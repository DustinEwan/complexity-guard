use crate::cache::{CachedFile, FileStamp, RepoCache};
use crate::config::{IGNORE_FILE, is_ignored_path, load_ignore_patterns};
use crate::extract::cpp::{is_c_header_path, parse_c_or_cpp};
use crate::extract::go::parse_go;
use crate::extract::metrics::ExtractedModule;
use crate::extract::python::parse_python;
use crate::extract::rust::parse_rust;
use crate::extract::typescript::parse_typescript;
use crate::ir::Language;
use anyhow::Result;
use ignore::WalkBuilder;
use std::collections::BTreeMap;
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
use std::time::UNIX_EPOCH;

enum FileScanOutcome {
    Hit(String, FileStamp),
    Parsed(String, FileStamp, Option<ExtractedModule>),
}

pub(crate) fn file_stat(abs_path: &Path) -> Option<(u64, i64, u32)> {
    let meta = fs::metadata(abs_path).ok()?;
    let mtime = meta.modified().ok()?;
    let (secs, nanos) = match mtime.duration_since(UNIX_EPOCH) {
        Ok(d) => (d.as_secs() as i64, d.subsec_nanos()),
        Err(e) => {
            let d = e.duration();
            (-(d.as_secs() as i64), d.subsec_nanos())
        }
    };
    Some((meta.len(), secs, nanos))
}

fn stat_matches_safely(
    stat: Option<(u64, i64, u32)>,
    stamp: &FileStamp,
    saved_at_secs: i64,
) -> bool {
    let Some((byte_len, mtime_secs, mtime_nanos)) = stat else {
        return false;
    };
    // Git-style racily-clean guard: only trust (len, mtime) without hashing when the file's
    // mtime is strictly older than the cache save time by > 1s.
    byte_len == stamp.byte_len
        && mtime_secs == stamp.mtime_secs
        && mtime_nanos == stamp.mtime_nanos
        && saved_at_secs > 0
        && mtime_secs < saved_at_secs.saturating_sub(1)
}

/// Fast header-only verification: checks whether all `candidates` still match `stamps`
/// (skipping file reads via `(byte_len, mtime)` when safe, falling back to BLAKE3 otherwise)
/// and returns the matching `composite_hash` if nothing changed.
pub(crate) fn verify_stamps_unchanged(
    candidates: &[(String, PathBuf)],
    manifests: &BTreeMap<String, String>,
    ops_cost: u64,
    cfg_hash: &str,
    stamps: &BTreeMap<String, FileStamp>,
    saved_at_secs: i64,
) -> Option<String> {
    if candidates.len() != stamps.len() {
        return None;
    }
    let changed = AtomicBool::new(false);
    let workers = worker_count(candidates.len(), 16);
    if workers <= 1 {
        for (rel, abs_path) in candidates {
            if !verify_one_stamp(rel, abs_path, stamps, saved_at_secs) {
                return None;
            }
        }
    } else {
        let cursor = AtomicUsize::new(0);
        std::thread::scope(|s| {
            for _ in 0..workers {
                s.spawn(|| {
                    while !changed.load(Ordering::Relaxed) {
                        let i = cursor.fetch_add(1, Ordering::Relaxed);
                        let Some((rel, abs_path)) = candidates.get(i) else {
                            break;
                        };
                        if !verify_one_stamp(rel, abs_path, stamps, saved_at_secs) {
                            changed.store(true, Ordering::Relaxed);
                            break;
                        }
                    }
                });
            }
        });
        if changed.load(Ordering::Relaxed) {
            return None;
        }
    }

    let hashes: BTreeMap<&str, &str> = stamps
        .iter()
        .map(|(k, v)| (k.as_str(), v.blake3_hex.as_str()))
        .collect();
    Some(compute_composite_hash_refs(&hashes, manifests, ops_cost, cfg_hash))
}

fn verify_one_stamp(
    rel: &str,
    abs_path: &Path,
    stamps: &BTreeMap<String, FileStamp>,
    saved_at_secs: i64,
) -> bool {
    let Some(stamp) = stamps.get(rel) else {
        return false;
    };
    let stat = file_stat(abs_path);
    if stat_matches_safely(stat, stamp, saved_at_secs) {
        return true;
    }
    let Ok(bytes) = fs::read(abs_path) else {
        return false;
    };
    blake3::hash(&bytes).to_hex().as_str() == stamp.blake3_hex
}

pub(crate) fn detect_language(path: &str) -> Option<Language> {
    let lower = path.to_ascii_lowercase();
    if is_ts_or_js_ext(&lower) {
        Some(Language::Typescript)
    } else if lower.ends_with(".rs") {
        Some(Language::Rust)
    } else if lower.ends_with(".py") {
        Some(Language::Python)
    } else if lower.ends_with(".go") {
        Some(Language::Go)
    } else if lower.ends_with(".c") || lower.ends_with(".h") {
        Some(Language::C)
    } else if is_cpp_ext(&lower) {
        Some(Language::Cpp)
    } else {
        None
    }
}

fn is_ts_or_js_ext(lower: &str) -> bool {
    [".ts", ".tsx", ".js", ".jsx", ".mjs", ".cjs"]
        .iter()
        .any(|ext| lower.ends_with(ext))
}

fn is_cpp_ext(lower: &str) -> bool {
    [
        ".cc", ".cpp", ".cxx", ".c++", ".hh", ".hpp", ".hxx", ".h++", ".ipp", ".tpp", ".inl",
        ".hip", ".cu", ".cuh",
    ]
    .iter()
    .any(|ext| lower.ends_with(ext))
}

fn parse_module(path: &str, source: &str) -> Result<Option<ExtractedModule>> {
    let in_test_file = is_test_code_file(path);
    match detect_language(path) {
        Some(Language::Typescript) => Ok(Some(parse_typescript(path, source, in_test_file)?)),
        Some(Language::Rust) => Ok(Some(parse_rust(path, source, in_test_file)?)),
        Some(Language::Python) => Ok(Some(parse_python(path, source)?)),
        Some(Language::Go) => parse_go(path, source),
        Some(Language::C | Language::Cpp) => Ok(Some(parse_c_or_cpp(path, source, in_test_file)?)),
        None => Ok(None),
    }
}

fn is_manifest_file(rel: &str) -> bool {
    let file_name = Path::new(rel)
        .file_name()
        .and_then(|s| s.to_str())
        .unwrap_or("");
    matches!(
        file_name,
        "tsconfig.json"
            | "package.json"
            | "Cargo.toml"
            | "pyproject.toml"
            | "go.mod"
            | "go.work"
            | "CMakeLists.txt"
            | "Makefile"
            | "meson.build"
            | "compile_commands.json"
    )
}

pub(crate) fn walk_repo_files(
    canonical_root: &Path,
) -> (Vec<(String, PathBuf)>, BTreeMap<String, String>, u64, usize) {
    let mut manifests: BTreeMap<String, String> = BTreeMap::new();
    let mut ops_cost: u64 = 0;
    let mut ignored_files: usize = 0;
    let ignore_patterns = load_ignore_patterns(canonical_root);

    let mut walker = WalkBuilder::new(canonical_root);
    walker.hidden(false).filter_entry(|entry| {
        let name = entry.file_name().to_string_lossy();
        !matches!(
            name.as_ref(),
            ".git" | ".lake" | "target" | "node_modules" | "dist" | "__pycache__" | ".venv" | "vendor"
        )
    });

    let mut candidate_files: Vec<(String, PathBuf)> = Vec::new();
    for entry in walker.build().flatten() {
        if !entry.file_type().map(|ft| ft.is_file()).unwrap_or(false) {
            continue;
        }
        let abs_path = entry.path().to_path_buf();
        let Ok(rel) = abs_path.strip_prefix(canonical_root) else {
            continue;
        };
        let rel_str = normalize_rel(rel);
        ops_cost += ops_weight_for_path(&rel_str);

        if (is_manifest_file(&rel_str) || rel_str == IGNORE_FILE)
            && !is_non_code_excluded(&rel_str)
            && !is_test_code_file(&rel_str)
        {
            if let Ok(bytes) = fs::read(&abs_path) {
                manifests.insert(rel_str.clone(), blake3::hash(&bytes).to_hex().to_string());
            }
        }

        if is_non_code_excluded(&rel_str) || detect_language(&rel_str).is_none() {
            continue;
        }
        if !ignore_patterns.is_empty() && is_ignored_path(&rel_str, &ignore_patterns) {
            ignored_files += 1;
            continue;
        }
        candidate_files.push((rel_str, abs_path));
    }

    (candidate_files, manifests, ops_cost, ignored_files)
}

fn worker_count(items: usize, min_items: usize) -> usize {
    if items < min_items {
        return 1;
    }
    std::thread::available_parallelism()
        .map(|n| n.get())
        .unwrap_or(1)
        .min(items)
}

/// Work-stealing parallel map preserving exact input slice ordering.
pub(crate) fn parallel_map_ordered<T: Sync, R: Send, F: Fn(&T) -> R + Sync>(
    items: &[T],
    f: F,
) -> Vec<R> {
    let workers = worker_count(items.len(), 8);
    if workers <= 1 {
        return items.iter().map(f).collect();
    }
    let cursor = AtomicUsize::new(0);
    let mut indexed: Vec<(usize, R)> = std::thread::scope(|s| {
        let handles: Vec<_> = (0..workers)
            .map(|_| {
                s.spawn(|| {
                    let mut local = Vec::new();
                    loop {
                        let i = cursor.fetch_add(1, Ordering::Relaxed);
                        let Some(item) = items.get(i) else {
                            break;
                        };
                        local.push((i, f(item)));
                    }
                    local
                })
            })
            .collect();
        let mut merged = Vec::with_capacity(items.len());
        for h in handles {
            merged.extend(h.join().expect("extract worker thread panicked"));
        }
        merged
    });
    indexed.sort_unstable_by_key(|(i, _)| *i);
    indexed.into_iter().map(|(_, r)| r).collect()
}

/// Single-pass parallel read + parse for uncached extraction (`--no-cache` / `extract_repo`).
pub(crate) fn extract_uncached_parallel(
    candidates: &[(String, PathBuf)],
) -> Result<BTreeMap<String, ExtractedModule>> {
    let workers = worker_count(candidates.len(), 16);
    if workers <= 1 {
        let mut out = BTreeMap::new();
        for (rel, abs_path) in candidates {
            if let Ok(source) = fs::read_to_string(abs_path) {
                if let Some(module) = parse_module(rel, &source)? {
                    out.insert(rel.clone(), module);
                }
            }
        }
        return Ok(out);
    }
    let cursor = AtomicUsize::new(0);
    let batches: Vec<Result<Vec<(String, ExtractedModule)>>> = std::thread::scope(|s| {
        let handles: Vec<_> = (0..workers)
            .map(|_| {
                s.spawn(|| {
                    let mut local = Vec::new();
                    loop {
                        let i = cursor.fetch_add(1, Ordering::Relaxed);
                        let Some((rel, abs_path)) = candidates.get(i) else {
                            break;
                        };
                        if let Ok(source) = fs::read_to_string(abs_path) {
                            if let Some(module) = parse_module(rel, &source)? {
                                local.push((rel.clone(), module));
                            }
                        }
                    }
                    Ok(local)
                })
            })
            .collect();
        handles
            .into_iter()
            .map(|h| h.join().expect("parser worker thread panicked"))
            .collect()
    });
    let mut out = BTreeMap::new();
    for batch in batches {
        for (rel, module) in batch? {
            out.insert(rel, module);
        }
    }
    Ok(out)
}

fn scan_one_incremental(
    rel: &str,
    abs_path: &Path,
    prev_stamps: &BTreeMap<String, FileStamp>,
    saved_at_secs: i64,
) -> Result<Option<FileScanOutcome>> {
    let stat = file_stat(abs_path);
    if let Some(prev) = prev_stamps.get(rel) {
        if stat_matches_safely(stat, prev, saved_at_secs) {
            return Ok(Some(FileScanOutcome::Hit(rel.to_string(), prev.clone())));
        }
    }
    let Ok(bytes) = fs::read(abs_path) else {
        return Ok(None);
    };
    let blake3_hex = blake3::hash(&bytes).to_hex().to_string();
    let (byte_len, mtime_secs, mtime_nanos) = stat.unwrap_or((bytes.len() as u64, 0, 0));
    let stamp = FileStamp {
        blake3_hex,
        byte_len,
        mtime_secs,
        mtime_nanos,
    };
    if prev_stamps
        .get(rel)
        .is_some_and(|c| c.blake3_hex == stamp.blake3_hex)
    {
        return Ok(Some(FileScanOutcome::Hit(rel.to_string(), stamp)));
    }
    let module = match String::from_utf8(bytes) {
        Ok(source) => parse_module(rel, &source)?,
        Err(_) => None,
    };
    Ok(Some(FileScanOutcome::Parsed(rel.to_string(), stamp, module)))
}

fn run_incremental_scan_workers(
    candidates: &[(String, PathBuf)],
    prev_stamps: &BTreeMap<String, FileStamp>,
    saved_at_secs: i64,
) -> Result<Vec<FileScanOutcome>> {
    let workers = worker_count(candidates.len(), 16);
    if workers <= 1 {
        let mut out = Vec::with_capacity(candidates.len());
        for (rel, abs_path) in candidates {
            if let Some(item) =
                scan_one_incremental(rel, abs_path, prev_stamps, saved_at_secs)?
            {
                out.push(item);
            }
        }
        return Ok(out);
    }
    let cursor = AtomicUsize::new(0);
    let batches: Vec<Result<Vec<FileScanOutcome>>> = std::thread::scope(|s| {
        let handles: Vec<_> = (0..workers)
            .map(|_| {
                s.spawn(|| {
                    let mut local = Vec::new();
                    loop {
                        let i = cursor.fetch_add(1, Ordering::Relaxed);
                        let Some((rel, abs_path)) = candidates.get(i) else {
                            break;
                        };
                        if let Some(item) =
                            scan_one_incremental(rel, abs_path, prev_stamps, saved_at_secs)?
                        {
                            local.push(item);
                        }
                    }
                    Ok(local)
                })
            })
            .collect();
        handles
            .into_iter()
            .map(|h| h.join().expect("scanner worker thread panicked"))
            .collect()
    });
    let mut out = Vec::with_capacity(candidates.len());
    for batch in batches {
        out.extend(batch?);
    }
    Ok(out)
}

/// Single-pass parallel hash + incremental parse directly into `cache.files` (zero module clones).
pub(crate) fn scan_and_extract_incremental(
    candidates: &[(String, PathBuf)],
    manifests: &BTreeMap<String, String>,
    ops_cost: u64,
    cfg_hash: &str,
    cache: &mut RepoCache,
) -> Result<(String, usize, usize)> {
    let mut prev_files = std::mem::take(&mut cache.files);
    let prev_stamps = std::mem::take(&mut cache.file_stamps);
    let saved_at_secs = cache.saved_at_secs;
    let outcomes = run_incremental_scan_workers(candidates, &prev_stamps, saved_at_secs)?;

    let mut new_stamps: BTreeMap<String, FileStamp> = BTreeMap::new();
    let mut new_cache_files: BTreeMap<String, CachedFile> = BTreeMap::new();
    let mut parsed_files: usize = 0;

    for outcome in outcomes {
        match outcome {
            FileScanOutcome::Hit(rel, stamp) => {
                if let Some(cached) = prev_files.remove(&rel) {
                    new_cache_files.insert(rel.clone(), cached);
                }
                new_stamps.insert(rel, stamp);
            }
            FileScanOutcome::Parsed(rel, stamp, opt_mod) => {
                if let Some(module) = opt_mod {
                    parsed_files += 1;
                    new_cache_files.insert(
                        rel.clone(),
                        CachedFile {
                            blake3_hex: stamp.blake3_hex.clone(),
                            module,
                        },
                    );
                }
                new_stamps.insert(rel, stamp);
            }
        }
    }

    let hashes: BTreeMap<&str, &str> = new_stamps
        .iter()
        .map(|(k, v)| (k.as_str(), v.blake3_hex.as_str()))
        .collect();
    let total_files = hashes.len();
    let composite_hash = compute_composite_hash_refs(&hashes, manifests, ops_cost, cfg_hash);
    cache.files = new_cache_files;
    cache.file_stamps = new_stamps;
    Ok((composite_hash, parsed_files, total_files))
}

fn compute_composite_hash_refs(
    hashes: &BTreeMap<&str, &str>,
    manifests: &BTreeMap<String, String>,
    ops_cost: u64,
    cfg_hash: &str,
) -> String {
    let mut hasher = blake3::Hasher::new();
    hasher.update(cfg_hash.as_bytes());
    hasher.update(&ops_cost.to_le_bytes());
    for (rel, hex) in manifests {
        hasher.update(b"M:");
        hasher.update(rel.as_bytes());
        hasher.update(b"\0");
        hasher.update(hex.as_bytes());
        hasher.update(b"\n");
    }
    for (rel, hex) in hashes {
        hasher.update(rel.as_bytes());
        hasher.update(b"\0");
        hasher.update(hex.as_bytes());
        hasher.update(b"\n");
    }
    hasher.finalize().to_hex().to_string()
}

fn normalize_rel(p: &Path) -> String {
    p.to_string_lossy().replace('\\', "/")
}

fn ops_weight_for_path(rel: &str) -> u64 {
    let lower = rel.to_ascii_lowercase();
    let file_name = Path::new(&lower)
        .file_name()
        .and_then(|s| s.to_str())
        .unwrap_or("");
    if file_name.starts_with("dockerfile") || file_name.starts_with("docker-compose") {
        5
    } else if lower.ends_with(".tf") {
        6
    } else if lower.starts_with(".github/workflows/")
        && (lower.ends_with(".yml") || lower.ends_with(".yaml"))
    {
        3
    } else if (lower.contains("k8s/") || lower.contains("helm/") || lower.contains("deploy/"))
        && (lower.ends_with(".yml") || lower.ends_with(".yaml"))
    {
        5
    } else {
        0
    }
}

pub(crate) fn is_non_code_excluded(rel: &str) -> bool {
    let lower = rel.to_ascii_lowercase();
    let file = Path::new(&lower)
        .file_name()
        .and_then(|s| s.to_str())
        .unwrap_or("");
    let excluded_prefix = [
        "testdata/",
        "examples/",
        "example/",
        "docs/",
        "doc/",
        "benches/",
        "bench/",
        "fixtures/",
        "playwright/",
    ];
    excluded_prefix
        .iter()
        .any(|p| lower.starts_with(p) || lower.contains(&format!("/{p}")))
        || file.ends_with(".d.ts")
        || file.ends_with(".min.js")
}

pub(crate) fn is_test_code_file(rel: &str) -> bool {
    let lower = rel.to_ascii_lowercase();
    let file = Path::new(&lower)
        .file_name()
        .and_then(|s| s.to_str())
        .unwrap_or("");
    let test_dirs = ["test/", "tests/", "test-d/"];
    test_dirs
        .iter()
        .any(|p| lower.starts_with(p) || lower.contains(&format!("/{p}")))
        || lower.contains("/__tests__/")
        || is_ts_js_test_filename(file)
        || (file.starts_with("test_") && file.ends_with(".py"))
        || file.ends_with("_test.py")
        || file == "conftest.py"
        || file.ends_with("_test.go")
        || file.ends_with("_test.rs")
        || file.ends_with("_tests.rs")
        || file == "tests.rs"
        || file == "test.rs"
        || is_cpp_test_filename(file)
}

fn is_ts_js_test_filename(file: &str) -> bool {
    [".ts", ".tsx", ".js", ".jsx", ".mjs", ".cjs"]
        .iter()
        .any(|ext| file.ends_with(&format!(".test{ext}")) || file.ends_with(&format!(".spec{ext}")))
}

fn is_cpp_test_filename(file: &str) -> bool {
    let cpp_exts = [".c", ".cc", ".cpp", ".cxx"];
    cpp_exts.iter().any(|ext| {
        file.ends_with(&format!("_test{ext}"))
            || file.ends_with(&format!("_tests{ext}"))
            || (file.starts_with("test_") && file.ends_with(ext))
    })
}

pub(crate) fn is_test_root_file(rel: &str, m: &ExtractedModule) -> bool {
    let lower = rel.to_ascii_lowercase();
    let file = Path::new(&lower)
        .file_name()
        .and_then(|s| s.to_str())
        .unwrap_or("");
    match m.language {
        Language::Rust => m.symbols.iter().any(|s| s.is_test),
        Language::Go => file.ends_with("_test.go"),
        Language::Typescript => is_ts_js_test_filename(file),
        Language::Python => {
            file.starts_with("test_") || file.ends_with("_test.py") || file == "conftest.py"
        }
        Language::C | Language::Cpp => {
            !is_c_header_path(rel)
                && (m.symbols.iter().any(|s| s.is_test) || is_cpp_test_filename(file))
        }
    }
}
