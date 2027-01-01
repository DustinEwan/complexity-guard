use crate::config::policy::{ComplexityPolicy, today_iso_date};
use crate::config::{CONFIG_DIR, ComplexityMap, ResolvedSpec};
use crate::engine::{self, AnalyzeOptions};
use crate::extract::git::{GitSignals, git_head_sha};
use crate::extract::{
    ExtractedModule, extract_repo_incremental_from_walk, verify_walk_unchanged, walk_repo,
};
use crate::ir::{AnalysisReport, ComplexityIr};
use anyhow::Result;
use serde::{Deserialize, Serialize};
use std::collections::BTreeMap;
use std::fs;
use std::ops::Range;
use std::path::{Path, PathBuf};
use std::time::{SystemTime, UNIX_EPOCH};

pub const CACHE_FILE: &str = "cache.cx";
/// Framed LZ4 cache: `[MAGIC][hdr_len][hdr][rep_len][rep][ir_len][ir][files_len][files]`.
const CACHE_MAGIC: &[u8; 5] = b"CXGH\x0c";

#[derive(Debug, Clone, Default, Serialize, Deserialize)]
pub struct FileStamp {
    pub blake3_hex: String,
    pub byte_len: u64,
    pub mtime_secs: i64,
    pub mtime_nanos: u32,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct CachedFile {
    pub blake3_hex: String,
    pub module: ExtractedModule,
}

#[derive(Debug, Default, Serialize, Deserialize)]
struct CacheHeader {
    saved_at_secs: i64,
    file_stamps: BTreeMap<String, FileStamp>,
    git_head: Option<String>,
    composite_hash: Option<String>,
    analysis_hash: Option<String>,
    report_hash: Option<String>,
}

#[derive(Debug, Default, Serialize, Deserialize)]
struct CachedFilesPayload {
    files: BTreeMap<String, CachedFile>,
    git_signals: GitSignals,
}

#[derive(Debug, Default, Serialize, Deserialize)]
pub struct RepoCache {
    pub saved_at_secs: i64,
    pub file_stamps: BTreeMap<String, FileStamp>,
    /// Per-file BLAKE3 hash -> parsed Tree-sitter `ExtractedModule` (Layer 1 cache).
    pub files: BTreeMap<String, CachedFile>,
    /// Cached Git churn/co-change signals keyed by HEAD SHA (Layer 2 cache).
    pub git_head: Option<String>,
    pub git_signals: GitSignals,
    /// Composite BLAKE3 over all file hashes + git HEAD + spec/map (Layer 3a IR cache).
    pub composite_hash: Option<String>,
    /// Composite BLAKE3 over `composite_hash` + detector thresholds (`max_cognitive`, `max_cyclomatic`, `axis_weights`).
    pub analysis_hash: Option<String>,
    /// Composite BLAKE3 over `analysis_hash` + policy waivers/deferred/allowance + `as_of` + `focus_bundle`.
    pub report_hash: Option<String>,
    pub ir: Option<ComplexityIr>,
    pub report: Option<AnalysisReport>,
}

pub struct CachedRunResult {
    pub ir: ComplexityIr,
    pub report: AnalysisReport,
    pub cache_hit: CacheHitKind,
    pub parsed_files: usize,
    pub total_files: usize,
}

pub struct CachedReportResult {
    pub report: AnalysisReport,
    pub cache_hit: CacheHitKind,
    pub parsed_files: usize,
    pub total_files: usize,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum CacheHitKind {
    FullHit,
    Incremental,
    Cold,
}

struct RawCacheFile {
    bytes: Vec<u8>,
    header_range: Range<usize>,
    report_range: Range<usize>,
    ir_range: Range<usize>,
    files_range: Range<usize>,
}

impl RawCacheFile {
    fn open(repo_root: &Path) -> Option<Self> {
        let bytes = fs::read(cache_path(repo_root)).ok()?;
        if bytes.len() < CACHE_MAGIC.len() + 16 || &bytes[..CACHE_MAGIC.len()] != CACHE_MAGIC {
            return None;
        }
        let mut off = CACHE_MAGIC.len();
        let header_range = read_frame_range(&bytes, &mut off)?;
        let report_range = read_frame_range(&bytes, &mut off)?;
        let ir_range = read_frame_range(&bytes, &mut off)?;
        let files_range = read_frame_range(&bytes, &mut off)?;
        Some(Self {
            bytes,
            header_range,
            report_range,
            ir_range,
            files_range,
        })
    }

    fn decode_header(&self) -> Option<CacheHeader> {
        decode_section(&self.bytes[self.header_range.clone()])
    }

    fn decode_report(&self) -> Option<Option<AnalysisReport>> {
        decode_section(&self.bytes[self.report_range.clone()])
    }

    fn decode_ir(&self) -> Option<Option<ComplexityIr>> {
        decode_section(&self.bytes[self.ir_range.clone()])
    }

    fn decode_files(&self) -> Option<CachedFilesPayload> {
        decode_section(&self.bytes[self.files_range.clone()])
    }

    fn into_repo_cache(&self, header: CacheHeader, load_ir: bool, load_report: bool) -> RepoCache {
        let payload = self.decode_files().unwrap_or_default();
        let ir = if load_ir {
            self.decode_ir().flatten()
        } else {
            None
        };
        let report = if load_report {
            self.decode_report().flatten()
        } else {
            None
        };
        RepoCache {
            saved_at_secs: header.saved_at_secs,
            file_stamps: header.file_stamps,
            files: payload.files,
            git_head: header.git_head,
            git_signals: payload.git_signals,
            composite_hash: header.composite_hash,
            analysis_hash: header.analysis_hash,
            report_hash: header.report_hash,
            ir,
            report,
        }
    }
}

fn read_frame_range(bytes: &[u8], off: &mut usize) -> Option<Range<usize>> {
    let end_len = off.checked_add(4)?;
    if end_len > bytes.len() {
        return None;
    }
    let len = u32::from_le_bytes(bytes[*off..end_len].try_into().ok()?) as usize;
    let start = end_len;
    let end = start.checked_add(len)?;
    if end > bytes.len() {
        return None;
    }
    *off = end;
    Some(start..end)
}

fn encode_section<T: Serialize>(val: &T) -> Result<Vec<u8>> {
    let raw = rmp_serde::to_vec_named(val)?;
    Ok(lz4_flex::compress_prepend_size(&raw))
}

fn decode_section<T: for<'de> Deserialize<'de>>(compressed: &[u8]) -> Option<T> {
    let raw = lz4_flex::decompress_size_prepended(compressed).ok()?;
    rmp_serde::from_slice(&raw).ok()
}

fn write_framed_cache(
    repo_root: &Path,
    header: &[u8],
    report: &[u8],
    ir: &[u8],
    files: &[u8],
) -> Result<()> {
    let path = cache_path(repo_root);
    if let Some(parent) = path.parent() {
        fs::create_dir_all(parent)?;
    }
    let total = CACHE_MAGIC.len() + 16 + header.len() + report.len() + ir.len() + files.len();
    let mut out = Vec::with_capacity(total);
    out.extend_from_slice(CACHE_MAGIC);
    for section in [header, report, ir, files] {
        out.extend_from_slice(&(section.len() as u32).to_le_bytes());
        out.extend_from_slice(section);
    }
    let tmp_path = path.with_extension(format!("cx.{}.tmp", std::process::id()));
    fs::write(&tmp_path, out)?;
    fs::rename(&tmp_path, &path)?;
    Ok(())
}

fn now_unix_secs() -> i64 {
    SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .map(|d| d.as_secs() as i64)
        .unwrap_or(0)
}

pub fn cache_path(repo_root: &Path) -> PathBuf {
    repo_root.join(CONFIG_DIR).join(CACHE_FILE)
}

/// If `repo_root` has no local `.complexity/` directory, return the nearest ancestor directory
/// that already holds a ComplexityGuard config (`spec.yaml`, `map.yaml`, or `policy.yaml`).
/// Prevents `cx analyze <subdir>` from creating stray nested `<subdir>/.complexity/cache.cx`.
pub fn find_ancestor_config_root(repo_root: &Path) -> Option<PathBuf> {
    if repo_root.join(CONFIG_DIR).exists() {
        return None;
    }
    let canonical = repo_root
        .canonicalize()
        .unwrap_or_else(|_| repo_root.to_path_buf());
    for ancestor in canonical.ancestors().skip(1) {
        let cfg = ancestor.join(CONFIG_DIR);
        if cfg.join("spec.yaml").exists()
            || cfg.join("map.yaml").exists()
            || cfg.join("policy.yaml").exists()
        {
            return Some(ancestor.to_path_buf());
        }
    }
    None
}

pub fn load_cache(repo_root: &Path) -> Option<RepoCache> {
    let raw = RawCacheFile::open(repo_root)?;
    let header = raw.decode_header()?;
    Some(raw.into_repo_cache(header, true, true))
}

pub fn save_cache(repo_root: &Path, cache: &RepoCache) -> Result<()> {
    let header = CacheHeader {
        saved_at_secs: now_unix_secs(),
        file_stamps: cache.file_stamps.clone(),
        git_head: cache.git_head.clone(),
        composite_hash: cache.composite_hash.clone(),
        analysis_hash: cache.analysis_hash.clone(),
        report_hash: cache.report_hash.clone(),
    };
    let payload = CachedFilesPayload {
        files: cache.files.clone(),
        git_signals: cache.git_signals.clone(),
    };
    let hdr_bytes = encode_section(&header)?;
    let rep_bytes = encode_section(&cache.report)?;
    let ir_bytes = encode_section(&cache.ir)?;
    let files_bytes = encode_section(&payload)?;
    write_framed_cache(repo_root, &hdr_bytes, &rep_bytes, &ir_bytes, &files_bytes)
}

/// Fast-path persistence: rewrites ONLY the tiny `[header]` and `[report]` frames while
/// copying the raw compressed `[ir]` and `[files]` frames verbatim (zero re-compression).
fn patch_cached_header_and_report(
    repo_root: &Path,
    raw: &RawCacheFile,
    header: &CacheHeader,
    report: &Option<AnalysisReport>,
) -> Result<()> {
    let hdr_bytes = encode_section(header)?;
    let rep_bytes = encode_section(report)?;
    write_framed_cache(
        repo_root,
        &hdr_bytes,
        &rep_bytes,
        &raw.bytes[raw.ir_range.clone()],
        &raw.bytes[raw.files_range.clone()],
    )
}

/// Update `cache.cx`'s cached report & policy hash in-place after `cx policy prune` / `defer`
/// so the immediately following `cx analyze --check` and `git commit` hook are instant `FullHit`s.
pub fn update_cached_policy_report(
    repo_root: &Path,
    policy: &ComplexityPolicy,
    report: &mut AnalysisReport,
) {
    if find_ancestor_config_root(repo_root).is_some() {
        return;
    }
    let Some(raw) = RawCacheFile::open(repo_root) else {
        return;
    };
    let Some(mut header) = raw.decode_header() else {
        return;
    };
    let Some(analysis_hash) = header.analysis_hash.clone() else {
        return;
    };
    let today = today_iso_date();
    engine::reapply_policy(report, policy, &today, None);
    header.report_hash = Some(report_config_digest(&analysis_hash, policy, &today, None));
    let _ = patch_cached_header_and_report(repo_root, &raw, &header, &Some(report.clone()));
}

/// Compute a deterministic BLAKE3 digest over `cx` version, resolved spec, map, and git HEAD
/// (everything that affects `ComplexityIr`, independent of `policy.yaml` / `as_of` / `--focus`).
fn ir_config_digest(spec: &ResolvedSpec, map: &ComplexityMap, git_head: Option<&str>) -> String {
    let mut hasher = blake3::Hasher::new();
    hasher.update(CACHE_MAGIC);
    hasher.update(env!("CARGO_PKG_VERSION").as_bytes());
    hasher.update(if spec.is_defined { b"1" } else { b"0" });
    if let Ok(b) = serde_json::to_vec(&spec.boundary_mode) {
        hasher.update(&b);
    }
    if let Ok(b) = serde_json::to_vec(&spec.requirements) {
        hasher.update(&b);
    }
    if let Ok(b) = serde_json::to_vec(map) {
        hasher.update(&b);
    }
    if let Some(head) = git_head {
        hasher.update(head.as_bytes());
    }
    hasher.finalize().to_hex().to_string()
}

/// Compute a deterministic BLAKE3 digest over the IR composite hash plus detector thresholds
/// (`max_cognitive`, `max_cyclomatic`, `axis_weights`). Policy waivers/deferred/allowance/focus
/// are intentionally excluded so they can be re-applied in `< 1 ms` without re-running detectors.
fn analysis_config_digest(ir_composite_hash: &str, policy: &ComplexityPolicy) -> String {
    let mut hasher = blake3::Hasher::new();
    hasher.update(ir_composite_hash.as_bytes());
    hasher.update(&policy.max_cognitive.to_le_bytes());
    hasher.update(&policy.max_cyclomatic.to_le_bytes());
    hasher.update(&policy.effective_test_max_cognitive().to_le_bytes());
    hasher.update(&policy.effective_test_max_cyclomatic().to_le_bytes());
    if let Ok(b) = serde_json::to_vec(&policy.axis_weights) {
        hasher.update(&b);
    }
    hasher.finalize().to_hex().to_string()
}

/// Compute a deterministic BLAKE3 digest over the analysis hash plus policy evaluation inputs.
fn report_config_digest(
    analysis_hash: &str,
    policy: &ComplexityPolicy,
    as_of: &str,
    focus_bundle: Option<&str>,
) -> String {
    let mut hasher = blake3::Hasher::new();
    hasher.update(analysis_hash.as_bytes());
    hasher.update(as_of.as_bytes());
    if let Some(fb) = focus_bundle {
        hasher.update(b"F:");
        hasher.update(fb.as_bytes());
    }
    if let Ok(b) = serde_json::to_vec(policy) {
        hasher.update(&b);
    }
    hasher.finalize().to_hex().to_string()
}

/// Load cached `ComplexityIr` or extract incrementally without running `engine::analyze`
/// (used by read-only graph queries: `cx query`, `cx trace`, `cx explain-cohesion`).
pub fn load_or_extract_ir(
    repo_root: &Path,
    spec: &ResolvedSpec,
    map: &ComplexityMap,
    use_cache: bool,
) -> Result<ComplexityIr> {
    if !use_cache {
        return crate::extract::extract_repo(repo_root, spec, map);
    }
    let walk = walk_repo(repo_root);
    let head_sha = git_head_sha(repo_root);
    let ir_cfg_hash = ir_config_digest(spec, map, head_sha.as_deref());

    let raw = RawCacheFile::open(repo_root);
    let header = raw.as_ref().and_then(RawCacheFile::decode_header);
    if let (Some(raw_ref), Some(hdr)) = (&raw, &header) {
        if let Some(comp) =
            verify_walk_unchanged(&walk, &ir_cfg_hash, &hdr.file_stamps, hdr.saved_at_secs)
        {
            if hdr.composite_hash.as_deref() == Some(comp.as_str()) {
                if let Some(ir) = raw_ref.decode_ir().flatten() {
                    return Ok(ir);
                }
            }
        }
    }

    let mut cache = match (raw, header) {
        (Some(raw_file), Some(hdr)) => raw_file.into_repo_cache(hdr, true, false),
        _ => RepoCache::default(),
    };
    let outcome = extract_repo_incremental_from_walk(
        &walk,
        spec,
        map,
        &mut cache,
        &ir_cfg_hash,
        head_sha,
    )?;
    if !outcome.full_hit && find_ancestor_config_root(repo_root).is_none() {
        cache.composite_hash = Some(outcome.composite_hash);
        cache.analysis_hash = None;
        cache.report_hash = None;
        cache.report = None;
        cache.ir = Some(outcome.ir.clone());
        let _ = save_cache(repo_root, &cache);
    }
    Ok(outcome.ir)
}

/// Run incremental cached extraction + analysis against `.complexity/cache.cx`.
pub fn run_cached_analysis(
    repo_root: &Path,
    spec: &ResolvedSpec,
    map: &ComplexityMap,
    policy: &ComplexityPolicy,
    use_cache: bool,
) -> Result<CachedRunResult> {
    run_cached_analysis_with_options(
        repo_root,
        spec,
        map,
        policy,
        use_cache,
        AnalyzeOptions::default(),
    )
}

/// Fast report-only cached analysis (skips decoding `ir` and `files` completely on warm hits;
/// used by `cx analyze`, `mcp::analyze_repo`, `cx policy prune`, and `cx policy defer`).
pub fn run_cached_report_with_options(
    repo_root: &Path,
    spec: &ResolvedSpec,
    map: &ComplexityMap,
    policy: &ComplexityPolicy,
    use_cache: bool,
    opts: AnalyzeOptions<'_>,
) -> Result<CachedReportResult> {
    let walk = walk_repo(repo_root);
    let head_sha = git_head_sha(repo_root);
    let effective_date = opts
        .as_of
        .map(str::to_string)
        .unwrap_or_else(today_iso_date);
    let ir_cfg_hash = ir_config_digest(spec, map, head_sha.as_deref());

    let raw = if use_cache {
        RawCacheFile::open(repo_root)
    } else {
        None
    };
    let header = raw.as_ref().and_then(RawCacheFile::decode_header);

    if let (Some(raw_ref), Some(hdr)) = (&raw, &header) {
        if let Some(hit) = try_warm_report_hit(
            repo_root,
            raw_ref,
            hdr,
            &walk,
            &ir_cfg_hash,
            spec,
            map,
            policy,
            &effective_date,
            opts,
        ) {
            return Ok(hit);
        }
    }

    let had_cache = header.is_some();
    let mut cache = match (raw, header) {
        (Some(raw_file), Some(hdr)) => raw_file.into_repo_cache(hdr, true, false),
        _ => RepoCache::default(),
    };
    let res = compute_and_persist_full(
        repo_root,
        &walk,
        spec,
        map,
        policy,
        &mut cache,
        &ir_cfg_hash,
        head_sha,
        &effective_date,
        opts,
        use_cache,
        had_cache,
    )?;
    Ok(CachedReportResult {
        report: res.report,
        cache_hit: res.cache_hit,
        parsed_files: res.parsed_files,
        total_files: res.total_files,
    })
}

/// Run incremental cached extraction + analysis with explicit `AnalyzeOptions` (`as_of`, `focus_bundle`)
/// returning both `ComplexityIr` and `AnalysisReport`.
pub fn run_cached_analysis_with_options(
    repo_root: &Path,
    spec: &ResolvedSpec,
    map: &ComplexityMap,
    policy: &ComplexityPolicy,
    use_cache: bool,
    opts: AnalyzeOptions<'_>,
) -> Result<CachedRunResult> {
    let walk = walk_repo(repo_root);
    let head_sha = git_head_sha(repo_root);
    let effective_date = opts
        .as_of
        .map(str::to_string)
        .unwrap_or_else(today_iso_date);
    let ir_cfg_hash = ir_config_digest(spec, map, head_sha.as_deref());

    let raw = if use_cache {
        RawCacheFile::open(repo_root)
    } else {
        None
    };
    let header = raw.as_ref().and_then(RawCacheFile::decode_header);

    if let (Some(raw_ref), Some(hdr)) = (&raw, &header) {
        if let Some(hit) = try_warm_report_hit(
            repo_root,
            raw_ref,
            hdr,
            &walk,
            &ir_cfg_hash,
            spec,
            map,
            policy,
            &effective_date,
            opts,
        ) {
            if let Some(ir) = raw_ref.decode_ir().flatten() {
                return Ok(CachedRunResult {
                    ir,
                    report: hit.report,
                    cache_hit: hit.cache_hit,
                    parsed_files: hit.parsed_files,
                    total_files: hit.total_files,
                });
            }
        }
    }

    let had_cache = header.is_some();
    let mut cache = match (raw, header) {
        (Some(raw_file), Some(hdr)) => raw_file.into_repo_cache(hdr, true, false),
        _ => RepoCache::default(),
    };
    compute_and_persist_full(
        repo_root,
        &walk,
        spec,
        map,
        policy,
        &mut cache,
        &ir_cfg_hash,
        head_sha,
        &effective_date,
        opts,
        use_cache,
        had_cache,
    )
}

#[allow(clippy::too_many_arguments)]
fn try_warm_report_hit(
    repo_root: &Path,
    raw: &RawCacheFile,
    header: &CacheHeader,
    walk: &crate::extract::RepoWalk,
    ir_cfg_hash: &str,
    spec: &ResolvedSpec,
    map: &ComplexityMap,
    policy: &ComplexityPolicy,
    effective_date: &str,
    opts: AnalyzeOptions<'_>,
) -> Option<CachedReportResult> {
    let comp = verify_walk_unchanged(
        walk,
        ir_cfg_hash,
        &header.file_stamps,
        header.saved_at_secs,
    )?;
    if header.composite_hash.as_deref() != Some(comp.as_str()) {
        return None;
    }
    let total_files = header.file_stamps.len();
    let analysis_hash = analysis_config_digest(&comp, policy);
    let report_hash = report_config_digest(&analysis_hash, policy, effective_date, opts.focus_bundle);

    if header.report_hash.as_deref() == Some(report_hash.as_str()) {
        if let Some(report) = raw.decode_report().flatten() {
            return Some(CachedReportResult {
                report,
                cache_hit: CacheHitKind::FullHit,
                parsed_files: 0,
                total_files,
            });
        }
    }

    let is_default_view = opts.focus_bundle.is_none() && opts.as_of.is_none();
    if header.analysis_hash.as_deref() == Some(analysis_hash.as_str()) {
        if let Some(mut report) = raw.decode_report().flatten() {
            engine::reapply_policy(&mut report, policy, effective_date, opts.focus_bundle);
            if is_default_view && find_ancestor_config_root(repo_root).is_none() {
                let mut updated = clone_header(header);
                updated.report_hash = Some(report_hash);
                let _ = patch_cached_header_and_report(
                    repo_root,
                    raw,
                    &updated,
                    &Some(report.clone()),
                );
            }
            return Some(CachedReportResult {
                report,
                cache_hit: CacheHitKind::Incremental,
                parsed_files: 0,
                total_files,
            });
        }
    }

    let ir = raw.decode_ir().flatten()?;
    let report = engine::analyze_with_options(
        &ir,
        spec,
        map,
        policy,
        AnalyzeOptions {
            as_of: Some(effective_date),
            focus_bundle: opts.focus_bundle,
        },
    );
    if is_default_view && find_ancestor_config_root(repo_root).is_none() {
        let mut updated = clone_header(header);
        updated.analysis_hash = Some(analysis_hash);
        updated.report_hash = Some(report_hash);
        let _ = patch_cached_header_and_report(repo_root, raw, &updated, &Some(report.clone()));
    }
    Some(CachedReportResult {
        report,
        cache_hit: CacheHitKind::Incremental,
        parsed_files: 0,
        total_files,
    })
}

fn clone_header(h: &CacheHeader) -> CacheHeader {
    CacheHeader {
        saved_at_secs: h.saved_at_secs,
        file_stamps: h.file_stamps.clone(),
        git_head: h.git_head.clone(),
        composite_hash: h.composite_hash.clone(),
        analysis_hash: h.analysis_hash.clone(),
        report_hash: h.report_hash.clone(),
    }
}

#[allow(clippy::too_many_arguments)]
fn compute_and_persist_full(
    repo_root: &Path,
    walk: &crate::extract::RepoWalk,
    spec: &ResolvedSpec,
    map: &ComplexityMap,
    policy: &ComplexityPolicy,
    cache: &mut RepoCache,
    ir_cfg_hash: &str,
    head_sha: Option<String>,
    effective_date: &str,
    opts: AnalyzeOptions<'_>,
    use_cache: bool,
    had_cache: bool,
) -> Result<CachedRunResult> {
    let outcome = extract_repo_incremental_from_walk(
        walk,
        spec,
        map,
        cache,
        ir_cfg_hash,
        head_sha,
    )?;
    let analysis_hash = analysis_config_digest(&outcome.composite_hash, policy);
    let report_hash =
        report_config_digest(&analysis_hash, policy, effective_date, opts.focus_bundle);
    let report = engine::analyze_with_options(
        &outcome.ir,
        spec,
        map,
        policy,
        AnalyzeOptions {
            as_of: Some(effective_date),
            focus_bundle: opts.focus_bundle,
        },
    );
    let hit_kind = if had_cache && outcome.parsed_files < outcome.total_files {
        CacheHitKind::Incremental
    } else {
        CacheHitKind::Cold
    };

    if use_cache && find_ancestor_config_root(repo_root).is_none() {
        cache.composite_hash = Some(outcome.composite_hash);
        cache.analysis_hash = Some(analysis_hash);
        cache.report_hash = Some(report_hash);
        cache.ir = Some(outcome.ir.clone());
        cache.report = Some(report.clone());
        let _ = save_cache(repo_root, cache);
    }

    Ok(CachedRunResult {
        ir: outcome.ir,
        report,
        cache_hit: hit_kind,
        parsed_files: outcome.parsed_files,
        total_files: outcome.total_files,
    })
}
