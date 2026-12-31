use crate::config::policy::{ComplexityPolicy, today_iso_date};
use crate::config::{CONFIG_DIR, ComplexityMap, ResolvedSpec};
use crate::engine::{self, AnalyzeOptions};
use crate::extract::extract_repo_incremental;
use crate::extract::git::{GitSignals, git_head_sha};
use crate::extract::ExtractedModule;
use crate::ir::{AnalysisReport, ComplexityIr};
use anyhow::Result;
use flate2::Compression;
use flate2::read::ZlibDecoder;
use flate2::write::ZlibEncoder;
use serde::{Deserialize, Serialize};
use std::collections::BTreeMap;
use std::fs;
use std::io::{Read, Write};
use std::path::{Path, PathBuf};

pub const CACHE_FILE: &str = "cache.cx";
const CACHE_MAGIC: &[u8; 5] = b"CXGH\x07";

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct CachedFile {
    pub blake3_hex: String,
    pub module: ExtractedModule,
}

#[derive(Debug, Default, Serialize, Deserialize)]
pub struct RepoCache {
    /// Per-file BLAKE3 hash -> parsed Tree-sitter `ExtractedModule` (Layer 1 cache).
    pub files: BTreeMap<String, CachedFile>,
    /// Cached Git churn/co-change signals keyed by HEAD SHA (Layer 2 cache).
    pub git_head: Option<String>,
    pub git_signals: GitSignals,
    /// Composite BLAKE3 over all file hashes + git HEAD + spec/map/policy (Layer 3 cache).
    pub composite_hash: Option<String>,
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

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum CacheHitKind {
    FullHit,
    Incremental,
    Cold,
}

pub fn cache_path(repo_root: &Path) -> PathBuf {
    repo_root.join(CONFIG_DIR).join(CACHE_FILE)
}

pub fn load_cache(repo_root: &Path) -> Option<RepoCache> {
    let bytes = fs::read(cache_path(repo_root)).ok()?;
    if bytes.len() < CACHE_MAGIC.len() || &bytes[..CACHE_MAGIC.len()] != CACHE_MAGIC {
        return None;
    }
    let mut decoder = ZlibDecoder::new(&bytes[CACHE_MAGIC.len()..]);
    let mut raw = Vec::new();
    decoder.read_to_end(&mut raw).ok()?;
    rmp_serde::from_slice(&raw).ok()
}

pub fn save_cache(repo_root: &Path, cache: &RepoCache) -> Result<()> {
    let path = cache_path(repo_root);
    if let Some(parent) = path.parent() {
        fs::create_dir_all(parent)?;
    }
    let raw = rmp_serde::to_vec_named(cache)?;
    let mut encoder = ZlibEncoder::new(Vec::new(), Compression::fast());
    encoder.write_all(&raw)?;
    let compressed = encoder.finish()?;

    let mut out = Vec::with_capacity(CACHE_MAGIC.len() + compressed.len());
    out.extend_from_slice(CACHE_MAGIC);
    out.extend_from_slice(&compressed);

    let tmp_path = path.with_extension(format!("cx.{}.tmp", std::process::id()));
    fs::write(&tmp_path, out)?;
    fs::rename(&tmp_path, &path)?;
    Ok(())
}

/// Compute a deterministic BLAKE3 digest over `cx` version, resolved spec, map, policy,
/// evaluation date (`as_of`), optional focus bundle, and git HEAD.
pub fn config_digest(
    spec: &ResolvedSpec,
    map: &ComplexityMap,
    policy: &ComplexityPolicy,
    git_head: Option<&str>,
    as_of: &str,
    focus_bundle: Option<&str>,
) -> String {
    let mut hasher = blake3::Hasher::new();
    hasher.update(CACHE_MAGIC);
    hasher.update(env!("CARGO_PKG_VERSION").as_bytes());
    hasher.update(as_of.as_bytes());
    if let Some(fb) = focus_bundle {
        hasher.update(b"F:");
        hasher.update(fb.as_bytes());
    }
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
    if let Ok(b) = serde_json::to_vec(policy) {
        hasher.update(&b);
    }
    if let Some(head) = git_head {
        hasher.update(head.as_bytes());
    }
    hasher.finalize().to_hex().to_string()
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

/// Run incremental cached extraction + analysis with explicit `AnalyzeOptions` (`as_of`, `focus_bundle`).
pub fn run_cached_analysis_with_options(
    repo_root: &Path,
    spec: &ResolvedSpec,
    map: &ComplexityMap,
    policy: &ComplexityPolicy,
    use_cache: bool,
    opts: AnalyzeOptions<'_>,
) -> Result<CachedRunResult> {
    let existing = if use_cache {
        load_cache(repo_root)
    } else {
        None
    };
    let had_cache = existing.is_some();
    let mut cache = existing.unwrap_or_default();

    let head_sha = git_head_sha(repo_root);
    let effective_date = opts
        .as_of
        .map(str::to_string)
        .unwrap_or_else(today_iso_date);
    let cfg_hash = config_digest(
        spec,
        map,
        policy,
        head_sha.as_deref(),
        &effective_date,
        opts.focus_bundle,
    );

    let outcome = extract_repo_incremental(repo_root, spec, map, &mut cache, &cfg_hash, head_sha)?;
    if outcome.full_hit {
        if let (Some(ir), Some(report)) = (cache.ir.clone(), cache.report.clone()) {
            return Ok(CachedRunResult {
                ir,
                report,
                cache_hit: CacheHitKind::FullHit,
                parsed_files: 0,
                total_files: outcome.total_files,
            });
        }
    }

    let report = engine::analyze_with_options(
        &outcome.ir,
        spec,
        map,
        policy,
        AnalyzeOptions {
            as_of: Some(&effective_date),
            focus_bundle: opts.focus_bundle,
        },
    );
    let hit_kind = if had_cache && outcome.parsed_files < outcome.total_files {
        CacheHitKind::Incremental
    } else {
        CacheHitKind::Cold
    };

    if use_cache {
        cache.composite_hash = Some(outcome.composite_hash);
        cache.ir = Some(outcome.ir.clone());
        cache.report = Some(report.clone());
        let _ = save_cache(repo_root, &cache);
    }

    Ok(CachedRunResult {
        ir: outcome.ir,
        report,
        cache_hit: hit_kind,
        parsed_files: outcome.parsed_files,
        total_files: outcome.total_files,
    })
}
