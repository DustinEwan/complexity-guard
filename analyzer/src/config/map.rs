use crate::config::CONFIG_DIR;
use anyhow::{Context, Result};
use serde::{Deserialize, Serialize};
use std::collections::HashSet;
use std::fs;
use std::path::{Path, PathBuf};

pub const MAP_FILE: &str = "map.yaml";

/// Implementation-to-spec mapping entry in `.complexity/map.yaml`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct TraceMapping {
    /// Symbol (`src/service.ts::searchBooks`), module (`src/audit.ts`), or infra path (`k8s/deploy.yaml`).
    pub target: String,
    /// Requirement IDs from `.complexity/spec.yaml` (or imported packs) satisfied by this target.
    pub satisfies: Vec<String>,
}

/// Explicit declaration in `.complexity/map.yaml` that a requirement from `spec.yaml`
/// (or an imported pack) is demanded by the overall system, but its complexity lives in
/// another layer outside this repository (e.g., managed cloud infra, API gateway, IdP).
/// Mutually exclusive with local `mappings`: delegated requirements justify zero local code.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct DelegatedRequirement {
    pub requirement: String,
    pub layer: String,
}

/// Repo-local traceability map (`.complexity/map.yaml`).
#[derive(Debug, Clone, PartialEq, Eq, Default, Serialize, Deserialize)]
pub struct ComplexityMap {
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub entry_points: Vec<String>,
    /// Additional custom framework/plugin entry points (supports scoped globs) merged
    /// alongside auto-inferred roots without overriding them.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub extra_entry_points: Vec<String>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub mappings: Vec<TraceMapping>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub delegated: Vec<DelegatedRequirement>,
}

impl ComplexityMap {
    pub fn delegated_ids(&self) -> HashSet<&str> {
        self.delegated.iter().map(|d| d.requirement.as_str()).collect()
    }
}

/// Match a POSIX path against a glob pattern supporting `*` (within a segment) and `**`
/// (zero or more path segments).
pub fn glob_matches(pattern: &str, path: &str) -> bool {
    let p_segs: Vec<&str> = pattern.split('/').collect();
    let s_segs: Vec<&str> = path.split('/').collect();
    match_segments(&p_segs, &s_segs)
}

fn match_segments(p: &[&str], s: &[&str]) -> bool {
    if p.is_empty() {
        return s.is_empty();
    }
    if p[0] == "**" {
        return match_segments(&p[1..], s) || (!s.is_empty() && match_segments(p, &s[1..]));
    }
    if s.is_empty() {
        return false;
    }
    match_single_segment(p[0], s[0]) && match_segments(&p[1..], &s[1..])
}

fn match_single_segment(pat: &str, text: &str) -> bool {
    let parts: Vec<&str> = pat.split('*').collect();
    if parts.len() == 1 {
        return pat == text;
    }
    let mut rest = text;
    if !parts[0].is_empty() {
        let Some(after) = rest.strip_prefix(parts[0]) else {
            return false;
        };
        rest = after;
    }
    let last = parts[parts.len() - 1];
    if !last.is_empty() {
        let Some(before) = rest.strip_suffix(last) else {
            return false;
        };
        rest = before;
    }
    for mid in &parts[1..parts.len() - 1] {
        if mid.is_empty() {
            continue;
        }
        let Some(pos) = rest.find(mid) else {
            return false;
        };
        rest = &rest[pos + mid.len()..];
    }
    true
}

/// Check whether an explicit `map.yaml` target (`file` or `file::symbol`) applies to
/// module `file_id`. Globs are disallowed in `mappings.target` to prevent over-attribution.
pub fn target_matches_file(target: &str, file_id: &str) -> bool {
    if target.contains('*') {
        return false;
    }
    let file_part = target.split_once("::").map_or(target, |(f, _)| f);
    file_part == file_id
}

pub fn map_path(repo_root: &Path) -> PathBuf {
    repo_root.join(CONFIG_DIR).join(MAP_FILE)
}

pub fn load_map(repo_root: &Path) -> Result<ComplexityMap> {
    let path = map_path(repo_root);
    if !path.exists() {
        return Ok(ComplexityMap::default());
    }
    let raw = fs::read_to_string(&path)
        .with_context(|| format!("failed to read map file {}", path.display()))?;
    serde_yaml::from_str(&raw)
        .with_context(|| format!("failed to parse YAML map {}", path.display()))
}

pub fn save_map(repo_root: &Path, map: &ComplexityMap) -> Result<PathBuf> {
    let path = map_path(repo_root);
    if let Some(parent) = path.parent() {
        fs::create_dir_all(parent)?;
    }
    let yaml = serde_yaml::to_string(map)?;
    fs::write(&path, yaml)?;
    Ok(path)
}
