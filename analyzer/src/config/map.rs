use crate::config::CONFIG_DIR;
use crate::ir::BoundaryMode;
use anyhow::{Context, Result};
use serde::{Deserialize, Serialize};
use std::borrow::Cow;
use std::collections::HashSet;
use std::fs;
use std::path::{Path, PathBuf};

pub const MAP_FILE: &str = "map.yaml";

/// Implementation-to-spec mapping entry in `.complexity/map.yaml`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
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
#[serde(deny_unknown_fields)]
pub struct DelegatedRequirement {
    pub requirement: String,
    pub layer: String,
}

/// Recursive subproject scope inside `.complexity/map.yaml`.
/// Supports nesting an `open_world` library/SDK inside a `closed_world` app, a `closed_world`
/// binary inside an `open_world` library, or arbitrary nesting (innermost matching `path` wins).
#[derive(Debug, Clone, PartialEq, Eq, Default, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ProjectScope {
    /// Directory prefix (repo-relative, or relative to its parent project's `path`).
    pub path: String,
    /// Optional boundary mode override (`open_world` or `closed_world`); inherits parent if omitted.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub boundary_mode: Option<BoundaryMode>,
    /// Optional explicit entry points scoped to this project.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub entry_points: Vec<String>,
    /// Additional entry points / globs scoped to this project.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub extra_entry_points: Vec<String>,
    /// Optional test-helper / fixture globs or directory prefixes scoped to this project.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub test_paths: Vec<String>,
    /// Requirement IDs automatically satisfied by roots discovered in this project.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub satisfies: Vec<String>,
    /// Optional explicit symbol/module mappings scoped to this project.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub mappings: Vec<TraceMapping>,
    /// Nested child subprojects (innermost matching `path` wins).
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub projects: Vec<ProjectScope>,
}

/// Flattened, repo-relative project scope produced by `ComplexityMap::flattened_projects`.
/// Sorted longest `path` first so the first matching scope is always the innermost one.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ResolvedProjectScope {
    pub path: String,
    pub boundary_mode: Option<BoundaryMode>,
    pub entry_points: Vec<String>,
    pub extra_entry_points: Vec<String>,
    pub test_paths: Vec<String>,
    pub satisfies: Vec<String>,
    pub mappings: Vec<TraceMapping>,
}

/// Repo-local traceability map (`.complexity/map.yaml`).
#[derive(Debug, Clone, PartialEq, Eq, Default, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ComplexityMap {
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub entry_points: Vec<String>,
    /// Additional custom framework/plugin entry points (supports scoped globs) merged
    /// alongside explicit `entry_points` and auto-inferred roots.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub extra_entry_points: Vec<String>,
    /// Optional scoped globs or directory prefixes declaring additional test-helper /
    /// test-fixture paths that belong to the stratified test layer rather than production code
    /// (e.g., `internal/testutil/**`, `mcp/mcptest/**`, `src/test-helpers/**`).
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub test_paths: Vec<String>,
    /// Nested subprojects with independent `boundary_mode`, `entry_points`, `test_paths`,
    /// and requirement attribution (`satisfies`). Innermost matching `path` wins.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub projects: Vec<ProjectScope>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub mappings: Vec<TraceMapping>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub delegated: Vec<DelegatedRequirement>,
}

impl ComplexityMap {
    pub fn delegated_ids(&self) -> HashSet<&str> {
        self.delegated.iter().map(|d| d.requirement.as_str()).collect()
    }

    /// Recursively flatten all nested `projects:` into repo-relative scopes sorted longest-path
    /// first so the first matching scope for any file is always its innermost project.
    pub fn flattened_projects(&self) -> Vec<ResolvedProjectScope> {
        let mut out = Vec::new();
        flatten_project_list(&self.projects, "", None, &mut out);
        out.sort_by(|a, b| b.path.len().cmp(&a.path.len()).then_with(|| a.path.cmp(&b.path)));
        out
    }

    /// Check whether `file_id` matches any configured `test_paths` entry (root or nested project).
    pub fn matches_test_path(&self, file_id: &str) -> bool {
        if matches_any_test_pattern(&self.test_paths, file_id) {
            return true;
        }
        if self.projects.is_empty() {
            return false;
        }
        self.flattened_projects()
            .iter()
            .any(|p| matches_any_test_pattern(&p.test_paths, file_id))
    }

    /// Materialize a `ComplexityMap` whose `mappings` include explicit root mappings, qualified
    /// nested-project mappings, and automatic root attributions from any nested project's
    /// `satisfies:` list. Zero-copy (`Cow::Borrowed`) when `projects` is empty.
    pub fn resolve_for_roots(&self, roots: &[String]) -> Cow<'_, ComplexityMap> {
        if self.projects.is_empty() {
            return Cow::Borrowed(self);
        }
        let scopes = self.flattened_projects();
        let mut resolved = self.clone();
        for scope in &scopes {
            resolved.mappings.extend(scope.mappings.iter().cloned());
        }
        let mapped_files: HashSet<String> = resolved
            .mappings
            .iter()
            .filter(|m| !m.target.contains('*'))
            .map(|m| {
                m.target
                    .split_once("::")
                    .map_or(m.target.as_str(), |(f, _)| f)
                    .to_string()
            })
            .collect();

        for root in roots {
            if mapped_files.contains(root.as_str()) {
                continue;
            }
            if let Some(idx) = deepest_project_index(&scopes, root) {
                if !scopes[idx].satisfies.is_empty() {
                    resolved.mappings.push(TraceMapping {
                        target: root.clone(),
                        satisfies: scopes[idx].satisfies.clone(),
                    });
                }
            }
        }
        Cow::Owned(resolved)
    }
}

/// Return the index of the innermost matching project scope in a longest-first slice.
pub fn deepest_project_index(scopes: &[ResolvedProjectScope], file_id: &str) -> Option<usize> {
    scopes.iter().position(|s| scope_contains_file(&s.path, file_id))
}

/// Check whether `file_id` lies inside project directory `scope_path`.
pub fn scope_contains_file(scope_path: &str, file_id: &str) -> bool {
    if scope_path.is_empty() {
        return true;
    }
    file_id == scope_path || file_id.starts_with(&format!("{scope_path}/"))
}

fn flatten_project_list(
    list: &[ProjectScope],
    parent_path: &str,
    parent_mode: Option<BoundaryMode>,
    out: &mut Vec<ResolvedProjectScope>,
) {
    for p in list {
        let full_path = qualify_scope_path(parent_path, &p.path);
        if full_path.is_empty() {
            continue;
        }
        let effective_mode = p.boundary_mode.or(parent_mode);
        let entry_points = p
            .entry_points
            .iter()
            .map(|e| qualify_scope_path(&full_path, e))
            .collect();
        let extra_entry_points = p
            .extra_entry_points
            .iter()
            .map(|e| qualify_scope_path(&full_path, e))
            .collect();
        let test_paths = p
            .test_paths
            .iter()
            .map(|t| qualify_scope_path(&full_path, t))
            .collect();
        let mappings = p
            .mappings
            .iter()
            .map(|m| TraceMapping {
                target: qualify_mapping_target(&full_path, &m.target),
                satisfies: m.satisfies.clone(),
            })
            .collect();

        out.push(ResolvedProjectScope {
            path: full_path.clone(),
            boundary_mode: effective_mode,
            entry_points,
            extra_entry_points,
            test_paths,
            satisfies: p.satisfies.clone(),
            mappings,
        });
        flatten_project_list(&p.projects, &full_path, effective_mode, out);
    }
}

fn normalize_rel_prefix(raw: &str) -> &str {
    raw.trim()
        .trim_start_matches("./")
        .trim_start_matches('/')
        .trim_end_matches('/')
}

fn qualify_scope_path(scope_path: &str, raw: &str) -> String {
    let norm = normalize_rel_prefix(raw);
    if norm.is_empty() {
        return String::new();
    }
    if scope_path.is_empty()
        || norm == scope_path
        || norm.starts_with(&format!("{scope_path}/"))
    {
        norm.to_string()
    } else {
        format!("{scope_path}/{norm}")
    }
}

fn qualify_mapping_target(scope_path: &str, raw: &str) -> String {
    if let Some((file, sym)) = raw.split_once("::") {
        format!("{}::{sym}", qualify_scope_path(scope_path, file))
    } else {
        qualify_scope_path(scope_path, raw)
    }
}

fn matches_any_test_pattern(patterns: &[String], file_id: &str) -> bool {
    patterns.iter().any(|raw| {
        let pat = normalize_rel_prefix(raw);
        if pat.is_empty() {
            return false;
        }
        if pat.contains('*') {
            glob_matches(pat, file_id)
        } else {
            file_id == pat || file_id.starts_with(&format!("{pat}/"))
        }
    })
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
