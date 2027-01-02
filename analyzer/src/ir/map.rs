use crate::ir::types::BoundaryMode;
pub use guard_policy::glob_matches;
use serde::{Deserialize, Serialize};
use std::borrow::Cow;
use std::collections::HashSet;

pub const MAP_FILE: &str = "map.yaml";

/// Implementation-to-spec mapping entry in `.complexity/map.yaml`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct TraceMapping {
    pub target: String,
    pub satisfies: Vec<String>,
}

/// Explicit declaration in `.complexity/map.yaml` that a requirement lives outside this repo.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct DelegatedRequirement {
    pub requirement: String,
    pub layer: String,
}

/// Recursive subproject scope inside `.complexity/map.yaml`.
#[derive(Debug, Clone, PartialEq, Eq, Default, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ProjectScope {
    pub path: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub boundary_mode: Option<BoundaryMode>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub entry_points: Vec<String>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub extra_entry_points: Vec<String>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub test_paths: Vec<String>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub satisfies: Vec<String>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub mappings: Vec<TraceMapping>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub projects: Vec<ProjectScope>,
}

/// Flattened, repo-relative project scope produced by `ComplexityMap::flattened_projects`.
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
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub extra_entry_points: Vec<String>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub test_paths: Vec<String>,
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

    pub fn flattened_projects(&self) -> Vec<ResolvedProjectScope> {
        let mut out = Vec::new();
        flatten_project_list(&self.projects, "", None, &mut out);
        out.sort_by(|a, b| b.path.len().cmp(&a.path.len()).then_with(|| a.path.cmp(&b.path)));
        out
    }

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

pub fn deepest_project_index(scopes: &[ResolvedProjectScope], file_id: &str) -> Option<usize> {
    scopes.iter().position(|s| scope_contains_file(&s.path, file_id))
}

pub fn scope_contains_file(scope_path: &str, file_id: &str) -> bool {
    if scope_path.is_empty() {
        return true;
    }
    file_id == scope_path || file_id.starts_with(&format!("{scope_path}/"))
}

pub fn target_matches_file(target: &str, file_id: &str) -> bool {
    if target.contains('*') {
        return false;
    }
    let file_part = target.split_once("::").map_or(target, |(f, _)| f);
    file_part == file_id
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
