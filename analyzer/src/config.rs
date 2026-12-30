use crate::ir::{AxisWeights, BoundaryMode, ProtectedAspect};
use anyhow::{Context, Result};
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, HashSet};
use std::fs;
use std::path::{Path, PathBuf};

pub const CONFIG_DIR: &str = ".complexity";
pub const SPEC_FILE: &str = "spec.yaml";
pub const MAP_FILE: &str = "map.yaml";
pub const POLICY_FILE: &str = "policy.yaml";

const STD_HIPAA_YAML: &str = include_str!("../../packs/hipaa.yaml");
const STD_SOC2_YAML: &str = include_str!("../../packs/soc2.yaml");
const STD_MULTI_TENANT_YAML: &str = include_str!("../../packs/multi-tenant.yaml");
const STD_HIGH_AVAILABILITY_YAML: &str = include_str!("../../packs/high-availability.yaml");

/// A uniform intrinsic requirement in `.complexity/spec.yaml` or an imported pack.
/// Completely implementation-agnostic (contains zero file paths).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Requirement {
    pub id: String,
    pub summary: String,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub protects: Vec<ProtectedAspect>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub volatility: Option<u64>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub flag: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub verify: Option<String>,
}

/// Reusable pack file format (`packs/*.yaml`).
#[derive(Debug, Clone, PartialEq, Eq, Default, Serialize, Deserialize)]
pub struct RequirementPack {
    #[serde(default)]
    pub requirements: Vec<Requirement>,
}

/// Repo-local implementation-agnostic specification (`.complexity/spec.yaml`).
#[derive(Debug, Clone, PartialEq, Eq, Default, Serialize, Deserialize)]
pub struct ComplexitySpec {
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub boundary_mode: Option<BoundaryMode>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub imports: Vec<String>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub requirements: Vec<Requirement>,
}

/// Resolved specification with all imported packs expanded into a single requirement table.
#[derive(Debug, Clone, Default)]
pub struct ResolvedSpec {
    /// True when `.complexity/spec.yaml` (or explicit requirements) is present (Mode A).
    pub is_defined: bool,
    pub boundary_mode: Option<BoundaryMode>,
    pub requirements: BTreeMap<String, Requirement>,
}

impl ResolvedSpec {
    /// Active runtime feature flags justified by at least one requirement in the spec.
    pub fn active_flags(&self) -> HashSet<String> {
        self.requirements
            .values()
            .filter_map(|r| r.flag.clone())
            .collect()
    }
}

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

/// Anti-catch-all guard for glob patterns in `map.yaml` `mappings.target`:
/// A glob is permitted iff it EITHER has at least 2 concrete leading directory segments
/// before the first wildcard (e.g. `src/permissions/**`, `packages/mcp/**`) OR constrains
/// the filename beyond a generic wildcard/extension (e.g. `src/app/api/**/contract*.ts`,
/// `**/route.ts`). Blocks repo-wide catch-alls like `**`, `src/**`, `**/*.ts`.
pub fn is_valid_mapping_glob(pattern: &str) -> bool {
    if !pattern.contains('*') {
        return true;
    }
    let file_pat = pattern.split_once("::").map_or(pattern, |(f, _)| f);
    let segs: Vec<&str> = file_pat.split('/').collect();
    let concrete_prefix = segs.iter().take_while(|s| !s.contains('*')).count();
    if concrete_prefix >= 2 {
        return true;
    }
    let last = segs.last().copied().unwrap_or("");
    has_specific_filename_pattern(last)
}

fn has_specific_filename_pattern(last: &str) -> bool {
    if last.is_empty() || last == "*" || last == "**" {
        return false;
    }
    let stem = last.split('.').next().unwrap_or("");
    !stem.is_empty() && stem != "*" && stem != "**"
}

/// Check whether a `map.yaml` target (exact file, `file::symbol`, or valid scoped glob)
/// applies to a module `file_id`.
pub fn target_matches_file(target: &str, file_id: &str) -> bool {
    let file_pat = target.split_once("::").map_or(target, |(f, _)| f);
    if file_pat.contains('*') {
        is_valid_mapping_glob(file_pat) && glob_matches(file_pat, file_id)
    } else {
        file_pat == file_id
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct AcceptedWaiver {
    pub id: String,
    pub reason: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub adr: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub owner: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub expires: Option<String>,
}

/// Repo-local governance policy (`.complexity/policy.yaml`) mirroring `ComplexityPolicy`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ComplexityPolicy {
    #[serde(default)]
    pub allowance: u64,
    #[serde(default = "default_max_cognitive")]
    pub max_cognitive: u64,
    #[serde(default = "default_max_cyclomatic")]
    pub max_cyclomatic: u64,
    #[serde(default)]
    pub axis_weights: AxisWeights,
    #[serde(default)]
    pub accepted: Vec<AcceptedWaiver>,
}

fn default_max_cognitive() -> u64 {
    20
}

fn default_max_cyclomatic() -> u64 {
    35
}

impl Default for ComplexityPolicy {
    fn default() -> Self {
        Self {
            allowance: 0,
            max_cognitive: default_max_cognitive(),
            max_cyclomatic: default_max_cyclomatic(),
            axis_weights: AxisWeights::default(),
            accepted: Vec::new(),
        }
    }
}

impl ComplexityPolicy {
    pub fn accepted_ids(&self) -> HashSet<&str> {
        self.accepted.iter().map(|w| w.id.as_str()).collect()
    }

    pub fn upsert_waiver(&mut self, waiver: AcceptedWaiver) {
        if let Some(existing) = self.accepted.iter_mut().find(|w| w.id == waiver.id) {
            *existing = waiver;
        } else {
            self.accepted.push(waiver);
        }
    }
}

pub fn spec_path(repo_root: &Path) -> PathBuf {
    repo_root.join(CONFIG_DIR).join(SPEC_FILE)
}

pub fn map_path(repo_root: &Path) -> PathBuf {
    repo_root.join(CONFIG_DIR).join(MAP_FILE)
}

pub fn policy_path(repo_root: &Path) -> PathBuf {
    repo_root.join(CONFIG_DIR).join(POLICY_FILE)
}

pub fn load_spec(repo_root: &Path) -> Result<ComplexitySpec> {
    let path = spec_path(repo_root);
    if !path.exists() {
        return Ok(ComplexitySpec::default());
    }
    let raw = fs::read_to_string(&path)
        .with_context(|| format!("failed to read spec file {}", path.display()))?;
    serde_yaml::from_str(&raw)
        .with_context(|| format!("failed to parse YAML spec {}", path.display()))
}

pub fn resolve_spec(repo_root: &Path, spec: &ComplexitySpec) -> Result<ResolvedSpec> {
    let is_defined =
        spec_path(repo_root).exists() || !spec.imports.is_empty() || !spec.requirements.is_empty();
    let mut requirements = BTreeMap::new();

    for import_ref in &spec.imports {
        let pack = load_pack(repo_root, import_ref)?;
        for req in pack.requirements {
            requirements.insert(req.id.clone(), req);
        }
    }
    for req in &spec.requirements {
        requirements.insert(req.id.clone(), req.clone());
    }

    Ok(ResolvedSpec {
        is_defined,
        boundary_mode: spec.boundary_mode,
        requirements,
    })
}

fn load_pack(repo_root: &Path, import_ref: &str) -> Result<RequirementPack> {
    let normalized = import_ref.split('@').next().unwrap_or(import_ref).trim();
    match normalized {
        "std/hipaa" => return Ok(serde_yaml::from_str(STD_HIPAA_YAML)?),
        "std/soc2" => return Ok(serde_yaml::from_str(STD_SOC2_YAML)?),
        "std/multi-tenant" => return Ok(serde_yaml::from_str(STD_MULTI_TENANT_YAML)?),
        "std/high-availability" => return Ok(serde_yaml::from_str(STD_HIGH_AVAILABILITY_YAML)?),
        _ => {}
    }

    let candidates = [
        repo_root.join(CONFIG_DIR).join(import_ref),
        repo_root.join(import_ref),
    ];
    for candidate in candidates {
        if candidate.exists() {
            let raw = fs::read_to_string(&candidate)
                .with_context(|| format!("failed to read pack {}", candidate.display()))?;
            return serde_yaml::from_str(&raw)
                .with_context(|| format!("failed to parse pack {}", candidate.display()));
        }
    }
    anyhow::bail!("could not resolve spec pack import '{import_ref}'")
}

pub fn save_spec(repo_root: &Path, spec: &ComplexitySpec) -> Result<PathBuf> {
    let path = spec_path(repo_root);
    if let Some(parent) = path.parent() {
        fs::create_dir_all(parent)?;
    }
    let yaml = serde_yaml::to_string(spec)?;
    fs::write(&path, yaml)?;
    Ok(path)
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

pub fn load_policy(repo_root: &Path) -> Result<ComplexityPolicy> {
    let path = policy_path(repo_root);
    if !path.exists() {
        return Ok(ComplexityPolicy::default());
    }
    let raw = fs::read_to_string(&path)
        .with_context(|| format!("failed to read policy file {}", path.display()))?;
    let mut policy: ComplexityPolicy = serde_yaml::from_str(&raw)
        .with_context(|| format!("failed to parse YAML policy {}", path.display()))?;
    policy.axis_weights.code = policy.axis_weights.code.max(1);
    policy.axis_weights.ops = policy.axis_weights.ops.max(1);
    policy.axis_weights.cognitive = policy.axis_weights.cognitive.max(1);
    policy.max_cognitive = policy.max_cognitive.max(1);
    policy.max_cyclomatic = policy.max_cyclomatic.max(1);
    Ok(policy)
}

pub fn save_policy(repo_root: &Path, policy: &ComplexityPolicy) -> Result<PathBuf> {
    let path = policy_path(repo_root);
    if let Some(parent) = path.parent() {
        fs::create_dir_all(parent)?;
    }
    let yaml = serde_yaml::to_string(policy)?;
    fs::write(&path, yaml)?;
    Ok(path)
}
