pub mod map;
pub mod policy;

pub use map::{
    ComplexityMap, DelegatedRequirement, MAP_FILE, ProjectScope, ResolvedProjectScope,
    TraceMapping, deepest_project_index, glob_matches, load_map, map_path, save_map,
    scope_contains_file, target_matches_file,
};
pub use policy::{
    AcceptedWaiver, ComplexityPolicy, DeferredBundle, DeferredPriority, EffectiveWaivers,
    POLICY_FILE, is_date_expired, load_policy, parse_iso_date, policy_path, save_policy,
    today_iso_date,
};

use crate::ir::{BoundaryMode, ProtectedAspect};
use anyhow::{Context, Result};
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, HashSet};
use std::fs;
use std::path::{Path, PathBuf};

pub const CONFIG_DIR: &str = ".complexity";
pub const SPEC_FILE: &str = "spec.yaml";
pub const IGNORE_FILE: &str = ".complexityignore";

/// Load out-of-scope file exclusion patterns from `.complexityignore` at `repo_root`.
/// Intended strictly for non-authored generated/vendored artifacts (`src/generated/**`, `vendor/**`).
pub fn load_ignore_patterns(repo_root: &Path) -> Vec<String> {
    let path = repo_root.join(IGNORE_FILE);
    let Ok(raw) = fs::read_to_string(path) else {
        return Vec::new();
    };
    raw.lines()
        .map(str::trim)
        .filter(|l| !l.is_empty() && !l.starts_with('#'))
        .map(|l| {
            l.trim_start_matches("./")
                .trim_start_matches('/')
                .to_string()
        })
        .filter(|l| !l.is_empty())
        .collect()
}

/// Match a POSIX relative path against `.complexityignore` patterns.
/// Supports globs (`src/generated/**`, `*.pb.ts`, `*_generated.go`) as well as bare directory
/// prefixes (`vendor/` or `vendor`). Patterns without `/` match basenames at any depth
/// (standard `.gitignore` semantics).
pub fn is_ignored_path(rel_path: &str, patterns: &[String]) -> bool {
    let file_name = rel_path.rsplit_once('/').map_or(rel_path, |(_, f)| f);
    patterns.iter().any(|raw| {
        let pat = raw.trim_end_matches('/');
        if pat.contains('*') {
            glob_matches(pat, rel_path) || (!pat.contains('/') && glob_matches(pat, file_name))
        } else {
            rel_path == pat
                || rel_path.starts_with(&format!("{pat}/"))
                || (!pat.contains('/') && file_name == pat)
        }
    })
}

const STD_HIPAA_YAML: &str = include_str!("../../../packs/hipaa.yaml");
const STD_MULTI_TENANT_YAML: &str = include_str!("../../../packs/multi-tenant.yaml");
const STD_HIGH_AVAILABILITY_YAML: &str = include_str!("../../../packs/high-availability.yaml");

/// A uniform intrinsic requirement in `.complexity/spec.yaml` or an imported pack.
/// Completely implementation-agnostic (contains zero file paths).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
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
#[serde(deny_unknown_fields)]
pub struct RequirementPack {
    #[serde(default)]
    pub requirements: Vec<Requirement>,
}

/// Repo-local implementation-agnostic specification (`.complexity/spec.yaml`).
#[derive(Debug, Clone, PartialEq, Eq, Default, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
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

pub fn spec_path(repo_root: &Path) -> PathBuf {
    repo_root.join(CONFIG_DIR).join(SPEC_FILE)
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
