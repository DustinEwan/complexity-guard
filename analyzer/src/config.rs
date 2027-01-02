pub use crate::ir::map::{
    ComplexityMap, DelegatedRequirement, MAP_FILE, ProjectScope, ResolvedProjectScope,
    TraceMapping, deepest_project_index, glob_matches, scope_contains_file, target_matches_file,
};
pub use crate::ir::schema::policy::{
    AcceptedWaiver, ComplexityPolicy, DeferredBundle, DeferredPriority, EffectiveWaivers,
    POLICY_FILE, is_date_expired, parse_iso_date, today_iso_date,
};
pub use crate::ir::schema::spec::{
    CONFIG_DIR, ComplexitySpec, IGNORE_FILE, Requirement, RequirementPack, ResolvedSpec, SPEC_FILE,
};

use anyhow::{Context, Result};
use guard_policy::GovernanceState;
use std::collections::BTreeMap;
use std::fs;
use std::path::{Path, PathBuf};

pub fn load_ignore_patterns(repo_root: &Path) -> Vec<String> {
    guard_policy::load_ignore_patterns(repo_root, IGNORE_FILE)
}

pub fn is_ignored_path(rel_path: &str, patterns: &[String]) -> bool {
    guard_policy::is_ignored_path(rel_path, patterns)
}

const STD_HIPAA_YAML: &str = include_str!("../../packs/hipaa.yaml");
const STD_MULTI_TENANT_YAML: &str = include_str!("../../packs/multi-tenant.yaml");
const STD_HIGH_AVAILABILITY_YAML: &str = include_str!("../../packs/high-availability.yaml");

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

pub fn policy_path(repo_root: &Path) -> PathBuf {
    repo_root.join(CONFIG_DIR).join(POLICY_FILE)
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
    if let Some(ref mut tc) = policy.max_test_cognitive {
        *tc = (*tc).max(1);
    }
    if let Some(ref mut ty) = policy.max_test_cyclomatic {
        *ty = (*ty).max(1);
    }
    let gov = GovernanceState {
        allowance: policy.allowance,
        accepted: policy.accepted.clone(),
        deferred: policy.deferred.clone(),
    };
    gov.validate_dates(&path.display().to_string())?;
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
