use crate::ir::{AxisWeights, BoundaryMode, ProtectedAspect};
use anyhow::{Context, Result};
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, HashSet};
use std::fs;
use std::path::{Path, PathBuf};

pub const CONFIG_DIR: &str = ".complexity";
pub const SPEC_FILE: &str = "spec.yaml";
pub const POLICY_FILE: &str = "policy.yaml";

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ProtectedPathSpec {
    pub path: String,
    pub aspects: Vec<ProtectedAspect>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub reason: Option<String>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum FlagStatus {
    ActiveAb,
    Retired,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct FeatureFlagSpec {
    pub status: FlagStatus,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub active_value: Option<bool>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub owner: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub expires: Option<String>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct VolatilityAxisSpec {
    pub volatility: u64,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub reason: Option<String>,
}

/// Repo-local specification (`.complexity/spec.yaml`).
#[derive(Debug, Clone, PartialEq, Eq, Default, Serialize, Deserialize)]
pub struct ComplexitySpec {
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub boundary_mode: Option<BoundaryMode>,
    #[serde(default)]
    pub entry_points: Vec<String>,
    #[serde(default)]
    pub protected_paths: Vec<ProtectedPathSpec>,
    #[serde(default)]
    pub feature_flags: BTreeMap<String, FeatureFlagSpec>,
    #[serde(default)]
    pub volatility_axes: BTreeMap<String, VolatilityAxisSpec>,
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
    #[serde(default)]
    pub axis_weights: AxisWeights,
    #[serde(default)]
    pub accepted: Vec<AcceptedWaiver>,
}

impl Default for ComplexityPolicy {
    fn default() -> Self {
        Self {
            allowance: 0,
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

pub fn save_spec(repo_root: &Path, spec: &ComplexitySpec) -> Result<PathBuf> {
    let path = spec_path(repo_root);
    if let Some(parent) = path.parent() {
        fs::create_dir_all(parent)?;
    }
    let yaml = serde_yaml::to_string(spec)?;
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
    // Enforce `MultiAxisSystem.PosWeights` (strictly positive weights >= 1).
    policy.axis_weights.code = policy.axis_weights.code.max(1);
    policy.axis_weights.ops = policy.axis_weights.ops.max(1);
    policy.axis_weights.cognitive = policy.axis_weights.cognitive.max(1);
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
