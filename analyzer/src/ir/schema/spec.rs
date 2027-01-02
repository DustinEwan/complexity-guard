use crate::ir::types::{BoundaryMode, ProtectedAspect};
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, HashSet};

pub const CONFIG_DIR: &str = ".complexity";
pub const SPEC_FILE: &str = "spec.yaml";
pub const IGNORE_FILE: &str = ".complexityignore";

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
