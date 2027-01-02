use crate::ir::report::{DeferredBundleSummary, FindingKind};
use serde::{Deserialize, Serialize};

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum TriageScope {
    Actionable,
    DeferredBacklog,
    AllActive,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct KindTriageBucket {
    pub kind: FindingKind,
    pub is_policy_check: bool,
    pub total: usize,
    pub prod: usize,
    pub test: usize,
    pub savings: u64,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum AnomalyKind {
    DeadSubtreeCluster,
    OrphanedTestCluster,
    ReadabilityFileOutlier,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct TriageAnomaly {
    pub kind: AnomalyKind,
    pub target: String,
    pub count: usize,
    #[serde(default)]
    pub cascading_test_count: usize,
    pub hint: String,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct SeverityBucket {
    pub label: String,
    pub total: usize,
    pub prod: usize,
    pub test: usize,
}

#[derive(Debug, Clone, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct ReadabilityTriage {
    pub total: usize,
    pub prod: usize,
    pub test: usize,
    pub cognitive_total: usize,
    pub cyclomatic_total: usize,
    pub severity_buckets: Vec<SeverityBucket>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct KindCount {
    pub kind: FindingKind,
    pub count: usize,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct HotspotBucket {
    pub target: String,
    pub total: usize,
    #[serde(default)]
    pub prod_count: usize,
    #[serde(default)]
    pub test_count: usize,
    pub savings: u64,
    pub distinct_kinds: usize,
    pub has_mixed_module: bool,
    /// Bottom-up topological layer for directory buckets (`0` = leaf foundation).
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub layer: Option<usize>,
    /// True when a directory bucket contains only stratified test modules.
    #[serde(default)]
    pub is_test_only: bool,
    /// Distinct directories directly depending on this directory.
    #[serde(default)]
    pub inbound_dirs: usize,
    pub kinds: Vec<KindCount>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct DominoStage {
    pub stage: usize,
    pub title: String,
    pub finding_count: usize,
    pub action: String,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct DomainMatrixRow {
    pub domain: String,
    #[serde(default)]
    pub has_topology: bool,
    #[serde(default)]
    pub min_layer: usize,
    #[serde(default)]
    pub max_layer: usize,
    #[serde(default)]
    pub is_test_only: bool,
    #[serde(default)]
    pub inbound_dirs: usize,
    pub dead_p0: usize,
    pub structure_p1: usize,
    pub readability_p2: usize,
    pub total: usize,
}

/// High-signal aggregation of an `AnalysisReport` for brownfield adoption and burn-down triage.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct TriageReport {
    pub root: String,
    pub scope: TriageScope,
    pub total_findings: usize,
    pub triaged_findings: usize,
    pub actionable_count: usize,
    pub deferred_count: usize,
    pub waived_count: usize,
    pub certified_count: usize,
    pub readability_count: usize,
    pub prod_count: usize,
    pub test_count: usize,
    pub max_cognitive_cap: u64,
    pub max_cyclomatic_cap: u64,
    pub by_kind: Vec<KindTriageBucket>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub domain_matrix: Vec<DomainMatrixRow>,
    pub anomalies: Vec<TriageAnomaly>,
    pub readability: ReadabilityTriage,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub bottom_up_directories: Vec<HotspotBucket>,
    pub top_directories: Vec<HotspotBucket>,
    pub top_files: Vec<HotspotBucket>,
    pub domino_order: Vec<DominoStage>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub deferred_bundles: Vec<DeferredBundleSummary>,
}
