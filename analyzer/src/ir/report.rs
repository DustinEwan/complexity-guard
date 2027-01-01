use crate::ir::{BoundaryMode, Confidence, ProtectedAspect};
use serde::{Deserialize, Serialize};
use std::collections::BTreeSet;

/// Multi-axis complexity vector mirroring `MultiAxisSystem` (`Code × Ops × Cognitive`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default, Serialize, Deserialize)]
pub struct MultiAxisCost {
    pub code: u64,
    pub ops: u64,
    pub cognitive: u64,
}

/// Strictly positive axis weights mirroring `MultiAxisSystem.PosWeights`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct AxisWeights {
    #[serde(default = "default_code_weight")]
    pub code: u64,
    #[serde(default = "default_ops_weight")]
    pub ops: u64,
    #[serde(default = "default_cognitive_weight")]
    pub cognitive: u64,
}

fn default_code_weight() -> u64 {
    1
}
fn default_ops_weight() -> u64 {
    2
}
fn default_cognitive_weight() -> u64 {
    1
}

impl Default for AxisWeights {
    fn default() -> Self {
        Self {
            code: 1,
            ops: 2,
            cognitive: 1,
        }
    }
}

impl MultiAxisCost {
    /// Strict Pareto dominance (`MultiAxisSystem.ParetoDominates`):
    /// `self` is `≤ other` on every axis and `< other` on at least one axis.
    pub fn pareto_dominates(&self, other: &Self) -> bool {
        let le_all = self.code <= other.code
            && self.ops <= other.ops
            && self.cognitive <= other.cognitive;
        let lt_any =
            self.code < other.code || self.ops < other.ops || self.cognitive < other.cognitive;
        le_all && lt_any
    }

    /// Weighted scalarization (`MultiAxisSystem.scalarize`).
    pub fn scalarize(&self, w: &AxisWeights) -> u64 {
        w.code
            .saturating_mul(self.code)
            .saturating_add(w.ops.saturating_mul(self.ops))
            .saturating_add(w.cognitive.saturating_mul(self.cognitive))
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum FindingKind {
    DeadModule,
    DeadSymbol,
    DeadTestModule,
    OrphanedTest,
    ShallowPort,
    PassThroughReexport,
    RetiredFeatureFlag,
    CyclicCoupling,
    HighCognitive,
    HighCyclomatic,
    OrphanedRequirement,
    UnmappedRequirement,
    UnmappedTarget,
    UnmappedSymbol,
    MixedResponsibilityModule,
    MixedResponsibilityDirectory,
    MixedResponsibilityRequirement,
    OverFragmentedModule,
    MisplacedModule,
}

impl FindingKind {
    /// Structural readability/style policy checks (`CombinedPolicy.acceptedStyleViolations`
    /// in `Policy.lean`) enforce team conventions without claiming a certified lower bound
    /// on global extrinsic complexity `E(i, P)`.
    pub fn is_policy_check(&self) -> bool {
        matches!(self, Self::HighCognitive | Self::HighCyclomatic)
    }
}

/// A single step in a composable `ReductionChain` (`formal/CodeComplexity/Policy.lean`).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct CertifiedFinding {
    pub id: String,
    pub kind: FindingKind,
    pub node_id: String,
    /// Optional 1-indexed start line for symbol-level findings (used by CLI, GitHub annotations, and SARIF).
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub line: Option<usize>,
    pub savings: u64,
    pub confidence: Confidence,
    pub accepted: bool,
    pub reason: String,
}

/// Status summary for a single `deferred:` cleanup bundle in `.complexity/policy.yaml`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct DeferredBundleSummary {
    pub id: String,
    pub reason: String,
    pub priority: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub expires: Option<String>,
    pub expired: bool,
    pub focused: bool,
    pub total_listed: usize,
    pub active_count: usize,
    pub stale_count: usize,
    pub certified_savings: u64,
    pub policy_violations: usize,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub finding_ids: Vec<String>,
}

/// Directory-level topological layer and dependency fan-in/fan-out summary for bottom-up triage.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct DirTopology {
    pub dir: String,
    /// True when the directory contains only stratified test modules (zero production modules).
    pub is_test_only: bool,
    /// Bottom-up topological layer over the directory dependency DAG (`0` = leaf foundation;
    /// higher layers depend on lower layers; pure-test directories sit above production layers).
    pub layer: usize,
    /// Distinct directories (production + test) that directly depend on this directory.
    pub inbound_dirs: usize,
    /// Distinct directories that this directory directly depends on.
    pub outbound_dirs: usize,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct AnalysisReport {
    pub root: String,
    pub boundary_mode: BoundaryMode,
    pub confidence: Confidence,
    pub node_count: usize,
    pub reachable_count: usize,
    /// Total stratified test modules analyzed (`StratifiedSystem.tests.nodes` in `Verification.lean`).
    #[serde(default)]
    pub test_node_count: usize,
    /// Live (non-orphaned, reachable) test modules (`StratifiedSystem.liveTestNodes`).
    #[serde(default)]
    pub live_test_count: usize,
    /// Number of source files excluded via `.complexityignore` (non-authored / generated files).
    #[serde(default)]
    pub ignored_files: usize,
    /// ISO date (`YYYY-MM-DD`) used to evaluate bundle/waiver expirations.
    #[serde(default, skip_serializing_if = "String::is_empty")]
    pub as_of: String,
    pub total_arch_cost: u64,
    /// Total intra-module unrelated symbol co-location (`UnifiedArchGraph.intraModuleCoLocation`).
    #[serde(default)]
    pub intra_colocation: u64,
    /// Unified structural cost (`total_arch_cost + intra_colocation` in `Unified.lean`).
    #[serde(default)]
    pub total_structural_cost: u64,
    pub axes: MultiAxisCost,
    pub scalar_cost: u64,
    /// Sum of certified savings along the composable `ReductionChain` (zero double-counting).
    pub total_certified_savings: u64,
    /// Permanently waived portion of `total_certified_savings` (`accepted:`).
    pub accepted_savings: u64,
    /// Active (non-expired, non-focused) deferred portion of `total_certified_savings` (`deferred:`).
    #[serde(default)]
    pub deferred_savings: u64,
    /// Unaccepted & non-deferred portion gated against `allowance`.
    pub actionable_savings: u64,
    pub allowance: u64,
    /// Total structural/readability policy violations (`CombinedPolicy` in `Policy.lean`).
    #[serde(default)]
    pub policy_violations: usize,
    /// Unwaived, non-deferred structural/readability policy violations.
    #[serde(default)]
    pub actionable_policy_violations: usize,
    pub passes_policy: bool,
    pub findings: Vec<CertifiedFinding>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub deferred_bundles: Vec<DeferredBundleSummary>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub expired_bundles: Vec<String>,
    pub protected_ports: Vec<String>,
    pub active_flags: Vec<String>,
    /// Directory-level bottom-up topological layers and fan-in/fan-out computed from the IR DAG.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub dir_topology: Vec<DirTopology>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum ParetoDiffVerdict {
    ParetoImprovement,
    ParetoRegression,
    ComplexityShiftingTradeoff,
    NoChange,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct DiffReport {
    pub base_arch_cost: u64,
    pub head_arch_cost: u64,
    pub arch_cost_delta: i64,
    #[serde(default)]
    pub base_colocation: u64,
    #[serde(default)]
    pub head_colocation: u64,
    #[serde(default)]
    pub base_structural_cost: u64,
    #[serde(default)]
    pub head_structural_cost: u64,
    #[serde(default)]
    pub structural_cost_delta: i64,
    pub base_axes: MultiAxisCost,
    pub head_axes: MultiAxisCost,
    pub pareto_verdict: ParetoDiffVerdict,
    pub base_scalar_cost: u64,
    pub head_scalar_cost: u64,
    pub scalar_delta: i64,
    pub new_unwaived_finding_ids: Vec<String>,
    pub resolved_finding_ids: Vec<String>,
    #[serde(default, skip_serializing_if = "String::is_empty")]
    pub as_of: String,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub expired_bundles: Vec<String>,
    pub head_passes_policy: bool,
}

/// Structured context returned to an agent to draft `.complexity/spec.yaml` (Direction B).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct SpecContext {
    pub boundary_mode: BoundaryMode,
    pub inferred_entry_points: Vec<String>,
    pub detected_flags: BTreeSet<String>,
    pub detected_ports: Vec<String>,
    pub high_volatility_modules: Vec<(String, u64)>,
    pub protected_candidates: Vec<(String, Vec<ProtectedAspect>)>,
    pub draft_spec_yaml: String,
    pub draft_map_yaml: String,
}
