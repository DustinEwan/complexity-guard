use serde::{Deserialize, Serialize};
use std::collections::BTreeSet;

pub const IR_SCHEMA_VERSION: &str = "1.0.0";

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum Language {
    Typescript,
    Rust,
    Python,
    Go,
}

/// Architectural role of a module:
/// * `Concrete`: domain logic or infrastructure adapter with concrete implementation.
/// * `Schema`: pure domain data/type definitions (not a deletable forwarding wrapper).
/// * `Port`: pure behavioral abstraction / forwarding indirection layer (`Models.NodeRole.port`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum NodeRole {
    Concrete,
    Schema,
    Port,
}

/// Closed-world (app/service) vs. open-world (public library/SDK).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum BoundaryMode {
    #[default]
    ClosedWorld,
    OpenWorld,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum Confidence {
    ModuleGraph,
    ScipCertified,
    HeuristicSyntax,
}

/// Non-functional observable aspects (`Refinement.prodBoundary`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum ProtectedAspect {
    Perf,
    FaultTolerance,
    Crypto,
    Concurrency,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct FlagRef {
    pub name: String,
    pub branch_cost: u64,
}

/// Symbol-level (function/method) metrics inside a module (`file::symbol`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum SymbolKind {
    #[default]
    Function,
    Class,
    Method,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct IrSymbol {
    pub id: String,
    pub name: String,
    #[serde(default)]
    pub kind: SymbolKind,
    pub exported: bool,
    /// McCabe cyclomatic complexity (`1 + decision points`).
    pub cyclomatic: u64,
    /// Nesting-weighted cognitive complexity (`+(1 + nesting)` per nested control structure;
    /// flat `match`/`switch` charges `1 + nesting` once rather than per arm).
    #[serde(default)]
    pub cognitive: u64,
    /// Other symbol names in the same file referenced from this symbol's body.
    #[serde(default)]
    pub local_refs: Vec<String>,
    /// External identifiers (imported functions/classes/methods) referenced from this symbol's body.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub external_refs: Vec<String>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct IrNode {
    pub id: String,
    pub path: String,
    pub language: Language,
    pub role: NodeRole,
    pub impl_cost: u64,
    pub surface: u64,
    pub volatility: u64,
    pub leaky: bool,
    pub deps: Vec<String>,
    /// Subset of `deps` imported strictly for compile/type checking (e.g. TS `import type`,
    /// Python `TYPE_CHECKING`). Excluded from runtime `CyclicCoupling` SCC detection.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub type_only_deps: Vec<String>,
    /// Resolved dependency IDs re-exported via barrel wildcards (`export * from '...'`, `pub use ...::*`).
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub star_reexports: Vec<String>,
    #[serde(default)]
    pub protected_aspects: Vec<ProtectedAspect>,
    #[serde(default)]
    pub flag_refs: Vec<FlagRef>,
    #[serde(default)]
    pub symbols: Vec<IrSymbol>,
    /// Symbol names referenced at top-level module scope (outside function bodies).
    #[serde(default)]
    pub top_level_refs: Vec<String>,
    /// External identifiers referenced at top-level module scope (e.g. re-exports, module init).
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub top_level_external_refs: Vec<String>,
    /// True when this module is a pure re-export barrel (zero concrete logic or type definitions).
    #[serde(default)]
    pub is_reexport_barrel: bool,
    /// Top-level declared or re-exported identifiers (functions, classes, types, consts) for precise barrel inlining.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub declared_idents: Vec<String>,
    /// Top-level identifiers declared locally in this module (excluding pass-through re-exports).
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub local_declared_idents: Vec<String>,
    /// Resolved dependency IDs re-exported via `export { ... } from '...'` / `export * from '...'`
    /// on a non-barrel concrete module (`ArchGraph.HasReexportTargets` in `Architecture.lean`).
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub reexport_targets: Vec<String>,
    /// Resolved dependency IDs imported directly for local implementation use (not solely re-exported).
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub direct_import_deps: Vec<String>,
    /// Exported surface contributed by pass-through re-exports on a hybrid module.
    #[serde(default)]
    pub reexport_surface: u64,
    /// Implementation cost contributed by pass-through re-export statements on a hybrid module.
    #[serde(default)]
    pub reexport_impl_cost: u64,
}

/// Language-agnostic IR mirroring `CodeGraph` and `ArchGraph` in `formal/CodeComplexity/`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ComplexityIr {
    pub schema_version: String,
    pub root: String,
    pub boundary_mode: BoundaryMode,
    pub confidence: Confidence,
    pub roots: Vec<String>,
    pub ops_cost: u64,
    pub nodes: Vec<IrNode>,
}

/// Multi-axis complexity vector mirroring `MultiAxisSystem` (`Code × Ops × Cognitive`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default, Serialize, Deserialize)]
pub struct MultiAxisCost {
    pub code: u64,
    pub ops: u64,
    pub cognitive: u64,
}

/// Strictly positive axis weights mirroring `MultiAxisSystem.PosWeights`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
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
    pub savings: u64,
    pub confidence: Confidence,
    pub accepted: bool,
    pub reason: String,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum BoundaryVerdict {
    ProtectedHexagonalPort,
    ProtectedNonFunctional,
    ShallowWrapperBloat,
    DomainSchemaModule,
    ConcreteModule,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct BoundaryExplanation {
    pub node_id: String,
    pub role: NodeRole,
    pub consumers_n: usize,
    pub adapters_m: usize,
    pub port_ceremony: u64,
    pub port_surface: u64,
    pub port_volatility: u64,
    pub propagated_volatility: u64,
    pub leaky: bool,
    pub protected_aspects: Vec<ProtectedAspect>,
    pub current_arch_cost: u64,
    pub inlined_arch_cost: Option<u64>,
    pub verdict: BoundaryVerdict,
    pub explanation: String,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum CohesionScope {
    Module,
    Directory,
    Requirement,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct CohesionMember {
    pub id: String,
    pub cognitive: u64,
    pub demand: u64,
    pub exposure: u64,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct CohesionClusterDetail {
    pub index: usize,
    pub total_cognitive: u64,
    pub total_exposure: u64,
    pub members: Vec<CohesionMember>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct CohesionExplanation {
    pub target: String,
    pub scope: CohesionScope,
    pub is_mixed: bool,
    pub trivial_cost: u64,
    pub best_cost: u64,
    pub boundary_ceremony: u64,
    pub member_count: usize,
    pub clusters: Vec<CohesionClusterDetail>,
    pub summary: String,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct AnalysisReport {
    pub root: String,
    pub boundary_mode: BoundaryMode,
    pub confidence: Confidence,
    pub node_count: usize,
    pub reachable_count: usize,
    pub total_arch_cost: u64,
    pub axes: MultiAxisCost,
    pub scalar_cost: u64,
    /// Sum of certified savings along the composable `ReductionChain` (zero double-counting).
    pub total_certified_savings: u64,
    /// Explicitly waived portion of `total_certified_savings`.
    pub accepted_savings: u64,
    /// Unaccepted portion gated against `allowance`.
    pub actionable_savings: u64,
    pub allowance: u64,
    /// Total structural/readability policy violations (`CombinedPolicy` in `Policy.lean`).
    #[serde(default)]
    pub policy_violations: usize,
    /// Unwaived structural/readability policy violations.
    #[serde(default)]
    pub actionable_policy_violations: usize,
    pub passes_policy: bool,
    pub findings: Vec<CertifiedFinding>,
    pub protected_ports: Vec<String>,
    pub active_flags: Vec<String>,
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
    pub base_axes: MultiAxisCost,
    pub head_axes: MultiAxisCost,
    pub pareto_verdict: ParetoDiffVerdict,
    pub base_scalar_cost: u64,
    pub head_scalar_cost: u64,
    pub scalar_delta: i64,
    pub new_unwaived_finding_ids: Vec<String>,
    pub resolved_finding_ids: Vec<String>,
    pub head_passes_policy: bool,
}

/// Reverse attribution explaining which active requirement(s) a module or symbol serves,
/// with one shortest upward path per direct caller (empty path = directly mapped target).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct RequirementAttribution {
    pub requirement_id: String,
    pub summary: String,
    /// Shortest upward caller paths (`[direct_caller, ..., mapped_anchor]`; empty = direct mapping).
    pub via_paths: Vec<Vec<String>>,
}

/// Output of `cx trace <target>`: reverse dependency attribution to active requirements.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct TraceReport {
    pub target: String,
    pub exists: bool,
    pub reachable_from_roots: bool,
    pub requirements: Vec<RequirementAttribution>,
    /// Direct callers that do not reach any active requirement in `spec.yaml`.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub unattributed_callers: Vec<String>,
}

/// A single matched symbol from `cx query <pattern>` with callees and requirement-grouped caller paths.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct SymbolQueryMatch {
    pub id: String,
    pub name: String,
    pub kind: SymbolKind,
    pub exported: bool,
    pub cyclomatic: u64,
    pub cognitive: u64,
    pub reachable_from_roots: bool,
    pub callees: Vec<String>,
    pub requirements: Vec<RequirementAttribution>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub unattributed_callers: Vec<String>,
}

/// Output of `cx query --target <pat> [--req <pat>]`: symbol matches + requirement-grouped traces.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct QueryReport {
    pub query: String,
    pub total_matches: usize,
    pub matches: Vec<SymbolQueryMatch>,
}

/// Compact summary of a symbol serving a requirement in `cx query --req <pat>`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct RequirementSymbolSummary {
    pub id: String,
    pub kind: SymbolKind,
    pub cyclomatic: u64,
    pub cognitive: u64,
}

/// Rollup complexity summary for an immediate child requirement under a hierarchical prefix.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ChildRequirementRollup {
    pub requirement_id: String,
    pub summary: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub delegated_layer: Option<String>,
    pub self_cyclomatic: u64,
    pub self_cognitive: u64,
    pub subtree_cyclomatic: u64,
    pub subtree_cognitive: u64,
    pub total_cyclomatic: u64,
    pub total_cognitive: u64,
    pub symbol_count: usize,
}

/// A single matched requirement (leaf or hierarchical parent rollup) from `cx query --req <pat>`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct RequirementQueryMatch {
    pub requirement_id: String,
    pub summary: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub delegated_layer: Option<String>,
    pub self_cyclomatic: u64,
    pub self_cognitive: u64,
    pub subtree_cyclomatic: u64,
    pub subtree_cognitive: u64,
    pub total_cyclomatic: u64,
    pub total_cognitive: u64,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub children: Vec<ChildRequirementRollup>,
    pub direct_targets: Vec<String>,
    pub transitive_modules: Vec<String>,
    pub symbols: Vec<RequirementSymbolSummary>,
}

/// Output of `cx query --req <pat>`: requirement matches + mapped/transitive code footprint.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct RequirementQueryReport {
    pub query: String,
    pub total_matches: usize,
    pub matches: Vec<RequirementQueryMatch>,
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
