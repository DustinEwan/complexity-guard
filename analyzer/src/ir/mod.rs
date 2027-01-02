pub mod explain;
pub mod map;
pub mod policy;
pub mod query;
pub mod report;
pub mod spec;
pub mod triage;
pub mod types;

pub use explain::{
    BoundaryExplanation, BoundaryVerdict, CohesionClusterDetail, CohesionExplanation,
    CohesionMember, CohesionScope,
};
pub use query::{
    ChildRequirementRollup, QueryReport, RequirementAttribution, RequirementQueryMatch,
    RequirementQueryReport, RequirementSymbolSummary, SymbolQueryMatch, TraceReport,
};
pub use report::{
    AnalysisReport, AxisWeights, CertifiedFinding, DeferredBundleSummary, DiffReport, DirTopology,
    FindingKind, MultiAxisCost, ParetoDiffVerdict, SpecContext,
};
pub use triage::{
    AnomalyKind, DomainMatrixRow, DominoStage, HotspotBucket, KindCount, KindTriageBucket,
    ReadabilityTriage, SeverityBucket, TriageAnomaly, TriageReport, TriageScope,
};
pub use types::{BoundaryMode, Confidence, Language, NodeRole, ProtectedAspect, SymbolKind};

use serde::{Deserialize, Serialize};

pub const IR_SCHEMA_VERSION: &str = "1.0.0";

fn is_zero_usize(v: &usize) -> bool {
    *v == 0
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct FlagRef {
    pub name: String,
    pub branch_cost: u64,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct IrSymbol {
    pub id: String,
    pub name: String,
    #[serde(default)]
    pub kind: SymbolKind,
    pub exported: bool,
    /// True when this symbol is a test entry function (e.g. `#[test]` / `Test*` / `test_*`).
    #[serde(default)]
    pub is_test: bool,
    /// 1-indexed source start line of this symbol (0 when unavailable).
    #[serde(default, skip_serializing_if = "is_zero_usize")]
    pub line: usize,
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

/// Exported type/interface/struct/enum declaration with exported surface weight and
/// intra-file references (for surface-aware cohesion of schema/contract modules).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct IrTypeDecl {
    pub name: String,
    pub surface: u64,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub local_refs: Vec<String>,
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
    /// Exported type/interface/struct/enum declarations for surface-aware contract cohesion.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub type_decls: Vec<IrTypeDecl>,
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
    /// Number of source files excluded via `.complexityignore` (non-authored / generated files).
    #[serde(default)]
    pub ignored_files: usize,
    pub nodes: Vec<IrNode>,
    /// Stratified verification/test entry-point file IDs (`StratifiedSystem.tests.roots` in `Verification.lean`).
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub test_roots: Vec<String>,
    /// Stratified verification/test modules (`StratifiedSystem.tests.nodes`); isolated from production `nodes`.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub test_nodes: Vec<IrNode>,
}
