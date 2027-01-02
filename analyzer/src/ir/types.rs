use serde::{Deserialize, Serialize};

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum Language {
    Typescript,
    Rust,
    Python,
    Go,
    C,
    Cpp,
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

/// Symbol-level (function/method) kind inside a module (`file::symbol`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum SymbolKind {
    #[default]
    Function,
    Class,
    Method,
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
