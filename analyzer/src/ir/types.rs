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
