use crate::ir::types::SymbolKind;
use serde::{Deserialize, Serialize};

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
    /// Exact AST-verified test callers (`file::test_fn` or `test_file`) referencing this target.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub test_callers: Vec<String>,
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
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub test_callers: Vec<String>,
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
