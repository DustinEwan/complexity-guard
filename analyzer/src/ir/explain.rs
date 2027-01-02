use crate::ir::types::{NodeRole, ProtectedAspect};
use serde::{Deserialize, Serialize};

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
