use crate::ir::map::ComplexityMap;
use crate::ir::schema::spec::ResolvedSpec;
use crate::engine::cohesion::dir_req::{
    DIRECTORY_BOUNDARY_CEREMONY, REQUIREMENT_BOUNDARY_CEREMONY, build_exclusive_req_owners,
    build_module_partition_graph, count_external_importers, node_cognitive, parent_dir,
};
use crate::engine::graph::propagated_volatility;
use crate::engine::cohesion::partition::{PartitionCluster, PartitionGraph};
use crate::engine::cohesion::symbol::{
    MODULE_BOUNDARY_CEREMONY, build_symbol_partition_graph, count_external_symbol_callers,
};
use crate::engine::verification::cohesion::{
    build_test_dir_partition_graph, build_test_module_partition_graph,
};
use crate::ir::{
    CohesionClusterDetail, CohesionExplanation, CohesionMember, CohesionScope, ComplexityIr,
    IrNode,
};
use std::collections::HashMap;

/// Inspect the full `PartitionGraph` cohesion breakdown for a module, directory, or requirement.
/// Returns every cluster with ALL its members (sorted by cognitive complexity) so engineers
/// and coding agents never have to guess from truncated 3-item summaries.
pub fn explain_cohesion(
    ir: &ComplexityIr,
    spec: &ResolvedSpec,
    map: &ComplexityMap,
    target: &str,
) -> Option<CohesionExplanation> {
    let resolved_map = map.resolve_for_roots(&ir.roots);
    let map = resolved_map.as_ref();
    let trimmed = target.trim().trim_end_matches('/');
    if let Some(node) = ir.nodes.iter().find(|n| n.id == trimmed) {
        return Some(explain_module_cohesion(ir, node));
    }
    if let Some(tn) = ir.test_nodes.iter().find(|n| n.id == trimmed) {
        return Some(explain_test_module_cohesion(ir, tn));
    }
    let dir_nodes: Vec<&IrNode> = ir
        .nodes
        .iter()
        .filter(|n| parent_dir(&n.id) == trimmed)
        .collect();
    if !dir_nodes.is_empty() {
        return Some(explain_node_set_cohesion(
            ir,
            trimmed,
            CohesionScope::Directory,
            &dir_nodes,
            DIRECTORY_BOUNDARY_CEREMONY,
        ));
    }
    let dir_tests: Vec<&IrNode> = ir
        .test_nodes
        .iter()
        .filter(|n| parent_dir(&n.id) == trimmed)
        .collect();
    if !dir_tests.is_empty() {
        let pg = build_test_dir_partition_graph(ir, &dir_tests);
        let cog_by_idx: Vec<u64> = dir_tests
            .iter()
            .map(|n| n.symbols.iter().map(|s| s.cognitive).sum())
            .collect();
        return Some(build_cohesion_explanation(
            trimmed,
            CohesionScope::Directory,
            &pg,
            &cog_by_idx,
            DIRECTORY_BOUNDARY_CEREMONY,
        ));
    }
    if spec.requirements.contains_key(trimmed) {
        let node_map: HashMap<&str, &IrNode> =
            ir.nodes.iter().map(|n| (n.id.as_str(), n)).collect();
        let owner_by_file = build_exclusive_req_owners(ir, spec, map);
        let owned: Vec<&IrNode> = owner_by_file
            .iter()
            .filter(|(_, owner)| owner.as_str() == trimmed)
            .filter_map(|(f, _)| node_map.get(f.as_str()).copied())
            .collect();
        return Some(explain_node_set_cohesion(
            ir,
            trimmed,
            CohesionScope::Requirement,
            &owned,
            REQUIREMENT_BOUNDARY_CEREMONY,
        ));
    }
    None
}

fn explain_module_cohesion(ir: &ComplexityIr, node: &IrNode) -> CohesionExplanation {
    let ext_sym_callers = count_external_symbol_callers(ir);
    let pg = build_symbol_partition_graph(node, &ext_sym_callers);
    let cog_by_idx: Vec<u64> = node
        .symbols
        .iter()
        .filter(|s| !s.is_test)
        .map(|s| s.cognitive)
        .collect();
    build_cohesion_explanation(
        &node.id,
        CohesionScope::Module,
        &pg,
        &cog_by_idx,
        MODULE_BOUNDARY_CEREMONY,
    )
}

fn explain_test_module_cohesion(ir: &ComplexityIr, tn: &IrNode) -> CohesionExplanation {
    let pg = build_test_module_partition_graph(ir, tn);
    let cog_by_idx: Vec<u64> = tn.symbols.iter().map(|s| s.cognitive).collect();
    build_cohesion_explanation(
        &tn.id,
        CohesionScope::Module,
        &pg,
        &cog_by_idx,
        MODULE_BOUNDARY_CEREMONY,
    )
}

fn explain_node_set_cohesion(
    ir: &ComplexityIr,
    target: &str,
    scope: CohesionScope,
    nodes: &[&IrNode],
    ceremony: u64,
) -> CohesionExplanation {
    let eff_vol = propagated_volatility(ir);
    let ext_importers = count_external_importers(ir, nodes);
    let pg = build_module_partition_graph(nodes, &ext_importers, &eff_vol, ceremony);
    let cog_by_idx: Vec<u64> = nodes.iter().map(|n| node_cognitive(n)).collect();
    build_cohesion_explanation(target, scope, &pg, &cog_by_idx, ceremony)
}

fn build_cohesion_explanation(
    target: &str,
    scope: CohesionScope,
    pg: &PartitionGraph,
    cog_by_idx: &[u64],
    ceremony: u64,
) -> CohesionExplanation {
    let member_count = pg.ids.len();
    let outcome = pg.find_improving_partition();
    match outcome {
        Some(out) => {
            let clusters = out
                .clusters
                .iter()
                .enumerate()
                .map(|(idx, c)| build_cluster_detail(idx + 1, c, pg, cog_by_idx))
                .collect::<Vec<_>>();
            let summary = format!(
                "Mixed responsibility: {}-cluster partition lowers partitionCost from {} to {} (ceremony={ceremony}).",
                clusters.len(),
                out.trivial_cost,
                out.best_cost
            );
            CohesionExplanation {
                target: target.to_string(),
                scope,
                is_mixed: true,
                trivial_cost: out.trivial_cost,
                best_cost: out.best_cost,
                boundary_ceremony: ceremony,
                member_count,
                clusters,
                summary,
            }
        }
        None => {
            let trivial_cost = pg.trivial_cost();
            let all_indices: Vec<usize> = (0..member_count).collect();
            let single = PartitionCluster {
                total_exposure: all_indices.iter().map(|&i| pg.exposure[i]).sum(),
                indices: all_indices,
            };
            let clusters = if member_count > 0 {
                vec![build_cluster_detail(1, &single, pg, cog_by_idx)]
            } else {
                Vec::new()
            };
            let summary = format!(
                "Cohesive: no partition improves on trivial single-cluster partitionCost={trivial_cost} (ceremony={ceremony})."
            );
            CohesionExplanation {
                target: target.to_string(),
                scope,
                is_mixed: false,
                trivial_cost,
                best_cost: trivial_cost,
                boundary_ceremony: ceremony,
                member_count,
                clusters,
                summary,
            }
        }
    }
}

fn build_cluster_detail(
    index: usize,
    c: &PartitionCluster,
    pg: &PartitionGraph,
    cog_by_idx: &[u64],
) -> CohesionClusterDetail {
    let mut members: Vec<CohesionMember> = c
        .indices
        .iter()
        .map(|&i| CohesionMember {
            id: pg.ids[i].clone(),
            cognitive: cog_by_idx.get(i).copied().unwrap_or(0),
            demand: pg.demand[i],
            exposure: pg.exposure[i],
        })
        .collect();
    members.sort_by(|a, b| {
        b.cognitive
            .cmp(&a.cognitive)
            .then_with(|| b.exposure.cmp(&a.exposure))
            .then_with(|| a.id.cmp(&b.id))
    });
    let total_cognitive = members.iter().map(|m| m.cognitive).sum();
    CohesionClusterDetail {
        index,
        total_cognitive,
        total_exposure: c.total_exposure,
        members,
    }
}
