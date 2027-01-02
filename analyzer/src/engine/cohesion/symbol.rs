use crate::ir::map::ComplexityMap;
use crate::ir::schema::spec::ResolvedSpec;
use crate::engine::cohesion::dir_req::build_file_req_domains;
use crate::engine::cohesion::parallel::parallel_map_ordered;
use crate::engine::cohesion::partition::{PartitionCluster, PartitionGraph};
use crate::engine::trace::short_ident;
use crate::ir::{
    CertifiedFinding, ComplexityIr, Confidence, FindingKind, IrNode, NodeRole,
};
use std::collections::{BTreeSet, HashMap, HashSet};

/// Structural boundary ceremony (`PartitionGraph.boundaryCeremony` in `Cohesion.lean`)
/// in linear `[consumers × (cognitive + volatility)]` units matching `ArchGraph`.
pub(crate) const MODULE_BOUNDARY_CEREMONY: u64 = 1_000;

/// Total intra-module unrelated co-location across all active modules
/// (`UnifiedArchGraph.intraModuleCoLocation` in `formal/CodeComplexity/Models/Unified.lean`).
pub fn total_intra_module_colocation(ir: &ComplexityIr) -> u64 {
    let ext_sym_callers = count_external_symbol_callers(ir);
    parallel_map_ordered(&ir.nodes, |node| {
        build_symbol_partition_graph(node, &ext_sym_callers).trivial_cost()
    })
    .into_iter()
    .fold(0u64, |a, b| a.saturating_add(b))
}

/// Detect "kitchen-sink" modules and God-Contracts via the exact `PartitionGraph` cost functional
/// (`repartitionReduction` in `formal/CodeComplexity/Models/Cohesion.lean`).
pub(crate) fn detect_mixed_responsibility_modules(
    working: &ComplexityIr,
    spec: &ResolvedSpec,
    map: &ComplexityMap,
    accepted_ids: &HashSet<&str>,
    findings: &mut Vec<CertifiedFinding>,
) {
    let ext_sym_callers = count_external_symbol_callers(working);
    let file_domains = build_file_req_domains(working, spec, map);
    let results = parallel_map_ordered(&working.nodes, |node| {
        if node.role == NodeRole::Port || !node.protected_aspects.is_empty() {
            return None;
        }
        let pg = build_symbol_partition_graph(node, &ext_sym_callers);
        let outcome = pg.find_improving_partition()?;
        let cluster_desc = format_symbol_clusters(&pg, &outcome.clusters, node, &file_domains);
        let savings = (outcome.clusters.len() as u64 - 1) * 5;
        let fid = format!("mixed-module:{}", node.id);
        Some(CertifiedFinding {
            accepted: accepted_ids.contains(fid.as_str()),
            id: fid,
            kind: FindingKind::MixedResponsibilityModule,
            node_id: node.id.clone(),
            line: None,
            savings,
            confidence: Confidence::HeuristicSyntax,
            reason: format!(
                "Module '{}' admits a lower-cost {}-cluster partition (partitionCost {} -> {}): {}; splitting by responsibility reduces coupled surface and unrelated change propagation.",
                node.id,
                outcome.clusters.len(),
                outcome.trivial_cost,
                outcome.best_cost,
                cluster_desc
            ),
        })
    });
    findings.extend(results.into_iter().flatten());
}

pub(crate) fn count_external_symbol_callers(ir: &ComplexityIr) -> HashMap<(&str, &str), u64> {
    let node_map: HashMap<&str, &IrNode> = ir.nodes.iter().map(|n| (n.id.as_str(), n)).collect();
    let workers = if ir.nodes.len() < 32 {
        1
    } else {
        std::thread::available_parallelism()
            .map(|n| n.get())
            .unwrap_or(1)
            .min(ir.nodes.len())
    };
    if workers <= 1 {
        let mut counts: HashMap<(&str, &str), u64> = HashMap::new();
        for caller in &ir.nodes {
            count_caller_target_refs(caller, &node_map, &mut counts);
        }
        return counts;
    }
    let chunk_size = ir.nodes.len().div_ceil(workers);
    let node_map_ref = &node_map;
    let partials: Vec<HashMap<(&str, &str), u64>> = std::thread::scope(|s| {
        let handles: Vec<_> = ir
            .nodes
            .chunks(chunk_size)
            .map(|chunk| {
                s.spawn(move || {
                    let mut local: HashMap<(&str, &str), u64> = HashMap::new();
                    for caller in chunk {
                        count_caller_target_refs(caller, node_map_ref, &mut local);
                    }
                    local
                })
            })
            .collect();
        handles
            .into_iter()
            .map(|h| h.join().expect("symbol caller worker panicked"))
            .collect()
    });
    let mut counts: HashMap<(&str, &str), u64> = HashMap::new();
    for partial in partials {
        for (k, v) in partial {
            *counts.entry(k).or_insert(0) += v;
        }
    }
    counts
}

fn count_caller_target_refs<'a>(
    caller: &IrNode,
    node_map: &HashMap<&str, &'a IrNode>,
    counts: &mut HashMap<(&'a str, &'a str), u64>,
) {
    let mut refs: HashSet<&str> = caller
        .top_level_external_refs
        .iter()
        .map(String::as_str)
        .collect();
    for s in &caller.symbols {
        refs.extend(s.external_refs.iter().map(String::as_str));
    }
    for dep_id in &caller.deps {
        let Some(&target) = node_map.get(dep_id.as_str()) else {
            continue;
        };
        for sym in &target.symbols {
            let short = short_ident(&sym.name);
            if refs.contains(sym.name.as_str()) || refs.contains(short) {
                *counts
                    .entry((target.id.as_str(), sym.name.as_str()))
                    .or_insert(0) += 1;
            }
        }
        for td in &target.type_decls {
            if refs.contains(td.name.as_str()) {
                *counts
                    .entry((target.id.as_str(), td.name.as_str()))
                    .or_insert(0) += 1;
            }
        }
    }
}

pub(crate) fn build_symbol_partition_graph(
    node: &IrNode,
    ext_sym_callers: &HashMap<(&str, &str), u64>,
) -> PartitionGraph {
    let mut idx_by_name: HashMap<&str, usize> = HashMap::new();
    let mut ids: Vec<String> = Vec::with_capacity(node.symbols.len() + node.type_decls.len());
    let mut demand: Vec<u64> = Vec::with_capacity(node.symbols.len() + node.type_decls.len());
    let mut exposure: Vec<u64> = Vec::with_capacity(node.symbols.len() + node.type_decls.len());

    for s in &node.symbols {
        if s.is_test {
            continue;
        }
        let idx = ids.len();
        idx_by_name.insert(s.name.as_str(), idx);
        ids.push(s.name.clone());
        let ext = ext_sym_callers
            .get(&(node.id.as_str(), s.name.as_str()))
            .copied()
            .unwrap_or(0);
        demand.push(if s.cognitive > 0 { 1 + ext } else { ext });
        exposure.push(s.cognitive);
    }

    let mut type_indices: Vec<(usize, &crate::ir::IrTypeDecl)> = Vec::new();
    for td in &node.type_decls {
        if idx_by_name.contains_key(td.name.as_str()) {
            continue;
        }
        let idx = ids.len();
        idx_by_name.insert(td.name.as_str(), idx);
        ids.push(td.name.clone());
        let ext = ext_sym_callers
            .get(&(node.id.as_str(), td.name.as_str()))
            .copied()
            .unwrap_or(0);
        demand.push(ext);
        exposure.push(td.surface);
        type_indices.push((idx, td));
    }

    let mut edges = Vec::new();
    add_symbol_partition_edges(node, &idx_by_name, &demand, &exposure, &mut edges);
    add_type_decl_partition_edges(&type_indices, &idx_by_name, &demand, &exposure, &mut edges);

    PartitionGraph {
        ids,
        demand,
        exposure,
        edges,
        boundary_ceremony: MODULE_BOUNDARY_CEREMONY,
    }
}

fn add_symbol_partition_edges(
    node: &IrNode,
    idx_by_name: &HashMap<&str, usize>,
    demand: &[u64],
    exposure: &[u64],
    edges: &mut Vec<(usize, usize, u64)>,
) {
    for sym in node.symbols.iter().filter(|s| !s.is_test) {
        let Some(&u) = idx_by_name.get(sym.name.as_str()) else {
            continue;
        };
        for r in sym.local_refs.iter().chain(sym.external_refs.iter()) {
            if let Some(&v) = idx_by_name.get(r.as_str()) {
                if u != v {
                    edges.push((u, v, demand[u].saturating_mul(exposure[v])));
                }
            }
        }
        bind_method_to_owner(&sym.name, u, idx_by_name, edges);
    }
}

pub(crate) fn bind_method_to_owner(
    name: &str,
    u: usize,
    idx_by_name: &HashMap<&str, usize>,
    edges: &mut Vec<(usize, usize, u64)>,
) {
    let Some((owner, _)) = name.rsplit_once("::").or_else(|| name.rsplit_once('.')) else {
        return;
    };
    if let Some(&owner_idx) = idx_by_name.get(owner) {
        if u != owner_idx {
            let bind_w = MODULE_BOUNDARY_CEREMONY.saturating_add(1);
            edges.push((u, owner_idx, bind_w));
            edges.push((owner_idx, u, bind_w));
        }
    }
}

fn add_type_decl_partition_edges(
    type_indices: &[(usize, &crate::ir::IrTypeDecl)],
    idx_by_name: &HashMap<&str, usize>,
    demand: &[u64],
    exposure: &[u64],
    edges: &mut Vec<(usize, usize, u64)>,
) {
    for &(u, td) in type_indices {
        for r in &td.local_refs {
            if let Some(&v) = idx_by_name.get(r.as_str()) {
                if u != v {
                    let w = demand[u].max(1).saturating_mul(exposure[v]);
                    edges.push((u, v, w));
                }
            }
        }
    }
}

fn format_symbol_clusters(
    pg: &PartitionGraph,
    clusters: &[PartitionCluster],
    node: &IrNode,
    file_domains: &HashMap<&str, BTreeSet<&str>>,
) -> String {
    let req_tag = format_symbol_req_tag(&node.id, file_domains);
    clusters
        .iter()
        .take(4)
        .map(|c| {
            let names: Vec<&str> = c.indices.iter().map(|&i| pg.ids[i].as_str()).collect();
            let preview: Vec<&str> = names.iter().take(3).copied().collect();
            let cog: u64 = c
                .indices
                .iter()
                .map(|&i| node.symbols.get(i).map_or(0, |s| s.cognitive))
                .sum();
            format!(
                "[{} syms, cog={cog}: {}]{req_tag}",
                c.indices.len(),
                preview.join(", ")
            )
        })
        .collect::<Vec<_>>()
        .join("; ")
}

fn format_symbol_req_tag(
    file_id: &str,
    file_domains: &HashMap<&str, BTreeSet<&str>>,
) -> String {
    let Some(domains) = file_domains.get(file_id) else {
        return String::new();
    };
    if domains.is_empty() {
        String::new()
    } else {
        format!(
            " [reqs: {}]",
            domains.iter().take(2).copied().collect::<Vec<_>>().join(", ")
        )
    }
}
