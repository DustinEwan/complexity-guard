use crate::config::{ComplexityMap, ResolvedSpec};
use crate::engine::graph::propagated_volatility;
use crate::engine::partition::{PartitionCluster, PartitionGraph};
use crate::engine::trace::trace_target;
use crate::ir::{CertifiedFinding, ComplexityIr, Confidence, FindingKind, IrNode};
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};

pub(crate) const DIRECTORY_BOUNDARY_CEREMONY: u64 = 2_000;
pub(crate) const REQUIREMENT_BOUNDARY_CEREMONY: u64 = 2_000;

/// Detect "kitchen-sink" flat directories via the exact `PartitionGraph` cost functional.
pub(crate) fn detect_mixed_responsibility_directories(
    working: &ComplexityIr,
    spec: &ResolvedSpec,
    map: &ComplexityMap,
    accepted_ids: &HashSet<&str>,
    findings: &mut Vec<CertifiedFinding>,
) {
    let eff_vol = propagated_volatility(working);
    let mut by_dir: BTreeMap<String, Vec<&IrNode>> = BTreeMap::new();
    for node in &working.nodes {
        by_dir.entry(parent_dir(&node.id)).or_default().push(node);
    }

    for (dir, nodes) in by_dir {
        let ext_importers = count_external_importers(working, &nodes);
        let pg = build_module_partition_graph(
            &nodes,
            &ext_importers,
            &eff_vol,
            DIRECTORY_BOUNDARY_CEREMONY,
        );
        let Some(outcome) = pg.find_improving_partition() else {
            continue;
        };
        let desc = format_file_clusters(&pg, &outcome.clusters, &nodes, working, spec, map);
        let savings = (outcome.clusters.len() as u64 - 1) * 5;
        let fid = format!("mixed-dir:{dir}");
        findings.push(CertifiedFinding {
            accepted: accepted_ids.contains(fid.as_str()),
            id: fid,
            kind: FindingKind::MixedResponsibilityDirectory,
            node_id: dir.clone(),
            savings,
            confidence: Confidence::HeuristicSyntax,
            reason: format!(
                "Directory '{dir}/' ({} files) admits a lower-cost {}-cluster partition (partitionCost {} -> {}): {}; consider organizing into feature sub-directories.",
                nodes.len(),
                outcome.clusters.len(),
                outcome.trivial_cost,
                outcome.best_cost,
                desc
            ),
        });
    }
}

/// Detect coarse requirements whose own exclusive module subgraph admits a strictly cheaper
/// multi-cluster `PartitionGraph` partition (witnessing Spec-Resolution Blindness per
/// `Cohesion.lean` + `Decomposition.lean` `optimal_retire_subset_eq_marginal`).
pub(crate) fn detect_mixed_responsibility_requirements(
    working: &ComplexityIr,
    spec: &ResolvedSpec,
    map: &ComplexityMap,
    accepted_ids: &HashSet<&str>,
    findings: &mut Vec<CertifiedFinding>,
) {
    if !spec.is_defined || map.mappings.is_empty() {
        return;
    }
    let delegated = map.delegated_ids();
    let eff_vol = propagated_volatility(working);
    let node_map: HashMap<&str, &IrNode> =
        working.nodes.iter().map(|n| (n.id.as_str(), n)).collect();
    let owner_by_file = build_exclusive_req_owners(working, spec, map);

    for req_id in spec.requirements.keys() {
        if delegated.contains(req_id.as_str()) {
            continue;
        }
        let owned_files: Vec<&IrNode> = owner_by_file
            .iter()
            .filter(|(_, owner)| owner.as_str() == req_id.as_str())
            .filter_map(|(f, _)| node_map.get(f.as_str()).copied())
            .collect();
        let ext_importers = count_external_importers(working, &owned_files);
        let pg = build_module_partition_graph(
            &owned_files,
            &ext_importers,
            &eff_vol,
            REQUIREMENT_BOUNDARY_CEREMONY,
        );
        let Some(outcome) = pg.find_improving_partition() else {
            continue;
        };
        let desc = format_req_clusters(&pg, &outcome.clusters, &owned_files);
        let savings = (outcome.clusters.len() as u64 - 1) * 5;
        let fid = format!("mixed-req:{req_id}");
        findings.push(CertifiedFinding {
            accepted: accepted_ids.contains(fid.as_str()),
            id: fid,
            kind: FindingKind::MixedResponsibilityRequirement,
            node_id: req_id.clone(),
            savings,
            confidence: Confidence::HeuristicSyntax,
            reason: format!(
                "Requirement '{req_id}' owns a {}-cluster subgraph (partitionCost {} -> {}): {}; consider decomposing into sub-requirements (e.g. '{req_id}.<part>').",
                outcome.clusters.len(),
                outcome.trivial_cost,
                outcome.best_cost,
                desc
            ),
        });
    }
}

pub(crate) fn count_external_importers<'a>(
    ir: &'a ComplexityIr,
    subset: &[&'a IrNode],
) -> HashMap<&'a str, u64> {
    let in_subset: HashSet<&str> = subset.iter().map(|n| n.id.as_str()).collect();
    let mut counts: HashMap<&str, u64> = HashMap::new();
    for caller in &ir.nodes {
        if in_subset.contains(caller.id.as_str()) {
            continue;
        }
        for dep in &caller.deps {
            if let Some(&target_id) = in_subset.get(dep.as_str()) {
                *counts.entry(target_id).or_insert(0) += 1;
            }
        }
    }
    counts
}

pub(crate) fn build_module_partition_graph(
    nodes: &[&IrNode],
    ext_importers: &HashMap<&str, u64>,
    eff_vol: &HashMap<String, u64>,
    boundary_ceremony: u64,
) -> PartitionGraph {
    let idx_by_id: HashMap<&str, usize> = nodes
        .iter()
        .enumerate()
        .map(|(i, n)| (n.id.as_str(), i))
        .collect();
    let ids: Vec<String> = nodes.iter().map(|n| n.id.clone()).collect();
    let demand: Vec<u64> = nodes
        .iter()
        .map(|n| {
            let ext = ext_importers.get(n.id.as_str()).copied().unwrap_or(0);
            if node_cognitive(n) > 0 { 1 + ext } else { ext }
        })
        .collect();
    let exposure: Vec<u64> = nodes
        .iter()
        .map(|n| {
            let vol = eff_vol.get(&n.id).copied().unwrap_or(0);
            node_cognitive(n) + vol
        })
        .collect();

    let mut edges = Vec::new();
    for (u, node) in nodes.iter().enumerate() {
        for dep in &node.deps {
            if let Some(&v) = idx_by_id.get(dep.as_str()) {
                if u != v {
                    let vol_v = eff_vol.get(&nodes[v].id).copied().unwrap_or(0);
                    let w = demand[u].saturating_mul(nodes[v].surface + vol_v + 1);
                    edges.push((u, v, w));
                }
            }
        }
    }

    PartitionGraph {
        ids,
        demand,
        exposure,
        edges,
        boundary_ceremony,
    }
}

pub(crate) fn node_cognitive(node: &IrNode) -> u64 {
    node.symbols.iter().map(|s| s.cognitive).sum()
}

/// Assign each module an exclusive owner requirement via blocked downward reachability:
/// walking downward from each requirement `R`'s direct targets (stopping whenever entering
/// a file directly mapped to another requirement) ensures an outer caller requirement
/// (`cli.main` -> `extract.all` -> `ts_parse.ts`) does not steal exclusive ownership of
/// `extract.all`'s internal modules.
pub(crate) fn build_exclusive_req_owners(
    working: &ComplexityIr,
    spec: &ResolvedSpec,
    map: &ComplexityMap,
) -> BTreeMap<String, String> {
    let delegated = map.delegated_ids();
    let node_map: HashMap<&str, &IrNode> =
        working.nodes.iter().map(|n| (n.id.as_str(), n)).collect();
    let mut direct_reqs: HashMap<&str, BTreeSet<&str>> = HashMap::new();
    let mut seeds_by_req: HashMap<&str, BTreeSet<&str>> = HashMap::new();
    for m in &map.mappings {
        if m.target.contains('*') {
            continue;
        }
        let file_id = m.target.split_once("::").map_or(m.target.as_str(), |(f, _)| f);
        for r in &m.satisfies {
            if spec.requirements.contains_key(r) && !delegated.contains(r.as_str()) {
                direct_reqs.entry(file_id).or_default().insert(r.as_str());
                seeds_by_req.entry(r.as_str()).or_default().insert(file_id);
            }
        }
    }

    let mut claimants: HashMap<&str, BTreeSet<&str>> = HashMap::new();
    for (&req_id, seeds) in &seeds_by_req {
        walk_req_owned_files(req_id, seeds, &node_map, &direct_reqs, &mut claimants);
    }

    claimants
        .into_iter()
        .filter_map(|(file_id, reqs)| {
            if reqs.len() == 1 {
                Some((file_id.to_string(), (*reqs.iter().next().unwrap()).to_string()))
            } else {
                None
            }
        })
        .collect()
}

fn walk_req_owned_files<'a>(
    req_id: &'a str,
    seeds: &BTreeSet<&'a str>,
    node_map: &HashMap<&'a str, &'a IrNode>,
    direct_reqs: &HashMap<&'a str, BTreeSet<&'a str>>,
    claimants: &mut HashMap<&'a str, BTreeSet<&'a str>>,
) {
    let mut seen: HashSet<&str> = seeds.iter().copied().collect();
    let mut queue: std::collections::VecDeque<&str> = seeds.iter().copied().collect();
    while let Some(cur) = queue.pop_front() {
        claimants.entry(cur).or_default().insert(req_id);
        let Some(&node) = node_map.get(cur) else {
            continue;
        };
        for dep in &node.deps {
            let d = dep.as_str();
            let owned_elsewhere = direct_reqs
                .get(d)
                .is_some_and(|reqs| !reqs.contains(req_id));
            if !owned_elsewhere && seen.insert(d) {
                queue.push_back(d);
            }
        }
    }
}

pub(crate) fn parent_dir(path: &str) -> String {
    match path.rsplit_once('/') {
        Some((dir, _)) => dir.to_string(),
        None => ".".to_string(),
    }
}

fn format_file_clusters(
    pg: &PartitionGraph,
    clusters: &[PartitionCluster],
    nodes: &[&IrNode],
    working: &ComplexityIr,
    spec: &ResolvedSpec,
    map: &ComplexityMap,
) -> String {
    clusters
        .iter()
        .take(5)
        .map(|c| {
            let preview: Vec<&str> = c
                .indices
                .iter()
                .take(3)
                .map(|&i| pg.ids[i].rsplit('/').next().unwrap_or(&pg.ids[i]))
                .collect();
            let cog: u64 = c.indices.iter().map(|&i| node_cognitive(nodes[i])).sum();
            let req_tag = format_file_req_tag(pg, c, working, spec, map);
            format!(
                "[{} files, cog={cog}: {}]{req_tag}",
                c.indices.len(),
                preview.join(", ")
            )
        })
        .collect::<Vec<_>>()
        .join("; ")
}

fn format_file_req_tag(
    pg: &PartitionGraph,
    c: &PartitionCluster,
    working: &ComplexityIr,
    spec: &ResolvedSpec,
    map: &ComplexityMap,
) -> String {
    if !spec.is_defined || map.mappings.is_empty() {
        return String::new();
    }
    let mut domains = BTreeSet::new();
    for &i in c.indices.iter().take(4) {
        let tr = trace_target(working, spec, map, &pg.ids[i]);
        for r in tr.requirements {
            let dom = r.requirement_id.split('.').next().unwrap_or(&r.requirement_id);
            domains.insert(dom.to_string());
        }
    }
    if domains.is_empty() {
        String::new()
    } else {
        format!(
            " [reqs: {}]",
            domains.into_iter().take(2).collect::<Vec<_>>().join(", ")
        )
    }
}

fn format_req_clusters(
    pg: &PartitionGraph,
    clusters: &[PartitionCluster],
    nodes: &[&IrNode],
) -> String {
    clusters
        .iter()
        .take(4)
        .map(|c| {
            let preview: Vec<&str> = c
                .indices
                .iter()
                .take(2)
                .map(|&i| pg.ids[i].rsplit('/').next().unwrap_or(&pg.ids[i]))
                .collect();
            let cog: u64 = c.indices.iter().map(|&i| node_cognitive(nodes[i])).sum();
            format!(
                "[{} files, cog={cog}: {}]",
                c.indices.len(),
                preview.join(", ")
            )
        })
        .collect::<Vec<_>>()
        .join("; ")
}
