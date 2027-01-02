use crate::engine::cohesion::parallel::parallel_map_ordered;
use crate::engine::cohesion::partition::{PartitionCluster, PartitionGraph};
use crate::engine::cohesion::symbol::{MODULE_BOUNDARY_CEREMONY, bind_method_to_owner};
use crate::engine::cohesion::dir_req::{DIRECTORY_BOUNDARY_CEREMONY, parent_dir};
use crate::engine::verification::subjects::ProdSubjectIndex;
use crate::ir::{CertifiedFinding, ComplexityIr, Confidence, FindingKind, IrNode};
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};

/// Build the `PartitionGraph` for a test directory (used by detection and `cx explain-cohesion`).
pub(crate) fn build_test_dir_partition_graph(
    ir: &ComplexityIr,
    dir_tests: &[&IrNode],
) -> PartitionGraph {
    let prod_index = ProdSubjectIndex::build(ir);
    let test_roots: HashSet<&str> = ir.test_roots.iter().map(String::as_str).collect();
    build_test_dir_suite_partition_graph(dir_tests, &test_roots, &prod_index).0
}

/// Detect flat kitchen-sink test directories (`tests/` with dozens of files spanning disjoint
/// verified production domains) via `TestSuiteGraph` (`Verification.lean`) at directory scale.
pub(crate) fn detect_mixed_responsibility_test_directories(
    ir: &ComplexityIr,
    live_tests: &HashSet<&str>,
    prod_index: &ProdSubjectIndex<'_>,
    accepted_ids: &HashSet<&str>,
    findings: &mut Vec<CertifiedFinding>,
) {
    let test_roots: HashSet<&str> = ir.test_roots.iter().map(String::as_str).collect();
    let mut by_dir: BTreeMap<String, Vec<&IrNode>> = BTreeMap::new();
    for tn in &ir.test_nodes {
        if live_tests.contains(tn.id.as_str()) {
            by_dir.entry(parent_dir(&tn.id)).or_default().push(tn);
        }
    }

    // Co-located test directories (e.g. Go `package foo` with `*_test.go` alongside `*.go`)
    // are governed by their production package directory layout, not standalone test directories.
    let prod_dirs: HashSet<String> = ir.nodes.iter().map(|n| parent_dir(&n.id)).collect();
    let dirs: Vec<(String, Vec<&IrNode>)> = by_dir
        .into_iter()
        .filter(|(dir, tests)| tests.len() >= 2 && !prod_dirs.contains(dir))
        .collect();
    let results = parallel_map_ordered(&dirs, |(dir, dir_tests)| {
        let (pg, eff_subjects) =
            build_test_dir_suite_partition_graph(dir_tests, &test_roots, prod_index);
        let outcome = pg.find_improving_partition()?;
        let desc = format_test_clusters(&pg, &outcome.clusters, &eff_subjects);
        let savings = (outcome.clusters.len() as u64 - 1) * 5;
        let fid = format!("mixed-dir:{dir}");
        Some(CertifiedFinding {
            accepted: accepted_ids.contains(fid.as_str()),
            id: fid,
            kind: FindingKind::MixedResponsibilityDirectory,
            node_id: dir.clone(),
            line: None,
            savings,
            confidence: Confidence::HeuristicSyntax,
            reason: format!(
                "Test directory '{dir}/' ({} files) mixes {} disjoint verification domains (partitionCost {} -> {}): {}; consider organizing into feature test sub-directories.",
                dir_tests.len(),
                outcome.clusters.len(),
                outcome.trivial_cost,
                outcome.best_cost,
                desc
            ),
        })
    });
    findings.extend(results.into_iter().flatten());
}

/// Build the `PartitionGraph` for a test module (used by detection and `cx explain-cohesion`).
pub(crate) fn build_test_module_partition_graph(
    ir: &ComplexityIr,
    test_node: &IrNode,
) -> PartitionGraph {
    let prod_index = ProdSubjectIndex::build(ir);
    build_test_suite_partition_graph(test_node, &prod_index).0
}

pub(crate) fn detect_mixed_responsibility_test_node(
    tn: &IrNode,
    prod_index: &ProdSubjectIndex<'_>,
    accepted_ids: &HashSet<&str>,
    findings: &mut Vec<CertifiedFinding>,
) {
    if tn.symbols.len() < 2 {
        return;
    }
    let (pg, eff_subjects) = build_test_suite_partition_graph(tn, prod_index);
    let Some(outcome) = pg.find_improving_partition() else {
        return;
    };
    let desc = format_test_clusters(&pg, &outcome.clusters, &eff_subjects);
    let savings = (outcome.clusters.len() as u64 - 1) * 5;
    let fid = format!("mixed-module:{}", tn.id);
    findings.push(CertifiedFinding {
        accepted: accepted_ids.contains(fid.as_str()),
        id: fid,
        kind: FindingKind::MixedResponsibilityModule,
        node_id: tn.id.clone(),
        line: None,
        savings,
        confidence: Confidence::HeuristicSyntax,
        reason: format!(
            "Test module '{}' mixes {} disjoint verification subjects (partitionCost {} -> {}): {}; splitting by verified subsystem reduces unrelated test co-location.",
            tn.id,
            outcome.clusters.len(),
            outcome.trivial_cost,
            outcome.best_cost,
            desc
        ),
    });
}

fn build_test_dir_suite_partition_graph<'a>(
    dir_tests: &[&'a IrNode],
    test_roots: &HashSet<&str>,
    prod_index: &ProdSubjectIndex<'a>,
) -> (PartitionGraph, Vec<BTreeSet<&'a str>>) {
    let idx_by_id: HashMap<&str, usize> = dir_tests
        .iter()
        .enumerate()
        .map(|(i, tn)| (tn.id.as_str(), i))
        .collect();
    let ids: Vec<String> = dir_tests.iter().map(|tn| tn.id.clone()).collect();

    let per_file_max: Vec<BTreeSet<&'a str>> = dir_tests
        .iter()
        .map(|tn| {
            let raw: BTreeSet<&'a str> = tn
                .deps
                .iter()
                .filter_map(|d| prod_index.prod_nodes.get_key_value(d.as_str()).map(|(&k, _)| k))
                .collect();
            prod_index.maximal_subjects(&raw)
        })
        .collect();
    let hubs = prod_index.compute_setup_hubs(&per_file_max);

    let eff_subjects: Vec<BTreeSet<&'a str>> = dir_tests
        .iter()
        .zip(per_file_max)
        .map(|(tn, subs)| {
            let specific: BTreeSet<&'a str> = subs.difference(&hubs).copied().collect();
            if !specific.is_empty() {
                specific
            } else if !subs.is_empty() {
                subs
            } else {
                BTreeSet::from([tn.id.as_str()])
            }
        })
        .collect();

    let demand: Vec<u64> = dir_tests
        .iter()
        .map(|tn| if test_roots.contains(tn.id.as_str()) { 1 } else { 0 })
        .collect();
    let exposure: Vec<u64> = dir_tests
        .iter()
        .map(|tn| {
            let cog: u64 = tn.symbols.iter().map(|s| s.cognitive).sum();
            tn.impl_cost.saturating_add(cog)
        })
        .collect();

    let mut edges = collect_test_dir_edges(dir_tests, &idx_by_id, &demand, &exposure);
    add_shared_subject_edges(&eff_subjects, &mut edges);
    add_shared_prod_domain_edges(&eff_subjects, prod_index, &mut edges);

    (
        PartitionGraph {
            ids,
            demand,
            exposure,
            edges,
            boundary_ceremony: DIRECTORY_BOUNDARY_CEREMONY,
        },
        eff_subjects,
    )
}

fn build_test_suite_partition_graph<'a>(
    tn: &'a IrNode,
    prod_index: &ProdSubjectIndex<'a>,
) -> (PartitionGraph, Vec<BTreeSet<&'a str>>) {
    let idx_by_name: HashMap<&str, usize> = tn
        .symbols
        .iter()
        .enumerate()
        .map(|(i, s)| (s.name.as_str(), i))
        .collect();
    let ids: Vec<String> = tn.symbols.iter().map(|s| s.name.clone()).collect();
    let eff_subjects = compute_effective_test_subjects(tn, prod_index);
    let (demand, exposure) = compute_test_demand_exposure(tn);
    let mut edges = collect_test_local_edges(tn, &idx_by_name, &demand, &exposure);
    add_shared_subject_edges(&eff_subjects, &mut edges);

    (
        PartitionGraph {
            ids,
            demand,
            exposure,
            edges,
            boundary_ceremony: MODULE_BOUNDARY_CEREMONY,
        },
        eff_subjects,
    )
}

fn compute_effective_test_subjects<'a>(
    tn: &'a IrNode,
    prod_index: &ProdSubjectIndex<'a>,
) -> Vec<BTreeSet<&'a str>> {
    let tn_deps: HashSet<&str> = tn.deps.iter().map(String::as_str).collect();
    let allowed_scope = prod_index.allowed_prod_scope(tn);
    let per_test_max: Vec<BTreeSet<&'a str>> = tn
        .symbols
        .iter()
        .map(|s| {
            let raw = prod_index.symbol_subjects(&tn_deps, &allowed_scope, &s.external_refs);
            prod_index.maximal_subjects(&raw)
        })
        .collect();
    let hubs = prod_index.compute_setup_hubs(&per_test_max);

    per_test_max
        .into_iter()
        .map(|subs| {
            let specific: BTreeSet<&'a str> = subs.difference(&hubs).copied().collect();
            if !specific.is_empty() {
                specific
            } else if !subs.is_empty() {
                subs
            } else {
                BTreeSet::from([tn.id.as_str()])
            }
        })
        .collect()
}

fn compute_test_demand_exposure(tn: &IrNode) -> (Vec<u64>, Vec<u64>) {
    let has_test_entries = tn.symbols.iter().any(|s| s.is_test);
    let mut demand = Vec::with_capacity(tn.symbols.len());
    let mut exposure = Vec::with_capacity(tn.symbols.len());
    for s in &tn.symbols {
        demand.push(if !has_test_entries || s.is_test { 1 } else { 0 });
        exposure.push(
            s.cyclomatic
                .saturating_add(s.cognitive)
                .saturating_add(s.external_refs.len() as u64),
        );
    }
    (demand, exposure)
}

fn collect_test_dir_edges(
    dir_tests: &[&IrNode],
    idx_by_id: &HashMap<&str, usize>,
    demand: &[u64],
    exposure: &[u64],
) -> Vec<(usize, usize, u64)> {
    let mut edges = Vec::new();
    for (u, tn) in dir_tests.iter().enumerate() {
        for dep in &tn.deps {
            if let Some(&v) = idx_by_id.get(dep.as_str()) {
                if u != v {
                    edges.push((u, v, demand[u].saturating_mul(exposure[v])));
                }
            }
        }
    }
    edges
}

fn collect_test_local_edges(
    tn: &IrNode,
    idx_by_name: &HashMap<&str, usize>,
    demand: &[u64],
    exposure: &[u64],
) -> Vec<(usize, usize, u64)> {
    let mut edges = Vec::new();
    for (u, s) in tn.symbols.iter().enumerate() {
        for r in &s.local_refs {
            if let Some(&v) = idx_by_name.get(r.as_str()) {
                if u != v {
                    edges.push((u, v, demand[u].saturating_mul(exposure[v])));
                }
            }
        }
        bind_method_to_owner(&s.name, u, idx_by_name, &mut edges);
    }
    edges
}

fn add_shared_subject_edges<'a>(
    eff_subjects: &[BTreeSet<&'a str>],
    edges: &mut Vec<(usize, usize, u64)>,
) {
    let mut subject_groups: BTreeMap<&'a str, Vec<usize>> = BTreeMap::new();
    for (i, subs) in eff_subjects.iter().enumerate() {
        for &sub in subs {
            subject_groups.entry(sub).or_default().push(i);
        }
    }
    for group in subject_groups.values() {
        for pair in group.windows(2) {
            edges.push((pair[0], pair[1], 0));
            edges.push((pair[1], pair[0], 0));
        }
    }
}

fn add_shared_prod_domain_edges<'a>(
    eff_subjects: &[BTreeSet<&'a str>],
    prod_index: &ProdSubjectIndex<'a>,
    edges: &mut Vec<(usize, usize, u64)>,
) {
    let mut by_prod_dir: BTreeMap<String, Vec<usize>> = BTreeMap::new();
    for (i, subs) in eff_subjects.iter().enumerate() {
        for &m in subs {
            if prod_index.prod_nodes.contains_key(m) {
                let d = parent_dir(m);
                if d != "." && d != "src" {
                    by_prod_dir.entry(d).or_default().push(i);
                }
            }
        }
    }
    for group in by_prod_dir.values() {
        for pair in group.windows(2) {
            edges.push((pair[0], pair[1], 0));
            edges.push((pair[1], pair[0], 0));
        }
    }
}

fn format_test_clusters(
    pg: &PartitionGraph,
    clusters: &[PartitionCluster],
    eff_subjects: &[BTreeSet<&str>],
) -> String {
    clusters
        .iter()
        .take(5)
        .map(|c| {
            let preview: Vec<&str> = c
                .indices
                .iter()
                .take(2)
                .map(|&i| pg.ids[i].as_str())
                .collect();
            let mut subs: BTreeSet<&str> = BTreeSet::new();
            for &i in &c.indices {
                subs.extend(eff_subjects[i].iter().copied());
            }
            let sub_preview: Vec<&str> = subs.into_iter().take(2).collect();
            format!(
                "[{} tests -> {}: {}]",
                c.indices.len(),
                sub_preview.join(", "),
                preview.join(", ")
            )
        })
        .collect::<Vec<_>>()
        .join("; ")
}
