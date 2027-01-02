pub mod cohesion;
mod subjects;

use crate::ir::schema::policy::ComplexityPolicy;
use crate::engine::cohesion::parallel::parallel_map_ordered;
use crate::engine::cohesion::partition::tarjan_scc_indices;
use crate::engine::verification::cohesion::{
    detect_mixed_responsibility_test_directories, detect_mixed_responsibility_test_node,
};
use crate::engine::verification::subjects::ProdSubjectIndex;
use crate::ir::{CertifiedFinding, ComplexityIr, Confidence, FindingKind, IrNode};
use std::collections::{BTreeSet, HashMap, HashSet, VecDeque};

/// Analyze the stratified verification stratum (`StratifiedSystem` and `TestSuiteGraph`
/// in `formal/CodeComplexity/Models/Verification.lean`):
/// 1. Dead test helpers (`DeadTestModule`) and orphaned tests (`OrphanedTest`) via
///    `pruneTestsReduction` (production liveness is strictly isolated).
/// 2. Readability policy checks (`HighCognitive` / `HighCyclomatic`) on live tests.
/// 3. Subject-induced test cohesion (`MixedResponsibilityModule`) via `TestSuiteGraph`.
///
/// Returns the count of live (non-orphaned, reachable) test modules.
pub(crate) fn analyze_test_stratum(
    ir: &ComplexityIr,
    live_prod_ids: &HashSet<String>,
    policy: &ComplexityPolicy,
    accepted_ids: &HashSet<&str>,
    findings: &mut Vec<CertifiedFinding>,
) -> usize {
    if ir.test_nodes.is_empty() {
        return 0;
    }

    let live_tests = detect_dead_and_orphaned_tests(ir, live_prod_ids, accepted_ids, findings);
    let prod_index = ProdSubjectIndex::build(ir);

    let live_test_nodes: Vec<&IrNode> = ir
        .test_nodes
        .iter()
        .filter(|tn| live_tests.contains(tn.id.as_str()))
        .collect();
    let per_node_findings = parallel_map_ordered(&live_test_nodes, |&tn| {
        let mut local = Vec::new();
        detect_test_node_readability(tn, policy, accepted_ids, &mut local);
        detect_mixed_responsibility_test_node(tn, &prod_index, accepted_ids, &mut local);
        local
    });
    for batch in per_node_findings {
        findings.extend(batch);
    }
    detect_mixed_responsibility_test_directories(ir, &live_tests, &prod_index, accepted_ids, findings);

    live_tests.len()
}

fn detect_dead_and_orphaned_tests<'a>(
    ir: &'a ComplexityIr,
    live_prod_ids: &HashSet<String>,
    accepted_ids: &HashSet<&str>,
    findings: &mut Vec<CertifiedFinding>,
) -> HashSet<&'a str> {
    let prod_ids: HashSet<&str> = ir.nodes.iter().map(|n| n.id.as_str()).collect();
    let test_idx: HashMap<&str, usize> = ir
        .test_nodes
        .iter()
        .enumerate()
        .map(|(i, n)| (n.id.as_str(), i))
        .collect();
    let test_map: HashMap<&str, &IrNode> = ir
        .test_nodes
        .iter()
        .map(|n| (n.id.as_str(), n))
        .collect();

    // Single O(T + E) Tarjan-SCC boolean propagation for `(exercises_any_prod, exercises_live_prod)`
    // instead of running a separate per-root BFS over dense same-package test suites.
    let (comp_of, reach_any, reach_live) =
        compute_test_prod_flags(ir, &prod_ids, live_prod_ids, &test_idx);

    let mut live_roots: Vec<&'a str> = Vec::new();
    let mut orphaned_roots: HashSet<&'a str> = HashSet::new();

    for root_id in &ir.test_roots {
        let Some(&r_idx) = test_idx.get(root_id.as_str()) else {
            continue;
        };
        let root_node = &ir.test_nodes[r_idx];
        let cid = comp_of[r_idx];
        let is_orphaned = reach_any[cid] && !reach_live[cid];
        if is_orphaned {
            orphaned_roots.insert(root_node.id.as_str());
            let savings = root_node.impl_cost.max(1);
            let fid = format!("orphaned-test:{}", root_node.id);
            let dead_list = sample_exercised_dead_prod(root_node.id.as_str(), &test_map, &prod_ids);
            findings.push(CertifiedFinding {
                accepted: accepted_ids.contains(fid.as_str()),
                id: fid,
                kind: FindingKind::OrphanedTest,
                node_id: root_node.id.clone(),
                line: None,
                savings,
                confidence: ir.confidence,
                reason: format!(
                    "Orphaned test '{}' only exercises unreachable/dead production module(s) ({}); pruning removes {} units of obsolete verification weight.",
                    root_node.id,
                    dead_list.join(", "),
                    savings
                ),
            });
        } else {
            live_roots.push(root_node.id.as_str());
        }
    }

    let live_tests = reachable_test_nodes(&live_roots, &test_map);
    for tn in &ir.test_nodes {
        if live_tests.contains(tn.id.as_str()) || orphaned_roots.contains(tn.id.as_str()) {
            continue;
        }
        let savings = tn.impl_cost.max(1);
        let fid = format!("dead-test:{}", tn.id);
        findings.push(CertifiedFinding {
            accepted: accepted_ids.contains(fid.as_str()),
            id: fid,
            kind: FindingKind::DeadTestModule,
            node_id: tn.id.clone(),
            line: None,
            savings,
            confidence: ir.confidence,
            reason: format!(
                "Unreachable test helper/module '{}' is not imported by any live test suite; removing saves {} units.",
                tn.id, savings
            ),
        });
    }

    live_tests
}

fn compute_test_prod_flags(
    ir: &ComplexityIr,
    prod_ids: &HashSet<&str>,
    live_prod_ids: &HashSet<String>,
    test_idx: &HashMap<&str, usize>,
) -> (Vec<usize>, Vec<bool>, Vec<bool>) {
    let (adj, direct_any, direct_live) =
        build_test_dep_graph(ir, prod_ids, live_prod_ids, test_idx);
    let (comp_of, comps) = tarjan_scc_indices(ir.test_nodes.len(), &adj);
    let (reach_any, reach_live) =
        propagate_scc_prod_flags(&comps, &comp_of, &adj, &direct_any, &direct_live);
    (comp_of, reach_any, reach_live)
}

fn build_test_dep_graph(
    ir: &ComplexityIr,
    prod_ids: &HashSet<&str>,
    live_prod_ids: &HashSet<String>,
    test_idx: &HashMap<&str, usize>,
) -> (Vec<Vec<usize>>, Vec<bool>, Vec<bool>) {
    let t_len = ir.test_nodes.len();
    let mut adj: Vec<Vec<usize>> = vec![Vec::new(); t_len];
    let mut direct_any = vec![false; t_len];
    let mut direct_live = vec![false; t_len];
    for (u, tn) in ir.test_nodes.iter().enumerate() {
        for dep in &tn.deps {
            if let Some(&v) = test_idx.get(dep.as_str()) {
                if u != v {
                    adj[u].push(v);
                }
            } else if prod_ids.contains(dep.as_str()) {
                direct_any[u] = true;
                direct_live[u] |= live_prod_ids.contains(dep.as_str());
            }
        }
    }
    (adj, direct_any, direct_live)
}

fn propagate_scc_prod_flags(
    comps: &[Vec<usize>],
    comp_of: &[usize],
    adj: &[Vec<usize>],
    direct_any: &[bool],
    direct_live: &[bool],
) -> (Vec<bool>, Vec<bool>) {
    let mut reach_any = vec![false; comps.len()];
    let mut reach_live = vec![false; comps.len()];
    for (cid, members) in comps.iter().enumerate() {
        let mut any_p = false;
        let mut live_p = false;
        for &u in members {
            any_p |= direct_any[u];
            live_p |= direct_live[u];
            for &v in &adj[u] {
                let vc = comp_of[v];
                if vc != cid {
                    any_p |= reach_any[vc];
                    live_p |= reach_live[vc];
                }
            }
        }
        reach_any[cid] = any_p;
        reach_live[cid] = live_p;
    }
    (reach_any, reach_live)
}

fn sample_exercised_dead_prod<'a>(
    root_id: &'a str,
    test_map: &HashMap<&'a str, &'a IrNode>,
    prod_ids: &HashSet<&str>,
) -> Vec<&'a str> {
    let reach = reachable_test_nodes(&[root_id], test_map);
    let exercised: BTreeSet<&str> = reach
        .iter()
        .filter_map(|id| test_map.get(*id))
        .flat_map(|tn| tn.deps.iter().map(String::as_str))
        .filter(|d| prod_ids.contains(*d))
        .collect();
    exercised.into_iter().take(3).collect()
}

fn reachable_test_nodes<'a>(
    roots: &[&'a str],
    test_map: &HashMap<&'a str, &'a IrNode>,
) -> HashSet<&'a str> {
    let mut visited: HashSet<&'a str> = HashSet::new();
    let mut q: VecDeque<&'a str> = VecDeque::new();
    for &r in roots {
        if test_map.contains_key(r) && visited.insert(r) {
            q.push_back(r);
        }
    }
    while let Some(cur) = q.pop_front() {
        let Some(&node) = test_map.get(cur) else {
            continue;
        };
        for dep in &node.deps {
            if let Some((&k, _)) = test_map.get_key_value(dep.as_str()) {
                if visited.insert(k) {
                    q.push_back(k);
                }
            }
        }
    }
    visited
}

fn detect_test_node_readability(
    tn: &IrNode,
    policy: &ComplexityPolicy,
    accepted_ids: &HashSet<&str>,
    findings: &mut Vec<CertifiedFinding>,
) {
    let max_cog = policy.effective_test_max_cognitive();
    let max_cyc = policy.effective_test_max_cyclomatic();
    for s in &tn.symbols {
        if s.cognitive > max_cog {
            let excess = s.cognitive - max_cog;
            let fid = format!("cognitive:{}", s.id);
            findings.push(CertifiedFinding {
                accepted: accepted_ids.contains(fid.as_str()),
                id: fid,
                kind: FindingKind::HighCognitive,
                node_id: s.id.clone(),
                line: None,
                savings: excess,
                confidence: Confidence::HeuristicSyntax,
                reason: format!(
                    "Test symbol '{}' has cognitive complexity {} (exceeds policy max_test_cognitive={}); extract setup/assertion helpers.",
                    s.id, s.cognitive, max_cog
                ),
            });
        }
        if s.cyclomatic > max_cyc {
            let excess = s.cyclomatic - max_cyc;
            let fid = format!("cyclomatic:{}", s.id);
            findings.push(CertifiedFinding {
                accepted: accepted_ids.contains(fid.as_str()),
                id: fid,
                kind: FindingKind::HighCyclomatic,
                node_id: s.id.clone(),
                line: None,
                savings: excess,
                confidence: Confidence::HeuristicSyntax,
                reason: format!(
                    "Test symbol '{}' has cyclomatic complexity {} (exceeds policy max_test_cyclomatic={}); split test cases.",
                    s.id, s.cyclomatic, max_cyc
                ),
            });
        }
    }
}
