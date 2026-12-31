pub mod cohesion;
mod subjects;

use crate::config::ComplexityPolicy;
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

    for tn in &ir.test_nodes {
        if !live_tests.contains(tn.id.as_str()) {
            continue;
        }
        detect_test_node_readability(tn, policy, accepted_ids, findings);
        detect_mixed_responsibility_test_node(tn, &prod_index, accepted_ids, findings);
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
    let test_map: HashMap<&str, &IrNode> = ir
        .test_nodes
        .iter()
        .map(|n| (n.id.as_str(), n))
        .collect();

    let mut live_roots: Vec<&'a str> = Vec::new();
    let mut orphaned_roots: HashSet<&'a str> = HashSet::new();

    for root_id in &ir.test_roots {
        let Some(&root_node) = test_map.get(root_id.as_str()) else {
            continue;
        };
        let reach_from_r = reachable_test_nodes(&[root_node.id.as_str()], &test_map);
        let exercised_prod: BTreeSet<&str> = reach_from_r
            .iter()
            .filter_map(|id| test_map.get(*id))
            .flat_map(|tn| tn.deps.iter().map(String::as_str))
            .filter(|d| prod_ids.contains(*d))
            .collect();

        let is_orphaned = !exercised_prod.is_empty()
            && exercised_prod.iter().all(|p| !live_prod_ids.contains(*p));
        if is_orphaned {
            orphaned_roots.insert(root_node.id.as_str());
            let savings = root_node.impl_cost.max(1);
            let fid = format!("orphaned-test:{}", root_node.id);
            let dead_list: Vec<&str> = exercised_prod.iter().take(3).copied().collect();
            findings.push(CertifiedFinding {
                accepted: accepted_ids.contains(fid.as_str()),
                id: fid,
                kind: FindingKind::OrphanedTest,
                node_id: root_node.id.clone(),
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
    for s in &tn.symbols {
        if s.cognitive > policy.max_cognitive {
            let excess = s.cognitive - policy.max_cognitive;
            let fid = format!("cognitive:{}", s.id);
            findings.push(CertifiedFinding {
                accepted: accepted_ids.contains(fid.as_str()),
                id: fid,
                kind: FindingKind::HighCognitive,
                node_id: s.id.clone(),
                savings: excess,
                confidence: Confidence::HeuristicSyntax,
                reason: format!(
                    "Test symbol '{}' has cognitive complexity {} (exceeds policy max_cognitive={}); extract setup/assertion helpers.",
                    s.id, s.cognitive, policy.max_cognitive
                ),
            });
        }
        if s.cyclomatic > policy.max_cyclomatic {
            let excess = s.cyclomatic - policy.max_cyclomatic;
            let fid = format!("cyclomatic:{}", s.id);
            findings.push(CertifiedFinding {
                accepted: accepted_ids.contains(fid.as_str()),
                id: fid,
                kind: FindingKind::HighCyclomatic,
                node_id: s.id.clone(),
                savings: excess,
                confidence: Confidence::HeuristicSyntax,
                reason: format!(
                    "Test symbol '{}' has cyclomatic complexity {} (exceeds policy max_cyclomatic={}); split test cases.",
                    s.id, s.cyclomatic, policy.max_cyclomatic
                ),
            });
        }
    }
}
