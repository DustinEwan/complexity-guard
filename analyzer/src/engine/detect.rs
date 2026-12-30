use crate::config::ComplexityPolicy;
use crate::engine::graph::{
    arch_cost, inline_port, is_inlineable_port, propagated_volatility, remove_node,
    strongly_connected_components,
};
use crate::ir::{CertifiedFinding, ComplexityIr, Confidence, FindingKind, IrNode, NodeRole};
use std::collections::{HashMap, HashSet, VecDeque};

pub(crate) fn detect_dead_modules(
    working: &mut ComplexityIr,
    initial_reachable: &HashSet<String>,
    accepted_ids: &HashSet<&str>,
    confidence: Confidence,
    findings: &mut Vec<CertifiedFinding>,
) {
    let dead_candidates: Vec<String> = working
        .nodes
        .iter()
        .filter(|n| {
            !initial_reachable.contains(&n.id)
                && n.protected_aspects.is_empty()
                && n.impl_cost > 0
        })
        .map(|n| n.id.clone())
        .collect();

    for dead_id in dead_candidates {
        let before = arch_cost(working);
        let after_ir = remove_node(working, &dead_id);
        let after = arch_cost(&after_ir);
        if after < before {
            let savings = before - after;
            let fid = format!("dead:{dead_id}");
            findings.push(CertifiedFinding {
                accepted: accepted_ids.contains(fid.as_str()),
                id: fid,
                kind: FindingKind::DeadModule,
                node_id: dead_id,
                savings,
                confidence,
                reason: format!(
                    "Unreachable from entry-point roots; pruning saves {savings} complexity units."
                ),
            });
            *working = after_ir;
        }
    }
}

pub(crate) fn detect_shallow_ports(
    working: &mut ComplexityIr,
    accepted_ids: &HashSet<&str>,
    confidence: Confidence,
    findings: &mut Vec<CertifiedFinding>,
    protected_ports: &mut Vec<String>,
) {
    let port_candidates: Vec<String> = working
        .nodes
        .iter()
        .filter(|n| n.role == NodeRole::Port)
        .map(|n| n.id.clone())
        .collect();

    for port_id in port_candidates {
        if !is_inlineable_port(working, &port_id) {
            protected_ports.push(port_id);
            continue;
        }
        let before = arch_cost(working);
        let inlined_ir = inline_port(working, &port_id);
        let after = arch_cost(&inlined_ir);
        if after < before {
            let savings = before - after;
            let fid = format!("shallow-port:{port_id}");
            findings.push(CertifiedFinding {
                accepted: accepted_ids.contains(fid.as_str()),
                id: fid,
                kind: FindingKind::ShallowPort,
                node_id: port_id,
                savings,
                confidence,
                reason: format!(
                    "Shallow/unjustified port wrapper; inlining lowers arch_cost from {before} to {after} (saves {savings})."
                ),
            });
            *working = inlined_ir;
        } else {
            protected_ports.push(port_id);
        }
    }
}

pub(crate) fn detect_cyclic_sccs(
    working: &ComplexityIr,
    accepted_ids: &HashSet<&str>,
    confidence: Confidence,
    findings: &mut Vec<CertifiedFinding>,
) {
    let eff_vol = propagated_volatility(working);
    let node_map: HashMap<&str, &IrNode> =
        working.nodes.iter().map(|n| (n.id.as_str(), n)).collect();

    for scc in strongly_connected_components(working) {
        let scc_set: HashSet<&str> = scc.iter().map(String::as_str).collect();
        let any_leaky = scc
            .iter()
            .filter_map(|id| node_map.get(id.as_str()))
            .any(|n| n.leaky);
        if !any_leaky {
            continue;
        }
        let internal_cyclic_cost = scc_internal_cost(&scc, &scc_set, &node_map, &eff_vol);
        if internal_cyclic_cost > 0 {
            let lead = scc[0].clone();
            let fid = format!("cyclic-scc:{lead}");
            findings.push(CertifiedFinding {
                accepted: accepted_ids.contains(fid.as_str()),
                id: fid,
                kind: FindingKind::CyclicCoupling,
                node_id: lead,
                savings: internal_cyclic_cost,
                confidence,
                reason: format!(
                    "Co-changing cyclic module cluster ({} modules: {}); consolidating removes {} units of internal cyclic coupling.",
                    scc.len(),
                    scc.join(", "),
                    internal_cyclic_cost
                ),
            });
        }
    }
}

fn scc_internal_cost(
    scc: &[String],
    scc_set: &HashSet<&str>,
    node_map: &HashMap<&str, &IrNode>,
    eff_vol: &HashMap<String, u64>,
) -> u64 {
    scc.iter()
        .filter_map(|id| node_map.get(id.as_str()))
        .map(|u| {
            u.deps
                .iter()
                .filter(|d| d.as_str() != u.id.as_str() && scc_set.contains(d.as_str()))
                .filter_map(|d| node_map.get(d.as_str()))
                .map(|t| {
                    t.surface
                        .saturating_add(eff_vol.get(&t.id).copied().unwrap_or(0))
                })
                .fold(0u64, |a, b| a.saturating_add(b))
        })
        .fold(0u64, |a, b| a.saturating_add(b))
}

pub(crate) fn enqueue_if_live<'a>(
    name: &str,
    sym_map: &HashMap<&'a str, &'a crate::ir::IrSymbol>,
    live: &mut HashSet<&'a str>,
    q: &mut VecDeque<&'a str>,
) {
    if let Some(&sym) = sym_map.get(name) {
        if live.insert(sym.name.as_str()) {
            q.push_back(sym.name.as_str());
        }
    }
}

pub(crate) fn live_symbols_in_node<'a>(
    node: &'a IrNode,
    mapped_targets: &HashSet<&str>,
) -> HashSet<&'a str> {
    let sym_map: HashMap<&'a str, &'a crate::ir::IrSymbol> = node
        .symbols
        .iter()
        .map(|s| (s.name.as_str(), s))
        .collect();
    let mut live: HashSet<&'a str> = HashSet::new();
    let mut q: VecDeque<&'a str> = VecDeque::new();

    for s in &node.symbols {
        if s.exported || mapped_targets.contains(s.id.as_str()) {
            enqueue_if_live(s.name.as_str(), &sym_map, &mut live, &mut q);
        }
    }
    for top in &node.top_level_refs {
        enqueue_if_live(top.as_str(), &sym_map, &mut live, &mut q);
    }
    while let Some(cur) = q.pop_front() {
        let Some(sym) = sym_map.get(cur) else {
            continue;
        };
        for r in &sym.local_refs {
            enqueue_if_live(r.as_str(), &sym_map, &mut live, &mut q);
        }
    }
    live
}

pub(crate) fn detect_dead_symbols(
    working: &ComplexityIr,
    mapped_targets: &HashSet<&str>,
    accepted_ids: &HashSet<&str>,
    confidence: Confidence,
    findings: &mut Vec<CertifiedFinding>,
) {
    for node in &working.nodes {
        if !node.protected_aspects.is_empty() || node.symbols.is_empty() {
            continue;
        }
        let live = live_symbols_in_node(node, mapped_targets);
        for s in &node.symbols {
            if !live.contains(s.name.as_str()) {
                let fid = format!("dead-symbol:{}", s.id);
                findings.push(CertifiedFinding {
                    accepted: accepted_ids.contains(fid.as_str()),
                    id: fid,
                    kind: FindingKind::DeadSymbol,
                    node_id: s.id.clone(),
                    savings: s.cyclomatic,
                    confidence,
                    reason: format!(
                        "Unexported helper '{}' inside '{}' is never referenced locally; removing saves {} complexity units.",
                        s.name, node.id, s.cyclomatic
                    ),
                });
            }
        }
    }
}

pub(crate) fn detect_complex_symbols(
    working: &ComplexityIr,
    policy: &ComplexityPolicy,
    accepted_ids: &HashSet<&str>,
    findings: &mut Vec<CertifiedFinding>,
) {
    for node in &working.nodes {
        if !node.protected_aspects.is_empty() {
            continue;
        }
        for s in &node.symbols {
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
                        "Symbol '{}' has cognitive complexity {} (exceeds policy max_cognitive={}); deeply nested logic candidate for decomposition.",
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
                        "Symbol '{}' has cyclomatic complexity {} (exceeds policy max_cyclomatic={}); flat-branch ceiling exceeded.",
                        s.id, s.cyclomatic, policy.max_cyclomatic
                    ),
                });
            }
        }
    }
}

