use crate::ir::schema::policy::ComplexityPolicy;
use crate::engine::graph::{arch_cost, propagated_volatility, strongly_connected_components};
use crate::engine::transform::{
    bypass_reexports, inline_port, is_bypassable_reexporter, is_inlineable_port, remove_node,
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
    if dead_candidates.is_empty() {
        return;
    }

    let mut eff_vol = propagated_volatility(working);
    let mut alive: HashSet<String> = working.nodes.iter().map(|n| n.id.clone()).collect();
    let mut rev_deps: HashMap<String, Vec<String>> = HashMap::new();
    for n in &working.nodes {
        for dep in &n.deps {
            rev_deps.entry(dep.clone()).or_default().push(n.id.clone());
        }
    }
    let mut node_idx: HashMap<String, usize> = working
        .nodes
        .iter()
        .enumerate()
        .map(|(i, n)| (n.id.clone(), i))
        .collect();

    let mut removed: HashSet<String> = HashSet::new();
    for dead_id in dead_candidates {
        let has_leaky_caller = has_alive_leaky_caller(working, &node_idx, &rev_deps, &alive, &dead_id);
        let savings = if !has_leaky_caller {
            exact_non_leaky_removal_savings(working, &node_idx, &rev_deps, &dead_id, &alive, &eff_vol)
        } else {
            flush_removed_nodes(working, &mut removed);
            let before = arch_cost(working);
            let after_ir = remove_node(working, &dead_id);
            let after = arch_cost(&after_ir);
            if after < before {
                *working = after_ir;
                eff_vol = propagated_volatility(working);
                node_idx = working
                    .nodes
                    .iter()
                    .enumerate()
                    .map(|(i, n)| (n.id.clone(), i))
                    .collect();
            }
            before.saturating_sub(after)
        };
        if savings > 0 {
            let fid = format!("dead:{dead_id}");
            findings.push(CertifiedFinding {
                accepted: accepted_ids.contains(fid.as_str()),
                id: fid,
                kind: FindingKind::DeadModule,
                node_id: dead_id.clone(),
                line: None,
                savings,
                confidence,
                reason: format!(
                    "Unreachable from entry-point roots; pruning saves {savings} complexity units."
                ),
            });
            alive.remove(&dead_id);
            if !has_leaky_caller {
                removed.insert(dead_id);
            }
        }
    }
    flush_removed_nodes(working, &mut removed);
}

fn has_alive_leaky_caller(
    working: &ComplexityIr,
    node_idx: &HashMap<String, usize>,
    rev_deps: &HashMap<String, Vec<String>>,
    alive: &HashSet<String>,
    dead_id: &str,
) -> bool {
    rev_deps.get(dead_id).is_some_and(|cs| {
        cs.iter().any(|c| {
            c != dead_id
                && alive.contains(c)
                && node_idx
                    .get(c)
                    .is_some_and(|&idx| working.nodes[idx].leaky)
        })
    })
}

fn flush_removed_nodes(working: &mut ComplexityIr, removed: &mut HashSet<String>) {
    if removed.is_empty() {
        return;
    }
    working.nodes.retain(|n| !removed.contains(&n.id));
    for n in &mut working.nodes {
        n.deps.retain(|d| !removed.contains(d));
        n.type_only_deps.retain(|d| !removed.contains(d));
    }
    removed.clear();
}

/// Exact `O(deg(d))` ArchGraph removal delta when no still-alive caller of `dead_id` is leaky
/// (removing `dead_id` cannot alter any other alive node's `eff_vol`).
fn exact_non_leaky_removal_savings(
    working: &ComplexityIr,
    node_idx: &HashMap<String, usize>,
    rev_deps: &HashMap<String, Vec<String>>,
    dead_id: &str,
    alive: &HashSet<String>,
    eff_vol: &HashMap<String, u64>,
) -> u64 {
    let Some(&idx) = node_idx.get(dead_id) else {
        return 0;
    };
    let node = &working.nodes[idx];
    let outgoing: u64 = node
        .deps
        .iter()
        .filter(|d| d.as_str() != dead_id && alive.contains(d.as_str()))
        .filter_map(|d| node_idx.get(d.as_str()).map(|&i| &working.nodes[i]))
        .map(|t| {
            t.surface
                .saturating_add(eff_vol.get(&t.id).copied().unwrap_or(0))
        })
        .fold(0u64, |a, b| a.saturating_add(b));
    let incoming_callers = rev_deps
        .get(dead_id)
        .map_or(0u64, |cs| {
            cs.iter()
                .filter(|c| c.as_str() != dead_id && alive.contains(c.as_str()))
                .count() as u64
        });
    let self_edge_cost = node
        .surface
        .saturating_add(eff_vol.get(dead_id).copied().unwrap_or(0));
    node.impl_cost
        .saturating_add(outgoing)
        .saturating_add(incoming_callers.saturating_mul(self_edge_cost))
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
                line: None,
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

/// Detect hybrid "half-barrel" concrete modules carrying pass-through re-exports
/// (`bypassReexportsReduction` in `formal/CodeComplexity/Models/Architecture.lean`).
pub(crate) fn detect_hybrid_reexports(
    working: &mut ComplexityIr,
    accepted_ids: &HashSet<&str>,
    confidence: Confidence,
    findings: &mut Vec<CertifiedFinding>,
) {
    let candidates: Vec<(String, usize)> = working
        .nodes
        .iter()
        .filter(|n| is_bypassable_reexporter(working, &n.id))
        .map(|n| (n.id.clone(), n.reexport_targets.len()))
        .collect();

    for (node_id, target_count) in candidates {
        if !is_bypassable_reexporter(working, &node_id) {
            continue;
        }
        let before = arch_cost(working);
        let bypassed_ir = bypass_reexports(working, &node_id);
        let after = arch_cost(&bypassed_ir);
        if after < before {
            let savings = before - after;
            let fid = format!("reexport-bypass:{node_id}");
            findings.push(CertifiedFinding {
                accepted: accepted_ids.contains(fid.as_str()),
                id: fid,
                kind: FindingKind::PassThroughReexport,
                node_id: node_id.clone(),
                line: None,
                savings,
                confidence,
                reason: format!(
                    "Module '{node_id}' mixes local code with pass-through re-exports from {target_count} module(s); importing directly from defining modules lowers arch_cost from {before} to {after} (saves {savings})."
                ),
            });
            *working = bypassed_ir;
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
                line: None,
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
        if !s.is_test && (s.exported || mapped_targets.contains(s.id.as_str())) {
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
            if s.is_test {
                continue;
            }
            if !live.contains(s.name.as_str()) {
                let fid = format!("dead-symbol:{}", s.id);
                findings.push(CertifiedFinding {
                    accepted: accepted_ids.contains(fid.as_str()),
                    id: fid,
                    kind: FindingKind::DeadSymbol,
                    node_id: s.id.clone(),
                    line: None,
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
            let max_cog = if s.is_test {
                policy.effective_test_max_cognitive()
            } else {
                policy.max_cognitive
            };
            let max_cyc = if s.is_test {
                policy.effective_test_max_cyclomatic()
            } else {
                policy.max_cyclomatic
            };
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
                        "Symbol '{}' has cognitive complexity {} (exceeds policy cap={}); deeply nested logic candidate for decomposition.",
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
                        "Symbol '{}' has cyclomatic complexity {} (exceeds policy cap={}); flat-branch ceiling exceeded.",
                        s.id, s.cyclomatic, max_cyc
                    ),
                });
            }
        }
    }
}

