use crate::config::{
    ComplexityMap, ComplexityPolicy, ComplexitySpec, Requirement, ResolvedSpec, TraceMapping,
};
use crate::ir::{
    AnalysisReport, BoundaryExplanation, BoundaryVerdict, CertifiedFinding, ComplexityIr,
    Confidence, DiffReport, FindingKind, IrNode, MultiAxisCost, NodeRole, ParetoDiffVerdict,
    QueryReport, RequirementAttribution, RequirementQueryMatch, RequirementQueryReport,
    RequirementSymbolSummary, SpecContext, SymbolQueryMatch, TraceReport,
};
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet, VecDeque};

/// Exact fixed-point reachability from `ir.roots` (`CodeGraph.reachable`).
pub fn reachable_nodes(ir: &ComplexityIr) -> HashSet<String> {
    let node_map: HashMap<&str, &IrNode> =
        ir.nodes.iter().map(|n| (n.id.as_str(), n)).collect();
    let mut visited: HashSet<String> = HashSet::new();
    let mut queue: VecDeque<String> = VecDeque::new();

    for r in &ir.roots {
        if node_map.contains_key(r.as_str()) && visited.insert(r.clone()) {
            queue.push_back(r.clone());
        }
    }

    while let Some(u) = queue.pop_front() {
        if let Some(node) = node_map.get(u.as_str()) {
            for dep in &node.deps {
                if node_map.contains_key(dep.as_str()) && visited.insert(dep.clone()) {
                    queue.push_back(dep.clone());
                }
            }
        }
    }
    visited
}

fn bfs_leaky_volatility(start: &IrNode, node_map: &HashMap<&str, &IrNode>) -> u64 {
    if !start.leaky {
        return start.volatility;
    }
    let mut visited: HashSet<&str> = HashSet::new();
    let mut queue: VecDeque<&IrNode> = VecDeque::new();
    visited.insert(start.id.as_str());
    queue.push_back(start);

    let mut total: u64 = 0;
    while let Some(cur) = queue.pop_front() {
        total = total.saturating_add(cur.volatility);
        if !cur.leaky {
            continue;
        }
        for dep in &cur.deps {
            if let Some(&dep_node) = node_map.get(dep.as_str()) {
                if visited.insert(dep_node.id.as_str()) {
                    queue.push_back(dep_node);
                }
            }
        }
    }
    total
}

/// Cycle-safe transitive volatility propagation (`Models/Architecture.lean`: `propagatedVolatility`).
/// * Encapsulating node (`leaky == false`): firewall caps effective volatility at `node.volatility`.
/// * Leaky node (`leaky == true`): traverses through leaky dependencies via BFS and sums each
///   distinct reachable node's volatility once (preventing exponential blowup on import cycles).
pub fn propagated_volatility(ir: &ComplexityIr) -> HashMap<String, u64> {
    let node_map: HashMap<&str, &IrNode> =
        ir.nodes.iter().map(|n| (n.id.as_str(), n)).collect();
    ir.nodes
        .iter()
        .map(|start| (start.id.clone(), bfs_leaky_volatility(start, &node_map)))
        .collect()
}

/// Architectural complexity cost (`ArchGraph.archCost` with propagated volatility):
/// `∑ u ∈ nodes, (impl_cost(u) + ∑ v ∈ deps(u) ∩ nodes, (surface(v) + eff_volatility(v)))`.
pub fn arch_cost(ir: &ComplexityIr) -> u64 {
    let eff_vol = propagated_volatility(ir);
    let node_map: HashMap<&str, &IrNode> =
        ir.nodes.iter().map(|n| (n.id.as_str(), n)).collect();

    ir.nodes
        .iter()
        .map(|u| {
            let coupling: u64 = u
                .deps
                .iter()
                .filter_map(|v| node_map.get(v.as_str()))
                .map(|target| {
                    target
                        .surface
                        .saturating_add(eff_vol.get(&target.id).copied().unwrap_or(0))
                })
                .fold(0u64, |a, b| a.saturating_add(b));
            u.impl_cost.saturating_add(coupling)
        })
        .fold(0u64, |a, b| a.saturating_add(b))
}

/// Compute multi-axis complexity vector (`MultiAxisSystem`: Code × Ops × Cognitive).
pub fn multi_axis_cost(ir: &ComplexityIr) -> MultiAxisCost {
    let eff_vol = propagated_volatility(ir);
    let node_map: HashMap<&str, &IrNode> =
        ir.nodes.iter().map(|n| (n.id.as_str(), n)).collect();

    let code: u64 = ir
        .nodes
        .iter()
        .map(|n| n.impl_cost)
        .fold(0u64, |a, b| a.saturating_add(b));

    let cognitive: u64 = ir
        .nodes
        .iter()
        .map(|u| {
            u.deps
                .iter()
                .filter_map(|v| node_map.get(v.as_str()))
                .map(|t| {
                    t.surface
                        .saturating_add(eff_vol.get(&t.id).copied().unwrap_or(0))
                })
                .fold(0u64, |a, b| a.saturating_add(b))
        })
        .fold(0u64, |a, b| a.saturating_add(b));

    MultiAxisCost {
        code,
        ops: ir.ops_cost,
        cognitive,
    }
}

/// Check `ArchGraph.IsInlineablePort`: active pure `Port`, non-root, non-self-looping,
/// carrying no non-functional protection aspects, and delegating to at least one active
/// downstream dependency (`M >= 1` — leaf type/constant modules are not forwarding wrappers).
pub fn is_inlineable_port(ir: &ComplexityIr, port_id: &str) -> bool {
    let Some(node) = ir.nodes.iter().find(|n| n.id == port_id) else {
        return false;
    };
    let active: HashSet<&str> = ir.nodes.iter().map(|n| n.id.as_str()).collect();
    let has_active_target = node
        .deps
        .iter()
        .any(|d| d != port_id && active.contains(d.as_str()));
    node.role == NodeRole::Port
        && has_active_target
        && node.protected_aspects.is_empty()
        && !ir.roots.iter().any(|r| r == port_id)
        && !node.deps.iter().any(|d| d == port_id)
}

/// Exact port-inlining transformation (`ArchGraph.inlinePort`).
pub fn inline_port(ir: &ComplexityIr, port_id: &str) -> ComplexityIr {
    let active: HashSet<&str> = ir.nodes.iter().map(|n| n.id.as_str()).collect();
    let port_targets: Vec<String> = ir
        .nodes
        .iter()
        .find(|n| n.id == port_id)
        .map(|p| {
            p.deps
                .iter()
                .filter(|d| active.contains(d.as_str()))
                .cloned()
                .collect()
        })
        .unwrap_or_default();

    let mut new_nodes: Vec<IrNode> = Vec::with_capacity(ir.nodes.len());
    for n in &ir.nodes {
        if n.id == port_id {
            continue;
        }
        let mut updated = n.clone();
        if updated.deps.iter().any(|d| d == port_id) {
            let mut dep_set: BTreeSet<String> = updated
                .deps
                .into_iter()
                .filter(|d| d != port_id)
                .collect();
            for t in &port_targets {
                if t != &updated.id {
                    dep_set.insert(t.clone());
                }
            }
            updated.deps = dep_set.into_iter().collect();
        }
        new_nodes.push(updated);
    }

    let mut next = ir.clone();
    next.nodes = new_nodes;
    next
}

struct TarjanState<'a> {
    index: usize,
    indices: HashMap<&'a str, usize>,
    lowlink: HashMap<&'a str, usize>,
    on_stack: HashSet<&'a str>,
    stack: Vec<&'a str>,
    sccs: Vec<Vec<String>>,
}

fn tarjan_strongconnect<'a>(
    v: &'a str,
    adj: &BTreeMap<&'a str, Vec<&'a str>>,
    t: &mut TarjanState<'a>,
) {
    t.indices.insert(v, t.index);
    t.lowlink.insert(v, t.index);
    t.index += 1;
    t.stack.push(v);
    t.on_stack.insert(v);

    if let Some(neighbors) = adj.get(v) {
        for &w in neighbors {
            tarjan_visit_edge(v, w, adj, t);
        }
    }

    if t.lowlink[v] == t.indices[v] {
        tarjan_pop_component(v, t);
    }
}

fn tarjan_visit_edge<'a>(
    v: &'a str,
    w: &'a str,
    adj: &BTreeMap<&'a str, Vec<&'a str>>,
    t: &mut TarjanState<'a>,
) {
    if !t.indices.contains_key(w) {
        tarjan_strongconnect(w, adj, t);
        let lw = t.lowlink[w];
        let lv = t.lowlink.get_mut(v).unwrap();
        if lw < *lv {
            *lv = lw;
        }
    } else if t.on_stack.contains(w) {
        let iw = t.indices[w];
        let lv = t.lowlink.get_mut(v).unwrap();
        if iw < *lv {
            *lv = iw;
        }
    }
}

fn tarjan_pop_component<'a>(root: &'a str, t: &mut TarjanState<'a>) {
    let mut comp: Vec<String> = Vec::new();
    while let Some(w) = t.stack.pop() {
        t.on_stack.remove(w);
        comp.push(w.to_string());
        if w == root {
            break;
        }
    }
    if comp.len() >= 2 {
        comp.sort();
        t.sccs.push(comp);
    }
}

/// Compute non-trivial strongly connected components (`len >= 2`) over runtime dependencies
/// (excluding compile-time `type_only_deps`) via Tarjan's algorithm in lexicographic order.
pub fn strongly_connected_components(ir: &ComplexityIr) -> Vec<Vec<String>> {
    let active: HashSet<&str> = ir.nodes.iter().map(|n| n.id.as_str()).collect();
    let mut adj: BTreeMap<&str, Vec<&str>> = BTreeMap::new();
    for n in &ir.nodes {
        let type_only: HashSet<&str> = n.type_only_deps.iter().map(String::as_str).collect();
        let mut deps: Vec<&str> = n
            .deps
            .iter()
            .map(String::as_str)
            .filter(|d| *d != n.id.as_str() && active.contains(d) && !type_only.contains(d))
            .collect();
        deps.sort_unstable();
        deps.dedup();
        adj.insert(n.id.as_str(), deps);
    }

    let mut state = TarjanState {
        index: 0,
        indices: HashMap::new(),
        lowlink: HashMap::new(),
        on_stack: HashSet::new(),
        stack: Vec::new(),
        sccs: Vec::new(),
    };

    for &v in adj.keys() {
        if !state.indices.contains_key(v) {
            tarjan_strongconnect(v, &adj, &mut state);
        }
    }
    state.sccs.sort();
    state.sccs
}

/// Remove a single dead node from the IR (used sequentially in `ReductionChain`).
fn remove_node(ir: &ComplexityIr, node_id: &str) -> ComplexityIr {
    let mut next = ir.clone();
    next.nodes.retain(|n| n.id != node_id);
    for n in &mut next.nodes {
        n.deps.retain(|d| d != node_id);
    }
    next
}

fn detect_dead_modules(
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

fn detect_shallow_ports(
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

fn detect_cyclic_sccs(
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

fn enqueue_if_live<'a>(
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

fn live_symbols_in_node<'a>(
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

fn detect_dead_symbols(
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

fn detect_complex_symbols(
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

fn detect_retired_flags(
    working: &ComplexityIr,
    spec: &ResolvedSpec,
    accepted_ids: &HashSet<&str>,
    confidence: Confidence,
    findings: &mut Vec<CertifiedFinding>,
) -> Vec<String> {
    let active_spec_flags = spec.active_flags();
    let mut active_flags_set: BTreeSet<String> = BTreeSet::new();
    for node in &working.nodes {
        for flag in &node.flag_refs {
            if !spec.is_defined || active_spec_flags.contains(&flag.name) {
                active_flags_set.insert(flag.name.clone());
            } else {
                let fid = format!("retired-flag:{}:{}", flag.name, node.id);
                findings.push(CertifiedFinding {
                    accepted: accepted_ids.contains(fid.as_str()),
                    id: fid,
                    kind: FindingKind::RetiredFeatureFlag,
                    node_id: node.id.clone(),
                    savings: flag.branch_cost,
                    confidence,
                    reason: format!(
                        "Feature flag '{}' has no active requirement in spec.yaml; specializing removes {} units of extrinsic branching.",
                        flag.name, flag.branch_cost
                    ),
                });
            }
        }
    }
    active_flags_set.into_iter().collect()
}

fn is_locally_active(spec: &ResolvedSpec, delegated_ids: &HashSet<&str>, req_id: &str) -> bool {
    spec.requirements.contains_key(req_id) && !delegated_ids.contains(req_id)
}

fn detect_orphaned_delegations(
    spec: &ResolvedSpec,
    map: &ComplexityMap,
    accepted_ids: &HashSet<&str>,
    confidence: Confidence,
    findings: &mut Vec<CertifiedFinding>,
) {
    for d in &map.delegated {
        if spec.requirements.contains_key(&d.requirement) {
            continue;
        }
        let fid = format!("orphaned-delegated:{}", d.requirement);
        findings.push(CertifiedFinding {
            accepted: accepted_ids.contains(fid.as_str()),
            id: fid,
            kind: FindingKind::OrphanedRequirement,
            node_id: d.requirement.clone(),
            savings: 1,
            confidence,
            reason: format!(
                "Delegated requirement '{}' (layer: '{}') is no longer present in spec.yaml; remove stale delegation.",
                d.requirement, d.layer
            ),
        });
    }
}

fn detect_orphaned_mappings(
    working: &ComplexityIr,
    spec: &ResolvedSpec,
    map: &ComplexityMap,
    accepted_ids: &HashSet<&str>,
    confidence: Confidence,
    findings: &mut Vec<CertifiedFinding>,
) {
    if !spec.is_defined {
        return;
    }
    detect_orphaned_delegations(spec, map, accepted_ids, confidence, findings);

    let delegated_ids = map.delegated_ids();
    let work_map: HashMap<&str, &IrNode> =
        working.nodes.iter().map(|n| (n.id.as_str(), n)).collect();
    for mapping in &map.mappings {
        if mapping.target.contains('*') {
            let fid = format!("glob-disallowed:{}", mapping.target);
            findings.push(CertifiedFinding {
                accepted: accepted_ids.contains(fid.as_str()),
                id: fid,
                kind: FindingKind::OrphanedRequirement,
                node_id: mapping.target.clone(),
                savings: 1,
                confidence,
                reason: format!(
                    "Wildcard target '{}' is not allowed in mappings; map explicit files or file::symbol targets so requirement attribution stays exact.",
                    mapping.target
                ),
            });
            continue;
        }
        if mapping.satisfies.is_empty() {
            continue;
        }
        let has_active_req = mapping
            .satisfies
            .iter()
            .any(|req_id| is_locally_active(spec, &delegated_ids, req_id));
        if !has_active_req {
            let savings = estimate_target_savings(&mapping.target, &work_map);
            let fid = format!("orphaned-req:{}", mapping.target);
            findings.push(CertifiedFinding {
                accepted: accepted_ids.contains(fid.as_str()),
                id: fid,
                kind: FindingKind::OrphanedRequirement,
                node_id: mapping.target.clone(),
                savings,
                confidence,
                reason: format!(
                    "Target '{}' maps only to retired, missing, or externally delegated requirement(s) [{}]; complexity does not belong in this layer.",
                    mapping.target,
                    mapping.satisfies.join(", ")
                ),
            });
            continue;
        }
        for req_id in &mapping.satisfies {
            if delegated_ids.contains(req_id.as_str()) {
                let fid = format!("delegated-conflict:{}::{req_id}", mapping.target);
                findings.push(CertifiedFinding {
                    accepted: accepted_ids.contains(fid.as_str()),
                    id: fid,
                    kind: FindingKind::OrphanedRequirement,
                    node_id: mapping.target.clone(),
                    savings: 1,
                    confidence,
                    reason: format!(
                        "Target '{}' claims requirement '{}' which is declared delegated to another layer in map.yaml (mutually exclusive).",
                        mapping.target, req_id
                    ),
                });
            }
        }
    }
}

fn estimate_target_savings(target: &str, work_map: &HashMap<&str, &IrNode>) -> u64 {
    if let Some((file_part, sym_name)) = target.split_once("::") {
        work_map
            .get(file_part)
            .and_then(|n| n.symbols.iter().find(|s| s.name == sym_name))
            .map(|s| s.cyclomatic)
            .unwrap_or(1)
    } else if let Some(n) = work_map.get(target) {
        n.impl_cost
    } else {
        5
    }
}

fn target_exists_in_ir(target: &str, ir: &ComplexityIr) -> bool {
    if target.contains('*') {
        false
    } else if let Some((file_part, sym_name)) = target.split_once("::") {
        ir.nodes
            .iter()
            .find(|n| n.id == file_part)
            .is_some_and(|n| n.symbols.iter().any(|s| s.name == sym_name))
    } else if ir.nodes.iter().any(|n| n.id == target) {
        true
    } else {
        // Allow infra/ops file mappings (e.g. `k8s/deploy.yaml`) that live on disk outside AST nodes.
        std::path::Path::new(&ir.root).join(target).exists()
    }
}

/// Detect requirements declared in `.complexity/spec.yaml` (or imported packs) that have
/// no implementing target mapped in `.complexity/map.yaml` (nor an active flag in code).
/// Mirrors the faithfulness deficit (`¬ Satisfies i P`) in `Core.lean`.
fn detect_unmapped_requirements(
    working: &ComplexityIr,
    spec: &ResolvedSpec,
    map: &ComplexityMap,
    active_flags: &[String],
    accepted_ids: &HashSet<&str>,
    confidence: Confidence,
    findings: &mut Vec<CertifiedFinding>,
) {
    if !spec.is_defined {
        return;
    }
    let active_flag_set: HashSet<&str> = active_flags.iter().map(String::as_str).collect();
    let delegated_ids = map.delegated_ids();
    let mut covered_reqs: HashSet<&str> = HashSet::new();
    for m in &map.mappings {
        if target_exists_in_ir(&m.target, working) {
            for req_id in &m.satisfies {
                if !delegated_ids.contains(req_id.as_str()) {
                    covered_reqs.insert(req_id.as_str());
                }
            }
        }
    }

    for (req_id, req) in &spec.requirements {
        let covered_by_flag = req
            .flag
            .as_deref()
            .is_some_and(|f| active_flag_set.contains(f));
        if covered_reqs.contains(req_id.as_str())
            || delegated_ids.contains(req_id.as_str())
            || covered_by_flag
        {
            continue;
        }
        let fid = format!("unmapped-req:{req_id}");
        findings.push(CertifiedFinding {
            accepted: accepted_ids.contains(fid.as_str()),
            id: fid,
            kind: FindingKind::UnmappedRequirement,
            node_id: req_id.clone(),
            savings: 1,
            confidence,
            reason: format!(
                "Requirement '{}' ({}) is declared in spec.yaml but has neither a local target in mappings nor an external layer entry in delegated.",
                req_id, req.summary
            ),
        });
    }
}

/// Compute modules reachable downward from locally active mapped targets in `map.yaml`.
fn reachable_from_mapped_modules(
    working: &ComplexityIr,
    spec: &ResolvedSpec,
    map: &ComplexityMap,
) -> HashSet<String> {
    let delegated_ids = map.delegated_ids();
    let node_map: HashMap<&str, &IrNode> =
        working.nodes.iter().map(|n| (n.id.as_str(), n)).collect();
    let mut visited: HashSet<String> = HashSet::new();
    let mut queue: VecDeque<String> = VecDeque::new();

    for m in &map.mappings {
        let is_active = m
            .satisfies
            .iter()
            .any(|r| is_locally_active(spec, &delegated_ids, r));
        if !is_active || m.target.contains('*') {
            continue;
        }
        let file_id = m.target.split_once("::").map_or(m.target.as_str(), |(f, _)| f);
        if node_map.contains_key(file_id) && visited.insert(file_id.to_string()) {
            queue.push_back(file_id.to_string());
        }
    }

    while let Some(u) = queue.pop_front() {
        let Some(node) = node_map.get(u.as_str()) else {
            continue;
        };
        for dep in &node.deps {
            if node_map.contains_key(dep.as_str()) && visited.insert(dep.clone()) {
                queue.push_back(dep.clone());
            }
        }
    }
    visited
}

/// Detect modules and exported symbols not reachable from any active mapped requirement
/// (`SpecExcess` / gold-plating). Only runs when both `spec.yaml` and `map.yaml` are populated.
fn detect_unmapped_targets_and_symbols(
    working: &ComplexityIr,
    spec: &ResolvedSpec,
    map: &ComplexityMap,
    accepted_ids: &HashSet<&str>,
    confidence: Confidence,
    findings: &mut Vec<CertifiedFinding>,
) {
    if !spec.is_defined || (map.mappings.is_empty() && map.delegated.is_empty()) {
        return;
    }

    // 1. Module-level SpecExcess: modules not reachable from any active mapped target.
    let justified_mods = reachable_from_mapped_modules(working, spec, map);
    let already_flagged_nodes: HashSet<String> = findings
        .iter()
        .filter(|f| {
            matches!(
                f.kind,
                FindingKind::DeadModule | FindingKind::OrphanedRequirement
            )
        })
        .map(|f| f.node_id.clone())
        .collect();

    for node in &working.nodes {
        if !node.protected_aspects.is_empty()
            || justified_mods.contains(&node.id)
            || already_flagged_nodes.contains(&node.id)
        {
            continue;
        }
        let fid = format!("unmapped-target:{}", node.id);
        findings.push(CertifiedFinding {
            accepted: accepted_ids.contains(fid.as_str()),
            id: fid,
            kind: FindingKind::UnmappedTarget,
            node_id: node.id.clone(),
            savings: node.impl_cost,
            confidence,
            reason: format!(
                "Module '{}' is not reachable from any active mapped requirement in map.yaml (spec-excess / unjustified complexity).",
                node.id
            ),
        });
    }

    // 2. Symbol-level SpecExcess: in files with explicit symbol mappings (and no whole-file
    // mapping), flag exported symbols not reachable from any active mapped symbol in that file.
    detect_unmapped_symbols_in_mapped_files(working, spec, map, accepted_ids, confidence, findings);
}

fn collect_symbol_mapping_sets<'a>(
    spec: &ResolvedSpec,
    map: &'a ComplexityMap,
) -> (HashSet<&'a str>, HashMap<&'a str, HashSet<&'a str>>) {
    let delegated_ids = map.delegated_ids();
    let mut whole_file_mapped: HashSet<&str> = HashSet::new();
    let mut file_mapped_syms: HashMap<&str, HashSet<&str>> = HashMap::new();

    for m in &map.mappings {
        let is_active = m
            .satisfies
            .iter()
            .any(|r| is_locally_active(spec, &delegated_ids, r));
        if !is_active || m.target.contains('*') {
            continue;
        }
        if let Some((f, sym)) = m.target.split_once("::") {
            file_mapped_syms.entry(f).or_default().insert(sym);
        } else {
            whole_file_mapped.insert(m.target.as_str());
        }
    }
    (whole_file_mapped, file_mapped_syms)
}

fn detect_unmapped_symbols_in_mapped_files(
    working: &ComplexityIr,
    spec: &ResolvedSpec,
    map: &ComplexityMap,
    accepted_ids: &HashSet<&str>,
    confidence: Confidence,
    findings: &mut Vec<CertifiedFinding>,
) {
    let (whole_file_mapped, file_mapped_syms) = collect_symbol_mapping_sets(spec, map);

    for node in &working.nodes {
        if !node.protected_aspects.is_empty() || whole_file_mapped.contains(node.id.as_str()) {
            continue;
        }
        let Some(seed_syms) = file_mapped_syms.get(node.id.as_str()) else {
            continue;
        };
        let reachable_syms = reachable_symbols_from_seeds(node, seed_syms);
        for s in &node.symbols {
            if s.exported && !reachable_syms.contains(s.name.as_str()) {
                let fid = format!("unmapped-symbol:{}", s.id);
                findings.push(CertifiedFinding {
                    accepted: accepted_ids.contains(fid.as_str()),
                    id: fid,
                    kind: FindingKind::UnmappedSymbol,
                    node_id: s.id.clone(),
                    savings: s.cyclomatic,
                    confidence,
                    reason: format!(
                        "Exported symbol '{}' is not reachable from any active mapped symbol in '{}' (symbol-level spec-excess).",
                        s.id, node.id
                    ),
                });
            }
        }
    }
}

fn reachable_symbols_from_seeds<'a>(
    node: &'a IrNode,
    seeds: &HashSet<&str>,
) -> HashSet<&'a str> {
    let sym_map: HashMap<&'a str, &'a crate::ir::IrSymbol> = node
        .symbols
        .iter()
        .map(|s| (s.name.as_str(), s))
        .collect();
    let mut live: HashSet<&'a str> = HashSet::new();
    let mut q: VecDeque<&'a str> = VecDeque::new();
    for &seed in seeds {
        enqueue_if_live(seed, &sym_map, &mut live, &mut q);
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

/// Run the full certified analysis and evaluate `ComplexityPolicy` (`Policy.lean`).
///
/// Findings are constructed along a sequential **composable `ReductionChain`** so savings
/// never double-count overlapping simplifications and obey exact Debt Conservation:
/// `accepted_savings + actionable_savings == total_certified_savings`.
pub fn analyze(
    ir: &ComplexityIr,
    spec: &ResolvedSpec,
    map: &ComplexityMap,
    policy: &ComplexityPolicy,
) -> AnalysisReport {
    let initial_arch_cost = arch_cost(ir);
    let initial_axes = multi_axis_cost(ir);
    let initial_scalar = initial_axes.scalarize(&policy.axis_weights);
    let initial_reachable = reachable_nodes(ir);
    let accepted_ids = policy.accepted_ids();
    let mapped_targets: HashSet<&str> = map.mappings.iter().map(|m| m.target.as_str()).collect();

    let mut working = ir.clone();
    let mut findings: Vec<CertifiedFinding> = Vec::new();
    let mut protected_ports: Vec<String> = Vec::new();

    detect_dead_modules(
        &mut working,
        &initial_reachable,
        &accepted_ids,
        ir.confidence,
        &mut findings,
    );
    detect_shallow_ports(
        &mut working,
        &accepted_ids,
        ir.confidence,
        &mut findings,
        &mut protected_ports,
    );
    detect_cyclic_sccs(&working, &accepted_ids, ir.confidence, &mut findings);
    detect_dead_symbols(
        &working,
        &mapped_targets,
        &accepted_ids,
        ir.confidence,
        &mut findings,
    );
    detect_complex_symbols(&working, policy, &accepted_ids, &mut findings);
    let active_flags = detect_retired_flags(
        &working,
        spec,
        &accepted_ids,
        ir.confidence,
        &mut findings,
    );
    detect_orphaned_mappings(
        &working,
        spec,
        map,
        &accepted_ids,
        ir.confidence,
        &mut findings,
    );
    detect_unmapped_requirements(
        &working,
        spec,
        map,
        &active_flags,
        &accepted_ids,
        ir.confidence,
        &mut findings,
    );
    detect_unmapped_targets_and_symbols(
        &working,
        spec,
        map,
        &accepted_ids,
        ir.confidence,
        &mut findings,
    );

    let total_certified_savings: u64 = findings.iter().map(|f| f.savings).sum();
    let accepted_savings: u64 = findings
        .iter()
        .filter(|f| f.accepted)
        .map(|f| f.savings)
        .sum();
    let actionable_savings: u64 = findings
        .iter()
        .filter(|f| !f.accepted)
        .map(|f| f.savings)
        .sum();
    debug_assert_eq!(accepted_savings + actionable_savings, total_certified_savings);

    let passes_policy = actionable_savings <= policy.allowance;

    AnalysisReport {
        root: ir.root.clone(),
        boundary_mode: ir.boundary_mode,
        confidence: ir.confidence,
        node_count: ir.nodes.len(),
        reachable_count: initial_reachable.len(),
        total_arch_cost: initial_arch_cost,
        axes: initial_axes,
        scalar_cost: initial_scalar,
        total_certified_savings,
        accepted_savings,
        actionable_savings,
        allowance: policy.allowance,
        passes_policy,
        findings,
        protected_ports,
        active_flags,
    }
}

/// Inspect a single module/port and return its exact architectural metrics and verdict.
pub fn explain_boundary(ir: &ComplexityIr, node_id: &str) -> Option<BoundaryExplanation> {
    let node = ir.nodes.iter().find(|n| n.id == node_id)?;
    let eff_vol = propagated_volatility(ir);
    let active: HashSet<&str> = ir.nodes.iter().map(|n| n.id.as_str()).collect();

    let consumers_n = ir
        .nodes
        .iter()
        .filter(|u| u.id != node_id && u.deps.iter().any(|d| d == node_id))
        .count();
    let adapters_m = node
        .deps
        .iter()
        .filter(|d| active.contains(d.as_str()) && d.as_str() != node_id)
        .count();

    let current_arch_cost = arch_cost(ir);
    let prop_vol = eff_vol.get(node_id).copied().unwrap_or(node.volatility);

    if !node.protected_aspects.is_empty() {
        return Some(BoundaryExplanation {
            node_id: node.id.clone(),
            role: node.role,
            consumers_n,
            adapters_m,
            port_ceremony: node.impl_cost,
            port_surface: node.surface,
            port_volatility: node.volatility,
            propagated_volatility: prop_vol,
            leaky: node.leaky,
            protected_aspects: node.protected_aspects.clone(),
            current_arch_cost,
            inlined_arch_cost: None,
            verdict: BoundaryVerdict::ProtectedNonFunctional,
            explanation: format!(
                "Protected by non-functional boundary aspects ({:?}); functional-only inlining is disallowed.",
                node.protected_aspects
            ),
        });
    }

    if node.role == NodeRole::Schema {
        return Some(BoundaryExplanation {
            node_id: node.id.clone(),
            role: node.role,
            consumers_n,
            adapters_m,
            port_ceremony: node.impl_cost,
            port_surface: node.surface,
            port_volatility: node.volatility,
            propagated_volatility: prop_vol,
            leaky: node.leaky,
            protected_aspects: Vec::new(),
            current_arch_cost,
            inlined_arch_cost: None,
            verdict: BoundaryVerdict::DomainSchemaModule,
            explanation: format!(
                "Domain schema/type definition module (not a deletable forwarding port). N={consumers_n}, surface={}, vol={} (eff={prop_vol}), leaky={}.",
                node.surface, node.volatility, node.leaky
            ),
        });
    }

    if node.role != NodeRole::Port {
        return Some(BoundaryExplanation {
            node_id: node.id.clone(),
            role: node.role,
            consumers_n,
            adapters_m,
            port_ceremony: node.impl_cost,
            port_surface: node.surface,
            port_volatility: node.volatility,
            propagated_volatility: prop_vol,
            leaky: node.leaky,
            protected_aspects: Vec::new(),
            current_arch_cost,
            inlined_arch_cost: None,
            verdict: BoundaryVerdict::ConcreteModule,
            explanation: "Concrete module (not a pure forwarding port/interface).".to_string(),
        });
    }

    if !is_inlineable_port(ir, node_id) {
        return Some(BoundaryExplanation {
            node_id: node.id.clone(),
            role: node.role,
            consumers_n,
            adapters_m,
            port_ceremony: node.impl_cost,
            port_surface: node.surface,
            port_volatility: node.volatility,
            propagated_volatility: prop_vol,
            leaky: node.leaky,
            protected_aspects: Vec::new(),
            current_arch_cost,
            inlined_arch_cost: None,
            verdict: BoundaryVerdict::ProtectedHexagonalPort,
            explanation: "Port is an entry-point root or recursive boundary; protected from inlining."
                .to_string(),
        });
    }

    let inlined_cost = arch_cost(&inline_port(ir, node_id));
    if inlined_cost < current_arch_cost {
        let savings = current_arch_cost - inlined_cost;
        Some(BoundaryExplanation {
            node_id: node.id.clone(),
            role: node.role,
            consumers_n,
            adapters_m,
            port_ceremony: node.impl_cost,
            port_surface: node.surface,
            port_volatility: node.volatility,
            propagated_volatility: prop_vol,
            leaky: node.leaky,
            protected_aspects: Vec::new(),
            current_arch_cost,
            inlined_arch_cost: Some(inlined_cost),
            verdict: BoundaryVerdict::ShallowWrapperBloat,
            explanation: format!(
                "Inlining reduces arch_cost from {current_arch_cost} to {inlined_cost} (saves {savings}). N={consumers_n}, M={adapters_m}, ceremony={}, surface={}, leaky={}.",
                node.impl_cost, node.surface, node.leaky
            ),
        })
    } else {
        let delta = inlined_cost - current_arch_cost;
        Some(BoundaryExplanation {
            node_id: node.id.clone(),
            role: node.role,
            consumers_n,
            adapters_m,
            port_ceremony: node.impl_cost,
            port_surface: node.surface,
            port_volatility: node.volatility,
            propagated_volatility: prop_vol,
            leaky: node.leaky,
            protected_aspects: Vec::new(),
            current_arch_cost,
            inlined_arch_cost: Some(inlined_cost),
            verdict: BoundaryVerdict::ProtectedHexagonalPort,
            explanation: format!(
                "Justified architectural boundary: inlining would increase arch_cost by {delta} ({current_arch_cost} -> {inlined_cost}). N={consumers_n}, M={adapters_m}, surface={}, eff_vol={prop_vol}.",
                node.surface
            ),
        })
    }
}

/// Diff accounting between a base IR and head IR (`Delta.lean` + `MultiAxis.lean`).
pub fn diff_irs(
    base_ir: &ComplexityIr,
    head_ir: &ComplexityIr,
    base_spec: &ResolvedSpec,
    head_spec: &ResolvedSpec,
    base_map: &ComplexityMap,
    head_map: &ComplexityMap,
    policy: &ComplexityPolicy,
) -> DiffReport {
    let base_report = analyze(base_ir, base_spec, base_map, policy);
    let head_report = analyze(head_ir, head_spec, head_map, policy);

    let pareto_verdict = if head_report.axes == base_report.axes {
        ParetoDiffVerdict::NoChange
    } else if head_report.axes.pareto_dominates(&base_report.axes) {
        ParetoDiffVerdict::ParetoImprovement
    } else if base_report.axes.pareto_dominates(&head_report.axes) {
        ParetoDiffVerdict::ParetoRegression
    } else {
        ParetoDiffVerdict::ComplexityShiftingTradeoff
    };

    let base_ids: HashSet<&str> = base_report
        .findings
        .iter()
        .map(|f| f.id.as_str())
        .collect();
    let head_ids: HashSet<&str> = head_report
        .findings
        .iter()
        .map(|f| f.id.as_str())
        .collect();

    let new_unwaived_finding_ids: Vec<String> = head_report
        .findings
        .iter()
        .filter(|f| !f.accepted && !base_ids.contains(f.id.as_str()))
        .map(|f| f.id.clone())
        .collect();

    let resolved_finding_ids: Vec<String> = base_report
        .findings
        .iter()
        .filter(|f| !head_ids.contains(f.id.as_str()))
        .map(|f| f.id.clone())
        .collect();

    DiffReport {
        base_arch_cost: base_report.total_arch_cost,
        head_arch_cost: head_report.total_arch_cost,
        arch_cost_delta: head_report.total_arch_cost as i64 - base_report.total_arch_cost as i64,
        base_axes: base_report.axes,
        head_axes: head_report.axes,
        pareto_verdict,
        base_scalar_cost: base_report.scalar_cost,
        head_scalar_cost: head_report.scalar_cost,
        scalar_delta: head_report.scalar_cost as i64 - base_report.scalar_cost as i64,
        new_unwaived_finding_ids,
        resolved_finding_ids,
        head_passes_policy: head_report.passes_policy,
    }
}

/// Reverse-graph attribution query: given a module (`src/util.ts`) or symbol
/// (`src/catalog.ts::normalize`), trace every direct caller upward to report all active
/// requirements it serves (grouped by requirement) plus any unattributed callers.
pub fn trace_target(
    ir: &ComplexityIr,
    spec: &ResolvedSpec,
    map: &ComplexityMap,
    target: &str,
) -> TraceReport {
    let (file_id, sym_opt) = target
        .split_once("::")
        .map_or((target, None), |(f, s)| (f, Some(s)));
    let Some(node) = ir.nodes.iter().find(|n| n.id == file_id) else {
        return TraceReport {
            target: target.to_string(),
            exists: false,
            reachable_from_roots: false,
            requirements: Vec::new(),
            unattributed_callers: Vec::new(),
        };
    };
    if let Some(sym_name) = sym_opt {
        if !node.symbols.iter().any(|s| s.name == sym_name) {
            return TraceReport {
                target: target.to_string(),
                exists: false,
                reachable_from_roots: false,
                requirements: Vec::new(),
                unattributed_callers: Vec::new(),
            };
        }
    }

    let reachable_mods = reachable_nodes(ir);
    let mapped_targets: HashSet<&str> = map.mappings.iter().map(|m| m.target.as_str()).collect();
    let reachable_from_roots = match sym_opt {
        None => reachable_mods.contains(file_id),
        Some(sym_name) => {
            reachable_mods.contains(file_id)
                && live_symbols_in_node(node, &mapped_targets).contains(sym_name)
        }
    };

    let anchors = collect_active_anchors(spec, map);
    let rev_deps = build_reverse_module_deps(ir);
    let mut req_paths: BTreeMap<String, Vec<Vec<String>>> = BTreeMap::new();
    let mut unattributed_callers: BTreeSet<String> = BTreeSet::new();

    match sym_opt {
        None => {
            trace_module_grouped(
                file_id,
                &rev_deps,
                &anchors,
                &mut req_paths,
                &mut unattributed_callers,
            );
        }
        Some(sym_name) => {
            trace_symbol_grouped(
                ir,
                file_id,
                sym_name,
                &rev_deps,
                &anchors,
                &mut req_paths,
                &mut unattributed_callers,
            );
        }
    }

    let requirements = req_paths
        .into_iter()
        .map(|(req_id, mut via_paths)| {
            via_paths.sort_by(|a, b| (a.len(), a).cmp(&(b.len(), b)));
            via_paths.dedup();
            let summary = spec
                .requirements
                .get(&req_id)
                .map(|r| r.summary.clone())
                .unwrap_or_default();
            RequirementAttribution {
                requirement_id: req_id,
                summary,
                via_paths,
            }
        })
        .collect();

    TraceReport {
        target: target.to_string(),
        exists: true,
        reachable_from_roots,
        requirements,
        unattributed_callers: unattributed_callers.into_iter().collect(),
    }
}

struct ActiveAnchor<'a> {
    target: &'a str,
    is_symbol: bool,
    reqs: Vec<&'a str>,
}

fn collect_active_anchors<'a>(
    spec: &'a ResolvedSpec,
    map: &'a ComplexityMap,
) -> HashMap<&'a str, Vec<ActiveAnchor<'a>>> {
    let delegated_ids = map.delegated_ids();
    let mut by_file: HashMap<&'a str, Vec<ActiveAnchor<'a>>> = HashMap::new();
    for m in &map.mappings {
        if m.target.contains('*') {
            continue;
        }
        let active_reqs: Vec<&str> = m
            .satisfies
            .iter()
            .map(String::as_str)
            .filter(|r| is_locally_active(spec, &delegated_ids, r))
            .collect();
        if active_reqs.is_empty() {
            continue;
        }
        let (file_id, is_symbol) = m
            .target
            .split_once("::")
            .map_or((m.target.as_str(), false), |(f, _)| (f, true));
        by_file.entry(file_id).or_default().push(ActiveAnchor {
            target: m.target.as_str(),
            is_symbol,
            reqs: active_reqs,
        });
    }
    by_file
}

fn build_reverse_module_deps(ir: &ComplexityIr) -> HashMap<&str, Vec<&str>> {
    let mut rev: HashMap<&str, Vec<&str>> = HashMap::new();
    for n in &ir.nodes {
        for dep in &n.deps {
            rev.entry(dep.as_str()).or_default().push(n.id.as_str());
        }
    }
    for callers in rev.values_mut() {
        callers.sort_unstable();
        callers.dedup();
    }
    rev
}

fn record_shorter_chain(
    best: &mut BTreeMap<String, Vec<String>>,
    req_id: &str,
    chain: Vec<String>,
) {
    match best.get(req_id) {
        Some(existing) if existing.len() <= chain.len() => {}
        _ => {
            best.insert(req_id.to_string(), chain);
        }
    }
}

fn reconstruct_chain<'a>(
    start: &'a str,
    end: &'a str,
    parent: &HashMap<&'a str, &'a str>,
) -> Vec<String> {
    let mut chain = vec![end.to_string()];
    let mut cur = end;
    while cur != start {
        let Some(&prev) = parent.get(cur) else {
            break;
        };
        chain.push(prev.to_string());
        cur = prev;
    }
    chain.reverse();
    chain
}

#[derive(Clone, PartialEq, Eq, Hash)]
enum SymTraceNode {
    /// Concrete symbol (`file`, `sym_name`).
    Sym(String, String),
    /// Barrel re-export or top-level module reference (`file`, `exported_ident`).
    Barrel(String, String),
}

impl SymTraceNode {
    fn label(&self) -> String {
        match self {
            Self::Sym(f, s) => format!("{f}::{s}"),
            Self::Barrel(f, _) => f.clone(),
        }
    }

    fn file_id(&self) -> &str {
        match self {
            Self::Sym(f, _) | Self::Barrel(f, _) => f.as_str(),
        }
    }
}

fn short_ident(sym_name: &str) -> &str {
    sym_name
        .rsplit_once("::")
        .or_else(|| sym_name.rsplit_once('.'))
        .map_or(sym_name, |(_, tail)| tail)
}

fn reconstruct_sym_chain(
    start: &SymTraceNode,
    end: &SymTraceNode,
    parent: &HashMap<SymTraceNode, SymTraceNode>,
) -> Vec<String> {
    let mut chain = vec![end.label()];
    let mut cur = end;
    while cur != start {
        let Some(prev) = parent.get(cur) else {
            break;
        };
        chain.push(prev.label());
        cur = prev;
    }
    chain.reverse();
    chain
}

fn record_sym_trace_anchors(
    start: &SymTraceNode,
    cur: &SymTraceNode,
    parent: &HashMap<SymTraceNode, SymTraceNode>,
    anchors: &HashMap<&str, Vec<ActiveAnchor<'_>>>,
    best: &mut BTreeMap<String, Vec<String>>,
) {
    let Some(file_anchors) = anchors.get(cur.file_id()) else {
        return;
    };
    let cur_label = cur.label();
    for a in file_anchors {
        let matches = match cur {
            SymTraceNode::Sym(_, _) => (!a.is_symbol) || a.target == cur_label,
            SymTraceNode::Barrel(_, _) => !a.is_symbol,
        };
        if !matches {
            continue;
        }
        let chain = reconstruct_sym_chain(start, cur, parent);
        for &req in &a.reqs {
            record_shorter_chain(best, req, chain.clone());
        }
    }
}

fn enqueue_cross_file_symbol_callers(
    cur: &SymTraceNode,
    file_id: &str,
    ident: &str,
    node_map: &HashMap<&str, &IrNode>,
    rev_deps: &HashMap<&str, Vec<&str>>,
    visited: &mut HashSet<SymTraceNode>,
    parent: &mut HashMap<SymTraceNode, SymTraceNode>,
    queue: &mut VecDeque<SymTraceNode>,
) {
    let Some(caller_files) = rev_deps.get(file_id) else {
        return;
    };
    for &caller_file in caller_files {
        let Some(&caller_node) = node_map.get(caller_file) else {
            continue;
        };
        let mut matched_sym = false;
        for cs in &caller_node.symbols {
            if cs.external_refs.iter().any(|r| r == ident) {
                matched_sym = true;
                let next = SymTraceNode::Sym(caller_file.to_string(), cs.name.clone());
                if visited.insert(next.clone()) {
                    parent.insert(next.clone(), cur.clone());
                    queue.push_back(next);
                }
            }
        }
        let is_barrel = caller_node.star_reexports.iter().any(|r| r == file_id)
            || (!matched_sym && caller_node.top_level_external_refs.iter().any(|r| r == ident));
        if is_barrel || (!matched_sym && caller_node.symbols.is_empty()) {
            let next = SymTraceNode::Barrel(caller_file.to_string(), ident.to_string());
            if visited.insert(next.clone()) {
                parent.insert(next.clone(), cur.clone());
                queue.push_back(next);
            }
        }
    }
}

fn enqueue_intra_file_callers(
    cur: &SymTraceNode,
    node: &IrNode,
    sym_name: &str,
    visited: &mut HashSet<SymTraceNode>,
    parent: &mut HashMap<SymTraceNode, SymTraceNode>,
    queue: &mut VecDeque<SymTraceNode>,
) {
    for caller in &node.symbols {
        if caller.local_refs.iter().any(|r| r == sym_name) {
            let next = SymTraceNode::Sym(node.id.clone(), caller.name.clone());
            if visited.insert(next.clone()) {
                parent.insert(next.clone(), cur.clone());
                queue.push_back(next);
            }
        }
    }
}

fn collect_direct_sym_callers(
    start: &SymTraceNode,
    node: &IrNode,
    sym_name: &str,
    node_map: &HashMap<&str, &IrNode>,
    rev_deps: &HashMap<&str, Vec<&str>>,
) -> Vec<SymTraceNode> {
    let mut visited: HashSet<SymTraceNode> = HashSet::from([start.clone()]);
    let mut parent: HashMap<SymTraceNode, SymTraceNode> = HashMap::new();
    let mut queue: VecDeque<SymTraceNode> = VecDeque::new();

    enqueue_intra_file_callers(start, node, sym_name, &mut visited, &mut parent, &mut queue);
    let escapes = node
        .symbols
        .iter()
        .find(|s| s.name == sym_name)
        .is_some_and(|s| s.exported)
        || node.top_level_refs.iter().any(|r| r == sym_name);
    if escapes {
        enqueue_cross_file_symbol_callers(
            start,
            &node.id,
            short_ident(sym_name),
            node_map,
            rev_deps,
            &mut visited,
            &mut parent,
            &mut queue,
        );
    }
    queue.into_iter().collect()
}

fn bfs_symbol_reqs_from(
    seed: &SymTraceNode,
    exclude: &SymTraceNode,
    node_map: &HashMap<&str, &IrNode>,
    rev_deps: &HashMap<&str, Vec<&str>>,
    anchors: &HashMap<&str, Vec<ActiveAnchor<'_>>>,
) -> BTreeMap<String, Vec<String>> {
    let mut best: BTreeMap<String, Vec<String>> = BTreeMap::new();
    let mut visited: HashSet<SymTraceNode> = HashSet::from([exclude.clone(), seed.clone()]);
    let mut parent: HashMap<SymTraceNode, SymTraceNode> = HashMap::new();
    let mut queue: VecDeque<SymTraceNode> = VecDeque::from([seed.clone()]);

    while let Some(cur) = queue.pop_front() {
        record_sym_trace_anchors(seed, &cur, &parent, anchors, &mut best);
        match &cur {
            SymTraceNode::Sym(file_id, sym_name) => {
                let Some(&node) = node_map.get(file_id.as_str()) else {
                    continue;
                };
                enqueue_intra_file_callers(&cur, node, sym_name, &mut visited, &mut parent, &mut queue);
                let escapes = node
                    .symbols
                    .iter()
                    .find(|s| s.name == *sym_name)
                    .is_some_and(|s| s.exported)
                    || node.top_level_refs.iter().any(|r| r == sym_name);
                if escapes {
                    enqueue_cross_file_symbol_callers(
                        &cur,
                        file_id,
                        short_ident(sym_name),
                        node_map,
                        rev_deps,
                        &mut visited,
                        &mut parent,
                        &mut queue,
                    );
                }
            }
            SymTraceNode::Barrel(file_id, ident) => {
                enqueue_cross_file_symbol_callers(
                    &cur,
                    file_id,
                    ident,
                    node_map,
                    rev_deps,
                    &mut visited,
                    &mut parent,
                    &mut queue,
                );
            }
        }
    }
    best
}

fn trace_symbol_grouped(
    ir: &ComplexityIr,
    start_file: &str,
    start_sym: &str,
    rev_deps: &HashMap<&str, Vec<&str>>,
    anchors: &HashMap<&str, Vec<ActiveAnchor<'_>>>,
    req_paths: &mut BTreeMap<String, Vec<Vec<String>>>,
    unattributed: &mut BTreeSet<String>,
) {
    let node_map: HashMap<&str, &IrNode> = ir.nodes.iter().map(|n| (n.id.as_str(), n)).collect();
    let Some(&node) = node_map.get(start_file) else {
        return;
    };
    let start = SymTraceNode::Sym(start_file.to_string(), start_sym.to_string());

    // Direct anchors on `start_file::start_sym` (or whole-file anchor on `start_file`).
    if let Some(file_anchors) = anchors.get(start_file) {
        let start_label = start.label();
        for a in file_anchors {
            if (!a.is_symbol) || a.target == start_label {
                for &req in &a.reqs {
                    req_paths.entry(req.to_string()).or_default().push(Vec::new());
                }
            }
        }
    }

    // Trace every direct caller individually so each caller is grouped under the requirement(s) it serves.
    let direct = collect_direct_sym_callers(&start, node, start_sym, &node_map, rev_deps);
    for caller in direct {
        let reached = bfs_symbol_reqs_from(&caller, &start, &node_map, rev_deps, anchors);
        if reached.is_empty() {
            unattributed.insert(caller.label());
        } else {
            for (req, path) in reached {
                req_paths.entry(req).or_default().push(path);
            }
        }
    }
}

fn record_module_trace_anchors(
    start_file: &str,
    cur: &str,
    file_anchors: &[ActiveAnchor<'_>],
    parent: &HashMap<&str, &str>,
    best: &mut BTreeMap<String, Vec<String>>,
) {
    let base_chain = reconstruct_chain(start_file, cur, parent);
    for a in file_anchors {
        let mut chain = base_chain.clone();
        if a.is_symbol && chain.last().map(String::as_str) != Some(a.target) {
            chain.push(a.target.to_string());
        }
        for &req in &a.reqs {
            record_shorter_chain(best, req, chain.clone());
        }
    }
}

fn bfs_module_reqs_from(
    seed: &str,
    exclude: &str,
    rev_deps: &HashMap<&str, Vec<&str>>,
    anchors: &HashMap<&str, Vec<ActiveAnchor<'_>>>,
) -> BTreeMap<String, Vec<String>> {
    let mut best: BTreeMap<String, Vec<String>> = BTreeMap::new();
    let mut visited: HashSet<&str> = HashSet::from([exclude, seed]);
    let mut parent: HashMap<&str, &str> = HashMap::new();
    let mut queue: VecDeque<&str> = VecDeque::from([seed]);

    while let Some(cur) = queue.pop_front() {
        if let Some(file_anchors) = anchors.get(cur) {
            record_module_trace_anchors(seed, cur, file_anchors, &parent, &mut best);
        }
        if let Some(callers) = rev_deps.get(cur) {
            for &c in callers {
                if visited.insert(c) {
                    parent.insert(c, cur);
                    queue.push_back(c);
                }
            }
        }
    }
    best
}

fn trace_module_grouped(
    start_file: &str,
    rev_deps: &HashMap<&str, Vec<&str>>,
    anchors: &HashMap<&str, Vec<ActiveAnchor<'_>>>,
    req_paths: &mut BTreeMap<String, Vec<Vec<String>>>,
    unattributed: &mut BTreeSet<String>,
) {
    if let Some(file_anchors) = anchors.get(start_file) {
        for a in file_anchors {
            for &req in &a.reqs {
                req_paths.entry(req.to_string()).or_default().push(Vec::new());
            }
        }
    }
    let Some(callers) = rev_deps.get(start_file) else {
        return;
    };
    for &caller in callers {
        let reached = bfs_module_reqs_from(caller, start_file, rev_deps, anchors);
        if reached.is_empty() {
            unattributed.insert(caller.to_string());
        } else {
            for (req, path) in reached {
                req_paths.entry(req).or_default().push(path);
            }
        }
    }
}

/// Symbol query across the cached graph (`--target <pat>` with optional `--req <pat>` intersection):
/// - Exact-first: if exact matches exist (and `include_fuzzy == false`), returns only exact matches.
/// - Fuzzy fallback: ranks prefix, substring, subsequence, and typo matches by Levenshtein edit distance.
/// - When `req_filter` is provided, drops symbols that do not serve any matching requirement.
pub fn query_symbols(
    ir: &ComplexityIr,
    spec: &ResolvedSpec,
    map: &ComplexityMap,
    query: &str,
    req_filter: Option<&str>,
    limit: usize,
    include_fuzzy: bool,
) -> QueryReport {
    let q_trimmed = query.trim();
    if q_trimmed.is_empty() {
        return QueryReport {
            query: query.to_string(),
            total_matches: 0,
            matches: Vec::new(),
        };
    }

    let matched_reqs: Option<HashSet<String>> = req_filter.map(|rf| {
        matching_requirement_ids(spec, rf, include_fuzzy)
            .into_iter()
            .collect()
    });

    let q_lower = q_trimmed.to_ascii_lowercase();
    let mut ranked: Vec<(u8, usize, usize, &IrNode, &crate::ir::IrSymbol)> = Vec::new();
    for node in &ir.nodes {
        for sym in &node.symbols {
            if let Some((tier, dist)) = rank_symbol_match(&q_lower, &sym.id, &sym.name) {
                ranked.push((tier, dist, sym.name.len(), node, sym));
            }
        }
    }
    ranked.sort_by(|a, b| (a.0, a.1, a.2, &a.4.id).cmp(&(b.0, b.1, b.2, &b.4.id)));

    if !include_fuzzy && ranked.iter().any(|r| r.0 == 0) {
        ranked.retain(|r| r.0 == 0);
    }

    let node_map: HashMap<&str, &IrNode> = ir.nodes.iter().map(|n| (n.id.as_str(), n)).collect();
    let mut all_matches: Vec<SymbolQueryMatch> = Vec::new();
    for (_, _, _, node, sym) in ranked {
        let mut trace = trace_target(ir, spec, map, &sym.id);
        if let Some(allowed) = &matched_reqs {
            trace
                .requirements
                .retain(|r| allowed.contains(&r.requirement_id));
            if trace.requirements.is_empty() {
                continue;
            }
        }
        let callees = direct_symbol_callees(node, sym, &node_map);
        all_matches.push(SymbolQueryMatch {
            id: sym.id.clone(),
            name: sym.name.clone(),
            kind: sym.kind,
            exported: sym.exported,
            cyclomatic: sym.cyclomatic,
            cognitive: sym.cognitive,
            reachable_from_roots: trace.reachable_from_roots,
            callees,
            requirements: trace.requirements,
            unattributed_callers: trace.unattributed_callers,
        });
    }

    let total_matches = all_matches.len();
    let matches = all_matches.into_iter().take(limit).collect();

    QueryReport {
        query: query.to_string(),
        total_matches,
        matches,
    }
}

/// Requirement-side query (`--req <pat>`): finds matching requirements (exact-first, then
/// distance-ranked fuzzy fallback) and reports whether delegated or which targets,
/// transitive modules, and symbols serve each requirement.
pub fn query_requirements(
    ir: &ComplexityIr,
    spec: &ResolvedSpec,
    map: &ComplexityMap,
    req_query: &str,
    limit: usize,
    include_fuzzy: bool,
) -> RequirementQueryReport {
    let q_trimmed = req_query.trim();
    if q_trimmed.is_empty() {
        return RequirementQueryReport {
            query: req_query.to_string(),
            total_matches: 0,
            matches: Vec::new(),
        };
    }

    let ids = matching_requirement_ids(spec, q_trimmed, include_fuzzy);
    let total_matches = ids.len();
    let node_map: HashMap<&str, &IrNode> = ir.nodes.iter().map(|n| (n.id.as_str(), n)).collect();
    let delegated_map: HashMap<&str, &str> = map
        .delegated
        .iter()
        .map(|d| (d.requirement.as_str(), d.layer.as_str()))
        .collect();

    let matches = ids
        .into_iter()
        .take(limit)
        .map(|req_id| {
            build_requirement_query_match(
                &req_id,
                spec,
                map,
                &node_map,
                &delegated_map,
            )
        })
        .collect();

    RequirementQueryReport {
        query: req_query.to_string(),
        total_matches,
        matches,
    }
}

fn matching_requirement_ids(
    spec: &ResolvedSpec,
    query: &str,
    include_fuzzy: bool,
) -> Vec<String> {
    let q_lower = query.trim().to_ascii_lowercase();
    let mut ranked: Vec<(u8, usize, usize, &str)> = Vec::new();
    for (req_id, req) in &spec.requirements {
        if let Some((tier, dist)) = rank_requirement_match(&q_lower, req_id, &req.summary) {
            ranked.push((tier, dist, req_id.len(), req_id.as_str()));
        }
    }
    ranked.sort_by(|a, b| (a.0, a.1, a.2, a.3).cmp(&(b.0, b.1, b.2, b.3)));
    if !include_fuzzy && ranked.iter().any(|r| r.0 == 0) {
        ranked.retain(|r| r.0 == 0);
    }
    ranked.into_iter().map(|r| r.3.to_string()).collect()
}

fn rank_requirement_match(q_lower: &str, req_id: &str, summary: &str) -> Option<(u8, usize)> {
    let id_lower = req_id.to_ascii_lowercase();
    let tail_lower = id_lower
        .rsplit_once('.')
        .map_or(id_lower.as_str(), |(_, tail)| tail);
    if id_lower == q_lower || tail_lower == q_lower {
        return Some((0, 0));
    }
    let dist = levenshtein(q_lower, &id_lower).min(levenshtein(q_lower, tail_lower));
    if id_lower.starts_with(q_lower) || tail_lower.starts_with(q_lower) {
        Some((1, dist))
    } else if id_lower.contains(q_lower) || summary.to_ascii_lowercase().contains(q_lower) {
        Some((2, dist))
    } else if is_subsequence(q_lower, &id_lower) {
        Some((3, dist))
    } else {
        let max_typo = (q_lower.chars().count() / 3).clamp(1, 3);
        if q_lower.len() >= 3 && dist <= max_typo {
            Some((3, dist))
        } else {
            None
        }
    }
}

fn build_requirement_query_match(
    req_id: &str,
    spec: &ResolvedSpec,
    map: &ComplexityMap,
    node_map: &HashMap<&str, &IrNode>,
    delegated_map: &HashMap<&str, &str>,
) -> RequirementQueryMatch {
    let summary = spec
        .requirements
        .get(req_id)
        .map(|r| r.summary.clone())
        .unwrap_or_default();
    if let Some(&layer) = delegated_map.get(req_id) {
        return RequirementQueryMatch {
            requirement_id: req_id.to_string(),
            summary,
            delegated_layer: Some(layer.to_string()),
            direct_targets: Vec::new(),
            transitive_modules: Vec::new(),
            symbols: Vec::new(),
        };
    }

    let mut direct_targets: Vec<String> = map
        .mappings
        .iter()
        .filter(|m| !m.target.contains('*') && m.satisfies.iter().any(|r| r == req_id))
        .map(|m| m.target.clone())
        .collect();
    direct_targets.sort();
    direct_targets.dedup();

    let (transitive_modules, symbols) =
        collect_requirement_footprint(&direct_targets, node_map);

    RequirementQueryMatch {
        requirement_id: req_id.to_string(),
        summary,
        delegated_layer: None,
        direct_targets,
        transitive_modules,
        symbols,
    }
}

#[derive(Clone, PartialEq, Eq, Hash)]
enum DownNode {
    /// Concrete symbol (`file`, `sym_name`) reached downward.
    Sym(String, String),
    /// Named symbol lookup passing through a barrel module (`file`, `ident`).
    BarrelLookup(String, String),
}

fn enqueue_downward_ident(
    dep_file: &str,
    ident: &str,
    node_map: &HashMap<&str, &IrNode>,
    visited: &mut HashSet<DownNode>,
    queue: &mut VecDeque<DownNode>,
    reached_mods: &mut HashSet<String>,
) {
    let Some(&dep_node) = node_map.get(dep_file) else {
        return;
    };
    let mut matched = false;
    for ds in &dep_node.symbols {
        let visible = ds.exported || dep_node.top_level_refs.iter().any(|r| r == &ds.name);
        if visible && short_ident(&ds.name) == ident {
            matched = true;
            reached_mods.insert(dep_file.to_string());
            let next = DownNode::Sym(dep_file.to_string(), ds.name.clone());
            if visited.insert(next.clone()) {
                queue.push_back(next);
            }
        }
    }
    if matched {
        return;
    }
    // Forward ONLY the specific requested identifier through barrel re-exports (do not pull siblings).
    if !dep_node.star_reexports.is_empty()
        || dep_node.top_level_external_refs.iter().any(|r| r == ident)
    {
        reached_mods.insert(dep_file.to_string());
        let next = DownNode::BarrelLookup(dep_file.to_string(), ident.to_string());
        if visited.insert(next.clone()) {
            queue.push_back(next);
        }
    }
}

fn step_downward_symbol(
    file_id: &str,
    sym_name: &str,
    node_map: &HashMap<&str, &IrNode>,
    visited: &mut HashSet<DownNode>,
    queue: &mut VecDeque<DownNode>,
    reached_mods: &mut HashSet<String>,
    reached_syms: &mut HashMap<String, HashSet<String>>,
) {
    let Some(&node) = node_map.get(file_id) else {
        return;
    };
    reached_mods.insert(file_id.to_string());
    reached_syms
        .entry(file_id.to_string())
        .or_default()
        .insert(sym_name.to_string());
    let Some(sym) = node.symbols.iter().find(|s| s.name == sym_name) else {
        return;
    };
    for local in &sym.local_refs {
        let next = DownNode::Sym(file_id.to_string(), local.clone());
        if visited.insert(next.clone()) {
            queue.push_back(next);
        }
    }
    for dep in &node.deps {
        let Some(&dep_node) = node_map.get(dep.as_str()) else {
            continue;
        };
        if dep_node.symbols.is_empty() && dep_node.star_reexports.is_empty() {
            reached_mods.insert(dep.clone());
            continue;
        }
        for ext in &sym.external_refs {
            enqueue_downward_ident(dep, ext, node_map, visited, queue, reached_mods);
        }
    }
}

fn step_downward_barrel(
    file_id: &str,
    ident: &str,
    node_map: &HashMap<&str, &IrNode>,
    visited: &mut HashSet<DownNode>,
    queue: &mut VecDeque<DownNode>,
    reached_mods: &mut HashSet<String>,
) {
    let Some(&node) = node_map.get(file_id) else {
        return;
    };
    let forward_deps: Vec<&str> = if !node.star_reexports.is_empty() {
        node.star_reexports.iter().map(String::as_str).collect()
    } else {
        node.deps.iter().map(String::as_str).collect()
    };
    for dep in forward_deps {
        enqueue_downward_ident(dep, ident, node_map, visited, queue, reached_mods);
    }
}

fn seed_whole_file_target(
    file_id: &str,
    node: &IrNode,
    node_map: &HashMap<&str, &IrNode>,
    visited: &mut HashSet<DownNode>,
    queue: &mut VecDeque<DownNode>,
    reached_mods: &mut HashSet<String>,
) {
    reached_mods.insert(file_id.to_string());
    for s in &node.symbols {
        let seed = DownNode::Sym(file_id.to_string(), s.name.clone());
        if visited.insert(seed.clone()) {
            queue.push_back(seed);
        }
    }
    for dep in &node.deps {
        let Some(&dep_node) = node_map.get(dep.as_str()) else {
            continue;
        };
        if dep_node.symbols.is_empty() && dep_node.star_reexports.is_empty() {
            reached_mods.insert(dep.clone());
            continue;
        }
        for ext in &node.top_level_external_refs {
            enqueue_downward_ident(dep, ext, node_map, visited, queue, reached_mods);
        }
    }
}

fn seed_requirement_targets(
    direct_targets: &[String],
    node_map: &HashMap<&str, &IrNode>,
    visited: &mut HashSet<DownNode>,
    queue: &mut VecDeque<DownNode>,
    reached_mods: &mut HashSet<String>,
) {
    for t in direct_targets {
        if let Some((f, s)) = t.split_once("::") {
            if node_map.contains_key(f) {
                reached_mods.insert(f.to_string());
                let seed = DownNode::Sym(f.to_string(), s.to_string());
                if visited.insert(seed.clone()) {
                    queue.push_back(seed);
                }
            }
        } else if let Some(&node) = node_map.get(t.as_str()) {
            seed_whole_file_target(t, node, node_map, visited, queue, reached_mods);
        }
    }
}

fn collect_requirement_footprint(
    direct_targets: &[String],
    node_map: &HashMap<&str, &IrNode>,
) -> (Vec<String>, Vec<RequirementSymbolSummary>) {
    let mut visited: HashSet<DownNode> = HashSet::new();
    let mut queue: VecDeque<DownNode> = VecDeque::new();
    let mut reached_mods: HashSet<String> = HashSet::new();
    let mut reached_syms: HashMap<String, HashSet<String>> = HashMap::new();

    seed_requirement_targets(
        direct_targets,
        node_map,
        &mut visited,
        &mut queue,
        &mut reached_mods,
    );

    while let Some(cur) = queue.pop_front() {
        match cur {
            DownNode::Sym(f, s) => step_downward_symbol(
                &f,
                &s,
                node_map,
                &mut visited,
                &mut queue,
                &mut reached_mods,
                &mut reached_syms,
            ),
            DownNode::BarrelLookup(f, ident) => {
                step_downward_barrel(&f, &ident, node_map, &mut visited, &mut queue, &mut reached_mods)
            }
        }
    }

    let mut modules: Vec<(String, u64)> = reached_mods
        .into_iter()
        .filter_map(|m| node_map.get(m.as_str()).map(|n| (m, n.impl_cost)))
        .collect();
    modules.sort_by(|a, b| b.1.cmp(&a.1).then_with(|| a.0.cmp(&b.0)));

    let mut symbols: Vec<RequirementSymbolSummary> = Vec::new();
    for (mod_id, sym_names) in &reached_syms {
        let Some(&node) = node_map.get(mod_id.as_str()) else {
            continue;
        };
        for s in &node.symbols {
            if sym_names.contains(&s.name) {
                symbols.push(RequirementSymbolSummary {
                    id: s.id.clone(),
                    kind: s.kind,
                    cyclomatic: s.cyclomatic,
                    cognitive: s.cognitive,
                });
            }
        }
    }
    symbols.sort_by(|a, b| {
        b.cognitive
            .cmp(&a.cognitive)
            .then_with(|| b.cyclomatic.cmp(&a.cyclomatic))
            .then_with(|| a.id.cmp(&b.id))
    });

    (modules.into_iter().map(|(m, _)| m).collect(), symbols)
}

fn rank_symbol_match(q_lower: &str, sym_id: &str, sym_name: &str) -> Option<(u8, usize)> {
    let id_lower = sym_id.to_ascii_lowercase();
    let name_lower = sym_name.to_ascii_lowercase();
    let short_lower = short_ident(sym_name).to_ascii_lowercase();

    if id_lower == q_lower || name_lower == q_lower || short_lower == q_lower {
        return Some((0, 0));
    }

    let dist = levenshtein(q_lower, &name_lower).min(levenshtein(q_lower, &short_lower));
    if name_lower.starts_with(q_lower) || short_lower.starts_with(q_lower) {
        Some((1, dist))
    } else if name_lower.contains(q_lower) || id_lower.contains(q_lower) {
        Some((2, dist))
    } else if is_subsequence(q_lower, &name_lower) {
        Some((3, dist))
    } else {
        let max_typo = (q_lower.chars().count() / 3).clamp(1, 3);
        if q_lower.len() >= 3 && dist <= max_typo {
            Some((3, dist))
        } else {
            None
        }
    }
}

fn levenshtein(a: &str, b: &str) -> usize {
    let b_chars: Vec<char> = b.chars().collect();
    let mut prev: Vec<usize> = (0..=b_chars.len()).collect();
    let mut curr: Vec<usize> = vec![0; b_chars.len() + 1];

    for (i, ac) in a.chars().enumerate() {
        curr[0] = i + 1;
        for (j, &bc) in b_chars.iter().enumerate() {
            let cost = usize::from(ac != bc);
            curr[j + 1] = (prev[j + 1] + 1).min(curr[j] + 1).min(prev[j] + cost);
        }
        std::mem::swap(&mut prev, &mut curr);
    }
    prev[b_chars.len()]
}

fn is_subsequence(needle: &str, haystack: &str) -> bool {
    let mut hay = haystack.chars();
    for nc in needle.chars() {
        if !hay.any(|hc| hc == nc) {
            return false;
        }
    }
    true
}

fn direct_symbol_callees(
    node: &IrNode,
    sym: &crate::ir::IrSymbol,
    node_map: &HashMap<&str, &IrNode>,
) -> Vec<String> {
    let mut out: BTreeSet<String> = BTreeSet::new();
    for r in &sym.local_refs {
        out.insert(format!("{}::{r}", node.id));
    }
    let ext_set: HashSet<&str> = sym.external_refs.iter().map(String::as_str).collect();
    for dep in &node.deps {
        let Some(&dep_node) = node_map.get(dep.as_str()) else {
            continue;
        };
        for ds in &dep_node.symbols {
            let visible = ds.exported || dep_node.top_level_refs.iter().any(|r| r == &ds.name);
            if visible && ext_set.contains(short_ident(&ds.name)) {
                out.insert(ds.id.clone());
            }
        }
    }
    out.into_iter().collect()
}

/// Direction B helper: extract structured spec context, a clean implementation-agnostic
/// draft `.complexity/spec.yaml` (zero file paths!), and a companion `.complexity/map.yaml`.
pub fn extract_spec_context(ir: &ComplexityIr) -> SpecContext {
    let mut detected_flags = BTreeSet::new();
    let mut detected_ports = Vec::new();
    let mut high_volatility_modules = Vec::new();
    let mut protected_candidates = Vec::new();

    for n in &ir.nodes {
        for f in &n.flag_refs {
            detected_flags.insert(f.name.clone());
        }
        if n.role == NodeRole::Port {
            detected_ports.push(n.id.clone());
        }
        if n.volatility >= 3 {
            high_volatility_modules.push((n.id.clone(), n.volatility));
        }
        if !n.protected_aspects.is_empty() {
            protected_candidates.push((n.id.clone(), n.protected_aspects.clone()));
        }
    }

    let mut requirements: Vec<Requirement> = Vec::new();
    let mut mappings: Vec<TraceMapping> = Vec::new();

    // Draft pure requirements for detected flags (delete a requirement to retire its flag!)
    for f in &detected_flags {
        let req_id = format!("experiment.{f}");
        requirements.push(Requirement {
            id: req_id,
            summary: format!("Support runtime toggling for feature flag '{f}'"),
            protects: Vec::new(),
            volatility: None,
            flag: Some(f.clone()),
            verify: None,
        });
    }

    // Draft pure requirements for protected non-functional modules, mapped via map.yaml
    for (idx, (path, aspects)) in protected_candidates.iter().enumerate() {
        let req_id = format!("constraint.nonfunctional.{}", idx + 1);
        requirements.push(Requirement {
            id: req_id.clone(),
            summary: format!("Non-functional invariant ({aspects:?})"),
            protects: aspects.clone(),
            volatility: None,
            flag: None,
            verify: None,
        });
        mappings.push(TraceMapping {
            target: path.clone(),
            satisfies: vec![req_id],
        });
    }

    let draft_spec = ComplexitySpec {
        boundary_mode: Some(ir.boundary_mode),
        imports: Vec::new(),
        requirements,
    };
    let draft_map = ComplexityMap {
        entry_points: ir.roots.clone(),
        extra_entry_points: Vec::new(),
        mappings,
        delegated: Vec::new(),
    };
    let draft_spec_yaml = serde_yaml::to_string(&draft_spec).unwrap_or_default();
    let draft_map_yaml = serde_yaml::to_string(&draft_map).unwrap_or_default();

    SpecContext {
        boundary_mode: ir.boundary_mode,
        inferred_entry_points: ir.roots.clone(),
        detected_flags,
        detected_ports,
        high_volatility_modules,
        protected_candidates,
        draft_spec_yaml,
        draft_map_yaml,
    }
}
