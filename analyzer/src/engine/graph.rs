use crate::ir::{ComplexityIr, IrNode, MultiAxisCost, NodeRole};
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
/// For pure re-export barrels (`is_reexport_barrel`), each consumer is rewired only to the
/// subset of target files whose declared/exported identifiers it actually references
/// (falling back to all barrel targets when no specific identifier match is found).
pub fn inline_port(ir: &ComplexityIr, port_id: &str) -> ComplexityIr {
    let active: HashSet<&str> = ir.nodes.iter().map(|n| n.id.as_str()).collect();
    let port_node = ir.nodes.iter().find(|n| n.id == port_id);
    let is_barrel = port_node.is_some_and(|p| p.is_reexport_barrel);
    let port_targets: Vec<String> = port_node
        .map(|p| {
            p.deps
                .iter()
                .filter(|d| active.contains(d.as_str()))
                .cloned()
                .collect()
        })
        .unwrap_or_default();
    let target_decls: HashMap<&str, HashSet<&str>> = if is_barrel {
        build_target_decl_sets(ir, &port_targets)
    } else {
        HashMap::new()
    };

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
            let chosen = if is_barrel {
                select_barrel_targets_for_caller(n, &port_targets, &target_decls)
            } else {
                port_targets.clone()
            };
            for t in chosen {
                if t != updated.id {
                    dep_set.insert(t);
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

fn build_target_decl_sets<'a>(
    ir: &'a ComplexityIr,
    targets: &[String],
) -> HashMap<&'a str, HashSet<&'a str>> {
    let target_set: HashSet<&str> = targets.iter().map(String::as_str).collect();
    let mut map: HashMap<&str, HashSet<&str>> = HashMap::new();
    for n in &ir.nodes {
        if !target_set.contains(n.id.as_str()) {
            continue;
        }
        let mut decls: HashSet<&str> = n.declared_idents.iter().map(String::as_str).collect();
        for s in &n.symbols {
            if s.exported {
                decls.insert(s.name.as_str());
                if let Some((_, tail)) = s.name.rsplit_once('.') {
                    decls.insert(tail);
                }
            }
        }
        map.insert(n.id.as_str(), decls);
    }
    map
}

fn select_barrel_targets_for_caller(
    caller: &IrNode,
    port_targets: &[String],
    target_decls: &HashMap<&str, HashSet<&str>>,
) -> Vec<String> {
    let mut refs: HashSet<&str> = caller
        .top_level_external_refs
        .iter()
        .map(String::as_str)
        .collect();
    for s in &caller.symbols {
        refs.extend(s.external_refs.iter().map(String::as_str));
    }
    let matched: Vec<String> = port_targets
        .iter()
        .filter(|t| {
            target_decls
                .get(t.as_str())
                .is_some_and(|decls| decls.iter().any(|d| refs.contains(d)))
        })
        .cloned()
        .collect();
    if matched.is_empty() {
        port_targets.to_vec()
    } else {
        matched
    }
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
pub(crate) fn remove_node(ir: &ComplexityIr, node_id: &str) -> ComplexityIr {
    let mut next = ir.clone();
    next.nodes.retain(|n| n.id != node_id);
    for n in &mut next.nodes {
        n.deps.retain(|d| d != node_id);
    }
    next
}

