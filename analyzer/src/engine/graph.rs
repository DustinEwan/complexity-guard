use crate::ir::{ComplexityIr, IrNode, MultiAxisCost};
use std::collections::{BTreeMap, HashMap, HashSet, VecDeque};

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

/// Production-only cognitive complexity of a module (excludes co-located `is_test` symbols
/// per `TestColocationScenario` in `formal/CodeComplexity/Models/Verification.lean`).
pub(crate) fn prod_node_cognitive(node: &IrNode) -> u64 {
    node.symbols
        .iter()
        .filter(|s| !s.is_test)
        .map(|s| s.cognitive)
        .fold(0u64, |a, b| a.saturating_add(b))
}

/// Canonical module exposure (`cognitive + surface + eff_volatility`) mirroring
/// `Cohesion.lean` + `Architecture.lean` and cross-checked by `formal/Verifier.lean`.
pub(crate) fn module_exposure(node: &IrNode, eff_vol: &HashMap<String, u64>) -> u64 {
    let vol = eff_vol.get(&node.id).copied().unwrap_or(0);
    prod_node_cognitive(node)
        .saturating_add(node.surface)
        .saturating_add(vol)
}

/// Compute multi-axis complexity vector (`MultiAxisSystem`: Code × Ops × Cognitive)
/// over inter-module architectural coupling only (`intra_colocation = 0`).
pub fn multi_axis_cost(ir: &ComplexityIr) -> MultiAxisCost {
    unified_multi_axis_cost(ir, 0)
}

/// Compute unified multi-axis complexity vector (`UnifiedArchGraph` in `Unified.lean`):
/// * `code = ∑ impl_cost`
/// * `ops = ops_cost`
/// * `cognitive = inter_module_coupling + intra_colocation`
pub fn unified_multi_axis_cost(ir: &ComplexityIr, intra_colocation: u64) -> MultiAxisCost {
    let eff_vol = propagated_volatility(ir);
    let node_map: HashMap<&str, &IrNode> =
        ir.nodes.iter().map(|n| (n.id.as_str(), n)).collect();

    let code: u64 = ir
        .nodes
        .iter()
        .map(|n| n.impl_cost)
        .fold(0u64, |a, b| a.saturating_add(b));

    let inter_coupling: u64 = ir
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
        cognitive: inter_coupling.saturating_add(intra_colocation),
    }
}

struct TarjanState<'a> {
    index: usize,
    min_len: usize,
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
    if comp.len() >= t.min_len {
        comp.sort();
        t.sccs.push(comp);
    }
}

pub(crate) fn run_tarjan<'a>(
    adj: &BTreeMap<&'a str, Vec<&'a str>>,
    min_len: usize,
) -> Vec<Vec<String>> {
    let mut state = TarjanState {
        index: 0,
        min_len,
        indices: HashMap::new(),
        lowlink: HashMap::new(),
        on_stack: HashSet::new(),
        stack: Vec::new(),
        sccs: Vec::new(),
    };

    for &v in adj.keys() {
        if !state.indices.contains_key(v) {
            tarjan_strongconnect(v, adj, &mut state);
        }
    }
    state.sccs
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

    let mut sccs = run_tarjan(&adj, 2);
    sccs.sort();
    sccs
}
