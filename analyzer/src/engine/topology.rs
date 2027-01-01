use crate::engine::graph::run_tarjan;
use crate::ir::{ComplexityIr, DirTopology, IrNode};
use std::collections::{BTreeMap, BTreeSet, HashMap};

fn dir_of_node_id(id: &str) -> &str {
    id.rsplit_once('/').map_or(".", |(d, _)| d)
}

struct DirEdges<'a> {
    prod_dirs: BTreeSet<&'a str>,
    all_dirs: BTreeSet<&'a str>,
    prod_out_edges: BTreeMap<&'a str, BTreeSet<&'a str>>,
    all_out_edges: BTreeMap<&'a str, BTreeSet<&'a str>>,
    in_edges: BTreeMap<&'a str, BTreeSet<&'a str>>,
}

fn record_node_dir_edges<'a>(
    nodes: &'a [IrNode],
    node_dir: &HashMap<&'a str, &'a str>,
    mut prod_out: Option<&mut BTreeMap<&'a str, BTreeSet<&'a str>>>,
    all_out: &mut BTreeMap<&'a str, BTreeSet<&'a str>>,
    in_edges: &mut BTreeMap<&'a str, BTreeSet<&'a str>>,
) {
    for n in nodes {
        let du = node_dir[n.id.as_str()];
        for dep in &n.deps {
            let Some(&dv) = node_dir.get(dep.as_str()) else {
                continue;
            };
            if dv == du {
                continue;
            }
            if let Some(ref mut po) = prod_out {
                po.entry(du).or_default().insert(dv);
            }
            all_out.entry(du).or_default().insert(dv);
            in_edges.entry(dv).or_default().insert(du);
        }
    }
}

fn collect_dir_edges(ir: &ComplexityIr) -> DirEdges<'_> {
    let mut node_dir: HashMap<&str, &str> = HashMap::new();
    let mut prod_dirs: BTreeSet<&str> = BTreeSet::new();
    let mut all_dirs: BTreeSet<&str> = BTreeSet::new();

    for n in &ir.nodes {
        let d = dir_of_node_id(&n.id);
        node_dir.insert(n.id.as_str(), d);
        prod_dirs.insert(d);
        all_dirs.insert(d);
    }
    for n in &ir.test_nodes {
        let d = dir_of_node_id(&n.id);
        node_dir.insert(n.id.as_str(), d);
        all_dirs.insert(d);
    }

    let mut prod_out_edges: BTreeMap<&str, BTreeSet<&str>> = BTreeMap::new();
    let mut all_out_edges: BTreeMap<&str, BTreeSet<&str>> = BTreeMap::new();
    let mut in_edges: BTreeMap<&str, BTreeSet<&str>> = BTreeMap::new();

    record_node_dir_edges(
        &ir.nodes,
        &node_dir,
        Some(&mut prod_out_edges),
        &mut all_out_edges,
        &mut in_edges,
    );
    record_node_dir_edges(
        &ir.test_nodes,
        &node_dir,
        None,
        &mut all_out_edges,
        &mut in_edges,
    );

    DirEdges {
        prod_dirs,
        all_dirs,
        prod_out_edges,
        all_out_edges,
        in_edges,
    }
}

fn build_restricted_adj<'a>(
    dirs: &BTreeSet<&'a str>,
    out_edges: &BTreeMap<&'a str, BTreeSet<&'a str>>,
) -> BTreeMap<&'a str, Vec<&'a str>> {
    dirs.iter()
        .map(|&d| {
            let deps: Vec<&str> = out_edges
                .get(d)
                .into_iter()
                .flatten()
                .copied()
                .filter(|target| dirs.contains(target))
                .collect();
            (d, deps)
        })
        .collect()
}

fn compute_condensation_layers<'a>(adj: &BTreeMap<&'a str, Vec<&'a str>>) -> HashMap<String, usize> {
    // Tarjan emits SCCs in reverse topological order (sinks/leaves first, callers last).
    let sccs = run_tarjan(adj, 1);
    let mut scc_of: HashMap<&str, usize> = HashMap::new();
    for (idx, comp) in sccs.iter().enumerate() {
        for member in comp {
            scc_of.insert(member.as_str(), idx);
        }
    }

    let mut scc_layers = vec![0usize; sccs.len()];
    for (idx, comp) in sccs.iter().enumerate() {
        let max_dep = comp
            .iter()
            .flat_map(|u| adj.get(u.as_str()).into_iter().flatten())
            .filter_map(|w| scc_of.get(w).copied())
            .filter(|&dep_idx| dep_idx != idx)
            .map(|dep_idx| scc_layers[dep_idx])
            .max();
        scc_layers[idx] = max_dep.map_or(0, |m| m + 1);
    }

    let mut layers = HashMap::new();
    for (idx, comp) in sccs.into_iter().enumerate() {
        let layer = scc_layers[idx];
        for member in comp {
            layers.insert(member, layer);
        }
    }
    layers
}

/// Compute directory-level bottom-up topological layers (`L0` = leaf foundation) and
/// inbound/outbound dependent directory counts over the full dependency DAG (`nodes` + `test_nodes`).
/// Production layer ranks use production-only edges so co-located external tests importing
/// higher-layer helpers never create artificial cycles, while pure-test directories sit above all
/// production layers so bottom-up burn-down always stabilizes production boundaries first.
pub fn compute_dir_topology(ir: &ComplexityIr) -> Vec<DirTopology> {
    let edges = collect_dir_edges(ir);
    let prod_adj = build_restricted_adj(&edges.prod_dirs, &edges.prod_out_edges);
    let prod_layers = compute_condensation_layers(&prod_adj);

    let test_only_dirs: BTreeSet<&str> = edges
        .all_dirs
        .iter()
        .copied()
        .filter(|d| !edges.prod_dirs.contains(d))
        .collect();
    let test_adj = build_restricted_adj(&test_only_dirs, &edges.all_out_edges);
    let test_layers = compute_condensation_layers(&test_adj);
    let test_base = if edges.prod_dirs.is_empty() {
        0
    } else {
        prod_layers.values().copied().max().unwrap_or(0) + 1
    };

    edges
        .all_dirs
        .iter()
        .map(|&dir| {
            let is_test_only = !edges.prod_dirs.contains(dir);
            let layer = if is_test_only {
                test_base + test_layers.get(dir).copied().unwrap_or(0)
            } else {
                prod_layers.get(dir).copied().unwrap_or(0)
            };
            let outbound_dirs = if is_test_only {
                edges.all_out_edges.get(dir).map_or(0, BTreeSet::len)
            } else {
                edges.prod_out_edges.get(dir).map_or(0, BTreeSet::len)
            };
            DirTopology {
                dir: dir.to_string(),
                is_test_only,
                layer,
                inbound_dirs: edges.in_edges.get(dir).map_or(0, BTreeSet::len),
                outbound_dirs,
            }
        })
        .collect()
}
