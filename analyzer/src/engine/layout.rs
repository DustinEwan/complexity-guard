use crate::engine::graph::propagated_volatility;
use crate::engine::trace::short_ident;
use crate::ir::{
    CertifiedFinding, ComplexityIr, Confidence, FindingKind, IrNode, Language, NodeRole,
};
use std::collections::{BTreeMap, HashMap, HashSet, VecDeque};

/// Detect over-fragmented private modules inside a directory via the two-sided
/// `PartitionGraph` merge criterion (`trivial_lt_partitionCost_iff` + `repartitionReduction`
/// in `formal/CodeComplexity/Models/Cohesion.lean`) paired with exact `ArchGraph` coupling
/// savings (`Architecture.lean`).
///
/// For any non-root, concrete, unprotected module `v` whose **sole** caller across the entire
/// repository is a sibling `u` in the same directory `D`:
/// * Merging `v` into `u` hides `v` privately inside `u` (zero added external surface),
///   eliminating the cross-file edge `u -> v` and any duplicated shared dependencies
///   (`arch_savings`), minus any added volatility exposure on `u`'s callers.
/// * It adds `symbol_colocation(u, v)` unrelated symbol co-location inside `u`.
/// * Fires iff `symbol_colocation(u, v) < arch_savings(u, v)` (zero arbitrary constants!).
pub(crate) fn detect_over_fragmented_modules(
    working: &ComplexityIr,
    accepted_ids: &HashSet<&str>,
    findings: &mut Vec<CertifiedFinding>,
) {
    let eff_vol = propagated_volatility(working);
    let node_map: HashMap<&str, &IrNode> =
        working.nodes.iter().map(|n| (n.id.as_str(), n)).collect();
    let roots: HashSet<&str> = working.roots.iter().map(String::as_str).collect();
    let rev_all = build_reverse_deps(working, &node_map);
    let by_dir = group_by_parent_dir(working);

    for nodes in by_dir.values() {
        let cands: Vec<&IrNode> = nodes
            .iter()
            .copied()
            .filter(|n| {
                // Go files in the same directory share one package compilation unit (no file-level import boundary).
                n.language != Language::Go
                    && n.role == NodeRole::Concrete
                    && !roots.contains(n.id.as_str())
                    && n.protected_aspects.is_empty()
            })
            .collect();
        if cands.len() < 2 {
            continue;
        }
        detect_dir_over_fragmentation(
            working,
            &cands,
            &node_map,
            &rev_all,
            &eff_vol,
            accepted_ids,
            findings,
        );
    }
}

fn detect_dir_over_fragmentation(
    working: &ComplexityIr,
    cands: &[&IrNode],
    node_map: &HashMap<&str, &IrNode>,
    rev_all: &HashMap<&str, Vec<&str>>,
    eff_vol: &HashMap<String, u64>,
    accepted_ids: &HashSet<&str>,
    findings: &mut Vec<CertifiedFinding>,
) {
    let graph = DirSymbolGraph::build(working, cands, node_map);
    let fi_by_id: HashMap<&str, usize> = cands
        .iter()
        .enumerate()
        .map(|(i, n)| (n.id.as_str(), i))
        .collect();

    for (fi, &caller) in cands.iter().enumerate() {
        for dep in &caller.deps {
            let Some(&fj) = fi_by_id.get(dep.as_str()) else {
                continue;
            };
            if fj == fi {
                continue;
            }
            let child = cands[fj];
            if !is_sole_caller(rev_all, child.id.as_str(), caller.id.as_str()) {
                continue;
            }
            let Some((arch_save, shared_cost)) =
                sole_caller_merge_arch_savings(caller, child, node_map, rev_all, eff_vol)
            else {
                continue;
            };
            // Self-contained leaf helpers with zero duplicated dependencies (`shared_cost == 0`)
            // do not multiply shared dependency fan-in and stay protected.
            if shared_cost == 0 {
                continue;
            }
            let coloc = graph.pair_file_colocation(fi, fj);
            if coloc < arch_save {
                let net = arch_save - coloc;
                let fid = format!("over-fragmented:{}", child.id);
                findings.push(CertifiedFinding {
                    accepted: accepted_ids.contains(fid.as_str()),
                    id: fid,
                    kind: FindingKind::OverFragmentedModule,
                    node_id: child.id.clone(),
                    savings: net,
                    confidence: Confidence::HeuristicSyntax,
                    reason: format!(
                        "Private fragment '{}' is imported only by sibling '{}' and duplicates {} shared dependency coupling; merging eliminates {} ArchGraph coupling units while adding only {} unrelated co-location (net savings {}).",
                        child.id, caller.id, shared_cost, arch_save, coloc, net
                    ),
                });
            }
        }
    }
}

fn is_sole_caller(rev_all: &HashMap<&str, Vec<&str>>, child_id: &str, caller_id: &str) -> bool {
    match rev_all.get(child_id) {
        Some(callers) => callers.len() == 1 && callers[0] == caller_id,
        None => false,
    }
}

fn sole_caller_merge_arch_savings(
    caller: &IrNode,
    child: &IrNode,
    node_map: &HashMap<&str, &IrNode>,
    rev_all: &HashMap<&str, Vec<&str>>,
    eff_vol: &HashMap<String, u64>,
) -> Option<(u64, u64)> {
    let child_vol = eff_vol.get(&child.id).copied().unwrap_or(0);
    let edge_cost = child.surface.saturating_add(child_vol);
    let caller_deps: HashSet<&str> = caller.deps.iter().map(String::as_str).collect();
    let shared_cost: u64 = child
        .deps
        .iter()
        .filter(|d| {
            d.as_str() != caller.id
                && d.as_str() != child.id
                && caller_deps.contains(d.as_str())
        })
        .filter_map(|d| node_map.get(d.as_str()))
        .map(|w| {
            w.surface
                .saturating_add(eff_vol.get(&w.id).copied().unwrap_or(0))
        })
        .fold(0u64, |a, b| a.saturating_add(b));
    let caller_fan_in = rev_all.get(caller.id.as_str()).map_or(0, Vec::len) as u64;
    let added_vol_exposure = caller_fan_in.saturating_mul(child.volatility);
    let total = edge_cost
        .saturating_add(shared_cost)
        .saturating_sub(added_vol_exposure);
    Some((total, shared_cost))
}

/// Detect modules placed in a directory with zero sibling connections whose entire active
/// dependency neighborhood (both incoming callers and outgoing dependencies) lives in a
/// single other non-entrypoint directory (`repartitionReduction` 1-node move in `Cohesion.lean`).
pub(crate) fn detect_misplaced_modules(
    working: &ComplexityIr,
    accepted_ids: &HashSet<&str>,
    findings: &mut Vec<CertifiedFinding>,
) {
    let eff_vol = propagated_volatility(working);
    let node_map: HashMap<&str, &IrNode> =
        working.nodes.iter().map(|n| (n.id.as_str(), n)).collect();
    let roots: HashSet<&str> = working.roots.iter().map(String::as_str).collect();
    let rev_all = build_reverse_deps(working, &node_map);
    let by_dir = group_by_parent_dir(working);
    let root_dirs: HashSet<String> = working
        .roots
        .iter()
        .map(|r| parent_dir(r))
        .collect();

    for (cur_dir, nodes) in &by_dir {
        if nodes.len() < 2 {
            continue;
        }
        for &node in nodes {
            if node.role != NodeRole::Concrete
                || roots.contains(node.id.as_str())
                || !node.protected_aspects.is_empty()
            {
                continue;
            }
            if let Some((target_dir, cut_saved)) = find_sole_foreign_dir(
                node,
                cur_dir,
                &node_map,
                &rev_all,
                &root_dirs,
                &eff_vol,
            ) {
                let fid = format!("misplaced:{}", node.id);
                findings.push(CertifiedFinding {
                    accepted: accepted_ids.contains(fid.as_str()),
                    id: fid,
                    kind: FindingKind::MisplacedModule,
                    node_id: node.id.clone(),
                    savings: cut_saved.max(1),
                    confidence: Confidence::HeuristicSyntax,
                    reason: format!(
                        "Module '{}' has zero connections inside '{cur_dir}/' while 100% of its active neighborhood lives in '{target_dir}/'; relocating eliminates {} cross-directory coupling units.",
                        node.id, cut_saved
                    ),
                });
            }
        }
    }
}

fn find_sole_foreign_dir(
    node: &IrNode,
    cur_dir: &str,
    node_map: &HashMap<&str, &IrNode>,
    rev_all: &HashMap<&str, Vec<&str>>,
    root_dirs: &HashSet<String>,
    eff_vol: &HashMap<String, u64>,
) -> Option<(String, u64)> {
    let mut neighbor_dirs: HashSet<String> = HashSet::new();
    let mut cut_saved: u64 = 0;

    for dep in &node.deps {
        if dep == &node.id {
            continue;
        }
        let Some(&target) = node_map.get(dep.as_str()) else {
            continue;
        };
        let d = parent_dir(&target.id);
        if d == cur_dir {
            return None;
        }
        neighbor_dirs.insert(d);
        let vol = eff_vol.get(&target.id).copied().unwrap_or(0);
        cut_saved = cut_saved.saturating_add(target.surface.saturating_add(vol).saturating_add(1));
    }

    if let Some(callers) = rev_all.get(node.id.as_str()) {
        let node_vol = eff_vol.get(&node.id).copied().unwrap_or(0);
        let edge_w = node.surface.saturating_add(node_vol).saturating_add(1);
        for &caller_id in callers {
            if caller_id == node.id {
                continue;
            }
            let d = parent_dir(caller_id);
            if d == cur_dir {
                return None;
            }
            neighbor_dirs.insert(d);
            cut_saved = cut_saved.saturating_add(edge_w);
        }
    }

    if neighbor_dirs.len() != 1 {
        return None;
    }
    let target_dir = neighbor_dirs.into_iter().next()?;
    if root_dirs.contains(&target_dir) {
        return None;
    }
    Some((target_dir, cut_saved))
}

struct DirSymbolGraph {
    file_syms: Vec<Vec<usize>>,
    demand: Vec<u64>,
    exposure: Vec<u64>,
    reaches: Vec<Vec<bool>>,
}

impl DirSymbolGraph {
    fn build(
        working: &ComplexityIr,
        cands: &[&IrNode],
        node_map: &HashMap<&str, &IrNode>,
    ) -> Self {
        let in_dir: HashSet<&str> = cands.iter().map(|n| n.id.as_str()).collect();
        let mut sym_idx: HashMap<(&str, &str), usize> = HashMap::new();
        let mut file_syms: Vec<Vec<usize>> = vec![Vec::new(); cands.len()];
        let mut sym_owner: Vec<(usize, &str, &crate::ir::IrSymbol)> = Vec::new();

        for (fi, &n) in cands.iter().enumerate() {
            for s in &n.symbols {
                let g = sym_owner.len();
                sym_idx.insert((n.id.as_str(), s.name.as_str()), g);
                file_syms[fi].push(g);
                sym_owner.push((fi, n.id.as_str(), s));
            }
        }

        let m = sym_owner.len();
        let ext_callers = count_outside_symbol_callers(working, &in_dir, node_map, &sym_idx, m);
        let demand: Vec<u64> = sym_owner
            .iter()
            .enumerate()
            .map(|(i, (_, _, s))| {
                if s.cognitive > 0 {
                    1 + ext_callers[i]
                } else {
                    ext_callers[i]
                }
            })
            .collect();
        let exposure: Vec<u64> = sym_owner.iter().map(|(_, _, s)| s.cognitive).collect();
        let adj = build_dir_symbol_adj(cands, &in_dir, node_map, &sym_owner, &sym_idx);
        let reaches = compute_reachability(&adj);

        Self {
            file_syms,
            demand,
            exposure,
            reaches,
        }
    }

    fn pair_file_colocation(&self, fi: usize, fj: usize) -> u64 {
        let mut total: u128 = 0;
        for &u in &self.file_syms[fi] {
            for &v in &self.file_syms[fj] {
                if !self.reaches[u][v] && !self.reaches[v][u] {
                    total += (self.demand[u] as u128) * (self.exposure[v] as u128)
                        + (self.demand[v] as u128) * (self.exposure[u] as u128);
                }
            }
        }
        total.min(u64::MAX as u128) as u64
    }
}

fn count_outside_symbol_callers<'a>(
    working: &'a ComplexityIr,
    in_dir: &HashSet<&str>,
    node_map: &HashMap<&str, &'a IrNode>,
    sym_idx: &HashMap<(&str, &str), usize>,
    sym_count: usize,
) -> Vec<u64> {
    let mut counts = vec![0u64; sym_count];
    for caller in &working.nodes {
        if in_dir.contains(caller.id.as_str()) {
            continue;
        }
        record_caller_refs_to_dir(caller, in_dir, node_map, sym_idx, &mut counts);
    }
    counts
}

fn record_caller_refs_to_dir(
    caller: &IrNode,
    in_dir: &HashSet<&str>,
    node_map: &HashMap<&str, &IrNode>,
    sym_idx: &HashMap<(&str, &str), usize>,
    counts: &mut [u64],
) {
    let mut refs: HashSet<&str> = caller
        .top_level_external_refs
        .iter()
        .map(String::as_str)
        .collect();
    for s in &caller.symbols {
        refs.extend(s.external_refs.iter().map(String::as_str));
    }
    for dep in &caller.deps {
        if !in_dir.contains(dep.as_str()) {
            continue;
        }
        let Some(&target) = node_map.get(dep.as_str()) else {
            continue;
        };
        for s in &target.symbols {
            let sh = short_ident(&s.name);
            if refs.contains(s.name.as_str()) || refs.contains(sh) {
                if let Some(&idx) = sym_idx.get(&(target.id.as_str(), s.name.as_str())) {
                    counts[idx] += 1;
                }
            }
        }
    }
}

fn build_dir_symbol_adj<'a>(
    cands: &[&'a IrNode],
    in_dir: &HashSet<&str>,
    node_map: &HashMap<&str, &'a IrNode>,
    sym_owner: &[(usize, &'a str, &'a crate::ir::IrSymbol)],
    sym_idx: &HashMap<(&str, &str), usize>,
) -> Vec<Vec<usize>> {
    let mut adj = vec![Vec::new(); sym_owner.len()];
    for (u, &(fi, fid, sym)) in sym_owner.iter().enumerate() {
        for r in &sym.local_refs {
            if let Some(&v) = sym_idx.get(&(fid, r.as_str())) {
                if u != v {
                    adj[u].push(v);
                }
            }
        }
        add_cross_file_sym_edges(u, cands[fi], sym, in_dir, node_map, sym_idx, &mut adj[u]);
    }
    adj
}

fn add_cross_file_sym_edges(
    u: usize,
    owner_node: &IrNode,
    sym: &crate::ir::IrSymbol,
    in_dir: &HashSet<&str>,
    node_map: &HashMap<&str, &IrNode>,
    sym_idx: &HashMap<(&str, &str), usize>,
    out: &mut Vec<usize>,
) {
    if sym.external_refs.is_empty() {
        return;
    }
    let ext_r: HashSet<&str> = sym.external_refs.iter().map(String::as_str).collect();
    for dep in &owner_node.deps {
        if dep == &owner_node.id || !in_dir.contains(dep.as_str()) {
            continue;
        }
        let Some(&target) = node_map.get(dep.as_str()) else {
            continue;
        };
        for ds in &target.symbols {
            let sh = short_ident(&ds.name);
            if ext_r.contains(ds.name.as_str()) || ext_r.contains(sh) {
                if let Some(&v) = sym_idx.get(&(target.id.as_str(), ds.name.as_str())) {
                    if u != v {
                        out.push(v);
                    }
                }
            }
        }
    }
}

fn compute_reachability(adj: &[Vec<usize>]) -> Vec<Vec<bool>> {
    let m = adj.len();
    let mut reaches = vec![vec![false; m]; m];
    for start in 0..m {
        reaches[start][start] = true;
        let mut q = VecDeque::from([start]);
        while let Some(cur) = q.pop_front() {
            for &nxt in &adj[cur] {
                if !reaches[start][nxt] {
                    reaches[start][nxt] = true;
                    q.push_back(nxt);
                }
            }
        }
    }
    reaches
}

fn build_reverse_deps<'a>(
    working: &'a ComplexityIr,
    node_map: &HashMap<&str, &'a IrNode>,
) -> HashMap<&'a str, Vec<&'a str>> {
    let mut rev: HashMap<&'a str, Vec<&'a str>> = HashMap::new();
    for n in &working.nodes {
        for dep in &n.deps {
            if dep != &n.id {
                if let Some(&target) = node_map.get(dep.as_str()) {
                    rev.entry(target.id.as_str()).or_default().push(n.id.as_str());
                }
            }
        }
    }
    rev
}

fn group_by_parent_dir(working: &ComplexityIr) -> BTreeMap<String, Vec<&IrNode>> {
    let mut by_dir: BTreeMap<String, Vec<&IrNode>> = BTreeMap::new();
    for node in &working.nodes {
        by_dir.entry(parent_dir(&node.id)).or_default().push(node);
    }
    by_dir
}

fn parent_dir(path: &str) -> String {
    match path.rsplit_once('/') {
        Some((dir, _)) => dir.to_string(),
        None => ".".to_string(),
    }
}
