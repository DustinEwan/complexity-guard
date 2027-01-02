use crate::engine::graph::propagated_volatility;
use crate::ir::{CertifiedFinding, ComplexityIr, Confidence, FindingKind, IrNode, NodeRole};
use std::collections::{BTreeMap, HashMap, HashSet};

pub(crate) fn build_reverse_deps<'a>(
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

pub(crate) fn group_by_parent_dir(working: &ComplexityIr) -> BTreeMap<String, Vec<&IrNode>> {
    let mut by_dir: BTreeMap<String, Vec<&IrNode>> = BTreeMap::new();
    for node in &working.nodes {
        by_dir.entry(parent_dir(&node.id)).or_default().push(node);
    }
    by_dir
}

pub(crate) fn parent_dir(path: &str) -> String {
    match path.rsplit_once('/') {
        Some((dir, _)) => dir.to_string(),
        None => ".".to_string(),
    }
}

/// Detect modules placed in a directory with zero sibling connections whose entire active
/// dependency neighborhood (both incoming callers and outgoing dependencies) lives in a
/// single other non-entrypoint, non-router directory (`repartitionReduction` 1-node move
/// in `formal/CodeComplexity/Models/Cohesion.lean`).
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
    let excluded_target_dirs = build_excluded_move_target_dirs(working, &node_map, &rev_all, &roots);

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
                &excluded_target_dirs,
                &eff_vol,
            ) {
                let fid = format!("misplaced:{}", node.id);
                findings.push(CertifiedFinding {
                    accepted: accepted_ids.contains(fid.as_str()),
                    id: fid,
                    kind: FindingKind::MisplacedModule,
                    node_id: node.id.clone(),
                    line: None,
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

/// Directories that should never act as a relocation target for `MisplacedModule`:
/// 1. Entry-point root directories (containing any node in `ir.roots`).
/// 2. Composition-root router directories (containing a wiring/routing hub whose only
///    callers are entry-point roots and whose cross-directory fan-out spans `>= 3`
///    external directories while exceeding its intra-directory sibling links).
fn build_excluded_move_target_dirs(
    working: &ComplexityIr,
    node_map: &HashMap<&str, &IrNode>,
    rev_all: &HashMap<&str, Vec<&str>>,
    roots: &HashSet<&str>,
) -> HashSet<String> {
    let mut excluded: HashSet<String> = working.roots.iter().map(|r| parent_dir(r)).collect();
    for node in &working.nodes {
        let Some(callers) = rev_all.get(node.id.as_str()) else {
            continue;
        };
        if callers.is_empty() || !callers.iter().all(|c| roots.contains(c)) {
            continue;
        }
        let cur_dir = parent_dir(&node.id);
        let mut ext_dirs: HashSet<String> = HashSet::new();
        let mut int_neighbors = 0usize;
        for dep in &node.deps {
            if dep == &node.id || !node_map.contains_key(dep.as_str()) {
                continue;
            }
            let d = parent_dir(dep);
            if d == cur_dir {
                int_neighbors += 1;
            } else {
                ext_dirs.insert(d);
            }
        }
        if ext_dirs.len() >= 3 && ext_dirs.len() > int_neighbors {
            excluded.insert(cur_dir);
        }
    }
    excluded
}

fn find_sole_foreign_dir(
    node: &IrNode,
    cur_dir: &str,
    node_map: &HashMap<&str, &IrNode>,
    rev_all: &HashMap<&str, Vec<&str>>,
    excluded_target_dirs: &HashSet<String>,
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
    if excluded_target_dirs.contains(&target_dir) {
        return None;
    }
    Some((target_dir, cut_saved))
}
