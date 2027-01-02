use super::{is_subsequence, levenshtein};
use crate::ir::map::ComplexityMap;
use crate::ir::schema::spec::ResolvedSpec;
use crate::engine::trace::short_ident;
use crate::ir::{
    ChildRequirementRollup, ComplexityIr, IrNode, RequirementQueryMatch, RequirementQueryReport,
    RequirementSymbolSummary,
};
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet, VecDeque};

/// Requirement-side query (`--req <pat>`): finds matching requirements (exact-first, then
/// distance-ranked fuzzy fallback) and reports hierarchical `own`/`subtree`/`total` rollups.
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

    let resolved_map = map.resolve_for_roots(&ir.roots);
    let map = resolved_map.as_ref();
    let node_map: HashMap<&str, &IrNode> = ir.nodes.iter().map(|n| (n.id.as_str(), n)).collect();
    let down_idx = DownwardIndex::build(ir);
    let delegated_map: HashMap<&str, &str> = map
        .delegated
        .iter()
        .map(|d| (d.requirement.as_str(), d.layer.as_str()))
        .collect();
    let direct_req_files = collect_direct_req_files(spec, map);

    let prefix_dot = format!("{q_trimmed}.");
    let descendants: Vec<String> = spec
        .requirements
        .keys()
        .filter(|id| id.starts_with(&prefix_dot))
        .cloned()
        .collect();
    if !descendants.is_empty() {
        let rollup = build_parent_requirement_rollup(
            q_trimmed,
            &descendants,
            spec,
            map,
            &node_map,
            &down_idx,
            &delegated_map,
            &direct_req_files,
        );
        return RequirementQueryReport {
            query: req_query.to_string(),
            total_matches: 1,
            matches: vec![rollup],
        };
    }

    let ids = matching_requirement_ids(spec, q_trimmed, include_fuzzy);
    let total_matches = ids.len();
    let matches = ids
        .into_iter()
        .take(limit)
        .map(|req_id| {
            build_requirement_query_match(
                &req_id,
                spec,
                map,
                &node_map,
                &down_idx,
                &delegated_map,
                &direct_req_files,
            )
        })
        .collect();

    RequirementQueryReport {
        query: req_query.to_string(),
        total_matches,
        matches,
    }
}

fn collect_direct_req_files<'a>(
    spec: &'a ResolvedSpec,
    map: &'a ComplexityMap,
) -> HashMap<&'a str, BTreeSet<&'a str>> {
    let delegated = map.delegated_ids();
    let mut by_file: HashMap<&str, BTreeSet<&str>> = HashMap::new();
    for m in &map.mappings {
        if m.target.contains('*') {
            continue;
        }
        let file_id = m.target.split_once("::").map_or(m.target.as_str(), |(f, _)| f);
        for r in &m.satisfies {
            if spec.requirements.contains_key(r) && !delegated.contains(r.as_str()) {
                by_file.entry(file_id).or_default().insert(r.as_str());
            }
        }
    }
    by_file
}

fn merge_match_into_rollup(
    m: &RequirementQueryMatch,
    direct_set: &mut BTreeSet<String>,
    mod_set: &mut BTreeSet<String>,
    all_syms: &mut BTreeMap<String, RequirementSymbolSummary>,
) {
    direct_set.extend(m.direct_targets.iter().cloned());
    mod_set.extend(m.transitive_modules.iter().cloned());
    for s in &m.symbols {
        all_syms.insert(s.id.clone(), s.clone());
    }
}

#[allow(clippy::too_many_arguments)]
fn build_parent_requirement_rollup<'a>(
    prefix: &str,
    descendants: &[String],
    spec: &ResolvedSpec,
    map: &ComplexityMap,
    node_map: &HashMap<&'a str, &'a IrNode>,
    down_idx: &DownwardIndex<'a>,
    delegated_map: &HashMap<&str, &str>,
    direct_req_files: &HashMap<&str, BTreeSet<&str>>,
) -> RequirementQueryMatch {
    let prefix_dot = format!("{prefix}.");
    let mut immediate_children: BTreeSet<String> = BTreeSet::new();
    for d in descendants {
        let rest = d.strip_prefix(&prefix_dot).unwrap_or(d);
        let seg = rest.split('.').next().unwrap_or(rest);
        immediate_children.insert(format!("{prefix}.{seg}"));
    }

    let mut children: Vec<ChildRequirementRollup> = Vec::new();
    let mut direct_set: BTreeSet<String> = BTreeSet::new();
    let mut mod_set: BTreeSet<String> = BTreeSet::new();
    let mut all_syms: BTreeMap<String, RequirementSymbolSummary> = BTreeMap::new();

    let (self_cyclomatic, self_cognitive) = if spec.requirements.contains_key(prefix) {
        let own = build_requirement_query_match(
            prefix,
            spec,
            map,
            node_map,
            down_idx,
            delegated_map,
            direct_req_files,
        );
        merge_match_into_rollup(&own, &mut direct_set, &mut mod_set, &mut all_syms);
        (own.self_cyclomatic, own.self_cognitive)
    } else {
        (0, 0)
    };

    for child_id in &immediate_children {
        let child_dot = format!("{child_id}.");
        let sub_descendants: Vec<String> = descendants
            .iter()
            .filter(|d| d.starts_with(&child_dot))
            .cloned()
            .collect();
        let child_match = if sub_descendants.is_empty() {
            build_requirement_query_match(
                child_id,
                spec,
                map,
                node_map,
                down_idx,
                delegated_map,
                direct_req_files,
            )
        } else {
            build_parent_requirement_rollup(
                child_id,
                &sub_descendants,
                spec,
                map,
                node_map,
                down_idx,
                delegated_map,
                direct_req_files,
            )
        };
        merge_match_into_rollup(&child_match, &mut direct_set, &mut mod_set, &mut all_syms);
        children.push(ChildRequirementRollup {
            requirement_id: child_id.clone(),
            summary: child_match.summary,
            delegated_layer: child_match.delegated_layer,
            self_cyclomatic: child_match.self_cyclomatic,
            self_cognitive: child_match.self_cognitive,
            subtree_cyclomatic: child_match.subtree_cyclomatic,
            subtree_cognitive: child_match.subtree_cognitive,
            total_cyclomatic: child_match.total_cyclomatic,
            total_cognitive: child_match.total_cognitive,
            symbol_count: child_match.symbols.len(),
        });
    }

    children.sort_by(|a, b| {
        b.subtree_cognitive
            .cmp(&a.subtree_cognitive)
            .then_with(|| b.total_cognitive.cmp(&a.total_cognitive))
            .then_with(|| a.requirement_id.cmp(&b.requirement_id))
    });

    let mut subtree_req_ids: Vec<String> = descendants.to_vec();
    if spec.requirements.contains_key(prefix) {
        subtree_req_ids.push(prefix.to_string());
    }
    let subtree_syms =
        collect_group_self_symbols(&subtree_req_ids, map, node_map, down_idx, direct_req_files);
    let subtree_cyclomatic = subtree_syms.iter().map(|s| s.cyclomatic).sum();
    let subtree_cognitive = subtree_syms.iter().map(|s| s.cognitive).sum();

    let mut symbols: Vec<RequirementSymbolSummary> = all_syms.into_values().collect();
    symbols.sort_by(|a, b| {
        b.cognitive
            .cmp(&a.cognitive)
            .then_with(|| b.cyclomatic.cmp(&a.cyclomatic))
            .then_with(|| a.id.cmp(&b.id))
    });
    let mut modules: Vec<(String, u64)> = mod_set
        .into_iter()
        .filter_map(|m| node_map.get(m.as_str()).map(|n| (m, n.impl_cost)))
        .collect();
    modules.sort_by(|a, b| b.1.cmp(&a.1).then_with(|| a.0.cmp(&b.0)));

    let total_cyclomatic = symbols.iter().map(|s| s.cyclomatic).sum();
    let total_cognitive = symbols.iter().map(|s| s.cognitive).sum();
    let summary = spec
        .requirements
        .get(prefix)
        .map(|r| r.summary.clone())
        .unwrap_or_else(|| format!("Hierarchical rollup of {} sub-requirement(s)", children.len()));

    RequirementQueryMatch {
        requirement_id: prefix.to_string(),
        summary,
        delegated_layer: None,
        self_cyclomatic,
        self_cognitive,
        subtree_cyclomatic,
        subtree_cognitive,
        total_cyclomatic,
        total_cognitive,
        children,
        direct_targets: direct_set.into_iter().collect(),
        transitive_modules: modules.into_iter().map(|(m, _)| m).collect(),
        symbols,
    }
}

fn collect_group_self_symbols<'a>(
    req_ids: &[String],
    map: &ComplexityMap,
    node_map: &HashMap<&'a str, &'a IrNode>,
    down_idx: &DownwardIndex<'a>,
    direct_req_files: &HashMap<&str, BTreeSet<&str>>,
) -> Vec<RequirementSymbolSummary> {
    let group_set: HashSet<&str> = req_ids.iter().map(String::as_str).collect();
    let direct_targets: Vec<String> = map
        .mappings
        .iter()
        .filter(|m| !m.target.contains('*') && m.satisfies.iter().any(|r| group_set.contains(r.as_str())))
        .map(|m| m.target.clone())
        .collect();
    let blocked: HashSet<&str> = direct_req_files
        .iter()
        .filter(|(_, reqs)| reqs.iter().all(|r| !group_set.contains(r)))
        .map(|(&f, _)| f)
        .collect();
    let (_, syms) =
        collect_requirement_footprint(&direct_targets, node_map, down_idx, Some(&blocked));
    syms
}

pub(super) fn matching_requirement_ids(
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

#[allow(clippy::too_many_arguments)]
fn build_requirement_query_match<'a>(
    req_id: &str,
    spec: &ResolvedSpec,
    map: &ComplexityMap,
    node_map: &HashMap<&'a str, &'a IrNode>,
    down_idx: &DownwardIndex<'a>,
    delegated_map: &HashMap<&str, &str>,
    direct_req_files: &HashMap<&str, BTreeSet<&str>>,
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
            self_cyclomatic: 0,
            self_cognitive: 0,
            subtree_cyclomatic: 0,
            subtree_cognitive: 0,
            total_cyclomatic: 0,
            total_cognitive: 0,
            children: Vec::new(),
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
        collect_requirement_footprint(&direct_targets, node_map, down_idx, None);
    let blocked: HashSet<&str> = direct_req_files
        .iter()
        .filter(|(_, reqs)| !reqs.contains(req_id))
        .map(|(&f, _)| f)
        .collect();
    let (_, self_syms) =
        collect_requirement_footprint(&direct_targets, node_map, down_idx, Some(&blocked));

    let self_cyclomatic = self_syms.iter().map(|s| s.cyclomatic).sum();
    let self_cognitive = self_syms.iter().map(|s| s.cognitive).sum();
    let total_cyclomatic = symbols.iter().map(|s| s.cyclomatic).sum();
    let total_cognitive = symbols.iter().map(|s| s.cognitive).sum();

    RequirementQueryMatch {
        requirement_id: req_id.to_string(),
        summary,
        delegated_layer: None,
        self_cyclomatic,
        self_cognitive,
        subtree_cyclomatic: self_cyclomatic,
        subtree_cognitive: self_cognitive,
        total_cyclomatic,
        total_cognitive,
        children: Vec::new(),
        direct_targets,
        transitive_modules,
        symbols,
    }
}

/// Pre-indexed O(1) lookup tables for downward symbol & barrel reachability.
struct DownwardIndex<'a> {
    sym_by_name: HashMap<(&'a str, &'a str), &'a crate::ir::IrSymbol>,
    visible_by_short: HashMap<&'a str, HashMap<&'a str, Vec<&'a str>>>,
    barrel_ext_refs: HashMap<&'a str, HashSet<&'a str>>,
}

impl<'a> DownwardIndex<'a> {
    fn build(ir: &'a ComplexityIr) -> Self {
        let mut sym_by_name = HashMap::new();
        let mut visible_by_short: HashMap<&'a str, HashMap<&'a str, Vec<&'a str>>> =
            HashMap::with_capacity(ir.nodes.len());
        let mut barrel_ext_refs = HashMap::new();

        for node in &ir.nodes {
            let file_id = node.id.as_str();
            let top_refs: HashSet<&str> = node.top_level_refs.iter().map(String::as_str).collect();
            let mut by_short: HashMap<&'a str, Vec<&'a str>> = HashMap::new();
            for s in &node.symbols {
                sym_by_name.insert((file_id, s.name.as_str()), s);
                if s.exported || top_refs.contains(s.name.as_str()) {
                    by_short
                        .entry(short_ident(&s.name))
                        .or_default()
                        .push(s.name.as_str());
                }
            }
            visible_by_short.insert(file_id, by_short);
            if node.is_reexport_barrel
                || !node.star_reexports.is_empty()
                || !node.reexport_targets.is_empty()
            {
                let ext: HashSet<&'a str> = node
                    .top_level_external_refs
                    .iter()
                    .map(String::as_str)
                    .collect();
                barrel_ext_refs.insert(file_id, ext);
            }
        }
        Self {
            sym_by_name,
            visible_by_short,
            barrel_ext_refs,
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum DownNode<'a> {
    Sym(&'a str, &'a str),
    BarrelLookup(&'a str, &'a str),
}

#[allow(clippy::too_many_arguments)]
fn enqueue_downward_ident<'a>(
    dep_file: &'a str,
    ident: &'a str,
    node_map: &HashMap<&'a str, &'a IrNode>,
    down_idx: &DownwardIndex<'a>,
    blocked_files: Option<&HashSet<&str>>,
    visited: &mut HashSet<DownNode<'a>>,
    queue: &mut VecDeque<DownNode<'a>>,
    reached_mods: &mut HashSet<&'a str>,
) {
    if blocked_files.is_some_and(|b| b.contains(dep_file)) {
        return;
    }
    let Some(&dep_node) = node_map.get(dep_file) else {
        return;
    };
    if let Some(names) = down_idx
        .visible_by_short
        .get(dep_file)
        .and_then(|m| m.get(ident))
    {
        reached_mods.insert(dep_file);
        for &sym_name in names {
            let next = DownNode::Sym(dep_file, sym_name);
            if visited.insert(next) {
                queue.push_back(next);
            }
        }
        return;
    }
    let forwards_ident = !dep_node.star_reexports.is_empty()
        || down_idx
            .barrel_ext_refs
            .get(dep_file)
            .is_some_and(|ext| ext.contains(ident));
    if forwards_ident {
        reached_mods.insert(dep_file);
        let next = DownNode::BarrelLookup(dep_file, ident);
        if visited.insert(next) {
            queue.push_back(next);
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn step_downward_symbol<'a>(
    file_id: &'a str,
    sym_name: &'a str,
    node_map: &HashMap<&'a str, &'a IrNode>,
    down_idx: &DownwardIndex<'a>,
    blocked_files: Option<&HashSet<&str>>,
    visited: &mut HashSet<DownNode<'a>>,
    queue: &mut VecDeque<DownNode<'a>>,
    reached_mods: &mut HashSet<&'a str>,
    reached_syms: &mut HashMap<&'a str, HashSet<&'a str>>,
) {
    let Some(&node) = node_map.get(file_id) else {
        return;
    };
    reached_mods.insert(file_id);
    reached_syms.entry(file_id).or_default().insert(sym_name);
    let Some(&sym) = down_idx.sym_by_name.get(&(file_id, sym_name)) else {
        return;
    };
    for local in &sym.local_refs {
        let next = DownNode::Sym(file_id, local.as_str());
        if visited.insert(next) {
            queue.push_back(next);
        }
    }
    for dep in &node.deps {
        let dep_str = dep.as_str();
        if blocked_files.is_some_and(|b| b.contains(dep_str)) {
            continue;
        }
        let Some(&dep_node) = node_map.get(dep_str) else {
            continue;
        };
        if dep_node.symbols.is_empty() && dep_node.star_reexports.is_empty() {
            reached_mods.insert(dep_node.id.as_str());
            continue;
        }
        enqueue_dep_refs(
            dep_node,
            &sym.external_refs,
            down_idx,
            visited,
            queue,
            reached_mods,
        );
    }
}

/// Fast dep-edge expansion: hoists per-dep hash lookups out of the `external_refs` loop
/// and iterates the smaller of `ext_refs` vs `visible_by_short[dep]` when `dep` is not a barrel.
fn enqueue_dep_refs<'a>(
    dep_node: &'a IrNode,
    ext_refs: &'a [String],
    down_idx: &DownwardIndex<'a>,
    visited: &mut HashSet<DownNode<'a>>,
    queue: &mut VecDeque<DownNode<'a>>,
    reached_mods: &mut HashSet<&'a str>,
) {
    if ext_refs.is_empty() {
        return;
    }
    let dep_file = dep_node.id.as_str();
    let by_short = down_idx.visible_by_short.get(dep_file);
    let has_star = !dep_node.star_reexports.is_empty();
    let barrel_ext = down_idx.barrel_ext_refs.get(dep_file);

    if has_star || barrel_ext.is_some() {
        enqueue_barrel_dep_refs(dep_file, ext_refs, by_short, has_star, barrel_ext, visited, queue, reached_mods);
        return;
    }
    let Some(by_short) = by_short else {
        return;
    };
    if by_short.is_empty() {
        return;
    }
    enqueue_direct_dep_refs(dep_file, ext_refs, by_short, visited, queue, reached_mods);
}

fn enqueue_direct_dep_refs<'a>(
    dep_file: &'a str,
    ext_refs: &'a [String],
    by_short: &HashMap<&'a str, Vec<&'a str>>,
    visited: &mut HashSet<DownNode<'a>>,
    queue: &mut VecDeque<DownNode<'a>>,
    reached_mods: &mut HashSet<&'a str>,
) {
    if by_short.len() * 2 < ext_refs.len() {
        let ext_set: HashSet<&str> = ext_refs.iter().map(String::as_str).collect();
        for (&short, names) in by_short {
            if ext_set.contains(short) {
                reached_mods.insert(dep_file);
                enqueue_sym_names(dep_file, names, visited, queue);
            }
        }
        return;
    }
    for ext in ext_refs {
        if let Some(names) = by_short.get(ext.as_str()) {
            reached_mods.insert(dep_file);
            enqueue_sym_names(dep_file, names, visited, queue);
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn enqueue_barrel_dep_refs<'a>(
    dep_file: &'a str,
    ext_refs: &'a [String],
    by_short: Option<&HashMap<&'a str, Vec<&'a str>>>,
    has_star: bool,
    barrel_ext: Option<&HashSet<&'a str>>,
    visited: &mut HashSet<DownNode<'a>>,
    queue: &mut VecDeque<DownNode<'a>>,
    reached_mods: &mut HashSet<&'a str>,
) {
    for ext in ext_refs {
        let ident = ext.as_str();
        if let Some(names) = by_short.and_then(|m| m.get(ident)) {
            reached_mods.insert(dep_file);
            enqueue_sym_names(dep_file, names, visited, queue);
            continue;
        }
        if has_star || barrel_ext.is_some_and(|b| b.contains(ident)) {
            reached_mods.insert(dep_file);
            let next = DownNode::BarrelLookup(dep_file, ident);
            if visited.insert(next) {
                queue.push_back(next);
            }
        }
    }
}

fn enqueue_sym_names<'a>(
    dep_file: &'a str,
    names: &[&'a str],
    visited: &mut HashSet<DownNode<'a>>,
    queue: &mut VecDeque<DownNode<'a>>,
) {
    for &sym_name in names {
        let next = DownNode::Sym(dep_file, sym_name);
        if visited.insert(next) {
            queue.push_back(next);
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn step_downward_barrel<'a>(
    file_id: &'a str,
    ident: &'a str,
    node_map: &HashMap<&'a str, &'a IrNode>,
    down_idx: &DownwardIndex<'a>,
    blocked_files: Option<&HashSet<&str>>,
    visited: &mut HashSet<DownNode<'a>>,
    queue: &mut VecDeque<DownNode<'a>>,
    reached_mods: &mut HashSet<&'a str>,
) {
    let Some(&node) = node_map.get(file_id) else {
        return;
    };
    let forward_deps: &[String] = if !node.star_reexports.is_empty() {
        &node.star_reexports
    } else {
        &node.deps
    };
    for dep in forward_deps {
        if let Some((&dep_key, _)) = node_map.get_key_value(dep.as_str()) {
            enqueue_downward_ident(
                dep_key,
                ident,
                node_map,
                down_idx,
                blocked_files,
                visited,
                queue,
                reached_mods,
            );
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn seed_whole_file_target<'a>(
    file_id: &'a str,
    node: &'a IrNode,
    node_map: &HashMap<&'a str, &'a IrNode>,
    down_idx: &DownwardIndex<'a>,
    blocked_files: Option<&HashSet<&str>>,
    visited: &mut HashSet<DownNode<'a>>,
    queue: &mut VecDeque<DownNode<'a>>,
    reached_mods: &mut HashSet<&'a str>,
) {
    reached_mods.insert(file_id);
    for s in &node.symbols {
        let seed = DownNode::Sym(file_id, s.name.as_str());
        if visited.insert(seed) {
            queue.push_back(seed);
        }
    }
    for dep in &node.deps {
        let dep_str = dep.as_str();
        if blocked_files.is_some_and(|b| b.contains(dep_str)) {
            continue;
        }
        let Some(&dep_node) = node_map.get(dep_str) else {
            continue;
        };
        if dep_node.symbols.is_empty() && dep_node.star_reexports.is_empty() {
            reached_mods.insert(dep_node.id.as_str());
            continue;
        }
        for ext in &node.top_level_external_refs {
            enqueue_downward_ident(
                dep_node.id.as_str(),
                ext.as_str(),
                node_map,
                down_idx,
                blocked_files,
                visited,
                queue,
                reached_mods,
            );
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn seed_requirement_targets<'a>(
    direct_targets: &[String],
    node_map: &HashMap<&'a str, &'a IrNode>,
    down_idx: &DownwardIndex<'a>,
    blocked_files: Option<&HashSet<&str>>,
    visited: &mut HashSet<DownNode<'a>>,
    queue: &mut VecDeque<DownNode<'a>>,
    reached_mods: &mut HashSet<&'a str>,
) {
    for t in direct_targets {
        if let Some((f, s)) = t.split_once("::") {
            let Some((&file_key, _)) = node_map.get_key_value(f) else {
                continue;
            };
            reached_mods.insert(file_key);
            if let Some(&sym) = down_idx.sym_by_name.get(&(file_key, s)) {
                let seed = DownNode::Sym(file_key, sym.name.as_str());
                if visited.insert(seed) {
                    queue.push_back(seed);
                }
            }
        } else if let Some((&file_key, &node)) = node_map.get_key_value(t.as_str()) {
            seed_whole_file_target(
                file_key,
                node,
                node_map,
                down_idx,
                blocked_files,
                visited,
                queue,
                reached_mods,
            );
        }
    }
}

fn collect_requirement_footprint<'a>(
    direct_targets: &[String],
    node_map: &HashMap<&'a str, &'a IrNode>,
    down_idx: &DownwardIndex<'a>,
    blocked_files: Option<&HashSet<&str>>,
) -> (Vec<String>, Vec<RequirementSymbolSummary>) {
    let mut visited: HashSet<DownNode<'a>> = HashSet::new();
    let mut queue: VecDeque<DownNode<'a>> = VecDeque::new();
    let mut reached_mods: HashSet<&'a str> = HashSet::new();
    let mut reached_syms: HashMap<&'a str, HashSet<&'a str>> = HashMap::new();

    seed_requirement_targets(
        direct_targets,
        node_map,
        down_idx,
        blocked_files,
        &mut visited,
        &mut queue,
        &mut reached_mods,
    );

    while let Some(cur) = queue.pop_front() {
        match cur {
            DownNode::Sym(f, s) => step_downward_symbol(
                f,
                s,
                node_map,
                down_idx,
                blocked_files,
                &mut visited,
                &mut queue,
                &mut reached_mods,
                &mut reached_syms,
            ),
            DownNode::BarrelLookup(f, ident) => step_downward_barrel(
                f,
                ident,
                node_map,
                down_idx,
                blocked_files,
                &mut visited,
                &mut queue,
                &mut reached_mods,
            ),
        }
    }

    let mut modules: Vec<(&str, u64)> = reached_mods
        .into_iter()
        .filter_map(|m| node_map.get(m).map(|n| (m, n.impl_cost)))
        .collect();
    modules.sort_by(|a, b| b.1.cmp(&a.1).then_with(|| a.0.cmp(b.0)));

    let mut symbols: Vec<RequirementSymbolSummary> = Vec::new();
    for (mod_id, sym_names) in &reached_syms {
        let Some(&node) = node_map.get(mod_id) else {
            continue;
        };
        for s in &node.symbols {
            if sym_names.contains(s.name.as_str()) {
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

    (
        modules.into_iter().map(|(m, _)| m.to_string()).collect(),
        symbols,
    )
}
