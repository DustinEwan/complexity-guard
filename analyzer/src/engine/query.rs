use crate::config::{ComplexityMap, ResolvedSpec};
use crate::engine::trace::{short_ident, trace_target};
use crate::ir::{
    ChildRequirementRollup, ComplexityIr, IrNode, QueryReport, RequirementQueryMatch,
    RequirementQueryReport, RequirementSymbolSummary, SymbolQueryMatch,
};
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet, VecDeque};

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

    let node_map: HashMap<&str, &IrNode> = ir.nodes.iter().map(|n| (n.id.as_str(), n)).collect();
    let delegated_map: HashMap<&str, &str> = map
        .delegated
        .iter()
        .map(|d| (d.requirement.as_str(), d.layer.as_str()))
        .collect();
    let direct_req_files = collect_direct_req_files(spec, map);

    // Check if `q_trimmed` is a hierarchical parent prefix (e.g. `cx` or `cx.extract-ir`)
    // that has descendant leaf requirements `"{prefix}.*"`.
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

fn build_parent_requirement_rollup(
    prefix: &str,
    descendants: &[String],
    spec: &ResolvedSpec,
    map: &ComplexityMap,
    node_map: &HashMap<&str, &IrNode>,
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

    // Include cross-cutting targets mapped directly to the parent requirement `prefix` itself.
    let (self_cyclomatic, self_cognitive) = if spec.requirements.contains_key(prefix) {
        let own = build_requirement_query_match(
            prefix,
            spec,
            map,
            node_map,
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
        collect_group_self_symbols(&subtree_req_ids, map, node_map, direct_req_files);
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

fn collect_group_self_symbols(
    leaf_ids: &[String],
    map: &ComplexityMap,
    node_map: &HashMap<&str, &IrNode>,
    direct_req_files: &HashMap<&str, BTreeSet<&str>>,
) -> Vec<RequirementSymbolSummary> {
    let group_set: HashSet<&str> = leaf_ids.iter().map(String::as_str).collect();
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
    let (_, syms) = collect_requirement_footprint(&direct_targets, node_map, Some(&blocked));
    syms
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
        collect_requirement_footprint(&direct_targets, node_map, None);
    let blocked: HashSet<&str> = direct_req_files
        .iter()
        .filter(|(_, reqs)| !reqs.contains(req_id))
        .map(|(&f, _)| f)
        .collect();
    let (_, self_syms) =
        collect_requirement_footprint(&direct_targets, node_map, Some(&blocked));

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
    blocked_files: Option<&HashSet<&str>>,
    visited: &mut HashSet<DownNode>,
    queue: &mut VecDeque<DownNode>,
    reached_mods: &mut HashSet<String>,
) {
    if blocked_files.is_some_and(|b| b.contains(dep_file)) {
        return;
    }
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
    blocked_files: Option<&HashSet<&str>>,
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
        if blocked_files.is_some_and(|b| b.contains(dep.as_str())) {
            continue;
        }
        let Some(&dep_node) = node_map.get(dep.as_str()) else {
            continue;
        };
        if dep_node.symbols.is_empty() && dep_node.star_reexports.is_empty() {
            reached_mods.insert(dep.clone());
            continue;
        }
        for ext in &sym.external_refs {
            enqueue_downward_ident(
                dep,
                ext,
                node_map,
                blocked_files,
                visited,
                queue,
                reached_mods,
            );
        }
    }
}

fn step_downward_barrel(
    file_id: &str,
    ident: &str,
    node_map: &HashMap<&str, &IrNode>,
    blocked_files: Option<&HashSet<&str>>,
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
        enqueue_downward_ident(
            dep,
            ident,
            node_map,
            blocked_files,
            visited,
            queue,
            reached_mods,
        );
    }
}

fn seed_whole_file_target(
    file_id: &str,
    node: &IrNode,
    node_map: &HashMap<&str, &IrNode>,
    blocked_files: Option<&HashSet<&str>>,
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
        if blocked_files.is_some_and(|b| b.contains(dep.as_str())) {
            continue;
        }
        let Some(&dep_node) = node_map.get(dep.as_str()) else {
            continue;
        };
        if dep_node.symbols.is_empty() && dep_node.star_reexports.is_empty() {
            reached_mods.insert(dep.clone());
            continue;
        }
        for ext in &node.top_level_external_refs {
            enqueue_downward_ident(
                dep,
                ext,
                node_map,
                blocked_files,
                visited,
                queue,
                reached_mods,
            );
        }
    }
}

fn seed_requirement_targets(
    direct_targets: &[String],
    node_map: &HashMap<&str, &IrNode>,
    blocked_files: Option<&HashSet<&str>>,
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
            seed_whole_file_target(
                t,
                node,
                node_map,
                blocked_files,
                visited,
                queue,
                reached_mods,
            );
        }
    }
}

fn collect_requirement_footprint(
    direct_targets: &[String],
    node_map: &HashMap<&str, &IrNode>,
    blocked_files: Option<&HashSet<&str>>,
) -> (Vec<String>, Vec<RequirementSymbolSummary>) {
    let mut visited: HashSet<DownNode> = HashSet::new();
    let mut queue: VecDeque<DownNode> = VecDeque::new();
    let mut reached_mods: HashSet<String> = HashSet::new();
    let mut reached_syms: HashMap<String, HashSet<String>> = HashMap::new();

    seed_requirement_targets(
        direct_targets,
        node_map,
        blocked_files,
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
                blocked_files,
                &mut visited,
                &mut queue,
                &mut reached_mods,
                &mut reached_syms,
            ),
            DownNode::BarrelLookup(f, ident) => step_downward_barrel(
                &f,
                &ident,
                node_map,
                blocked_files,
                &mut visited,
                &mut queue,
                &mut reached_mods,
            ),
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
