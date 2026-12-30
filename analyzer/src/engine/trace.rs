use crate::config::{ComplexityMap, ResolvedSpec};
use crate::engine::detect::live_symbols_in_node;
use crate::engine::traceability::is_locally_active;
use crate::engine::graph::reachable_nodes;
use crate::ir::{ComplexityIr, IrNode, RequirementAttribution, TraceReport};
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet, VecDeque};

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

pub(crate) fn short_ident(sym_name: &str) -> &str {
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
