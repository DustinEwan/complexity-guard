mod symbol;

use crate::ir::map::ComplexityMap;
use crate::ir::schema::spec::ResolvedSpec;
use crate::engine::detect::live_symbols_in_node;
use crate::engine::graph::reachable_nodes;
use crate::engine::trace::symbol::{
    ReverseSymIndex, build_reverse_sym_index, trace_symbol_grouped,
};
use crate::engine::traceability::is_locally_active;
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
    let resolved_map = map.resolve_for_roots(&ir.roots);
    TraceContext::build(ir, spec, resolved_map.as_ref()).trace(target)
}

pub(crate) fn short_ident(sym_name: &str) -> &str {
    sym_name
        .rsplit_once("::")
        .or_else(|| sym_name.rsplit_once('.'))
        .map_or(sym_name, |(_, tail)| tail)
}

/// Reusable pre-indexed reverse-graph context shared across multi-symbol queries
/// (`cx query --target`) so reverse indexes are built once instead of per match.
pub(crate) struct TraceContext<'a> {
    spec: &'a ResolvedSpec,
    node_map: HashMap<&'a str, &'a IrNode>,
    reachable_mods: HashSet<String>,
    mapped_targets: HashSet<&'a str>,
    anchors: HashMap<&'a str, Vec<ActiveAnchor<'a>>>,
    total_active_reqs: usize,
    rev_deps: HashMap<&'a str, Vec<&'a str>>,
    sym_idx: ReverseSymIndex<'a>,
    test_rev_deps: HashMap<&'a str, Vec<&'a IrNode>>,
}

impl<'a> TraceContext<'a> {
    pub(crate) fn build(
        ir: &'a ComplexityIr,
        spec: &'a ResolvedSpec,
        map: &'a ComplexityMap,
    ) -> Self {
        let node_map: HashMap<&str, &IrNode> = ir.nodes.iter().map(|n| (n.id.as_str(), n)).collect();
        let reachable_mods = reachable_nodes(ir);
        let mapped_targets: HashSet<&str> = map.mappings.iter().map(|m| m.target.as_str()).collect();
        let (anchors, total_active_reqs) = collect_active_anchors(spec, map);
        let rev_deps = build_reverse_module_deps(ir);
        let sym_idx = build_reverse_sym_index(ir);
        let test_rev_deps = build_test_reverse_deps(ir);
        Self {
            spec,
            node_map,
            reachable_mods,
            mapped_targets,
            anchors,
            total_active_reqs,
            rev_deps,
            sym_idx,
            test_rev_deps,
        }
    }

    pub(crate) fn trace(&self, target: &str) -> TraceReport {
        let (file_id, sym_opt) = target
            .split_once("::")
            .map_or((target, None), |(f, s)| (f, Some(s)));
        let Some((&file_key, &node)) = self.node_map.get_key_value(file_id) else {
            return empty_trace(target);
        };
        let sym_key = match sym_opt {
            None => None,
            Some(sym_name) => {
                let Some(sym) = node.symbols.iter().find(|s| s.name == sym_name) else {
                    return empty_trace(target);
                };
                Some(sym.name.as_str())
            }
        };

        let reachable_from_roots = match sym_key {
            None => self.reachable_mods.contains(file_key),
            Some(sn) => {
                self.reachable_mods.contains(file_key)
                    && live_symbols_in_node(node, &self.mapped_targets).contains(sn)
            }
        };

        let mut req_paths: BTreeMap<String, Vec<Vec<String>>> = BTreeMap::new();
        let mut unattributed_callers: BTreeSet<String> = BTreeSet::new();

        match sym_key {
            None => trace_module_grouped(
                file_key,
                &self.rev_deps,
                &self.anchors,
                &mut req_paths,
                &mut unattributed_callers,
            ),
            Some(sn) => trace_symbol_grouped(
                file_key,
                sn,
                reachable_from_roots,
                &self.rev_deps,
                &self.sym_idx,
                &self.anchors,
                self.total_active_reqs,
                &mut req_paths,
                &mut unattributed_callers,
            ),
        }

        let test_callers = collect_test_callers(node, sym_key, &self.test_rev_deps);

        let requirements = req_paths
            .into_iter()
            .map(|(req_id, mut via_paths)| {
                via_paths.sort_by(|a, b| (a.len(), a).cmp(&(b.len(), b)));
                via_paths.dedup();
                let summary = self
                    .spec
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
            test_callers,
        }
    }
}

fn empty_trace(target: &str) -> TraceReport {
    TraceReport {
        target: target.to_string(),
        exists: false,
        reachable_from_roots: false,
        requirements: Vec::new(),
        unattributed_callers: Vec::new(),
        test_callers: Vec::new(),
    }
}

fn build_test_reverse_deps<'a>(ir: &'a ComplexityIr) -> HashMap<&'a str, Vec<&'a IrNode>> {
    let mut rev: HashMap<&'a str, Vec<&'a IrNode>> = HashMap::new();
    for tn in &ir.test_nodes {
        for dep in &tn.deps {
            rev.entry(dep.as_str()).or_default().push(tn);
        }
    }
    rev
}

fn collect_test_callers(
    node: &IrNode,
    sym_key: Option<&str>,
    test_rev_deps: &HashMap<&str, Vec<&IrNode>>,
) -> Vec<String> {
    let mut callers: BTreeSet<String> = BTreeSet::new();
    let Some(sn) = sym_key else {
        if let Some(tests) = test_rev_deps.get(node.id.as_str()) {
            for tn in tests {
                callers.insert(tn.id.clone());
            }
        }
        return callers.into_iter().collect();
    };
    let short = short_ident(sn);

    // Co-located test symbols inside the same file (e.g. Rust `#[cfg(test)] mod tests`)
    for s in &node.symbols {
        if s.is_test
            && (s.local_refs.iter().any(|r| r == sn || r == short)
                || s.external_refs.iter().any(|r| r == short))
        {
            callers.insert(format!("{}::{}", node.id, s.name));
        }
    }

    // Stratified test files depending on `node`
    if let Some(tests) = test_rev_deps.get(node.id.as_str()) {
        for tn in tests {
            let mut matched_sym = false;
            for ts in &tn.symbols {
                if ts.external_refs.iter().any(|r| r == short)
                    || ts.local_refs.iter().any(|r| r == sn || r == short)
                {
                    callers.insert(format!("{}::{}", tn.id, ts.name));
                    matched_sym = true;
                }
            }
            if !matched_sym
                && (tn.top_level_external_refs.iter().any(|r| r == short)
                    || tn.top_level_refs.iter().any(|r| r == sn || r == short))
            {
                callers.insert(tn.id.clone());
            }
        }
    }
    callers.into_iter().collect()
}

pub(super) struct ActiveAnchor<'a> {
    pub(super) target: &'a str,
    pub(super) is_symbol: bool,
    pub(super) reqs: Vec<&'a str>,
}

fn collect_active_anchors<'a>(
    spec: &'a ResolvedSpec,
    map: &'a ComplexityMap,
) -> (HashMap<&'a str, Vec<ActiveAnchor<'a>>>, usize) {
    let delegated_ids = map.delegated_ids();
    let mut by_file: HashMap<&'a str, Vec<ActiveAnchor<'a>>> = HashMap::new();
    let mut distinct_reqs: HashSet<&'a str> = HashSet::new();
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
        distinct_reqs.extend(active_reqs.iter().copied());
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
    (by_file, distinct_reqs.len())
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

pub(super) fn record_shorter_chain(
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
