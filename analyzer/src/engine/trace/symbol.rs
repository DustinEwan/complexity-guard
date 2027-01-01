use super::{ActiveAnchor, record_shorter_chain, short_ident};
use crate::ir::{ComplexityIr, IrNode};
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet, VecDeque};

/// O(1) reverse symbol lookup tables eliminating per-BFS linear scans of symbols and refs.
pub(super) struct ReverseSymIndex<'a> {
    intra_callers: HashMap<(&'a str, &'a str), Vec<&'a str>>,
    ext_ref_syms: HashMap<(&'a str, &'a str), Vec<&'a str>>,
    ext_ref_files: HashMap<&'a str, Vec<&'a str>>,
    rev_dep_sets: HashMap<&'a str, HashSet<&'a str>>,
    star_reexporters: HashMap<&'a str, Vec<&'a str>>,
    barrel_ref_files: HashMap<&'a str, Vec<&'a str>>,
    empty_sym_callers: HashMap<&'a str, Vec<&'a str>>,
    escapes: HashSet<(&'a str, &'a str)>,
}

pub(super) fn build_reverse_sym_index<'a>(ir: &'a ComplexityIr) -> ReverseSymIndex<'a> {
    let mut idx = ReverseSymIndex {
        intra_callers: HashMap::new(),
        ext_ref_syms: HashMap::new(),
        ext_ref_files: HashMap::new(),
        rev_dep_sets: HashMap::new(),
        star_reexporters: HashMap::new(),
        barrel_ref_files: HashMap::new(),
        empty_sym_callers: HashMap::new(),
        escapes: HashSet::new(),
    };
    for node in &ir.nodes {
        record_node_reverse_edges(node, &mut idx);
        record_node_reverse_syms(node, &mut idx);
    }
    idx
}

fn record_node_reverse_edges<'a>(node: &'a IrNode, idx: &mut ReverseSymIndex<'a>) {
    let file_id = node.id.as_str();
    let is_empty = node.symbols.is_empty();
    for dep in &node.deps {
        let d = dep.as_str();
        idx.rev_dep_sets.entry(d).or_default().insert(file_id);
        if is_empty {
            idx.empty_sym_callers.entry(d).or_default().push(file_id);
        }
    }
    for sr in &node.star_reexports {
        idx.star_reexporters
            .entry(sr.as_str())
            .or_default()
            .push(file_id);
    }
    if node.is_reexport_barrel
        || !node.star_reexports.is_empty()
        || !node.reexport_targets.is_empty()
    {
        for er in &node.top_level_external_refs {
            idx.barrel_ref_files
                .entry(er.as_str())
                .or_default()
                .push(file_id);
        }
    }
}

fn record_node_reverse_syms<'a>(node: &'a IrNode, idx: &mut ReverseSymIndex<'a>) {
    let file_id = node.id.as_str();
    let top_refs: HashSet<&str> = node.top_level_refs.iter().map(String::as_str).collect();
    let mut file_ext_idents: HashSet<&'a str> = HashSet::new();
    for s in &node.symbols {
        let sname = s.name.as_str();
        if s.exported || top_refs.contains(sname) {
            idx.escapes.insert((file_id, sname));
        }
        for lr in &s.local_refs {
            idx.intra_callers
                .entry((file_id, lr.as_str()))
                .or_default()
                .push(sname);
        }
        for er in &s.external_refs {
            let er_s = er.as_str();
            idx.ext_ref_syms.entry((file_id, er_s)).or_default().push(sname);
            if file_ext_idents.insert(er_s) {
                idx.ext_ref_files.entry(er_s).or_default().push(file_id);
            }
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum SymTraceNode<'a> {
    Sym(&'a str, &'a str),
    Barrel(&'a str, &'a str),
}

impl<'a> SymTraceNode<'a> {
    fn label(self) -> String {
        match self {
            Self::Sym(f, s) => format!("{f}::{s}"),
            Self::Barrel(f, _) => f.to_string(),
        }
    }

    fn file_id(self) -> &'a str {
        match self {
            Self::Sym(f, _) | Self::Barrel(f, _) => f,
        }
    }
}

#[allow(clippy::too_many_arguments)]
pub(super) fn trace_symbol_grouped<'a>(
    start_file: &'a str,
    start_sym: &'a str,
    reachable_from_roots: bool,
    rev_deps: &HashMap<&'a str, Vec<&'a str>>,
    sym_idx: &ReverseSymIndex<'a>,
    anchors: &HashMap<&str, Vec<ActiveAnchor<'_>>>,
    total_active_reqs: usize,
    req_paths: &mut BTreeMap<String, Vec<Vec<String>>>,
    unattributed: &mut BTreeSet<String>,
) {
    let start = SymTraceNode::Sym(start_file, start_sym);

    if let Some(file_anchors) = anchors.get(start_file) {
        let start_label = start.label();
        for a in file_anchors {
            // Only inherit a file-level mapping when the symbol itself is reachable;
            // dead unexported symbols inside a live mapped file must not claim direct mapping.
            let matches_anchor = if a.is_symbol {
                a.target == start_label
            } else {
                reachable_from_roots
            };
            if matches_anchor {
                for &req in &a.reqs {
                    req_paths.entry(req.to_string()).or_default().push(Vec::new());
                }
            }
        }
    }

    let direct = collect_direct_sym_callers(start, start_file, start_sym, rev_deps, sym_idx);
    for caller in direct {
        let reached = bfs_symbol_reqs_from(
            caller,
            start,
            rev_deps,
            sym_idx,
            anchors,
            total_active_reqs,
        );
        if reached.is_empty() {
            unattributed.insert(caller.label());
        } else {
            for (req, path) in reached {
                req_paths.entry(req).or_default().push(path);
            }
        }
    }
}

fn reconstruct_sym_chain<'a>(
    start: SymTraceNode<'a>,
    end: SymTraceNode<'a>,
    parent: &HashMap<SymTraceNode<'a>, SymTraceNode<'a>>,
) -> Vec<String> {
    let mut chain = vec![end.label()];
    let mut cur = end;
    while cur != start {
        let Some(&prev) = parent.get(&cur) else {
            break;
        };
        chain.push(prev.label());
        cur = prev;
    }
    chain.reverse();
    chain
}

fn record_sym_trace_anchors<'a>(
    start: SymTraceNode<'a>,
    cur: SymTraceNode<'a>,
    parent: &HashMap<SymTraceNode<'a>, SymTraceNode<'a>>,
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

#[allow(clippy::too_many_arguments)]
fn enqueue_cross_file_symbol_callers<'a>(
    cur: SymTraceNode<'a>,
    file_id: &'a str,
    ident: &'a str,
    rev_deps: &HashMap<&'a str, Vec<&'a str>>,
    sym_idx: &ReverseSymIndex<'a>,
    visited: &mut HashSet<SymTraceNode<'a>>,
    parent: &mut HashMap<SymTraceNode<'a>, SymTraceNode<'a>>,
    queue: &mut VecDeque<SymTraceNode<'a>>,
) {
    let Some(caller_files) = rev_deps.get(file_id) else {
        return;
    };
    let Some(rev_set) = sym_idx.rev_dep_sets.get(file_id) else {
        return;
    };
    enqueue_matching_sym_callers(
        cur,
        ident,
        caller_files,
        rev_set,
        sym_idx,
        visited,
        parent,
        queue,
    );
    enqueue_forwarding_barrel_callers(cur, file_id, ident, rev_set, sym_idx, visited, parent, queue);
}

#[allow(clippy::too_many_arguments)]
fn enqueue_matching_sym_callers<'a>(
    cur: SymTraceNode<'a>,
    ident: &'a str,
    caller_files: &[&'a str],
    rev_set: &HashSet<&'a str>,
    sym_idx: &ReverseSymIndex<'a>,
    visited: &mut HashSet<SymTraceNode<'a>>,
    parent: &mut HashMap<SymTraceNode<'a>, SymTraceNode<'a>>,
    queue: &mut VecDeque<SymTraceNode<'a>>,
) {
    let Some(ref_files) = sym_idx.ext_ref_files.get(ident) else {
        return;
    };
    if ref_files.len() < caller_files.len() {
        for &cf in ref_files {
            if rev_set.contains(cf) {
                enqueue_caller_syms(cur, cf, ident, sym_idx, visited, parent, queue);
            }
        }
    } else {
        for &cf in caller_files {
            enqueue_caller_syms(cur, cf, ident, sym_idx, visited, parent, queue);
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn enqueue_forwarding_barrel_callers<'a>(
    cur: SymTraceNode<'a>,
    file_id: &'a str,
    ident: &'a str,
    rev_set: &HashSet<&'a str>,
    sym_idx: &ReverseSymIndex<'a>,
    visited: &mut HashSet<SymTraceNode<'a>>,
    parent: &mut HashMap<SymTraceNode<'a>, SymTraceNode<'a>>,
    queue: &mut VecDeque<SymTraceNode<'a>>,
) {
    if let Some(star_files) = sym_idx.star_reexporters.get(file_id) {
        for &cf in star_files {
            enqueue_barrel_caller(cur, cf, ident, visited, parent, queue);
        }
    }
    if let Some(b_files) = sym_idx.barrel_ref_files.get(ident) {
        for &cf in b_files {
            if rev_set.contains(cf) && !sym_idx.ext_ref_syms.contains_key(&(cf, ident)) {
                enqueue_barrel_caller(cur, cf, ident, visited, parent, queue);
            }
        }
    }
    if let Some(empty_files) = sym_idx.empty_sym_callers.get(file_id) {
        for &cf in empty_files {
            enqueue_barrel_caller(cur, cf, ident, visited, parent, queue);
        }
    }
}

fn enqueue_caller_syms<'a>(
    cur: SymTraceNode<'a>,
    caller_file: &'a str,
    ident: &'a str,
    sym_idx: &ReverseSymIndex<'a>,
    visited: &mut HashSet<SymTraceNode<'a>>,
    parent: &mut HashMap<SymTraceNode<'a>, SymTraceNode<'a>>,
    queue: &mut VecDeque<SymTraceNode<'a>>,
) {
    let Some(callers) = sym_idx.ext_ref_syms.get(&(caller_file, ident)) else {
        return;
    };
    for &cs_name in callers {
        let next = SymTraceNode::Sym(caller_file, cs_name);
        if visited.insert(next) {
            parent.insert(next, cur);
            queue.push_back(next);
        }
    }
}

fn enqueue_barrel_caller<'a>(
    cur: SymTraceNode<'a>,
    caller_file: &'a str,
    ident: &'a str,
    visited: &mut HashSet<SymTraceNode<'a>>,
    parent: &mut HashMap<SymTraceNode<'a>, SymTraceNode<'a>>,
    queue: &mut VecDeque<SymTraceNode<'a>>,
) {
    let next = SymTraceNode::Barrel(caller_file, ident);
    if visited.insert(next) {
        parent.insert(next, cur);
        queue.push_back(next);
    }
}

fn enqueue_intra_file_callers<'a>(
    cur: SymTraceNode<'a>,
    file_id: &'a str,
    sym_name: &'a str,
    sym_idx: &ReverseSymIndex<'a>,
    visited: &mut HashSet<SymTraceNode<'a>>,
    parent: &mut HashMap<SymTraceNode<'a>, SymTraceNode<'a>>,
    queue: &mut VecDeque<SymTraceNode<'a>>,
) {
    let Some(callers) = sym_idx.intra_callers.get(&(file_id, sym_name)) else {
        return;
    };
    for &caller_name in callers {
        let next = SymTraceNode::Sym(file_id, caller_name);
        if visited.insert(next) {
            parent.insert(next, cur);
            queue.push_back(next);
        }
    }
}

fn collect_direct_sym_callers<'a>(
    start: SymTraceNode<'a>,
    file_id: &'a str,
    sym_name: &'a str,
    rev_deps: &HashMap<&'a str, Vec<&'a str>>,
    sym_idx: &ReverseSymIndex<'a>,
) -> Vec<SymTraceNode<'a>> {
    let mut visited: HashSet<SymTraceNode<'a>> = HashSet::from([start]);
    let mut parent: HashMap<SymTraceNode<'a>, SymTraceNode<'a>> = HashMap::new();
    let mut queue: VecDeque<SymTraceNode<'a>> = VecDeque::new();

    enqueue_intra_file_callers(start, file_id, sym_name, sym_idx, &mut visited, &mut parent, &mut queue);
    if sym_idx.escapes.contains(&(file_id, sym_name)) {
        enqueue_cross_file_symbol_callers(
            start,
            file_id,
            short_ident(sym_name),
            rev_deps,
            sym_idx,
            &mut visited,
            &mut parent,
            &mut queue,
        );
    }
    queue.into_iter().collect()
}

fn bfs_symbol_reqs_from<'a>(
    seed: SymTraceNode<'a>,
    exclude: SymTraceNode<'a>,
    rev_deps: &HashMap<&'a str, Vec<&'a str>>,
    sym_idx: &ReverseSymIndex<'a>,
    anchors: &HashMap<&str, Vec<ActiveAnchor<'_>>>,
    total_active_reqs: usize,
) -> BTreeMap<String, Vec<String>> {
    let mut best: BTreeMap<String, Vec<String>> = BTreeMap::new();
    let mut visited: HashSet<SymTraceNode<'a>> = HashSet::from([exclude, seed]);
    let mut parent: HashMap<SymTraceNode<'a>, SymTraceNode<'a>> = HashMap::new();
    let mut queue: VecDeque<SymTraceNode<'a>> = VecDeque::from([seed]);

    while let Some(cur) = queue.pop_front() {
        record_sym_trace_anchors(seed, cur, &parent, anchors, &mut best);
        if total_active_reqs > 0 && best.len() >= total_active_reqs {
            break;
        }
        match cur {
            SymTraceNode::Sym(file_id, sym_name) => {
                enqueue_intra_file_callers(
                    cur,
                    file_id,
                    sym_name,
                    sym_idx,
                    &mut visited,
                    &mut parent,
                    &mut queue,
                );
                if sym_idx.escapes.contains(&(file_id, sym_name)) {
                    enqueue_cross_file_symbol_callers(
                        cur,
                        file_id,
                        short_ident(sym_name),
                        rev_deps,
                        sym_idx,
                        &mut visited,
                        &mut parent,
                        &mut queue,
                    );
                }
            }
            SymTraceNode::Barrel(file_id, ident) => {
                enqueue_cross_file_symbol_callers(
                    cur,
                    file_id,
                    ident,
                    rev_deps,
                    sym_idx,
                    &mut visited,
                    &mut parent,
                    &mut queue,
                );
            }
        }
    }
    best
}
