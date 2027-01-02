mod req;

pub use req::query_requirements;

use crate::ir::map::{ComplexityMap, glob_matches};
use crate::ir::schema::spec::ResolvedSpec;
use crate::engine::query::req::matching_requirement_ids;
use crate::engine::trace::{TraceContext, short_ident};
use crate::ir::{ComplexityIr, IrNode, QueryReport, SymbolQueryMatch};
use anyhow::{Result, bail};
use std::collections::{BTreeSet, HashMap, HashSet};

/// Max symbols traced by `query_symbols_guarded` before requiring explicit `--force`.
/// Prevents runaway repo-wide queries like `cx query --target '**' --all` from spending
/// minutes tracing tens of thousands of symbols when `cx triage` or a narrower glob was meant.
pub const QUERY_TRACE_GUARD_LIMIT: usize = 500;

pub fn query_symbols(
    ir: &ComplexityIr,
    spec: &ResolvedSpec,
    map: &ComplexityMap,
    query: &str,
    req_filter: Option<&str>,
    limit: usize,
    include_fuzzy: bool,
) -> QueryReport {
    query_symbols_guarded(ir, spec, map, query, req_filter, limit, include_fuzzy, true)
        .expect("force=true query_symbols_guarded never returns a guard error")
}

#[allow(clippy::too_many_arguments)]
pub fn query_symbols_guarded(
    ir: &ComplexityIr,
    spec: &ResolvedSpec,
    map: &ComplexityMap,
    query: &str,
    req_filter: Option<&str>,
    limit: usize,
    include_fuzzy: bool,
    force: bool,
) -> Result<QueryReport> {
    let q_trimmed = query.trim();
    if q_trimmed.is_empty() {
        return Ok(QueryReport {
            query: query.to_string(),
            total_matches: 0,
            matches: Vec::new(),
        });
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

    let total_unfiltered = ranked.len();
    let trace_count = if matched_reqs.is_none() {
        total_unfiltered.min(limit)
    } else {
        total_unfiltered
    };
    if !force && trace_count > QUERY_TRACE_GUARD_LIMIT {
        bail!(
            "Refusing to trace {trace_count} symbols for --target '{q_trimmed}' (safety limit is {QUERY_TRACE_GUARD_LIMIT}).\n\
             Tracing thousands of symbols across the full graph is slow and rarely needed.\n\
             Instead, narrow the query (e.g. `cx query --target \"<pkg>/**\"` or `--limit 50`), \
             use `cx triage .` (or `cx analyze . --json`) for repo-wide complexity summaries, \
             or pass `--force` to run the full trace anyway."
        );
    }

    let resolved_map = map.resolve_for_roots(&ir.roots);
    let node_map: HashMap<&str, &IrNode> = ir.nodes.iter().map(|n| (n.id.as_str(), n)).collect();
    let trace_ctx = TraceContext::build(ir, spec, resolved_map.as_ref());
    let to_trace: Vec<_> = if matched_reqs.is_none() {
        ranked.into_iter().take(limit).collect()
    } else {
        ranked
    };
    let mut all_matches: Vec<SymbolQueryMatch> = Vec::new();
    for (_, _, _, node, sym) in to_trace {
        let mut trace = trace_ctx.trace(&sym.id);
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
            test_callers: trace.test_callers,
        });
    }

    let total_matches = if matched_reqs.is_none() {
        total_unfiltered
    } else {
        all_matches.len()
    };
    let matches = all_matches.into_iter().take(limit).collect();

    Ok(QueryReport {
        query: query.to_string(),
        total_matches,
        matches,
    })
}

fn rank_symbol_match(q_lower: &str, sym_id: &str, sym_name: &str) -> Option<(u8, usize)> {
    let id_lower = sym_id.to_ascii_lowercase();
    let name_lower = sym_name.to_ascii_lowercase();
    let short_lower = short_ident(sym_name).to_ascii_lowercase();

    if id_lower == q_lower || name_lower == q_lower || short_lower == q_lower {
        return Some((0, 0));
    }

    if q_lower.contains('*') {
        let pat = q_lower.trim_start_matches("./").trim_start_matches('/');
        let file_lower = id_lower.split_once("::").map_or(id_lower.as_str(), |(f, _)| f);
        if glob_matches(pat, &id_lower)
            || glob_matches(pat, file_lower)
            || glob_matches(pat, &name_lower)
        {
            return Some((1, 0));
        }
        return None;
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

pub(super) fn levenshtein(a: &str, b: &str) -> usize {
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

pub(super) fn is_subsequence(needle: &str, haystack: &str) -> bool {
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
        let top_refs: HashSet<&str> = dep_node
            .top_level_refs
            .iter()
            .map(String::as_str)
            .collect();
        for ds in &dep_node.symbols {
            let visible = ds.exported || top_refs.contains(ds.name.as_str());
            if visible && ext_set.contains(short_ident(&ds.name)) {
                out.insert(ds.id.clone());
            }
        }
    }
    out.into_iter().collect()
}
