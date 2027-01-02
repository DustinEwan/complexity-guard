use crate::ir::{FlagRef, IrSymbol, IrTypeDecl, ProtectedAspect};
use std::collections::{BTreeMap, BTreeSet};
use tree_sitter::Node;

pub(crate) struct RawTypeDecl {
    pub name: String,
    pub surface: u64,
    pub refs: BTreeSet<String>,
}

#[derive(Default)]
pub(crate) struct WalkStats {
    pub concrete_bodies: u64,
    pub port_decls: u64,
    pub schema_decls: u64,
    pub forwarding_wrappers: u64,
    pub reexports: u64,
    pub branch_points: u64,
    pub exported_surface: u64,
    pub imports: BTreeSet<String>,
    pub runtime_imports: BTreeSet<String>,
    pub star_reexports: BTreeSet<String>,
    pub direct_imports: BTreeSet<String>,
    pub has_value_imports: bool,
    pub flag_refs: Vec<FlagRef>,
    pub protected_aspects: BTreeSet<ProtectedAspect>,
    pub has_main_fn: bool,
    pub package_name: Option<String>,
    pub declared_idents: BTreeSet<String>,
    pub local_declared_idents: BTreeSet<String>,
    pub has_init_fn: bool,
    pub exported_decl_count: u64,
    pub reexport_counts: BTreeMap<String, u64>,
    pub raw_type_decls: Vec<RawTypeDecl>,
}

pub(crate) fn finalize_type_decls(raw: Vec<RawTypeDecl>, symbols: &[IrSymbol]) -> Vec<IrTypeDecl> {
    if raw.is_empty() {
        return Vec::new();
    }
    let mut by_name: BTreeMap<String, RawTypeDecl> = BTreeMap::new();
    for td in raw {
        by_name
            .entry(td.name.clone())
            .and_modify(|existing| {
                existing.surface = existing.surface.saturating_add(td.surface);
                existing.refs.extend(td.refs.iter().cloned());
            })
            .or_insert(td);
    }
    let mut local_names: BTreeSet<String> = by_name.keys().cloned().collect();
    for s in symbols {
        local_names.insert(s.name.clone());
    }
    by_name
        .into_values()
        .map(|td| {
            let local_refs = td
                .refs
                .into_iter()
                .filter(|r| r != &td.name && local_names.contains(r))
                .collect();
            IrTypeDecl {
                name: td.name,
                surface: td.surface.max(1),
                local_refs,
            }
        })
        .collect()
}

pub(crate) use guard_resolve::clean_join;

pub(crate) fn node_text<'a>(node: Node<'_>, src: &'a [u8]) -> &'a str {
    node.utf8_text(src).unwrap_or("")
}

pub(crate) fn strip_quotes(s: &str) -> String {
    s.trim()
        .trim_matches('"')
        .trim_matches('\'')
        .trim_matches('`')
        .to_string()
}

pub(crate) fn extract_first_quoted_literal(s: &str) -> Option<String> {
    for quote in ['"', '\''] {
        if let Some(start) = s.find(quote) {
            let rest = &s[start + 1..];
            if let Some(end) = rest.find(quote) {
                return Some(rest[..end].to_string());
            }
        }
    }
    None
}

pub(crate) fn collect_type_refs(node: Node<'_>, src: &[u8], out: &mut BTreeSet<String>) {
    if matches!(node.kind(), "type_identifier" | "identifier") {
        let t = node_text(node, src).trim();
        if !t.is_empty() {
            out.insert(t.to_string());
        }
    }
    let mut cursor = node.walk();
    for child in node.children(&mut cursor) {
        collect_type_refs(child, src, out);
    }
}

pub(crate) fn record_common_ast_node(node: Node<'_>, src: &[u8], stats: &mut WalkStats) {
    let kind = node.kind();
    if matches!(kind, "comment" | "line_comment" | "block_comment") {
        check_comment_protection(node_text(node, src), &mut stats.protected_aspects);
    }
    if is_decision_node(kind) {
        stats.branch_points += 1;
    }
}

fn check_comment_protection(comment_text: &str, out: &mut BTreeSet<ProtectedAspect>) {
    let lower = comment_text.to_ascii_lowercase();
    if lower.contains("@cx-protect:") || lower.contains("cx-protect:") {
        if lower.contains("perf") {
            out.insert(ProtectedAspect::Perf);
        }
        if lower.contains("fault_tolerance") || lower.contains("fault-tolerance") {
            out.insert(ProtectedAspect::FaultTolerance);
        }
        if lower.contains("crypto") {
            out.insert(ProtectedAspect::Crypto);
        }
        if lower.contains("concurrency") {
            out.insert(ProtectedAspect::Concurrency);
        }
    }
}

pub(crate) fn add_param_surface(node: Node<'_>, stats: &mut WalkStats) {
    if let Some(params) = node.child_by_field_name("parameters") {
        stats.exported_surface += params.named_child_count() as u64;
    }
}

pub(crate) fn is_tiny_forwarder(text: &str) -> bool {
    let lines: Vec<&str> = text
        .lines()
        .map(str::trim)
        .filter(|l| !l.is_empty() && !l.starts_with("//") && !l.starts_with('#'))
        .collect();
    if lines.len() > 5 {
        return false;
    }
    let joined = lines.join(" ");
    !joined.contains("if ")
        && !joined.contains("for ")
        && !joined.contains("while ")
        && !joined.contains("match ")
        && (joined.contains("self.")
            || joined.contains("this.")
            || joined.contains("inner.")
            || joined.contains("return new "))
}

pub(crate) fn detect_flag_call(node: Node<'_>, src: &[u8], stats: &mut WalkStats) {
    let Some(func_node) = node.child_by_field_name("function") else {
        return;
    };
    let func_text = node_text(func_node, src);
    let callee = func_text
        .rsplit(['.', ':'])
        .next()
        .unwrap_or(func_text)
        .trim()
        .to_ascii_lowercase();
    let is_flag_fn = matches!(
        callee.as_str(),
        "is_enabled" | "isenabled" | "feature_flag" | "featureflag" | "flag_enabled" | "get_flag"
    );
    if !is_flag_fn {
        return;
    }
    let Some(args_node) = node.child_by_field_name("arguments") else {
        return;
    };
    if let Some(flag_name) = extract_first_quoted_literal(node_text(args_node, src)) {
        if !flag_name.is_empty() {
            stats.flag_refs.push(FlagRef {
                name: flag_name,
                branch_cost: 3,
            });
        }
    }
}

pub(crate) fn is_decision_node(kind: &str) -> bool {
    matches!(
        kind,
        "if_statement"
            | "if_expression"
            | "for_statement"
            | "for_in_statement"
            | "for_expression"
            | "for_range_loop"
            | "while_statement"
            | "while_expression"
            | "do_statement"
            | "loop_expression"
            | "switch_case"
            | "case_statement"
            | "match_arm"
            | "case_clause"
            | "expression_case"
            | "type_case"
            | "communication_case"
            | "catch_clause"
            | "except_clause"
            | "ternary_expression"
            | "conditional_expression"
    )
}
