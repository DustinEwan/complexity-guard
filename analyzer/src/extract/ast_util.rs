use crate::extract::metrics::WalkStats;
use crate::ir::{FlagRef, ProtectedAspect};
use std::collections::BTreeSet;
use std::path::{Component, Path, PathBuf};
use tree_sitter::Node;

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

pub(crate) fn clean_join(base: &Path, rel: &str) -> String {
    let joined = if base.as_os_str().is_empty() {
        PathBuf::from(rel)
    } else {
        base.join(rel)
    };
    let mut parts: Vec<String> = Vec::new();
    for comp in joined.components() {
        match comp {
            Component::CurDir => {}
            Component::ParentDir => {
                parts.pop();
            }
            Component::Normal(os) => parts.push(os.to_string_lossy().into_owned()),
            Component::RootDir | Component::Prefix(_) => {}
        }
    }
    parts.join("/")
}
