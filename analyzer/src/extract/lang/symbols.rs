use super::{extract_first_quoted_literal, has_rust_pub, node_text};
use crate::ir::{IrSymbol, Language, SymbolKind};
use std::collections::{BTreeMap, BTreeSet};
use tree_sitter::Node;

fn is_decision_node(kind: &str) -> bool {
    matches!(
        kind,
        "if_statement"
            | "if_expression"
            | "for_statement"
            | "for_in_statement"
            | "for_expression"
            | "while_statement"
            | "while_expression"
            | "loop_expression"
            | "switch_case"
            | "match_arm"
            | "case_clause"
            | "catch_clause"
            | "except_clause"
            | "ternary_expression"
            | "conditional_expression"
    )
}

fn count_decisions(node: Node<'_>) -> u64 {
    let mut total = if is_decision_node(node.kind()) { 1 } else { 0 };
    let mut cursor = node.walk();
    for child in node.children(&mut cursor) {
        total += count_decisions(child);
    }
    total
}

/// Nesting-weighted cognitive complexity:
/// * Control-flow structures (`if`, loops, `catch`/`except`, ternaries, and `match`/`switch`
///   as a single dispatch unit) add `1 + nesting` and increment nesting for their bodies.
/// * `else if` / `elif` chains add `+1` without compounding nesting depth.
fn count_cognitive(node: Node<'_>, nesting: u64) -> u64 {
    let kind = node.kind();
    let (added, next_nesting) = match kind {
        "elif_clause" => (1, nesting + 1),
        "if_statement" | "if_expression" => {
            // Avoid double-nesting `else if` chains (parent is `else_clause`).
            let is_else_if = node
                .parent()
                .is_some_and(|p| p.kind() == "else_clause");
            if is_else_if {
                (1, nesting)
            } else {
                (1 + nesting, nesting + 1)
            }
        }
        "for_statement"
        | "for_in_statement"
        | "for_expression"
        | "while_statement"
        | "while_expression"
        | "loop_expression"
        | "catch_clause"
        | "except_clause"
        | "ternary_expression"
        | "conditional_expression"
        | "switch_statement"
        | "match_expression"
        | "match_statement" => (1 + nesting, nesting + 1),
        _ => (0, nesting),
    };

    let mut total = added;
    let mut cursor = node.walk();
    for child in node.children(&mut cursor) {
        total += count_cognitive(child, next_nesting);
    }
    total
}

fn collect_identifiers(node: Node<'_>, src: &[u8], out: &mut BTreeSet<String>) {
    if matches!(
        node.kind(),
        "identifier"
            | "property_identifier"
            | "field_identifier"
            | "shorthand_property_identifier"
            | "jsx_identifier"
    ) {
        let t = node_text(node, src);
        if !t.is_empty() {
            out.insert(t.to_string());
        }
    } else if node.kind() == "attribute_item" {
        // Recognize Rust attribute function references like `#[serde(default = "default_code_weight")]`.
        if let Some(lit) = extract_first_quoted_literal(node_text(node, src)) {
            if !lit.is_empty() {
                out.insert(lit);
            }
        }
    }
    let mut cursor = node.walk();
    for child in node.children(&mut cursor) {
        collect_identifiers(child, src, out);
    }
}

struct RawSymbol {
    name: String,
    kind: SymbolKind,
    exported: bool,
    cyclomatic: u64,
    cognitive: u64,
    identifiers: BTreeSet<String>,
    byte_range: Option<(usize, usize)>,
}

fn short_symbol_name(name: &str) -> &str {
    name.rsplit_once("::")
        .or_else(|| name.rsplit_once('.'))
        .map_or(name, |(_, tail)| tail)
}

pub(super) fn extract_symbols(
    path: &str,
    root: Node<'_>,
    src: &[u8],
    lang: Language,
) -> (Vec<IrSymbol>, Vec<String>, Vec<String>) {
    let mut raw_syms: Vec<RawSymbol> = Vec::new();
    collect_top_level_symbols(root, src, lang, false, &mut raw_syms);

    // Deduplicate by symbol name (keeping max complexity if overloaded/duplicated).
    let mut by_name: BTreeMap<String, RawSymbol> = BTreeMap::new();
    for s in raw_syms {
        by_name
            .entry(s.name.clone())
            .and_modify(|existing| {
                existing.exported |= s.exported;
                existing.cyclomatic = existing.cyclomatic.max(s.cyclomatic);
                existing.cognitive = existing.cognitive.max(s.cognitive);
                existing.identifiers.extend(s.identifiers.iter().cloned());
            })
            .or_insert(s);
    }

    // Map both full names (`Foo.bar`, `Foo::bar`) and short method names (`bar`) to full symbol names.
    let mut ident_to_syms: BTreeMap<String, Vec<String>> = BTreeMap::new();
    for name in by_name.keys() {
        ident_to_syms
            .entry(name.clone())
            .or_default()
            .push(name.clone());
        let short = short_symbol_name(name);
        if short != name {
            ident_to_syms
                .entry(short.to_string())
                .or_default()
                .push(name.clone());
        }
    }

    let ranges: Vec<(usize, usize)> = by_name.values().filter_map(|s| s.byte_range).collect();

    // Collect identifiers referenced outside function/method bodies (module init, exports,
    // dispatch tables, class field initializers) for both local liveness and cross-file trace.
    let mut top_idents = BTreeSet::new();
    collect_outside_ranges(root, src, &ranges, &mut top_idents);
    let mut top_level_refs: BTreeSet<String> = BTreeSet::new();
    let mut top_level_external_refs: Vec<String> = Vec::new();
    for id in top_idents {
        if let Some(matched) = ident_to_syms.get(&id) {
            top_level_refs.extend(matched.iter().cloned());
        } else {
            top_level_external_refs.push(id);
        }
    }

    let symbols: Vec<IrSymbol> = by_name
        .into_values()
        .map(|s| {
            let mut local_refs: BTreeSet<String> = BTreeSet::new();
            let mut external_refs: Vec<String> = Vec::new();
            for id in s.identifiers {
                if let Some(matched) = ident_to_syms.get(&id) {
                    for target in matched {
                        if target != &s.name {
                            local_refs.insert(target.clone());
                        }
                    }
                } else {
                    external_refs.push(id);
                }
            }
            IrSymbol {
                id: format!("{path}::{}", s.name),
                name: s.name,
                kind: s.kind,
                exported: s.exported,
                cyclomatic: s.cyclomatic,
                cognitive: s.cognitive,
                local_refs: local_refs.into_iter().collect(),
                external_refs,
            }
        })
        .collect();

    (
        symbols,
        top_level_refs.into_iter().collect(),
        top_level_external_refs,
    )
}

fn collect_outside_ranges(
    node: Node<'_>,
    src: &[u8],
    ranges: &[(usize, usize)],
    out: &mut BTreeSet<String>,
) {
    let start = node.start_byte();
    let end = node.end_byte();
    if ranges.iter().any(|&(rs, re)| start >= rs && end <= re) {
        return;
    }
    if matches!(
        node.kind(),
        "identifier"
            | "property_identifier"
            | "field_identifier"
            | "shorthand_property_identifier"
            | "jsx_identifier"
    ) {
        let t = node_text(node, src);
        if !t.is_empty() {
            out.insert(t.to_string());
        }
    } else if node.kind() == "attribute_item" {
        // Recognize Rust attribute function references like `#[serde(default = "default_code_weight")]`.
        if let Some(lit) = extract_first_quoted_literal(node_text(node, src)) {
            if !lit.is_empty() {
                out.insert(lit);
            }
        }
    }
    let mut cursor = node.walk();
    for child in node.children(&mut cursor) {
        collect_outside_ranges(child, src, ranges, out);
    }
}

fn push_named_symbol(
    node: Node<'_>,
    src: &[u8],
    kind: SymbolKind,
    prefix: Option<&str>,
    exported: bool,
    out: &mut Vec<RawSymbol>,
) {
    let Some(name_node) = node.child_by_field_name("name") else {
        return;
    };
    let raw_name = node_text(name_node, src);
    let name = match prefix {
        Some(p) => format!("{p}{raw_name}"),
        None => raw_name.to_string(),
    };
    let mut idents = BTreeSet::new();
    if let Some(body) = node.child_by_field_name("body") {
        collect_identifiers(body, src, &mut idents);
    }
    out.push(RawSymbol {
        name,
        kind,
        exported,
        cyclomatic: 1 + count_decisions(node),
        cognitive: count_cognitive(node, 0),
        identifiers: idents,
        byte_range: Some((node.start_byte(), node.end_byte())),
    });
}

fn collect_top_level_symbols(
    node: Node<'_>,
    src: &[u8],
    lang: Language,
    parent_exported: bool,
    out: &mut Vec<RawSymbol>,
) {
    match lang {
        Language::Typescript => collect_ts_symbols(node, src, parent_exported, out),
        Language::Rust => collect_rust_symbols(node, src, out),
        Language::Python => collect_python_symbols(node, src, parent_exported, out),
    }
}

fn collect_ts_symbols(
    node: Node<'_>,
    src: &[u8],
    parent_exported: bool,
    out: &mut Vec<RawSymbol>,
) {
    match node.kind() {
        "program" => {
            let mut cursor = node.walk();
            for child in node.children(&mut cursor) {
                collect_ts_symbols(child, src, false, out);
            }
        }
        "export_statement" => {
            let mut cursor = node.walk();
            for child in node.children(&mut cursor) {
                collect_ts_symbols(child, src, true, out);
            }
        }
        "function_declaration" => {
            push_named_symbol(node, src, SymbolKind::Function, None, parent_exported, out);
        }
        "class_declaration" => collect_ts_class_symbols(node, src, parent_exported, out),
        "lexical_declaration" | "variable_declaration" => {
            collect_ts_var_fns(node, src, parent_exported, out);
        }
        _ => {}
    }
}

fn collect_ts_class_symbols(
    node: Node<'_>,
    src: &[u8],
    parent_exported: bool,
    out: &mut Vec<RawSymbol>,
) {
    let Some(name_node) = node.child_by_field_name("name") else {
        return;
    };
    let class_name = node_text(name_node, src).to_string();
    let mut class_idents = BTreeSet::new();
    let mut cursor = node.walk();
    for child in node.children(&mut cursor) {
        if child.kind() == "class_heritage" {
            collect_identifiers(child, src, &mut class_idents);
        } else if child.kind() == "class_body" {
            collect_ts_class_methods(child, src, &class_name, parent_exported, out);
        }
    }
    out.push(RawSymbol {
        name: class_name,
        kind: SymbolKind::Class,
        exported: parent_exported,
        cyclomatic: 1,
        cognitive: 0,
        identifiers: class_idents,
        byte_range: None,
    });
}

fn collect_ts_class_methods(
    body: Node<'_>,
    src: &[u8],
    class_name: &str,
    class_exported: bool,
    out: &mut Vec<RawSymbol>,
) {
    let prefix = format!("{class_name}.");
    let mut cursor = body.walk();
    for member in body.children(&mut cursor) {
        if member.kind() != "method_definition" {
            continue;
        }
        let member_text = node_text(member, src).trim_start();
        let is_private = member_text.starts_with("private ") || member_text.starts_with('#');
        let exported = class_exported && !is_private;
        push_named_symbol(member, src, SymbolKind::Method, Some(&prefix), exported, out);
    }
}

fn collect_ts_var_fns(
    node: Node<'_>,
    src: &[u8],
    parent_exported: bool,
    out: &mut Vec<RawSymbol>,
) {
    let mut cursor = node.walk();
    for child in node.children(&mut cursor) {
        if child.kind() != "variable_declarator" {
            continue;
        }
        let (Some(name_node), Some(val_node)) = (
            child.child_by_field_name("name"),
            child.child_by_field_name("value"),
        ) else {
            continue;
        };
        if !matches!(val_node.kind(), "arrow_function" | "function_expression") {
            continue;
        }
        let mut idents = BTreeSet::new();
        collect_identifiers(val_node, src, &mut idents);
        out.push(RawSymbol {
            name: node_text(name_node, src).to_string(),
            kind: SymbolKind::Function,
            exported: parent_exported,
            cyclomatic: 1 + count_decisions(val_node),
            cognitive: count_cognitive(val_node, 0),
            identifiers: idents,
            byte_range: Some((child.start_byte(), child.end_byte())),
        });
    }
}

fn is_rust_test_attr(attr: &str) -> bool {
    attr.contains("cfg(test)") || attr.contains("#[test]") || attr.contains("::test]")
}

fn collect_rust_symbols(node: Node<'_>, src: &[u8], out: &mut Vec<RawSymbol>) {
    match node.kind() {
        "source_file" | "mod_item" | "declaration_list" => {
            let mut cursor = node.walk();
            let mut next_is_test = false;
            for child in node.children(&mut cursor) {
                if child.kind() == "attribute_item" {
                    next_is_test |= is_rust_test_attr(node_text(child, src));
                    continue;
                }
                if next_is_test && matches!(child.kind(), "mod_item" | "function_item") {
                    next_is_test = false;
                    continue;
                }
                if !matches!(child.kind(), "line_comment" | "block_comment") {
                    next_is_test = false;
                }
                collect_rust_symbols(child, src, out);
            }
        }
        "function_item" => {
            let is_main = node
                .child_by_field_name("name")
                .is_some_and(|n| node_text(n, src) == "main");
            let exported = has_rust_pub(node, src) || is_main;
            push_named_symbol(node, src, SymbolKind::Function, None, exported, out);
        }
        "impl_item" => collect_rust_impl_methods(node, src, out),
        _ => {}
    }
}

fn collect_rust_impl_methods(node: Node<'_>, src: &[u8], out: &mut Vec<RawSymbol>) {
    let Some(ty_node) = node.child_by_field_name("type") else {
        return;
    };
    let raw_ty = node_text(ty_node, src);
    let clean_ty = raw_ty.split('<').next().unwrap_or(raw_ty).trim();
    if clean_ty.is_empty() {
        return;
    }
    let is_trait_impl = node.child_by_field_name("trait").is_some();
    let Some(body) = node.child_by_field_name("body") else {
        return;
    };
    let prefix = format!("{clean_ty}::");
    let mut cursor = body.walk();
    for child in body.children(&mut cursor) {
        if child.kind() == "function_item" {
            let exported = is_trait_impl || has_rust_pub(child, src);
            push_named_symbol(child, src, SymbolKind::Method, Some(&prefix), exported, out);
        }
    }
}

fn collect_python_symbols(
    node: Node<'_>,
    src: &[u8],
    parent_exported: bool,
    out: &mut Vec<RawSymbol>,
) {
    match node.kind() {
        "module" => {
            let mut cursor = node.walk();
            for child in node.children(&mut cursor) {
                collect_python_symbols(child, src, false, out);
            }
        }
        "decorated_definition" => {
            let mut cursor = node.walk();
            for child in node.children(&mut cursor) {
                if child.kind() == "function_definition" {
                    collect_python_symbols(child, src, true, out);
                }
            }
        }
        "class_definition" => collect_python_class_symbols(node, src, parent_exported, out),
        "function_definition" => {
            let name = node
                .child_by_field_name("name")
                .map(|n| node_text(n, src))
                .unwrap_or("");
            let is_dunder = name.starts_with("__") && name.ends_with("__");
            let exported = parent_exported || !name.starts_with('_') || is_dunder;
            push_named_symbol(node, src, SymbolKind::Function, None, exported, out);
        }
        _ => {}
    }
}

fn collect_python_class_symbols(
    node: Node<'_>,
    src: &[u8],
    parent_exported: bool,
    out: &mut Vec<RawSymbol>,
) {
    let Some(name_node) = node.child_by_field_name("name") else {
        return;
    };
    let class_name = node_text(name_node, src).to_string();
    let class_exported = parent_exported || !class_name.starts_with('_');
    let mut class_idents = BTreeSet::new();
    if let Some(supers) = node.child_by_field_name("superclasses") {
        collect_identifiers(supers, src, &mut class_idents);
    }
    if let Some(body) = node.child_by_field_name("body") {
        collect_python_class_methods(body, src, &class_name, class_exported, out);
    }
    out.push(RawSymbol {
        name: class_name,
        kind: SymbolKind::Class,
        exported: class_exported,
        cyclomatic: 1,
        cognitive: 0,
        identifiers: class_idents,
        byte_range: None,
    });
}

fn collect_python_class_methods(
    body: Node<'_>,
    src: &[u8],
    class_name: &str,
    class_exported: bool,
    out: &mut Vec<RawSymbol>,
) {
    let prefix = format!("{class_name}.");
    let mut cursor = body.walk();
    for stmt in body.children(&mut cursor) {
        let fn_node = if stmt.kind() == "function_definition" {
            Some(stmt)
        } else if stmt.kind() == "decorated_definition" {
            find_child_of_kind(stmt, "function_definition")
        } else {
            None
        };
        if let Some(f) = fn_node {
            let mname = f
                .child_by_field_name("name")
                .map(|n| node_text(n, src))
                .unwrap_or("");
            let is_dunder = mname.starts_with("__") && mname.ends_with("__");
            let exported = class_exported && (!mname.starts_with('_') || is_dunder);
            push_named_symbol(f, src, SymbolKind::Method, Some(&prefix), exported, out);
        }
    }
}

fn find_child_of_kind<'a>(node: Node<'a>, kind: &str) -> Option<Node<'a>> {
    let mut cursor = node.walk();
    node.children(&mut cursor).find(|c| c.kind() == kind)
}
