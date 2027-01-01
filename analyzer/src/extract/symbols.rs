use crate::extract::metrics::{extract_first_quoted_literal, is_decision_node, node_text};
use crate::ir::{IrSymbol, SymbolKind};
use std::collections::{BTreeMap, BTreeSet};
use tree_sitter::Node;

pub(crate) struct RawSymbol {
    pub name: String,
    pub kind: SymbolKind,
    pub exported: bool,
    pub is_test: bool,
    pub cyclomatic: u64,
    pub cognitive: u64,
    pub identifiers: BTreeSet<String>,
    pub byte_range: Option<(usize, usize)>,
}

pub(crate) fn count_decisions(node: Node<'_>) -> u64 {
    let mut total = if is_decision_node(node.kind()) { 1 } else { 0 };
    let mut cursor = node.walk();
    for child in node.children(&mut cursor) {
        total += count_decisions(child);
    }
    total
}

pub(crate) fn count_cognitive(node: Node<'_>, nesting: u64) -> u64 {
    let kind = node.kind();
    let (added, next_nesting) = match kind {
        "elif_clause" => (1, nesting + 1),
        "if_statement" | "if_expression" => {
            let is_else_if = node.parent().is_some_and(|p| {
                p.kind() == "else_clause"
                    || (p.kind() == "if_statement"
                        && p.child_by_field_name("alternative")
                            .is_some_and(|alt| alt.id() == node.id()))
            });
            if is_else_if {
                (1, nesting)
            } else {
                (1 + nesting, nesting + 1)
            }
        }
        "for_statement"
        | "for_in_statement"
        | "for_expression"
        | "for_range_loop"
        | "while_statement"
        | "while_expression"
        | "do_statement"
        | "loop_expression"
        | "catch_clause"
        | "except_clause"
        | "ternary_expression"
        | "conditional_expression"
        | "switch_statement"
        | "expression_switch_statement"
        | "type_switch_statement"
        | "select_statement"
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

pub(crate) fn collect_identifiers(node: Node<'_>, src: &[u8], out: &mut BTreeSet<String>) {
    if matches!(
        node.kind(),
        "identifier"
            | "property_identifier"
            | "field_identifier"
            | "shorthand_property_identifier"
            | "jsx_identifier"
            | "type_identifier"
    ) {
        let t = node_text(node, src);
        if !t.is_empty() {
            out.insert(t.to_string());
        }
    } else if node.kind() == "attribute_item" {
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

pub(crate) fn push_named_symbol(
    node: Node<'_>,
    src: &[u8],
    kind: SymbolKind,
    prefix: Option<&str>,
    exported: bool,
    out: &mut Vec<RawSymbol>,
) {
    push_named_symbol_with_test(node, src, kind, prefix, exported, false, out);
}

pub(crate) fn push_named_symbol_with_test(
    node: Node<'_>,
    src: &[u8],
    kind: SymbolKind,
    prefix: Option<&str>,
    exported: bool,
    is_test: bool,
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
        is_test,
        cyclomatic: 1 + count_decisions(node),
        cognitive: count_cognitive(node, 0),
        identifiers: idents,
        byte_range: Some((node.start_byte(), node.end_byte())),
    });
}

fn short_symbol_name(name: &str) -> &str {
    name.rsplit_once("::")
        .or_else(|| name.rsplit_once('.'))
        .map_or(name, |(_, tail)| tail)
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
            | "type_identifier"
    ) {
        let t = node_text(node, src);
        if !t.is_empty() {
            out.insert(t.to_string());
        }
    } else if node.kind() == "attribute_item" {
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

pub(crate) fn finalize_symbols(
    path: &str,
    root: Node<'_>,
    src: &[u8],
    raw_syms: Vec<RawSymbol>,
) -> (Vec<IrSymbol>, Vec<String>, Vec<String>) {
    let mut by_name: BTreeMap<String, RawSymbol> = BTreeMap::new();
    for s in raw_syms {
        by_name
            .entry(s.name.clone())
            .and_modify(|existing| {
                existing.exported |= s.exported;
                existing.is_test |= s.is_test;
                existing.cyclomatic = existing.cyclomatic.max(s.cyclomatic);
                existing.cognitive = existing.cognitive.max(s.cognitive);
                existing.identifiers.extend(s.identifiers.iter().cloned());
            })
            .or_insert(s);
    }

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
    let mut top_idents = BTreeSet::new();
    collect_outside_ranges(root, src, &ranges, &mut top_idents);
    let mut top_level_refs: BTreeSet<String> = BTreeSet::new();
    let mut top_level_external_refs: Vec<String> = Vec::new();
    for id in top_idents {
        if let Some(matched) = ident_to_syms.get(&id) {
            top_level_refs.extend(matched.iter().cloned());
            if has_qualified_symbol(matched) {
                top_level_external_refs.push(id);
            }
        } else {
            top_level_external_refs.push(id);
        }
    }

    let symbols: Vec<IrSymbol> = by_name
        .into_values()
        .map(|s| build_ir_symbol(path, s, src, &ident_to_syms))
        .collect();

    (
        symbols,
        top_level_refs.into_iter().collect(),
        top_level_external_refs,
    )
}

fn has_qualified_symbol(matched: &[String]) -> bool {
    matched.iter().any(|t| short_symbol_name(t) != t)
}

fn line_number_at_byte(src: &[u8], byte_offset: usize) -> usize {
    let clamped = byte_offset.min(src.len());
    1 + src[..clamped].iter().filter(|&&b| b == b'\n').count()
}

fn build_ir_symbol(
    path: &str,
    s: RawSymbol,
    src: &[u8],
    ident_to_syms: &BTreeMap<String, Vec<String>>,
) -> IrSymbol {
    let line = s
        .byte_range
        .map_or(0, |(start, _)| line_number_at_byte(src, start));
    let mut local_refs: BTreeSet<String> = BTreeSet::new();
    let mut external_refs: Vec<String> = Vec::new();
    for id in s.identifiers {
        if let Some(matched) = ident_to_syms.get(&id) {
            for target in matched {
                if target != &s.name {
                    local_refs.insert(target.clone());
                }
            }
            // Preserve short method names in external_refs so cross-file calls to
            // another type's same-named method (e.g. `share.reserve()` inside
            // `Retention.reserve`) are never swallowed as purely local.
            if has_qualified_symbol(matched) {
                external_refs.push(id);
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
        is_test: s.is_test,
        line,
        cyclomatic: s.cyclomatic,
        cognitive: s.cognitive,
        local_refs: local_refs.into_iter().collect(),
        external_refs,
    }
}
