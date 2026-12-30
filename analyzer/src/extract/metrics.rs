use crate::ir::{FlagRef, IrSymbol, Language, NodeRole, ProtectedAspect, SymbolKind};
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};
use std::path::{Component, Path, PathBuf};
use tree_sitter::Node;

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct ExtractedModule {
    pub language: Language,
    pub role: NodeRole,
    pub impl_cost: u64,
    pub surface: u64,
    pub raw_imports: Vec<String>,
    pub raw_runtime_imports: Vec<String>,
    pub raw_star_reexports: Vec<String>,
    pub flag_refs: Vec<FlagRef>,
    pub protected_aspects: Vec<ProtectedAspect>,
    pub is_entrypoint_hint: bool,
    pub symbols: Vec<IrSymbol>,
    pub top_level_refs: Vec<String>,
    pub top_level_external_refs: Vec<String>,
}

#[derive(Default)]
pub(crate) struct WalkStats {
    pub concrete_bodies: u64,
    pub port_decls: u64,
    pub schema_decls: u64,
    pub forwarding_wrappers: u64,
    pub branch_points: u64,
    pub exported_surface: u64,
    pub imports: BTreeSet<String>,
    pub runtime_imports: BTreeSet<String>,
    pub star_reexports: BTreeSet<String>,
    pub has_value_imports: bool,
    pub flag_refs: Vec<FlagRef>,
    pub protected_aspects: BTreeSet<ProtectedAspect>,
    pub has_main_fn: bool,
}

pub(crate) struct RawSymbol {
    pub name: String,
    pub kind: SymbolKind,
    pub exported: bool,
    pub cyclomatic: u64,
    pub cognitive: u64,
    pub identifiers: BTreeSet<String>,
    pub byte_range: Option<(usize, usize)>,
}

pub fn detect_language(path: &str) -> Option<Language> {
    let lower = path.to_ascii_lowercase();
    if lower.ends_with(".ts") || lower.ends_with(".tsx") {
        Some(Language::Typescript)
    } else if lower.ends_with(".rs") {
        Some(Language::Rust)
    } else if lower.ends_with(".py") {
        Some(Language::Python)
    } else {
        None
    }
}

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
    if lines.len() > 4 {
        return false;
    }
    let joined = lines.join(" ");
    !joined.contains("if ")
        && !joined.contains("for ")
        && !joined.contains("while ")
        && !joined.contains("match ")
        && (joined.contains("self.") || joined.contains("this.") || joined.contains("inner."))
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
            let is_else_if = node.parent().is_some_and(|p| p.kind() == "else_clause");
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

pub(crate) fn collect_identifiers(node: Node<'_>, src: &[u8], out: &mut BTreeSet<String>) {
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

pub(crate) fn finalize_module(
    lang: Language,
    stats: WalkStats,
    symbols: Vec<IrSymbol>,
    top_level_refs: Vec<String>,
    top_level_external_refs: Vec<String>,
) -> ExtractedModule {
    let role = if stats.forwarding_wrappers > 0
        && stats.forwarding_wrappers >= stats.concrete_bodies
        && stats.branch_points == 0
    {
        NodeRole::Port
    } else if stats.port_decls > 0 && stats.concrete_bodies == 0 && stats.branch_points == 0 {
        if lang == Language::Typescript && !stats.has_value_imports {
            NodeRole::Schema
        } else {
            NodeRole::Port
        }
    } else if stats.schema_decls > 0 && stats.concrete_bodies == 0 && stats.branch_points == 0 {
        NodeRole::Schema
    } else {
        NodeRole::Concrete
    };

    let impl_cost =
        (1 + stats.concrete_bodies + stats.port_decls + stats.schema_decls + stats.branch_points)
            .max(1);
    let surface = stats.exported_surface.max(1);

    ExtractedModule {
        language: lang,
        role,
        impl_cost,
        surface,
        raw_imports: stats.imports.into_iter().collect(),
        raw_runtime_imports: stats.runtime_imports.into_iter().collect(),
        raw_star_reexports: stats.star_reexports.into_iter().collect(),
        flag_refs: stats.flag_refs,
        protected_aspects: stats.protected_aspects.into_iter().collect(),
        is_entrypoint_hint: stats.has_main_fn,
        symbols,
        top_level_refs,
        top_level_external_refs,
    }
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
