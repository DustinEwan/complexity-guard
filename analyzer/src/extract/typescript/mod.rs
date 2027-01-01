pub mod jsonc;
pub mod project;
mod symbols;

use crate::extract::metrics::{
    ExtractedModule, RawTypeDecl, WalkStats, add_param_surface, clean_join, collect_type_refs,
    detect_flag_call, extract_first_quoted_literal, finalize_module, is_tiny_forwarder, node_text,
    record_common_ast_node, strip_quotes,
};
use crate::extract::symbols::finalize_symbols;
use crate::extract::typescript::project::TsProject;
use crate::extract::typescript::symbols::collect_ts_symbols;
use crate::ir::Language;
use anyhow::{Context, Result};
use std::cell::RefCell;
use std::collections::BTreeSet;
use std::path::Path;
use tree_sitter::{Node, Parser};

thread_local! {
    static TS_PARSER: RefCell<Option<Parser>> = const { RefCell::new(None) };
    static TSX_PARSER: RefCell<Option<Parser>> = const { RefCell::new(None) };
}

fn parse_ts_tree(path: &str, source: &str) -> Result<tree_sitter::Tree> {
    let lower = path.to_ascii_lowercase();
    let is_tsx = lower.ends_with(".tsx") || lower.ends_with(".jsx") || lower.ends_with(".js");
    let slot = if is_tsx { &TSX_PARSER } else { &TS_PARSER };
    slot.with(|cell| {
        let mut opt = cell.borrow_mut();
        if opt.is_none() {
            let mut p = Parser::new();
            if is_tsx {
                p.set_language(&tree_sitter_typescript::LANGUAGE_TSX.into())
                    .context("failed to load TSX grammar")?;
            } else {
                p.set_language(&tree_sitter_typescript::LANGUAGE_TYPESCRIPT.into())
                    .context("failed to load TypeScript grammar")?;
            }
            *opt = Some(p);
        }
        opt.as_mut()
            .unwrap()
            .parse(source, None)
            .with_context(|| format!("tree-sitter failed to parse {path}"))
    })
}

pub(crate) fn parse_typescript(
    path: &str,
    source: &str,
    in_test_file: bool,
) -> Result<ExtractedModule> {
    let tree = parse_ts_tree(path, source)?;

    let mut stats = WalkStats::default();
    walk_ts(tree.root_node(), source.as_bytes(), &mut stats);

    let mut raw_syms = Vec::new();
    collect_ts_symbols(
        tree.root_node(),
        source.as_bytes(),
        false,
        in_test_file,
        &mut raw_syms,
    );
    let (symbols, top_refs, top_ext_refs) =
        finalize_symbols(path, tree.root_node(), source.as_bytes(), raw_syms);

    Ok(finalize_module(
        Language::Typescript,
        stats,
        symbols,
        top_refs,
        top_ext_refs,
    ))
}

fn walk_ts(node: Node<'_>, src: &[u8], stats: &mut WalkStats) {
    record_common_ast_node(node, src, stats);
    match node.kind() {
        "import_statement" | "export_statement" => visit_ts_import_export(node, src, stats),
        "interface_declaration" => visit_ts_interface(node, src, stats),
        "type_alias_declaration" => visit_ts_type_alias(node, src, stats),
        "function_declaration" | "method_definition" => visit_ts_fn_or_method(node, src, stats),
        "arrow_function" | "function_expression" => {
            stats.concrete_bodies += 1;
            add_param_surface(node, stats);
        }
        "class_declaration" => stats.concrete_bodies += 2,
        "call_expression" => {
            detect_dynamic_ts_import(node, src, stats);
            detect_flag_call(node, src, stats);
        }
        _ => {}
    }
    let mut cursor = node.walk();
    for child in node.children(&mut cursor) {
        walk_ts(child, src, stats);
    }
}

fn detect_dynamic_ts_import(node: Node<'_>, src: &[u8], stats: &mut WalkStats) {
    let Some(func) = node.child_by_field_name("function") else {
        return;
    };
    let is_dynamic_or_require =
        func.kind() == "import" || (func.kind() == "identifier" && node_text(func, src) == "require");
    if !is_dynamic_or_require {
        return;
    }
    let Some(args) = node.child_by_field_name("arguments") else {
        return;
    };
    if let Some(raw) = extract_first_quoted_literal(node_text(args, src)) {
        if !raw.is_empty() {
            stats.imports.insert(raw.clone());
            stats.direct_imports.insert(raw.clone());
            stats.runtime_imports.insert(raw);
            stats.has_value_imports = true;
        }
    }
}

fn visit_ts_import_export(node: Node<'_>, src: &[u8], stats: &mut WalkStats) {
    if let Some(source_node) = node.child_by_field_name("source") {
        let raw = strip_quotes(node_text(source_node, src));
        if !raw.is_empty() {
            let trimmed = node_text(node, src).trim_start();
            let is_type_only =
                trimmed.starts_with("import type ") || trimmed.starts_with("export type ");
            stats.imports.insert(raw.clone());
            if node.kind() == "export_statement" {
                record_ts_reexport(node, src, &raw, trimmed, stats);
            } else {
                stats.direct_imports.insert(raw.clone());
            }
            if !is_type_only {
                stats.runtime_imports.insert(raw);
                if node.kind() == "import_statement" {
                    stats.has_value_imports = true;
                }
            }
        }
    } else if node.kind() == "export_statement" {
        record_ts_exported_decls(node, src, stats);
    }
    if node.kind() == "export_statement" {
        stats.exported_surface += count_ts_export_items(node);
    }
}

fn record_ts_reexport(
    node: Node<'_>,
    src: &[u8],
    raw: &str,
    trimmed: &str,
    stats: &mut WalkStats,
) {
    stats.reexports += 1;
    let is_star = trimmed.starts_with("export *");
    if is_star {
        stats.star_reexports.insert(raw.to_string());
    }
    let count = if is_star {
        u64::MAX
    } else {
        collect_ts_reexported_names(node, src, &mut stats.declared_idents)
    };
    stats
        .reexport_counts
        .entry(raw.to_string())
        .and_modify(|cur| *cur = cur.saturating_add(count))
        .or_insert(count);
    stats.exported_decl_count = stats.exported_decl_count.saturating_add(count.min(1000));
}

fn collect_ts_reexported_names(
    node: Node<'_>,
    src: &[u8],
    declared: &mut BTreeSet<String>,
) -> u64 {
    let mut count = 0u64;
    let mut cursor = node.walk();
    for child in node.children(&mut cursor) {
        if child.kind() != "export_clause" {
            continue;
        }
        let mut clause_cursor = child.walk();
        for spec in child.children(&mut clause_cursor) {
            if spec.kind() != "export_specifier" {
                continue;
            }
            count += 1;
            let exported = spec
                .child_by_field_name("alias")
                .or_else(|| spec.child_by_field_name("name"));
            if let Some(name_node) = exported {
                let text = node_text(name_node, src).trim();
                if !text.is_empty() {
                    declared.insert(text.to_string());
                }
            }
        }
    }
    count.max(1)
}

fn record_ts_exported_decls(node: Node<'_>, src: &[u8], stats: &mut WalkStats) {
    let mut cursor = node.walk();
    for child in node.children(&mut cursor) {
        match child.kind() {
            "function_declaration"
            | "class_declaration"
            | "interface_declaration"
            | "type_alias_declaration"
            | "enum_declaration" => record_named_ts_export(child, src, stats),
            "lexical_declaration" | "variable_declaration" => {
                let mut vcur = child.walk();
                for decl in child.children(&mut vcur) {
                    if decl.kind() == "variable_declarator" {
                        record_named_ts_export(decl, src, stats);
                    }
                }
            }
            _ => {}
        }
    }
}

fn record_named_ts_export(node: Node<'_>, src: &[u8], stats: &mut WalkStats) {
    if let Some(name) = node.child_by_field_name("name") {
        let text = node_text(name, src).trim();
        if !text.is_empty() {
            stats.declared_idents.insert(text.to_string());
            stats.local_declared_idents.insert(text.to_string());
            stats.exported_decl_count += 1;
        }
    }
}

fn count_ts_export_items(node: Node<'_>) -> u64 {
    let mut cursor = node.walk();
    for child in node.children(&mut cursor) {
        if child.kind() == "export_clause" {
            let mut clause_cursor = child.walk();
            let specs = child
                .children(&mut clause_cursor)
                .filter(|c| c.kind() == "export_specifier")
                .count() as u64;
            return specs.max(1);
        }
    }
    1
}

fn visit_ts_interface(node: Node<'_>, src: &[u8], stats: &mut WalkStats) {
    let mut has_methods = false;
    let mut members = 0u64;
    let mut cursor = node.walk();
    for child in node.children(&mut cursor) {
        if matches!(child.kind(), "interface_body" | "object_type") {
            members += child.named_child_count() as u64;
            has_methods |= has_child_kind(child, "method_signature");
        }
    }
    stats.exported_surface += members;
    if has_methods {
        stats.port_decls += 1;
    } else {
        stats.schema_decls += 1;
    }
    record_ts_exported_type_decl(node, src, members.max(1), stats);
}

fn has_child_kind(node: Node<'_>, target: &str) -> bool {
    let mut cursor = node.walk();
    node.children(&mut cursor).any(|c| c.kind() == target)
}

fn visit_ts_type_alias(node: Node<'_>, src: &[u8], stats: &mut WalkStats) {
    stats.schema_decls += 1;
    let mut members = 0u64;
    let mut cursor = node.walk();
    for child in node.children(&mut cursor) {
        if child.kind() == "object_type" {
            members += child.named_child_count() as u64;
        }
    }
    stats.exported_surface += members;
    record_ts_exported_type_decl(node, src, members.max(1), stats);
}

fn record_ts_exported_type_decl(
    node: Node<'_>,
    src: &[u8],
    surface: u64,
    stats: &mut WalkStats,
) {
    if !node.parent().is_some_and(|p| p.kind() == "export_statement") {
        return;
    }
    let Some(name_node) = node.child_by_field_name("name") else {
        return;
    };
    let name = node_text(name_node, src).trim();
    if name.is_empty() {
        return;
    }
    let mut refs = BTreeSet::new();
    collect_type_refs(node, src, &mut refs);
    refs.remove(name);
    stats.raw_type_decls.push(RawTypeDecl {
        name: name.to_string(),
        surface,
        refs,
    });
}

fn visit_ts_fn_or_method(node: Node<'_>, src: &[u8], stats: &mut WalkStats) {
    let name = node
        .child_by_field_name("name")
        .map(|n| node_text(n, src))
        .unwrap_or("");
    if name != "constructor" && is_tiny_forwarder(node_text(node, src)) {
        stats.forwarding_wrappers += 1;
    } else {
        stats.concrete_bodies += 1;
    }
    add_param_surface(node, stats);
}

pub(crate) fn resolve_ts_import(
    from_id: &str,
    parent: &Path,
    raw: &str,
    all_ids: &BTreeSet<String>,
    ts_project: &TsProject,
    resolved: &mut BTreeSet<String>,
) {
    if raw.starts_with('.') {
        let base = clean_join(parent, raw);
        try_insert_ts_base(from_id, &base, all_ids, resolved);
        return;
    }
    for base in ts_project.resolve_non_relative_bases(raw) {
        let normalized = clean_join(Path::new(""), &base);
        if try_insert_ts_base(from_id, &normalized, all_ids, resolved) {
            return;
        }
    }
}

fn try_insert_ts_base(
    from_id: &str,
    base: &str,
    all_ids: &BTreeSet<String>,
    resolved: &mut BTreeSet<String>,
) -> bool {
    if all_ids.contains(base) && base != from_id {
        resolved.insert(base.to_string());
        return true;
    }
    let stripped = base
        .strip_suffix(".js")
        .or_else(|| base.strip_suffix(".jsx"))
        .or_else(|| base.strip_suffix(".mjs"))
        .or_else(|| base.strip_suffix(".cjs"))
        .unwrap_or(base);
    let exts = [".ts", ".tsx", ".js", ".jsx", ".mjs", ".cjs"];
    for ext in exts {
        let candidate = format!("{stripped}{ext}");
        if all_ids.contains(&candidate) && candidate != from_id {
            resolved.insert(candidate);
            return true;
        }
    }
    for ext in exts {
        let candidate = format!("{stripped}/index{ext}");
        if all_ids.contains(&candidate) && candidate != from_id {
            resolved.insert(candidate);
            return true;
        }
    }
    if all_ids.contains(stripped) && stripped != from_id {
        resolved.insert(stripped.to_string());
        return true;
    }
    false
}
