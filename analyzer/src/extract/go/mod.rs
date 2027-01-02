pub mod resolve;
pub use guard_resolve::GoProject;

use crate::extract::metrics::{
    ExtractedModule, RawTypeDecl, WalkStats, add_param_surface, collect_type_refs,
    detect_flag_call, finalize_module, node_text, record_common_ast_node, strip_quotes,
};
use crate::extract::symbols::{
    RawSymbol, collect_identifiers, count_cognitive, count_decisions, finalize_symbols,
};
use crate::ir::{Language, SymbolKind};
use anyhow::{Context, Result};
use std::cell::RefCell;
use std::collections::BTreeSet;
use tree_sitter::{Node, Parser};

thread_local! {
    static GO_PARSER: RefCell<Option<Parser>> = const { RefCell::new(None) };
}

pub(crate) fn parse_go(path: &str, source: &str) -> Result<Option<ExtractedModule>> {
    if has_go_build_ignore(source) {
        return Ok(None);
    }

    let tree = GO_PARSER.with(|cell| -> Result<tree_sitter::Tree> {
        let mut opt = cell.borrow_mut();
        if opt.is_none() {
            let mut p = Parser::new();
            p.set_language(&tree_sitter_go::LANGUAGE.into())
                .context("failed to load Go grammar")?;
            *opt = Some(p);
        }
        opt.as_mut()
            .unwrap()
            .parse(source, None)
            .with_context(|| format!("tree-sitter failed to parse {path}"))
    })?;

    let mut stats = WalkStats::default();
    walk_go(tree.root_node(), source.as_bytes(), &mut stats);

    let mut raw_syms = Vec::new();
    collect_go_symbols(tree.root_node(), source.as_bytes(), &mut raw_syms);
    if stats.declared_idents.is_empty()
        && !stats.has_init_fn
        && stats.imports.is_empty()
        && raw_syms.is_empty()
    {
        return Ok(None);
    }

    let (symbols, top_refs, top_ext_refs) =
        finalize_symbols(path, tree.root_node(), source.as_bytes(), raw_syms);

    Ok(Some(finalize_module(
        Language::Go,
        stats,
        symbols,
        top_refs,
        top_ext_refs,
    )))
}

fn has_go_build_ignore(source: &str) -> bool {
    for line in source.lines() {
        let trimmed = line.trim();
        if trimmed.is_empty() {
            continue;
        }
        if !trimmed.starts_with("//") {
            break;
        }
        if let Some(expr) = trimmed.strip_prefix("//go:build ") {
            if expr.trim() == "ignore" {
                return true;
            }
        } else if let Some(expr) = trimmed.strip_prefix("// +build ") {
            if expr.split_whitespace().any(|tok| tok == "ignore") {
                return true;
            }
        }
    }
    false
}

pub(crate) fn is_go_exported(name: &str) -> bool {
    name.chars().next().is_some_and(char::is_uppercase)
}

fn walk_go(node: Node<'_>, src: &[u8], stats: &mut WalkStats) {
    record_common_ast_node(node, src, stats);
    match node.kind() {
        "package_clause" => visit_go_package(node, src, stats),
        "import_spec" => visit_go_import(node, src, stats),
        "type_spec" | "type_alias" => visit_go_type(node, src, stats),
        "var_spec" | "const_spec" => visit_go_top_binding(node, src, stats),
        "function_declaration" => visit_go_fn(node, src, stats),
        "method_declaration" => visit_go_method(node, src, stats),
        "call_expression" => detect_flag_call(node, src, stats),
        _ => {}
    }
    let mut cursor = node.walk();
    for child in node.children(&mut cursor) {
        walk_go(child, src, stats);
    }
}

fn visit_go_package(node: Node<'_>, src: &[u8], stats: &mut WalkStats) {
    let mut cursor = node.walk();
    for child in node.children(&mut cursor) {
        if child.kind() == "package_identifier" {
            let pkg = node_text(child, src).trim();
            if !pkg.is_empty() {
                stats.package_name = Some(pkg.to_string());
            }
            break;
        }
    }
}

fn visit_go_import(node: Node<'_>, src: &[u8], stats: &mut WalkStats) {
    let Some(path_node) = node.child_by_field_name("path") else {
        return;
    };
    let path = strip_quotes(node_text(path_node, src));
    if path.is_empty() {
        return;
    }
    let is_blank = node
        .child_by_field_name("name")
        .is_some_and(|n| node_text(n, src).trim() == "_");
    let raw = if is_blank {
        format!("_ {path}")
    } else {
        path
    };
    stats.imports.insert(raw.clone());
    stats.runtime_imports.insert(raw);
}

fn visit_go_type(node: Node<'_>, src: &[u8], stats: &mut WalkStats) {
    let Some(name_node) = node.child_by_field_name("name") else {
        return;
    };
    let name = node_text(name_node, src).trim();
    if !name.is_empty() {
        stats.declared_idents.insert(name.to_string());
    }
    let exported = is_go_exported(name);
    let type_node = node.child_by_field_name("type");
    let surface = if type_node.is_some_and(|t| t.kind() == "interface_type") {
        stats.port_decls += 1;
        1 + type_node.map_or(0, |t| t.named_child_count() as u64)
    } else {
        stats.schema_decls += 1;
        1 + type_node
            .and_then(|t| t.child_by_field_name("fields"))
            .map_or(0, |f| f.named_child_count() as u64)
    };
    if exported {
        stats.exported_surface += surface;
        let mut refs = BTreeSet::new();
        collect_type_refs(node, src, &mut refs);
        refs.remove(name);
        stats.raw_type_decls.push(RawTypeDecl {
            name: name.to_string(),
            surface,
            refs,
        });
    }
}

fn is_top_level_go_decl(mut node: Node<'_>) -> bool {
    while let Some(parent) = node.parent() {
        match parent.kind() {
            "source_file" => return true,
            "var_declaration" | "const_declaration" | "var_spec_list" | "const_spec_list" => {
                node = parent;
            }
            _ => return false,
        }
    }
    false
}

fn visit_go_top_binding(node: Node<'_>, src: &[u8], stats: &mut WalkStats) {
    if !is_top_level_go_decl(node) {
        return;
    }
    let mut cursor = node.walk();
    for child in node.children_by_field_name("name", &mut cursor) {
        let name = node_text(child, src).trim();
        if !name.is_empty() && name != "_" {
            stats.declared_idents.insert(name.to_string());
            if is_go_exported(name) {
                stats.exported_surface += 1;
            }
        }
    }
}

fn visit_go_fn(node: Node<'_>, src: &[u8], stats: &mut WalkStats) {
    let name = node
        .child_by_field_name("name")
        .map(|n| node_text(n, src))
        .unwrap_or("");
    if !name.is_empty() {
        stats.declared_idents.insert(name.to_string());
    }
    if name == "main" && stats.package_name.as_deref() == Some("main") {
        stats.has_main_fn = true;
    }
    if name == "init" {
        stats.has_init_fn = true;
    }
    if is_go_exported(name) {
        stats.exported_surface += 1;
        add_param_surface(node, stats);
    }
    stats.concrete_bodies += 1;
}

fn visit_go_method(node: Node<'_>, src: &[u8], stats: &mut WalkStats) {
    let name = node
        .child_by_field_name("name")
        .map(|n| node_text(n, src))
        .unwrap_or("");
    if !name.is_empty() {
        stats.declared_idents.insert(name.to_string());
    }
    if is_go_exported(name) {
        stats.exported_surface += 1;
        add_param_surface(node, stats);
    }
    if is_go_tiny_forwarder(node, src) {
        stats.forwarding_wrappers += 1;
    } else {
        stats.concrete_bodies += 1;
    }
}

fn extract_go_receiver_var<'a>(node: Node<'_>, src: &'a [u8]) -> Option<&'a str> {
    let recv = node.child_by_field_name("receiver")?;
    let mut cursor = recv.walk();
    for child in recv.children(&mut cursor) {
        if child.kind() == "parameter_declaration" {
            if let Some(name_node) = child.child_by_field_name("name") {
                let name = node_text(name_node, src).trim();
                if !name.is_empty() && name != "_" {
                    return Some(name);
                }
            }
        }
    }
    None
}

fn is_go_tiny_forwarder(node: Node<'_>, src: &[u8]) -> bool {
    let Some(recv_var) = extract_go_receiver_var(node, src) else {
        return false;
    };
    let Some(body) = node.child_by_field_name("body") else {
        return false;
    };
    let text = node_text(body, src);
    let lines: Vec<&str> = text
        .lines()
        .map(str::trim)
        .filter(|l| !l.is_empty() && !l.starts_with("//") && *l != "{" && *l != "}")
        .collect();
    if lines.len() != 1 {
        return false;
    }
    let stmt = lines[0];
    if stmt.contains("if ")
        || stmt.contains("for ")
        || stmt.contains("switch ")
        || stmt.contains("select ")
        || stmt.contains("go ")
        || stmt.contains("defer ")
    {
        return false;
    }
    let prefix = format!("{recv_var}.");
    let Some(after_recv) = stmt.split(&prefix).nth(1) else {
        return false;
    };
    let before_call = after_recv.split('(').next().unwrap_or("");
    after_recv.contains('(') && before_call.contains('.')
}

fn extract_first_type_ident(node: Node<'_>, src: &[u8]) -> Option<String> {
    if node.kind() == "type_identifier" {
        let t = node_text(node, src).trim();
        if !t.is_empty() {
            return Some(t.to_string());
        }
    }
    let mut cursor = node.walk();
    for child in node.children(&mut cursor) {
        if let Some(found) = extract_first_type_ident(child, src) {
            return Some(found);
        }
    }
    None
}

fn extract_go_receiver_type(node: Node<'_>, src: &[u8]) -> Option<String> {
    let recv = node.child_by_field_name("receiver")?;
    extract_first_type_ident(recv, src)
}

fn collect_go_symbols(root: Node<'_>, src: &[u8], out: &mut Vec<RawSymbol>) {
    let mut cursor = root.walk();
    for child in root.children(&mut cursor) {
        match child.kind() {
            "function_declaration" => {
                let name = child
                    .child_by_field_name("name")
                    .map(|n| node_text(n, src))
                    .unwrap_or("");
                let exported = is_go_exported(name) || name == "main" || name == "init";
                push_go_symbol(child, src, SymbolKind::Function, None, exported, out);
            }
            "method_declaration" => {
                let name = child
                    .child_by_field_name("name")
                    .map(|n| node_text(n, src))
                    .unwrap_or("");
                let exported = is_go_exported(name);
                let prefix = extract_go_receiver_type(child, src).map(|t| format!("{t}."));
                push_go_symbol(
                    child,
                    src,
                    SymbolKind::Method,
                    prefix.as_deref(),
                    exported,
                    out,
                );
            }
            _ => {}
        }
    }
}

fn push_go_symbol(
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
    for field in ["receiver", "parameters", "result", "body"] {
        if let Some(sub) = node.child_by_field_name(field) {
            collect_identifiers(sub, src, &mut idents);
        }
    }
    out.push(RawSymbol {
        name,
        kind,
        exported,
        is_test: false,
        cyclomatic: 1 + count_decisions(node),
        cognitive: count_cognitive(node, 0),
        identifiers: idents,
        byte_range: Some((node.start_byte(), node.end_byte())),
    });
}
