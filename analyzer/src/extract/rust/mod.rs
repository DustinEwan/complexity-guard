pub mod resolve;

use crate::extract::metrics::{
    ExtractedModule, RawTypeDecl, WalkStats, add_param_surface, collect_type_refs,
    detect_flag_call, finalize_module, is_tiny_forwarder, node_text, record_common_ast_node,
};
use crate::extract::symbols::{RawSymbol, finalize_symbols, push_named_symbol};
use crate::ir::{Language, ProtectedAspect, SymbolKind};
use anyhow::{Context, Result};
use std::collections::BTreeSet;
use tree_sitter::{Node, Parser};

pub(crate) fn parse_rust(path: &str, source: &str) -> Result<ExtractedModule> {
    let mut parser = Parser::new();
    parser
        .set_language(&tree_sitter_rust::LANGUAGE.into())
        .context("failed to load Rust grammar")?;
    let tree = parser
        .parse(source, None)
        .with_context(|| format!("tree-sitter failed to parse {path}"))?;

    let mut stats = WalkStats::default();
    walk_rust(tree.root_node(), source.as_bytes(), &mut stats);

    let mut raw_syms = Vec::new();
    collect_rust_symbols(tree.root_node(), source.as_bytes(), &mut raw_syms);
    let (symbols, top_refs, top_ext_refs) =
        finalize_symbols(path, tree.root_node(), source.as_bytes(), raw_syms);

    Ok(finalize_module(
        Language::Rust,
        stats,
        symbols,
        top_refs,
        top_ext_refs,
    ))
}

fn walk_rust(node: Node<'_>, src: &[u8], stats: &mut WalkStats) {
    record_common_ast_node(node, src, stats);
    match node.kind() {
        "use_declaration" => visit_rust_use(node, src, stats),
        "mod_item" => visit_rust_mod(node, src, stats),
        "trait_item" => {
            stats.port_decls += 1;
            add_rust_pub_body_surface(node, src, stats);
        }
        "struct_item" | "enum_item" | "type_item" => {
            add_rust_pub_body_surface(node, src, stats);
            stats.schema_decls += 1;
        }
        "function_item" => visit_rust_fn(node, src, stats),
        "unsafe_block" => {
            stats.protected_aspects.insert(ProtectedAspect::Perf);
        }
        "call_expression" => detect_flag_call(node, src, stats),
        "type_identifier" | "scoped_type_identifier" => visit_rust_type_id(node, src, stats),
        _ => {}
    }
    let mut cursor = node.walk();
    for child in node.children(&mut cursor) {
        walk_rust(child, src, stats);
    }
}

fn has_rust_pub(node: Node<'_>, src: &[u8]) -> bool {
    let mut cursor = node.walk();
    for child in node.children(&mut cursor) {
        if child.kind() == "visibility_modifier" && node_text(child, src).starts_with("pub") {
            return true;
        }
    }
    false
}

fn visit_rust_use(node: Node<'_>, src: &[u8], stats: &mut WalkStats) {
    let cleaned = node_text(node, src)
        .trim_start_matches("pub ")
        .trim_start_matches("pub(crate) ")
        .trim_start_matches("use ")
        .trim_end_matches(';')
        .trim();
    if !cleaned.is_empty() {
        if node_text(node, src).trim_start().starts_with("pub use ") && cleaned.ends_with("::*") {
            stats.star_reexports.insert(cleaned.to_string());
        }
        stats.imports.insert(cleaned.to_string());
        stats.runtime_imports.insert(cleaned.to_string());
    }
}

fn visit_rust_mod(node: Node<'_>, src: &[u8], stats: &mut WalkStats) {
    if node_text(node, src).trim_end().ends_with(';') {
        if let Some(name) = node.child_by_field_name("name") {
            let dep = format!("mod::{}", node_text(name, src));
            stats.imports.insert(dep.clone());
            stats.runtime_imports.insert(dep);
        }
    }
}

fn add_rust_pub_body_surface(node: Node<'_>, src: &[u8], stats: &mut WalkStats) {
    if has_rust_pub(node, src) {
        let body_members = node
            .child_by_field_name("body")
            .map_or(0, |b| b.named_child_count() as u64);
        let surface = 1 + body_members;
        stats.exported_surface += surface;
        if let Some(name_node) = node.child_by_field_name("name") {
            let name = node_text(name_node, src).trim();
            if !name.is_empty() {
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
    }
}

fn visit_rust_fn(node: Node<'_>, src: &[u8], stats: &mut WalkStats) {
    if let Some(name) = node.child_by_field_name("name") {
        if node_text(name, src) == "main" {
            stats.has_main_fn = true;
        }
    }
    if is_tiny_forwarder(node_text(node, src)) {
        stats.forwarding_wrappers += 1;
    } else {
        stats.concrete_bodies += 1;
    }
    if has_rust_pub(node, src) {
        stats.exported_surface += 1;
        add_param_surface(node, stats);
    }
}

fn visit_rust_type_id(node: Node<'_>, src: &[u8], stats: &mut WalkStats) {
    let t = node_text(node, src);
    if t.contains("Mutex") || t.contains("RwLock") || t.contains("Atomic") || t.contains("Arc") {
        stats.protected_aspects.insert(ProtectedAspect::Concurrency);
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
