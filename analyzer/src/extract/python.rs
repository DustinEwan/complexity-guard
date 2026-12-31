use crate::extract::metrics::{
    ExtractedModule, WalkStats, clean_join, detect_flag_call, finalize_module, is_tiny_forwarder,
    node_text, record_common_ast_node,
};
use crate::extract::symbols::{
    RawSymbol, collect_identifiers, finalize_symbols, push_named_symbol,
};
use crate::ir::{Language, SymbolKind};
use anyhow::{Context, Result};
use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;
use tree_sitter::{Node, Parser};

thread_local! {
    static PYTHON_PARSER: RefCell<Option<Parser>> = const { RefCell::new(None) };
}

pub(crate) fn parse_python(path: &str, source: &str) -> Result<ExtractedModule> {
    let tree = PYTHON_PARSER.with(|cell| -> Result<tree_sitter::Tree> {
        let mut opt = cell.borrow_mut();
        if opt.is_none() {
            let mut p = Parser::new();
            p.set_language(&tree_sitter_python::LANGUAGE.into())
                .context("failed to load Python grammar")?;
            *opt = Some(p);
        }
        opt.as_mut()
            .unwrap()
            .parse(source, None)
            .with_context(|| format!("tree-sitter failed to parse {path}"))
    })?;

    let mut stats = WalkStats::default();
    walk_python(tree.root_node(), source.as_bytes(), &mut stats);

    let mut raw_syms = Vec::new();
    collect_python_symbols(tree.root_node(), source.as_bytes(), false, &mut raw_syms);
    let (symbols, top_refs, top_ext_refs) =
        finalize_symbols(path, tree.root_node(), source.as_bytes(), raw_syms);

    Ok(finalize_module(
        Language::Python,
        stats,
        symbols,
        top_refs,
        top_ext_refs,
    ))
}

fn walk_python(node: Node<'_>, src: &[u8], stats: &mut WalkStats) {
    record_common_ast_node(node, src, stats);
    match node.kind() {
        "import_statement" | "import_from_statement" => {
            let text = node_text(node, src).trim().to_string();
            stats.imports.insert(text.clone());
            if !is_inside_python_type_checking(node, src) {
                stats.runtime_imports.insert(text);
            }
        }
        "class_definition" => visit_python_class(node, src, stats),
        "function_definition" => visit_python_fn(node, src, stats),
        "call" => detect_flag_call(node, src, stats),
        _ => {}
    }
    let mut cursor = node.walk();
    for child in node.children(&mut cursor) {
        walk_python(child, src, stats);
    }
}

fn is_inside_python_type_checking(mut node: Node<'_>, src: &[u8]) -> bool {
    while let Some(parent) = node.parent() {
        if parent.kind() == "if_statement" {
            if let Some(cond) = parent.child_by_field_name("condition") {
                if node_text(cond, src).contains("TYPE_CHECKING") {
                    return true;
                }
            }
        }
        node = parent;
    }
    false
}

fn visit_python_class(node: Node<'_>, src: &[u8], stats: &mut WalkStats) {
    let text = node_text(node, src);
    if text.contains("(Protocol)") || text.contains("(ABC)") {
        stats.port_decls += 1;
        stats.exported_surface += 1;
    } else {
        stats.concrete_bodies += 1;
        if let Some(name) = node.child_by_field_name("name") {
            if !node_text(name, src).starts_with('_') {
                stats.exported_surface += 1;
            }
        }
    }
}

fn visit_python_fn(node: Node<'_>, src: &[u8], stats: &mut WalkStats) {
    let name = node
        .child_by_field_name("name")
        .map(|n| node_text(n, src))
        .unwrap_or("");
    if name == "main" {
        stats.has_main_fn = true;
    }
    if !name.starts_with('_') {
        stats.exported_surface += 1;
        if let Some(params) = node.child_by_field_name("parameters") {
            stats.exported_surface += params.named_child_count() as u64;
        }
    }
    let text = node_text(node, src);
    if text.contains("raise NotImplementedError") || text.trim_end().ends_with("...") {
        stats.port_decls += 1;
    } else if !name.starts_with("__") && is_tiny_forwarder(text) {
        stats.forwarding_wrappers += 1;
    } else {
        stats.concrete_bodies += 1;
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
        let before = out.len();
        collect_python_class_methods(body, src, &class_name, class_exported, &mut class_idents, out);
        let init_sym = format!("{class_name}.__init__");
        if out[before..].iter().any(|s| s.name == init_sym) {
            class_idents.insert(init_sym);
        }
    }
    out.push(RawSymbol {
        name: class_name,
        kind: SymbolKind::Class,
        exported: class_exported,
        is_test: false,
        cyclomatic: 1,
        cognitive: 0,
        identifiers: class_idents,
        byte_range: Some((node.start_byte(), node.end_byte())),
    });
}

fn collect_python_class_methods(
    body: Node<'_>,
    src: &[u8],
    class_name: &str,
    class_exported: bool,
    class_idents: &mut BTreeSet<String>,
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
        } else {
            collect_identifiers(stmt, src, class_idents);
        }
    }
}

fn find_child_of_kind<'a>(node: Node<'a>, kind: &str) -> Option<Node<'a>> {
    let mut cursor = node.walk();
    node.children(&mut cursor).find(|c| c.kind() == kind)
}

pub(crate) fn collect_python_imported_symbols<'a>(
    extracted: &BTreeMap<&'a str, &'a ExtractedModule>,
) -> BTreeSet<String> {
    let mut syms: BTreeSet<String> = BTreeSet::new();
    for m in extracted.values().filter(|m| m.language == Language::Python) {
        for raw in &m.raw_imports {
            let Some((_, rhs)) = raw.split_once(" import ") else {
                continue;
            };
            for part in rhs.split([',', '(', ')', '\n']) {
                let name = part.split(" as ").next().unwrap_or("").trim();
                if !name.is_empty() && name != "*" {
                    syms.insert(name.to_string());
                }
            }
        }
    }
    syms
}

pub(crate) fn resolve_python_import(
    from_id: &str,
    parent: &Path,
    raw: &str,
    all_ids: &BTreeSet<String>,
    resolved: &mut BTreeSet<String>,
) {
    let module_part = if let Some(rest) = raw.strip_prefix("from ") {
        rest.split(" import ").next().unwrap_or("").trim()
    } else if let Some(rest) = raw.strip_prefix("import ") {
        rest.split(',').next().unwrap_or("").split(" as ").next().unwrap_or("").trim()
    } else {
        return;
    };

    if module_part.is_empty() {
        return;
    }

    let (base_dir, trimmed) = if let Some(rel) = module_part.strip_prefix("..") {
        (parent.parent().unwrap_or_else(|| Path::new("")), rel)
    } else if let Some(rel) = module_part.strip_prefix('.') {
        (parent, rel)
    } else {
        (Path::new(""), module_part)
    };

    let rel_path = trimmed.replace('.', "/");
    if rel_path.is_empty() {
        return;
    }

    for candidate in [
        clean_join(base_dir, &format!("{rel_path}.py")),
        clean_join(base_dir, &format!("{rel_path}/__init__.py")),
        clean_join(Path::new("src"), &format!("{rel_path}.py")),
        clean_join(Path::new("src"), &format!("{rel_path}/__init__.py")),
        clean_join(parent, &format!("{rel_path}.py")),
    ] {
        if all_ids.contains(&candidate) && candidate != from_id {
            resolved.insert(candidate);
            return;
        }
    }
}

pub(crate) fn is_top_level_python_pkg_init(rel: &str) -> bool {
    let parts: Vec<&str> = rel.split('/').collect();
    match parts.as_slice() {
        [_, "__init__.py"] => true,
        ["src", _, "__init__.py"] => true,
        _ => false,
    }
}
