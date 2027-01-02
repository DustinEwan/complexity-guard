pub mod resolve;
pub use guard_resolve::CppProject;

use crate::extract::metrics::{
    ExtractedModule, RawTypeDecl, WalkStats, add_param_surface, collect_type_refs,
    detect_flag_call, finalize_module, is_tiny_forwarder, node_text, record_common_ast_node,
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
    static C_PARSER: RefCell<Option<Parser>> = const { RefCell::new(None) };
    static CPP_PARSER: RefCell<Option<Parser>> = const { RefCell::new(None) };
}

pub(crate) fn is_c_or_cpp_lang(lang: Language) -> bool {
    matches!(lang, Language::C | Language::Cpp)
}

pub(crate) fn is_c_header_path(path: &str) -> bool {
    let lower = path.to_ascii_lowercase();
    lower.ends_with(".h")
        || lower.ends_with(".hh")
        || lower.ends_with(".hpp")
        || lower.ends_with(".hxx")
        || lower.ends_with(".h++")
        || lower.ends_with(".ipp")
        || lower.ends_with(".tpp")
        || lower.ends_with(".inl")
        || lower.ends_with(".cuh")
}

pub(crate) fn parse_c_or_cpp(
    path: &str,
    source: &str,
    in_test_file: bool,
) -> Result<ExtractedModule> {
    let lower = path.to_ascii_lowercase();
    let is_c_source = lower.ends_with(".c");
    let is_ambiguous_header = lower.ends_with(".h");

    // Parse `.c` with tree-sitter-c and `.h`/C++ files with tree-sitter-cpp (which handles
    // both C headers and C++ class/namespace/template headers cleanly without syntax errors).
    let tree = if is_c_source {
        parse_with_c(path, source)?
    } else {
        parse_with_cpp(path, source)?
    };

    let mut stats = WalkStats::default();
    let mut raw_syms = Vec::new();
    let mut has_cpp_syntax = !is_c_source && !is_ambiguous_header;
    let is_header = is_c_header_path(path);
    let mut ctx = CppWalkCtx {
        src: source.as_bytes(),
        in_test_file,
        is_header,
        anon_ns_depth: 0,
        enclosing_class: None,
        has_cpp_syntax: &mut has_cpp_syntax,
        stats: &mut stats,
        raw_syms: &mut raw_syms,
    };
    walk_cpp(tree.root_node(), &mut ctx);

    let (symbols, top_refs, top_ext_refs) =
        finalize_symbols(path, tree.root_node(), source.as_bytes(), raw_syms);
    let lang = if is_c_source || (is_ambiguous_header && !has_cpp_syntax) {
        Language::C
    } else {
        Language::Cpp
    };

    Ok(finalize_module(
        lang,
        stats,
        symbols,
        top_refs,
        top_ext_refs,
    ))
}

fn parse_with_c(path: &str, source: &str) -> Result<tree_sitter::Tree> {
    C_PARSER.with(|cell| -> Result<tree_sitter::Tree> {
        let mut opt = cell.borrow_mut();
        if opt.is_none() {
            let mut p = Parser::new();
            p.set_language(&tree_sitter_c::LANGUAGE.into())
                .context("failed to load C grammar")?;
            *opt = Some(p);
        }
        opt.as_mut()
            .unwrap()
            .parse(source, None)
            .with_context(|| format!("tree-sitter failed to parse {path}"))
    })
}

fn parse_with_cpp(path: &str, source: &str) -> Result<tree_sitter::Tree> {
    CPP_PARSER.with(|cell| -> Result<tree_sitter::Tree> {
        let mut opt = cell.borrow_mut();
        if opt.is_none() {
            let mut p = Parser::new();
            p.set_language(&tree_sitter_cpp::LANGUAGE.into())
                .context("failed to load C++ grammar")?;
            *opt = Some(p);
        }
        opt.as_mut()
            .unwrap()
            .parse(source, None)
            .with_context(|| format!("tree-sitter failed to parse {path}"))
    })
}

struct CppWalkCtx<'a> {
    src: &'a [u8],
    in_test_file: bool,
    is_header: bool,
    anon_ns_depth: usize,
    enclosing_class: Option<String>,
    has_cpp_syntax: &'a mut bool,
    stats: &'a mut WalkStats,
    raw_syms: &'a mut Vec<RawSymbol>,
}

fn walk_cpp(node: Node<'_>, ctx: &mut CppWalkCtx<'_>) {
    record_common_ast_node(node, ctx.src, ctx.stats);
    let kind = node.kind();
    if is_cpp_only_node(kind) {
        *ctx.has_cpp_syntax = true;
    }

    match kind {
        "preproc_include" => visit_include(node, ctx),
        "preproc_def" | "preproc_function_def" => visit_macro_def(node, ctx),
        "namespace_definition" => {
            visit_namespace(node, ctx);
            return;
        }
        "class_specifier" | "struct_specifier" => {
            visit_record_type(node, ctx);
            return;
        }
        "enum_specifier" | "union_specifier" => visit_enum_or_union(node, ctx),
        "type_definition" | "alias_declaration" => visit_type_alias(node, ctx),
        "function_definition" => visit_function_def(node, ctx),
        "declaration" => visit_declaration(node, ctx),
        "field_declaration" => visit_field_decl(node, ctx),
        "call_expression" => detect_flag_call(node, ctx.src, ctx.stats),
        _ => {}
    }

    let mut cursor = node.walk();
    for child in node.children(&mut cursor) {
        walk_cpp(child, ctx);
    }
}

fn is_cpp_only_node(kind: &str) -> bool {
    matches!(
        kind,
        "class_specifier"
            | "namespace_definition"
            | "template_declaration"
            | "using_declaration"
            | "alias_declaration"
            | "qualified_identifier"
            | "reference_declarator"
            | "access_specifier"
            | "lambda_expression"
            | "for_range_loop"
            | "try_statement"
    )
}

fn visit_include(node: Node<'_>, ctx: &mut CppWalkCtx<'_>) {
    let Some(path_node) = node.child_by_field_name("path") else {
        return;
    };
    let raw = node_text(path_node, ctx.src)
        .trim()
        .trim_matches('"')
        .trim_matches('<')
        .trim_matches('>');
    if raw.is_empty() {
        return;
    }
    ctx.stats.imports.insert(raw.to_string());
    ctx.stats.runtime_imports.insert(raw.to_string());
    ctx.stats.direct_imports.insert(raw.to_string());
}

fn visit_macro_def(node: Node<'_>, ctx: &mut CppWalkCtx<'_>) {
    let Some(name_node) = node.child_by_field_name("name") else {
        return;
    };
    let name = node_text(name_node, ctx.src).trim();
    if name.is_empty() {
        return;
    }
    // Skip empty `#define FOO_H` header include guards so they don't count as API surface.
    let has_value = node.child_by_field_name("value").is_some();
    if node.kind() == "preproc_def" && !has_value && ctx.is_header {
        return;
    }
    ctx.stats.declared_idents.insert(name.to_string());
    ctx.stats.local_declared_idents.insert(name.to_string());
    if ctx.is_header {
        ctx.stats.exported_surface += 1;
        ctx.stats.exported_decl_count += 1;
    }
}

fn visit_namespace(node: Node<'_>, ctx: &mut CppWalkCtx<'_>) {
    let is_anon = node.child_by_field_name("name").is_none();
    if is_anon {
        ctx.anon_ns_depth += 1;
    }
    let mut cursor = node.walk();
    for child in node.children(&mut cursor) {
        walk_cpp(child, ctx);
    }
    if is_anon {
        ctx.anon_ns_depth -= 1;
    }
}

fn visit_record_type(node: Node<'_>, ctx: &mut CppWalkCtx<'_>) {
    let Some(body) = node.child_by_field_name("body") else {
        return;
    };
    let name = node
        .child_by_field_name("name")
        .map(|n| node_text(n, ctx.src).trim().to_string())
        .filter(|s| !s.is_empty());

    let (has_pure_virtual, has_concrete_method, field_count) = inspect_record_body(body, ctx.src);
    if has_pure_virtual && !has_concrete_method {
        ctx.stats.port_decls += 1;
    } else if !has_concrete_method {
        ctx.stats.schema_decls += 1;
    }

    let member_surface = 1 + field_count;
    ctx.stats.exported_surface += member_surface;
    ctx.stats.exported_decl_count += 1;

    if let Some(ref type_name) = name {
        ctx.stats.declared_idents.insert(type_name.clone());
        ctx.stats.local_declared_idents.insert(type_name.clone());
        let mut refs = BTreeSet::new();
        collect_type_refs(node, ctx.src, &mut refs);
        ctx.stats.raw_type_decls.push(RawTypeDecl {
            name: type_name.clone(),
            surface: member_surface,
            refs,
        });
    }

    let prev_class = std::mem::replace(&mut ctx.enclosing_class, name);
    let mut cursor = body.walk();
    for child in body.children(&mut cursor) {
        walk_cpp(child, ctx);
    }
    ctx.enclosing_class = prev_class;
}

fn inspect_record_body(body: Node<'_>, src: &[u8]) -> (bool, bool, u64) {
    let mut has_pure_virtual = false;
    let mut has_concrete_method = false;
    let mut field_count = 0u64;
    let mut cursor = body.walk();
    for child in body.children(&mut cursor) {
        match child.kind() {
            "function_definition" => {
                has_concrete_method = true;
                field_count += 1;
            }
            "field_declaration" | "declaration" => {
                field_count += 1;
                if is_pure_virtual_decl(child, src) {
                    has_pure_virtual = true;
                }
            }
            _ => {}
        }
    }
    (has_pure_virtual, has_concrete_method, field_count)
}

fn is_pure_virtual_decl(node: Node<'_>, src: &[u8]) -> bool {
    let text = node_text(node, src);
    text.contains("virtual") && text.contains("= 0")
}

fn visit_enum_or_union(node: Node<'_>, ctx: &mut CppWalkCtx<'_>) {
    let Some(body) = node.child_by_field_name("body") else {
        return;
    };
    let count = body.named_child_count() as u64;
    let surface = 1 + count;
    ctx.stats.schema_decls += 1;
    ctx.stats.exported_surface += surface;
    ctx.stats.exported_decl_count += 1;
    if let Some(name_node) = node.child_by_field_name("name") {
        let name = node_text(name_node, ctx.src).trim();
        if !name.is_empty() {
            ctx.stats.declared_idents.insert(name.to_string());
            ctx.stats.local_declared_idents.insert(name.to_string());
            let mut refs = BTreeSet::new();
            collect_type_refs(node, ctx.src, &mut refs);
            ctx.stats.raw_type_decls.push(RawTypeDecl {
                name: name.to_string(),
                surface,
                refs,
            });
        }
    }
}

fn visit_type_alias(node: Node<'_>, ctx: &mut CppWalkCtx<'_>) {
    let name = if node.kind() == "alias_declaration" {
        node.child_by_field_name("name")
            .map(|n| node_text(n, ctx.src).trim().to_string())
    } else {
        node.child_by_field_name("declarator")
            .and_then(|d| extract_declarator_name(d, ctx.src))
    };
    let Some(name) = name.filter(|s| !s.is_empty()) else {
        return;
    };
    ctx.stats.schema_decls += 1;
    ctx.stats.exported_surface += 2;
    ctx.stats.exported_decl_count += 1;
    ctx.stats.declared_idents.insert(name.clone());
    ctx.stats.local_declared_idents.insert(name.clone());
    let mut refs = BTreeSet::new();
    collect_type_refs(node, ctx.src, &mut refs);
    ctx.stats.raw_type_decls.push(RawTypeDecl {
        name,
        surface: 2,
        refs,
    });
}

fn visit_declaration(node: Node<'_>, ctx: &mut CppWalkCtx<'_>) {
    // Only capture top-level / namespace-level prototypes (not local variable declarations).
    if !is_top_or_namespace_parent(node) {
        return;
    }
    let Some(decl) = node.child_by_field_name("declarator") else {
        return;
    };
    let Some(fn_decl) = find_function_declarator(decl) else {
        return;
    };
    let Some(name) = extract_declarator_name(fn_decl, ctx.src) else {
        return;
    };
    let is_internal = has_static_storage(node, ctx.src) || ctx.anon_ns_depth > 0;
    if !is_internal {
        ctx.stats.declared_idents.insert(name.clone());
        ctx.stats.local_declared_idents.insert(name);
        ctx.stats.exported_surface += 1;
        ctx.stats.exported_decl_count += 1;
        add_param_surface(fn_decl, ctx.stats);
        if ctx.is_header {
            ctx.stats.schema_decls += 1;
        }
    }
}

fn visit_field_decl(node: Node<'_>, ctx: &mut CppWalkCtx<'_>) {
    let Some(decl) = node.child_by_field_name("declarator") else {
        return;
    };
    let Some(fn_decl) = find_function_declarator(decl) else {
        return;
    };
    let Some(raw_name) = extract_declarator_name(fn_decl, ctx.src) else {
        return;
    };
    let full = match ctx.enclosing_class.as_deref() {
        Some(cls) => format!("{cls}::{raw_name}"),
        None => raw_name.clone(),
    };
    ctx.stats.declared_idents.insert(full);
    if ctx.enclosing_class.is_none() {
        ctx.stats.declared_idents.insert(raw_name);
    }
    if let Some(cls) = ctx.enclosing_class.as_deref() {
        ctx.stats.local_declared_idents.insert(cls.to_string());
    }
    add_param_surface(fn_decl, ctx.stats);
}

fn visit_function_def(node: Node<'_>, ctx: &mut CppWalkCtx<'_>) {
    let Some(decl) = node.child_by_field_name("declarator") else {
        return;
    };
    let Some(fn_decl) = find_function_declarator(decl) else {
        return;
    };
    let Some(raw_name) = extract_declarator_name(fn_decl, ctx.src) else {
        return;
    };

    let (name, is_test_macro) = format_function_name(&raw_name, fn_decl, ctx);
    let is_static = has_static_storage(node, ctx.src);
    // In C/C++ headers, `static inline` is the standard idiom for header-exported helpers
    // (avoiding ODR/multiple-definition linker errors), whereas `static` in `.c`/`.cpp`
    // translation units denotes genuinely file-private internal linkage.
    let exported = ctx.is_header || (!is_static && ctx.anon_ns_depth == 0);
    let is_test = is_test_macro
        || (ctx.in_test_file
            && (name == "main" || name.starts_with("test_") || name.starts_with("Test")));

    if name == "main" && !ctx.in_test_file {
        ctx.stats.has_main_fn = true;
    }

    let body = node.child_by_field_name("body");
    let body_text = body.map_or("", |b| node_text(b, ctx.src));
    if is_cpp_forwarder(body_text) {
        ctx.stats.forwarding_wrappers += 1;
    } else {
        ctx.stats.concrete_bodies += 1;
    }

    if exported {
        ctx.stats.exported_surface += 1;
        ctx.stats.exported_decl_count += 1;
        add_param_surface(fn_decl, ctx.stats);
        record_exported_fn_idents(&name, ctx.stats);
    }

    let mut idents = BTreeSet::new();
    if let Some(b) = body {
        collect_identifiers(b, ctx.src, &mut idents);
    }
    let kind = if name.contains("::") && !is_test_macro {
        SymbolKind::Method
    } else {
        SymbolKind::Function
    };
    ctx.raw_syms.push(RawSymbol {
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

fn format_function_name(
    raw_name: &str,
    fn_decl: Node<'_>,
    ctx: &CppWalkCtx<'_>,
) -> (String, bool) {
    if is_cpp_test_macro(raw_name) {
        let params = fn_decl
            .child_by_field_name("parameters")
            .map(|p| {
                node_text(p, ctx.src)
                    .chars()
                    .filter(|c| !c.is_whitespace() && *c != '"')
                    .collect::<String>()
            })
            .unwrap_or_default();
        return (format!("{raw_name}{params}"), true);
    }
    if !raw_name.contains("::") {
        if let Some(cls) = ctx.enclosing_class.as_deref() {
            return (format!("{cls}::{raw_name}"), false);
        }
    }
    (raw_name.to_string(), false)
}

fn record_exported_fn_idents(name: &str, stats: &mut WalkStats) {
    stats.declared_idents.insert(name.to_string());
    stats.local_declared_idents.insert(name.to_string());
    if let Some((owner, _method)) = name.rsplit_once("::") {
        if !owner.is_empty() {
            // Track the owning class/namespace qualifier (not the bare method name like
            // `size`/`init`/`reset`, which would over-match unrelated types across headers).
            let owner_leaf = owner.rsplit("::").next().unwrap_or(owner);
            stats.declared_idents.insert(owner.to_string());
            stats.declared_idents.insert(owner_leaf.to_string());
        }
    }
}

fn is_cpp_test_macro(name: &str) -> bool {
    matches!(
        name,
        "TEST" | "TEST_F" | "TEST_P" | "TYPED_TEST" | "TYPED_TEST_P" | "TEST_CASE" | "SCENARIO"
    )
}

fn is_cpp_forwarder(body_text: &str) -> bool {
    if is_tiny_forwarder(body_text) {
        return true;
    }
    let lines: Vec<&str> = body_text
        .lines()
        .map(str::trim)
        .filter(|l| !l.is_empty() && !l.starts_with("//") && !l.starts_with("/*"))
        .collect();
    if lines.len() > 4 {
        return false;
    }
    let joined = lines.join(" ");
    !joined.contains("if")
        && !joined.contains("for")
        && !joined.contains("while")
        && !joined.contains("switch")
        && (joined.contains("->") || joined.contains("impl_.") || joined.contains("inner_."))
}

fn is_top_or_namespace_parent(node: Node<'_>) -> bool {
    let Some(parent) = node.parent() else {
        return true;
    };
    matches!(
        parent.kind(),
        "translation_unit"
            | "declaration_list"
            | "linkage_specification"
            | "template_declaration"
            | "preproc_ifdef"
            | "preproc_if"
            | "preproc_else"
            | "preproc_elif"
    )
}

fn has_static_storage(node: Node<'_>, src: &[u8]) -> bool {
    let mut cursor = node.walk();
    for child in node.children(&mut cursor) {
        if child.kind() == "storage_class_specifier" && node_text(child, src).trim() == "static" {
            return true;
        }
    }
    false
}

fn find_function_declarator<'a>(node: Node<'a>) -> Option<Node<'a>> {
    if node.kind() == "function_declarator" {
        return Some(node);
    }
    let mut cursor = node.walk();
    for child in node.children(&mut cursor) {
        if matches!(
            child.kind(),
            "function_declarator"
                | "pointer_declarator"
                | "reference_declarator"
                | "parenthesized_declarator"
                | "init_declarator"
        ) {
            if let Some(found) = find_function_declarator(child) {
                return Some(found);
            }
        }
    }
    None
}

fn extract_declarator_name(node: Node<'_>, src: &[u8]) -> Option<String> {
    match node.kind() {
        "identifier" | "field_identifier" | "type_identifier" | "destructor_name"
        | "operator_name" => {
            let t = node_text(node, src).trim();
            if t.is_empty() { None } else { Some(t.to_string()) }
        }
        "qualified_identifier" => {
            let t = node_text(node, src)
                .trim()
                .trim_start_matches("::")
                .to_string();
            if t.is_empty() { None } else { Some(t) }
        }
        _ => {
            if let Some(inner) = node.child_by_field_name("declarator") {
                return extract_declarator_name(inner, src);
            }
            let mut cursor = node.walk();
            for child in node.children(&mut cursor) {
                if let Some(name) = extract_declarator_name(child, src) {
                    return Some(name);
                }
            }
            None
        }
    }
}
