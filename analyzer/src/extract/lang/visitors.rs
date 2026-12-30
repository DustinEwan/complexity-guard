use super::{
    WalkStats, check_comment_protection, extract_first_quoted_literal, has_rust_pub, node_text,
    strip_quotes,
};
use crate::ir::{FlagRef, Language, ProtectedAspect};
use tree_sitter::Node;

pub(super) fn walk_node(node: Node<'_>, src: &[u8], lang: Language, stats: &mut WalkStats) {
    let kind = node.kind();

    // Only inspect actual AST comment nodes (never string literals inside tests or code!).
    if matches!(kind, "comment" | "line_comment" | "block_comment") {
        check_comment_protection(node_text(node, src), &mut stats.protected_aspects);
    }

    // Common branching / decision complexity points across TS, Rust, Python.
    match kind {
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
        | "conditional_expression" => {
            stats.branch_points += 1;
        }
        _ => {}
    }

    match lang {
        Language::Typescript => visit_ts(node, src, stats),
        Language::Rust => visit_rust(node, src, stats),
        Language::Python => visit_python(node, src, stats),
    }

    let mut cursor = node.walk();
    for child in node.children(&mut cursor) {
        walk_node(child, src, lang, stats);
    }
}

fn visit_ts(node: Node<'_>, src: &[u8], stats: &mut WalkStats) {
    match node.kind() {
        "import_statement" | "export_statement" => visit_ts_import_export(node, src, stats),
        "interface_declaration" => visit_ts_interface(node, stats),
        "type_alias_declaration" => visit_ts_type_alias(node, stats),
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
}

fn detect_dynamic_ts_import(node: Node<'_>, src: &[u8], stats: &mut WalkStats) {
    let Some(func) = node.child_by_field_name("function") else {
        return;
    };
    if func.kind() != "import" {
        return;
    }
    let Some(args) = node.child_by_field_name("arguments") else {
        return;
    };
    if let Some(raw) = extract_first_quoted_literal(node_text(args, src)) {
        if !raw.is_empty() {
            stats.imports.insert(raw.clone());
            stats.runtime_imports.insert(raw);
            stats.has_value_imports = true;
        }
    }
}

fn add_param_surface(node: Node<'_>, stats: &mut WalkStats) {
    if let Some(params) = node.child_by_field_name("parameters") {
        stats.exported_surface += params.named_child_count() as u64;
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
            if node.kind() == "export_statement" && trimmed.starts_with("export *") {
                stats.star_reexports.insert(raw.clone());
            }
            if !is_type_only {
                stats.runtime_imports.insert(raw);
                if node.kind() == "import_statement" {
                    stats.has_value_imports = true;
                }
            }
        }
    }
    if node.kind() == "export_statement" {
        stats.exported_surface += 1;
    }
}

fn visit_ts_interface(node: Node<'_>, stats: &mut WalkStats) {
    let mut has_methods = false;
    let mut cursor = node.walk();
    for child in node.children(&mut cursor) {
        if matches!(child.kind(), "interface_body" | "object_type") {
            stats.exported_surface += child.named_child_count() as u64;
            has_methods |= has_child_kind(child, "method_signature");
        }
    }
    if has_methods {
        stats.port_decls += 1;
    } else {
        stats.schema_decls += 1;
    }
}

fn has_child_kind(node: Node<'_>, target: &str) -> bool {
    let mut cursor = node.walk();
    node.children(&mut cursor).any(|c| c.kind() == target)
}

fn visit_ts_type_alias(node: Node<'_>, stats: &mut WalkStats) {
    stats.schema_decls += 1;
    let mut cursor = node.walk();
    for child in node.children(&mut cursor) {
        if child.kind() == "object_type" {
            stats.exported_surface += child.named_child_count() as u64;
        }
    }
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

fn visit_rust(node: Node<'_>, src: &[u8], stats: &mut WalkStats) {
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
        stats.exported_surface += 1;
        if let Some(body) = node.child_by_field_name("body") {
            stats.exported_surface += body.named_child_count() as u64;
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

fn visit_python(node: Node<'_>, src: &[u8], stats: &mut WalkStats) {
    match node.kind() {
        "import_statement" | "import_from_statement" => {
            let text = node_text(node, src).trim().to_string();
            stats.imports.insert(text.clone());
            if !is_inside_python_type_checking(node, src) {
                stats.runtime_imports.insert(text);
            }
        }
        "class_definition" => visit_python_class(node, src, stats),
        "function_definition" => {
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
        "call" => {
            detect_flag_call(node, src, stats);
        }
        _ => {}
    }
}


fn is_tiny_forwarder(text: &str) -> bool {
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

/// Detects feature-flag lookups by inspecting the AST callee name and first string
/// literal argument—never matching string literals inside unrelated function calls.
fn detect_flag_call(node: Node<'_>, src: &[u8], stats: &mut WalkStats) {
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

