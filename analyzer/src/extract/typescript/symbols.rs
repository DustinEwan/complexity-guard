use crate::extract::metrics::{node_text, strip_quotes};
use crate::extract::symbols::{
    RawSymbol, collect_identifiers, count_cognitive, count_decisions, push_named_symbol,
};
use crate::ir::SymbolKind;
use std::collections::BTreeSet;
use tree_sitter::Node;

pub(crate) fn collect_ts_symbols(
    node: Node<'_>,
    src: &[u8],
    parent_exported: bool,
    in_test_file: bool,
    out: &mut Vec<RawSymbol>,
) {
    match node.kind() {
        "program" | "statement_block" => {
            let mut cursor = node.walk();
            for child in node.children(&mut cursor) {
                collect_ts_symbols(child, src, false, in_test_file, out);
            }
        }
        "export_statement" => {
            let mut cursor = node.walk();
            for child in node.children(&mut cursor) {
                collect_ts_symbols(child, src, true, in_test_file, out);
            }
        }
        "function_declaration" => {
            push_named_symbol(node, src, SymbolKind::Function, None, parent_exported, out);
        }
        "class_declaration" => collect_ts_class_symbols(node, src, parent_exported, out),
        "lexical_declaration" | "variable_declaration" => {
            collect_ts_var_fns(node, src, parent_exported, out);
        }
        "expression_statement" if in_test_file => {
            collect_ts_test_call(node, src, out);
        }
        _ => {}
    }
}

fn unwrap_ts_call(node: Node<'_>) -> Option<Node<'_>> {
    let mut cur = node;
    loop {
        if cur.kind() == "call_expression" {
            return Some(cur);
        }
        let mut cursor = cur.walk();
        let next = cur
            .named_children(&mut cursor)
            .find(|c| matches!(c.kind(), "call_expression" | "await_expression"))?;
        cur = next;
    }
}

fn collect_ts_test_call(stmt: Node<'_>, src: &[u8], out: &mut Vec<RawSymbol>) {
    let Some(call) = unwrap_ts_call(stmt) else {
        return;
    };
    let Some(callee_node) = call.child_by_field_name("function") else {
        return;
    };
    let callee = node_text(callee_node, src).trim();
    let is_describe = matches!(callee, "describe" | "describe.only" | "describe.skip");
    let is_test = matches!(
        callee,
        "test" | "it" | "test.only" | "test.skip" | "it.only" | "it.skip"
    );
    if !is_describe && !is_test {
        return;
    }
    let Some(args) = call.child_by_field_name("arguments") else {
        return;
    };
    let (title, callback) = extract_ts_test_args(args, src);
    let Some(cb) = callback else {
        return;
    };
    if is_describe {
        if let Some(body) = cb.child_by_field_name("body") {
            collect_ts_symbols(body, src, false, true, out);
        }
        return;
    }
    let name = title
        .map(|t| format!("test:{t}"))
        .unwrap_or_else(|| format!("test#{}", out.len() + 1));
    let mut idents = BTreeSet::new();
    collect_identifiers(cb, src, &mut idents);
    out.push(RawSymbol {
        name,
        kind: SymbolKind::Function,
        exported: true,
        is_test: true,
        cyclomatic: 1 + count_decisions(cb),
        cognitive: count_cognitive(cb, 0),
        identifiers: idents,
        byte_range: Some((call.start_byte(), call.end_byte())),
    });
}

fn extract_ts_test_args<'a>(args: Node<'a>, src: &[u8]) -> (Option<String>, Option<Node<'a>>) {
    let mut cursor = args.walk();
    let mut title: Option<String> = None;
    let mut callback: Option<Node<'a>> = None;
    for arg in args.named_children(&mut cursor) {
        if title.is_none() && matches!(arg.kind(), "string" | "template_string") {
            let stripped = strip_quotes(node_text(arg, src)).trim().to_string();
            if !stripped.is_empty() {
                title = Some(stripped);
            }
        } else if matches!(arg.kind(), "arrow_function" | "function_expression") {
            callback = Some(arg);
        }
    }
    (title, callback)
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
    let ctor_sym = format!("{class_name}.constructor");
    let mut class_idents = BTreeSet::new();
    let mut cursor = node.walk();
    for child in node.children(&mut cursor) {
        if child.kind() == "class_heritage" {
            collect_identifiers(child, src, &mut class_idents);
        } else if child.kind() == "class_body" {
            let before = out.len();
            collect_ts_class_methods(
                child,
                src,
                &class_name,
                parent_exported,
                &mut class_idents,
                out,
            );
            if out[before..].iter().any(|s| s.name == ctor_sym) {
                class_idents.insert(ctor_sym.clone());
            }
        }
    }
    out.push(RawSymbol {
        name: class_name,
        kind: SymbolKind::Class,
        exported: parent_exported,
        is_test: false,
        cyclomatic: 1,
        cognitive: 0,
        identifiers: class_idents,
        byte_range: Some((node.start_byte(), node.end_byte())),
    });
}

fn collect_ts_class_methods(
    body: Node<'_>,
    src: &[u8],
    class_name: &str,
    class_exported: bool,
    class_idents: &mut BTreeSet<String>,
    out: &mut Vec<RawSymbol>,
) {
    let prefix = format!("{class_name}.");
    let mut cursor = body.walk();
    for member in body.children(&mut cursor) {
        if member.kind() != "method_definition" {
            collect_identifiers(member, src, class_idents);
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
            is_test: false,
            cyclomatic: 1 + count_decisions(val_node),
            cognitive: count_cognitive(val_node, 0),
            identifiers: idents,
            byte_range: Some((child.start_byte(), child.end_byte())),
        });
    }
}
