use crate::ir::{FlagRef, Language, NodeRole, ProtectedAspect};
use anyhow::{Context, Result};
use std::collections::BTreeSet;
use tree_sitter::{Node, Parser};

#[derive(Debug, Clone)]
pub struct ExtractedModule {
    pub language: Language,
    pub role: NodeRole,
    pub impl_cost: u64,
    pub surface: u64,
    pub raw_imports: Vec<String>,
    pub flag_refs: Vec<FlagRef>,
    pub protected_aspects: Vec<ProtectedAspect>,
    pub is_entrypoint_hint: bool,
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

pub fn parse_module(path: &str, source: &str) -> Result<Option<ExtractedModule>> {
    let Some(lang) = detect_language(path) else {
        return Ok(None);
    };

    let mut parser = Parser::new();
    match lang {
        Language::Typescript => {
            if path.ends_with(".tsx") {
                parser
                    .set_language(&tree_sitter_typescript::LANGUAGE_TSX.into())
                    .context("failed to load TSX grammar")?;
            } else {
                parser
                    .set_language(&tree_sitter_typescript::LANGUAGE_TYPESCRIPT.into())
                    .context("failed to load TypeScript grammar")?;
            }
        }
        Language::Rust => {
            parser
                .set_language(&tree_sitter_rust::LANGUAGE.into())
                .context("failed to load Rust grammar")?;
        }
        Language::Python => {
            parser
                .set_language(&tree_sitter_python::LANGUAGE.into())
                .context("failed to load Python grammar")?;
        }
    }

    let tree = parser
        .parse(source, None)
        .with_context(|| format!("tree-sitter failed to parse {path}"))?;

    let mut stats = WalkStats::default();
    walk_node(tree.root_node(), source.as_bytes(), lang, &mut stats);

    // Classify architectural role:
    // * `Port`: behavioral interface/trait/Protocol or pure forwarding wrapper (inlineable).
    // * `Schema`: pure domain data/type definitions with no runtime forwarding (NOT inlineable).
    // * `Concrete`: concrete implementation logic.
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

    // Structural complexity: 1 base + declarations + branching/decision points.
    let impl_cost =
        (1 + stats.concrete_bodies + stats.port_decls + stats.schema_decls + stats.branch_points)
            .max(1);
    let surface = stats.exported_surface.max(1);

    Ok(Some(ExtractedModule {
        language: lang,
        role,
        impl_cost,
        surface,
        raw_imports: stats.imports.into_iter().collect(),
        flag_refs: stats.flag_refs,
        protected_aspects: stats.protected_aspects.into_iter().collect(),
        is_entrypoint_hint: stats.has_main_fn,
    }))
}

#[derive(Default)]
struct WalkStats {
    concrete_bodies: u64,
    port_decls: u64,
    schema_decls: u64,
    forwarding_wrappers: u64,
    branch_points: u64,
    exported_surface: u64,
    imports: BTreeSet<String>,
    has_value_imports: bool,
    flag_refs: Vec<FlagRef>,
    protected_aspects: BTreeSet<ProtectedAspect>,
    has_main_fn: bool,
}

fn node_text<'a>(node: Node<'_>, src: &'a [u8]) -> &'a str {
    node.utf8_text(src).unwrap_or("")
}

fn strip_quotes(s: &str) -> String {
    s.trim()
        .trim_matches('"')
        .trim_matches('\'')
        .trim_matches('`')
        .to_string()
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

fn walk_node(node: Node<'_>, src: &[u8], lang: Language, stats: &mut WalkStats) {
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
        "import_statement" | "export_statement" => {
            if let Some(source_node) = node.child_by_field_name("source") {
                let raw = strip_quotes(node_text(source_node, src));
                if !raw.is_empty() {
                    stats.imports.insert(raw);
                    if node.kind() == "import_statement" {
                        let stmt = node_text(node, src).trim_start();
                        if !stmt.starts_with("import type ") {
                            stats.has_value_imports = true;
                        }
                    }
                }
            }
            if node.kind() == "export_statement" {
                stats.exported_surface += 1;
            }
        }
        "interface_declaration" => {
            // Interfaces with method signatures are behavioral ports; property-only
            // interfaces are domain data schemas.
            let mut has_methods = false;
            let mut cursor = node.walk();
            for child in node.children(&mut cursor) {
                if child.kind() == "interface_body" || child.kind() == "object_type" {
                    stats.exported_surface += child.named_child_count() as u64;
                    let mut mcur = child.walk();
                    for member in child.children(&mut mcur) {
                        if member.kind() == "method_signature" {
                            has_methods = true;
                        }
                    }
                }
            }
            if has_methods {
                stats.port_decls += 1;
            } else {
                stats.schema_decls += 1;
            }
        }
        "type_alias_declaration" => {
            stats.schema_decls += 1;
            let mut cursor = node.walk();
            for child in node.children(&mut cursor) {
                if child.kind() == "object_type" {
                    stats.exported_surface += child.named_child_count() as u64;
                }
            }
        }
        "function_declaration" | "method_definition" => {
            let name = node
                .child_by_field_name("name")
                .map(|n| node_text(n, src))
                .unwrap_or("");
            let text = node_text(node, src);
            if name != "constructor" && is_tiny_forwarder(text) {
                stats.forwarding_wrappers += 1;
            } else {
                stats.concrete_bodies += 1;
            }
            if let Some(params) = node.child_by_field_name("parameters") {
                stats.exported_surface += params.named_child_count() as u64;
            }
        }
        "arrow_function" | "function_expression" => {
            stats.concrete_bodies += 1;
            if let Some(params) = node.child_by_field_name("parameters") {
                stats.exported_surface += params.named_child_count() as u64;
            }
        }
        "class_declaration" => {
            // Concrete classes (e.g. Error subclasses, domain entities) are not pure ports.
            stats.concrete_bodies += 2;
        }
        "call_expression" => {
            detect_flag_call(node, src, stats);
        }
        _ => {}
    }
}

fn visit_rust(node: Node<'_>, src: &[u8], stats: &mut WalkStats) {
    match node.kind() {
        "use_declaration" => {
            let text = node_text(node, src);
            let cleaned = text
                .trim_start_matches("pub ")
                .trim_start_matches("pub(crate) ")
                .trim_start_matches("use ")
                .trim_end_matches(';')
                .trim();
            if !cleaned.is_empty() {
                stats.imports.insert(cleaned.to_string());
            }
        }
        "mod_item" => {
            // `mod foo;` references a submodule file `foo.rs` or `foo/mod.rs`.
            let text = node_text(node, src);
            if text.trim_end().ends_with(';') {
                if let Some(name) = node.child_by_field_name("name") {
                    stats.imports.insert(format!("mod::{}", node_text(name, src)));
                }
            }
        }
        "trait_item" => {
            stats.port_decls += 1;
            if has_rust_pub(node, src) {
                stats.exported_surface += 1;
                if let Some(body) = node.child_by_field_name("body") {
                    stats.exported_surface += body.named_child_count() as u64;
                }
            }
        }
        "struct_item" | "enum_item" | "type_item" => {
            if has_rust_pub(node, src) {
                stats.exported_surface += 1;
                if let Some(body) = node.child_by_field_name("body") {
                    stats.exported_surface += body.named_child_count() as u64;
                }
            }
            stats.schema_decls += 1;
        }
        "function_item" => {
            if let Some(name) = node.child_by_field_name("name") {
                if node_text(name, src) == "main" {
                    stats.has_main_fn = true;
                }
            }
            let text = node_text(node, src);
            if is_tiny_forwarder(text) {
                stats.forwarding_wrappers += 1;
            } else {
                stats.concrete_bodies += 1;
            }
            if has_rust_pub(node, src) {
                stats.exported_surface += 1;
                if let Some(params) = node.child_by_field_name("parameters") {
                    stats.exported_surface += params.named_child_count() as u64;
                }
            }
        }
        "unsafe_block" => {
            stats.protected_aspects.insert(ProtectedAspect::Perf);
        }
        "call_expression" => {
            detect_flag_call(node, src, stats);
        }
        "type_identifier" | "scoped_type_identifier" => {
            let t = node_text(node, src);
            if t.contains("Mutex")
                || t.contains("RwLock")
                || t.contains("Atomic")
                || t.contains("Arc")
            {
                stats.protected_aspects.insert(ProtectedAspect::Concurrency);
            }
        }
        _ => {}
    }
}

fn visit_python(node: Node<'_>, src: &[u8], stats: &mut WalkStats) {
    match node.kind() {
        "import_statement" | "import_from_statement" => {
            let text = node_text(node, src);
            stats.imports.insert(text.trim().to_string());
        }
        "class_definition" => {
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

fn has_rust_pub(node: Node<'_>, src: &[u8]) -> bool {
    let mut cursor = node.walk();
    for child in node.children(&mut cursor) {
        if child.kind() == "visibility_modifier" && node_text(child, src).starts_with("pub") {
            return true;
        }
    }
    false
}

/// Heuristic for 1-line pure delegation/forwarding wrappers (e.g. `return this.inner.foo(x)`).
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

fn extract_first_quoted_literal(s: &str) -> Option<String> {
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
