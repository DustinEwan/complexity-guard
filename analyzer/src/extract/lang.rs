use crate::ir::{FlagRef, IrSymbol, Language, NodeRole, ProtectedAspect};
use anyhow::{Context, Result};
use std::collections::{BTreeMap, BTreeSet};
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
    pub symbols: Vec<IrSymbol>,
    pub top_level_refs: Vec<String>,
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

    // Extract symbol-level cyclomatic complexity and intra-file symbol references.
    let (symbols, top_level_refs) = extract_symbols(path, tree.root_node(), source.as_bytes(), lang);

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
        symbols,
        top_level_refs,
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

/* ---------- Symbol-Level Extraction (Cyclomatic Complexity + Intra-File Graph) ---------- */

fn is_decision_node(kind: &str) -> bool {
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

fn count_decisions(node: Node<'_>) -> u64 {
    let mut total = if is_decision_node(node.kind()) { 1 } else { 0 };
    let mut cursor = node.walk();
    for child in node.children(&mut cursor) {
        total += count_decisions(child);
    }
    total
}

/// Nesting-weighted cognitive complexity:
/// * Control-flow structures (`if`, loops, `catch`/`except`, ternaries, and `match`/`switch`
///   as a single dispatch unit) add `1 + nesting` and increment nesting for their bodies.
/// * `else if` / `elif` chains add `+1` without compounding nesting depth.
fn count_cognitive(node: Node<'_>, nesting: u64) -> u64 {
    let kind = node.kind();
    let (added, next_nesting) = match kind {
        "elif_clause" => (1, nesting + 1),
        "if_statement" | "if_expression" => {
            // Avoid double-nesting `else if` chains (parent is `else_clause`).
            let is_else_if = node
                .parent()
                .is_some_and(|p| p.kind() == "else_clause");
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

fn collect_identifiers(node: Node<'_>, src: &[u8], out: &mut BTreeSet<String>) {
    if matches!(node.kind(), "identifier" | "property_identifier" | "field_identifier") {
        let t = node_text(node, src);
        if !t.is_empty() {
            out.insert(t.to_string());
        }
    } else if node.kind() == "attribute_item" {
        // Recognize Rust attribute function references like `#[serde(default = "default_code_weight")]`.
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

struct RawSymbol {
    name: String,
    exported: bool,
    cyclomatic: u64,
    cognitive: u64,
    identifiers: BTreeSet<String>,
    byte_range: (usize, usize),
}

fn extract_symbols(
    path: &str,
    root: Node<'_>,
    src: &[u8],
    lang: Language,
) -> (Vec<IrSymbol>, Vec<String>) {
    let mut raw_syms: Vec<RawSymbol> = Vec::new();
    collect_top_level_symbols(root, src, lang, false, &mut raw_syms);

    // Deduplicate by symbol name (keeping max complexity if overloaded/duplicated).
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

    let known_names: BTreeSet<String> = by_name.keys().cloned().collect();
    let ranges: Vec<(usize, usize)> = by_name.values().map(|s| s.byte_range).collect();

    // Collect identifiers referenced outside all top-level function bodies (e.g., module init,
    // exports, dispatch tables, decorators) so callbacks/exports are never falsely marked dead.
    let mut top_idents = BTreeSet::new();
    collect_outside_ranges(root, src, &ranges, &mut top_idents);
    let top_level_refs: Vec<String> = top_idents
        .into_iter()
        .filter(|id| known_names.contains(id))
        .collect();

    let symbols: Vec<IrSymbol> = by_name
        .into_values()
        .map(|s| {
            let local_refs: Vec<String> = s
                .identifiers
                .into_iter()
                .filter(|id| id != &s.name && known_names.contains(id))
                .collect();
            IrSymbol {
                id: format!("{path}::{}", s.name),
                name: s.name,
                exported: s.exported,
                cyclomatic: s.cyclomatic,
                cognitive: s.cognitive,
                local_refs,
            }
        })
        .collect();

    (symbols, top_level_refs)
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
    if matches!(node.kind(), "identifier" | "property_identifier" | "field_identifier") {
        let t = node_text(node, src);
        if !t.is_empty() {
            out.insert(t.to_string());
        }
    } else if node.kind() == "attribute_item" {
        // Recognize Rust attribute function references like `#[serde(default = "default_code_weight")]`.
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

fn collect_top_level_symbols(
    node: Node<'_>,
    src: &[u8],
    lang: Language,
    parent_exported: bool,
    out: &mut Vec<RawSymbol>,
) {
    match lang {
        Language::Typescript => match node.kind() {
            "export_statement" => {
                let mut cursor = node.walk();
                for child in node.children(&mut cursor) {
                    collect_top_level_symbols(child, src, lang, true, out);
                }
            }
            "function_declaration" => {
                if let Some(name_node) = node.child_by_field_name("name") {
                    let name = node_text(name_node, src).to_string();
                    let mut idents = BTreeSet::new();
                    if let Some(body) = node.child_by_field_name("body") {
                        collect_identifiers(body, src, &mut idents);
                    }
                    out.push(RawSymbol {
                        name,
                        exported: parent_exported,
                        cyclomatic: 1 + count_decisions(node),
                        cognitive: count_cognitive(node, 0),
                        identifiers: idents,
                        byte_range: (node.start_byte(), node.end_byte()),
                    });
                }
            }
            "lexical_declaration" | "variable_declaration" => {
                let mut cursor = node.walk();
                for child in node.children(&mut cursor) {
                    if child.kind() == "variable_declarator" {
                        if let (Some(name_node), Some(val_node)) = (
                            child.child_by_field_name("name"),
                            child.child_by_field_name("value"),
                        ) {
                            if matches!(val_node.kind(), "arrow_function" | "function_expression") {
                                let name = node_text(name_node, src).to_string();
                                let mut idents = BTreeSet::new();
                                collect_identifiers(val_node, src, &mut idents);
                                out.push(RawSymbol {
                                    name,
                                    exported: parent_exported,
                                    cyclomatic: 1 + count_decisions(val_node),
                                    cognitive: count_cognitive(val_node, 0),
                                    identifiers: idents,
                                    byte_range: (child.start_byte(), child.end_byte()),
                                });
                            }
                        }
                    }
                }
            }
            "program" => {
                let mut cursor = node.walk();
                for child in node.children(&mut cursor) {
                    collect_top_level_symbols(child, src, lang, false, out);
                }
            }
            _ => {}
        },
        Language::Rust => match node.kind() {
            "source_file" | "mod_item" | "declaration_list" => {
                let mut cursor = node.walk();
                let mut next_is_test = false;
                for child in node.children(&mut cursor) {
                    if child.kind() == "attribute_item" {
                        let attr = node_text(child, src);
                        if attr.contains("cfg(test)") || attr.contains("#[test]") || attr.contains("::test]") {
                            next_is_test = true;
                        }
                        continue;
                    }
                    if next_is_test && matches!(child.kind(), "mod_item" | "function_item") {
                        next_is_test = false;
                        continue;
                    }
                    if !matches!(child.kind(), "line_comment" | "block_comment") {
                        next_is_test = false;
                    }
                    collect_top_level_symbols(child, src, lang, false, out);
                }
            }
            "function_item" => {
                if let Some(name_node) = node.child_by_field_name("name") {
                    let name = node_text(name_node, src).to_string();
                    let exported = has_rust_pub(node, src) || name == "main";
                    let mut idents = BTreeSet::new();
                    if let Some(body) = node.child_by_field_name("body") {
                        collect_identifiers(body, src, &mut idents);
                    }
                    out.push(RawSymbol {
                        name,
                        exported,
                        cyclomatic: 1 + count_decisions(node),
                        cognitive: count_cognitive(node, 0),
                        identifiers: idents,
                        byte_range: (node.start_byte(), node.end_byte()),
                    });
                }
            }
            _ => {}
        },
        Language::Python => match node.kind() {
            "module" => {
                let mut cursor = node.walk();
                for child in node.children(&mut cursor) {
                    collect_top_level_symbols(child, src, lang, false, out);
                }
            }
            "decorated_definition" => {
                let mut cursor = node.walk();
                for child in node.children(&mut cursor) {
                    if child.kind() == "function_definition" {
                        collect_top_level_symbols(child, src, lang, true, out);
                    }
                }
            }
            "function_definition" => {
                if let Some(name_node) = node.child_by_field_name("name") {
                    let name = node_text(name_node, src).to_string();
                    let is_dunder = name.starts_with("__") && name.ends_with("__");
                    let exported = parent_exported || !name.starts_with('_') || is_dunder;
                    let mut idents = BTreeSet::new();
                    if let Some(body) = node.child_by_field_name("body") {
                        collect_identifiers(body, src, &mut idents);
                    }
                    out.push(RawSymbol {
                        name,
                        exported,
                        cyclomatic: 1 + count_decisions(node),
                        cognitive: count_cognitive(node, 0),
                        identifiers: idents,
                        byte_range: (node.start_byte(), node.end_byte()),
                    });
                }
            }
            _ => {}
        },
    }
}
