use crate::ir::{FlagRef, IrSymbol, Language, NodeRole, ProtectedAspect, SymbolKind};
use anyhow::{Context, Result};
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};
use tree_sitter::{Node, Parser};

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

    // Extract symbol-level complexity and intra-/cross-file symbol references.
    let (symbols, top_level_refs, top_level_external_refs) =
        extract_symbols(path, tree.root_node(), source.as_bytes(), lang);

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
        raw_runtime_imports: stats.runtime_imports.into_iter().collect(),
        raw_star_reexports: stats.star_reexports.into_iter().collect(),
        flag_refs: stats.flag_refs,
        protected_aspects: stats.protected_aspects.into_iter().collect(),
        is_entrypoint_hint: stats.has_main_fn,
        symbols,
        top_level_refs,
        top_level_external_refs,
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
    runtime_imports: BTreeSet<String>,
    star_reexports: BTreeSet<String>,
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
    kind: SymbolKind,
    exported: bool,
    cyclomatic: u64,
    cognitive: u64,
    identifiers: BTreeSet<String>,
    byte_range: Option<(usize, usize)>,
}

fn short_symbol_name(name: &str) -> &str {
    name.rsplit_once("::")
        .or_else(|| name.rsplit_once('.'))
        .map_or(name, |(_, tail)| tail)
}

fn extract_symbols(
    path: &str,
    root: Node<'_>,
    src: &[u8],
    lang: Language,
) -> (Vec<IrSymbol>, Vec<String>, Vec<String>) {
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

    // Map both full names (`Foo.bar`, `Foo::bar`) and short method names (`bar`) to full symbol names.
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

    // Collect identifiers referenced outside function/method bodies (module init, exports,
    // dispatch tables, class field initializers) for both local liveness and cross-file trace.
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

fn push_named_symbol(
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

fn collect_top_level_symbols(
    node: Node<'_>,
    src: &[u8],
    lang: Language,
    parent_exported: bool,
    out: &mut Vec<RawSymbol>,
) {
    match lang {
        Language::Typescript => collect_ts_symbols(node, src, parent_exported, out),
        Language::Rust => collect_rust_symbols(node, src, out),
        Language::Python => collect_python_symbols(node, src, parent_exported, out),
    }
}

fn collect_ts_symbols(
    node: Node<'_>,
    src: &[u8],
    parent_exported: bool,
    out: &mut Vec<RawSymbol>,
) {
    match node.kind() {
        "program" => {
            let mut cursor = node.walk();
            for child in node.children(&mut cursor) {
                collect_ts_symbols(child, src, false, out);
            }
        }
        "export_statement" => {
            let mut cursor = node.walk();
            for child in node.children(&mut cursor) {
                collect_ts_symbols(child, src, true, out);
            }
        }
        "function_declaration" => {
            push_named_symbol(node, src, SymbolKind::Function, None, parent_exported, out);
        }
        "class_declaration" => collect_ts_class_symbols(node, src, parent_exported, out),
        "lexical_declaration" | "variable_declaration" => {
            collect_ts_var_fns(node, src, parent_exported, out);
        }
        _ => {}
    }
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
    let mut class_idents = BTreeSet::new();
    let mut cursor = node.walk();
    for child in node.children(&mut cursor) {
        if child.kind() == "class_heritage" {
            collect_identifiers(child, src, &mut class_idents);
        } else if child.kind() == "class_body" {
            collect_ts_class_methods(child, src, &class_name, parent_exported, out);
        }
    }
    out.push(RawSymbol {
        name: class_name,
        kind: SymbolKind::Class,
        exported: parent_exported,
        cyclomatic: 1,
        cognitive: 0,
        identifiers: class_idents,
        byte_range: None,
    });
}

fn collect_ts_class_methods(
    body: Node<'_>,
    src: &[u8],
    class_name: &str,
    class_exported: bool,
    out: &mut Vec<RawSymbol>,
) {
    let prefix = format!("{class_name}.");
    let mut cursor = body.walk();
    for member in body.children(&mut cursor) {
        if member.kind() != "method_definition" {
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
            cyclomatic: 1 + count_decisions(val_node),
            cognitive: count_cognitive(val_node, 0),
            identifiers: idents,
            byte_range: Some((child.start_byte(), child.end_byte())),
        });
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
        collect_python_class_methods(body, src, &class_name, class_exported, out);
    }
    out.push(RawSymbol {
        name: class_name,
        kind: SymbolKind::Class,
        exported: class_exported,
        cyclomatic: 1,
        cognitive: 0,
        identifiers: class_idents,
        byte_range: None,
    });
}

fn collect_python_class_methods(
    body: Node<'_>,
    src: &[u8],
    class_name: &str,
    class_exported: bool,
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
        }
    }
}

fn find_child_of_kind<'a>(node: Node<'a>, kind: &str) -> Option<Node<'a>> {
    let mut cursor = node.walk();
    node.children(&mut cursor).find(|c| c.kind() == kind)
}
