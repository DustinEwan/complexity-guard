mod symbols;
mod visitors;

use crate::ir::{FlagRef, IrSymbol, Language, NodeRole, ProtectedAspect};
use anyhow::{Context, Result};
use serde::{Deserialize, Serialize};
use std::collections::BTreeSet;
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
    visitors::walk_node(tree.root_node(), source.as_bytes(), lang, &mut stats);

    // Extract symbol-level complexity and intra-/cross-file symbol references.
    let (symbols, top_level_refs, top_level_external_refs) =
        symbols::extract_symbols(path, tree.root_node(), source.as_bytes(), lang);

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
pub(super) struct WalkStats {
    pub(super) concrete_bodies: u64,
    pub(super) port_decls: u64,
    pub(super) schema_decls: u64,
    pub(super) forwarding_wrappers: u64,
    pub(super) branch_points: u64,
    pub(super) exported_surface: u64,
    pub(super) imports: BTreeSet<String>,
    pub(super) runtime_imports: BTreeSet<String>,
    pub(super) star_reexports: BTreeSet<String>,
    pub(super) has_value_imports: bool,
    pub(super) flag_refs: Vec<FlagRef>,
    pub(super) protected_aspects: BTreeSet<ProtectedAspect>,
    pub(super) has_main_fn: bool,
}

pub(super) fn node_text<'a>(node: Node<'_>, src: &'a [u8]) -> &'a str {
    node.utf8_text(src).unwrap_or("")
}

pub(super) fn strip_quotes(s: &str) -> String {
    s.trim()
        .trim_matches('"')
        .trim_matches('\'')
        .trim_matches('`')
        .to_string()
}

pub(super) fn check_comment_protection(comment_text: &str, out: &mut BTreeSet<ProtectedAspect>) {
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


pub(super) fn has_rust_pub(node: Node<'_>, src: &[u8]) -> bool {
    let mut cursor = node.walk();
    for child in node.children(&mut cursor) {
        if child.kind() == "visibility_modifier" && node_text(child, src).starts_with("pub") {
            return true;
        }
    }
    false
}

/// Heuristic for 1-line pure delegation/forwarding wrappers (e.g. `return this.inner.foo(x)`).

pub(super) fn extract_first_quoted_literal(s: &str) -> Option<String> {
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

