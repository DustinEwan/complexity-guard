use crate::ir::{FlagRef, IrSymbol, Language, NodeRole, ProtectedAspect};
use serde::{Deserialize, Serialize};
use std::collections::BTreeSet;
use std::path::{Component, Path, PathBuf};
use tree_sitter::Node;

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct ExtractedModule {
    pub language: Language,
    pub role: NodeRole,
    pub impl_cost: u64,
    pub surface: u64,
    pub raw_imports: Vec<String>,
    pub raw_runtime_imports: Vec<String>,
    pub raw_star_reexports: Vec<String>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub raw_direct_imports: Vec<String>,
    pub flag_refs: Vec<FlagRef>,
    pub protected_aspects: Vec<ProtectedAspect>,
    pub is_entrypoint_hint: bool,
    pub symbols: Vec<IrSymbol>,
    pub top_level_refs: Vec<String>,
    pub top_level_external_refs: Vec<String>,
    /// Optional package identifier for directory-scoped package languages (e.g. Go `package foo`).
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub package_name: Option<String>,
    /// Top-level declared identifiers (functions, methods, types, vars, consts) for package-level resolution.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub declared_idents: Vec<String>,
    /// Top-level identifiers declared locally in this module (excluding pass-through re-exports).
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub local_declared_idents: Vec<String>,
    /// True when the module defines a package initializer executed on import (e.g. Go `func init()`).
    #[serde(default)]
    pub has_init_fn: bool,
    /// True when the module is a pure re-export barrel (zero local logic or type definitions).
    #[serde(default)]
    pub is_reexport_barrel: bool,
    /// Count of top-level exported declarations (used to compute proportional pass-through surface for barrels).
    #[serde(default)]
    pub exported_decl_count: u64,
    /// Count of re-export statements (`export ... from '...'`) contributing to `impl_cost`.
    #[serde(default)]
    pub reexport_stmts: u64,
    /// Raw import specifier -> count of re-exported items (`u64::MAX` for wildcard `export *`).
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub reexport_counts: Vec<(String, u64)>,
}

#[derive(Default)]
pub(crate) struct WalkStats {
    pub concrete_bodies: u64,
    pub port_decls: u64,
    pub schema_decls: u64,
    pub forwarding_wrappers: u64,
    pub reexports: u64,
    pub branch_points: u64,
    pub exported_surface: u64,
    pub imports: BTreeSet<String>,
    pub runtime_imports: BTreeSet<String>,
    pub star_reexports: BTreeSet<String>,
    pub direct_imports: BTreeSet<String>,
    pub has_value_imports: bool,
    pub flag_refs: Vec<FlagRef>,
    pub protected_aspects: BTreeSet<ProtectedAspect>,
    pub has_main_fn: bool,
    pub package_name: Option<String>,
    pub declared_idents: BTreeSet<String>,
    pub local_declared_idents: BTreeSet<String>,
    pub has_init_fn: bool,
    pub exported_decl_count: u64,
    pub reexport_counts: std::collections::BTreeMap<String, u64>,
}

pub fn detect_language(path: &str) -> Option<Language> {
    let lower = path.to_ascii_lowercase();
    if lower.ends_with(".ts") || lower.ends_with(".tsx") {
        Some(Language::Typescript)
    } else if lower.ends_with(".rs") {
        Some(Language::Rust)
    } else if lower.ends_with(".py") {
        Some(Language::Python)
    } else if lower.ends_with(".go") {
        Some(Language::Go)
    } else {
        None
    }
}

pub(crate) fn node_text<'a>(node: Node<'_>, src: &'a [u8]) -> &'a str {
    node.utf8_text(src).unwrap_or("")
}

pub(crate) fn strip_quotes(s: &str) -> String {
    s.trim()
        .trim_matches('"')
        .trim_matches('\'')
        .trim_matches('`')
        .to_string()
}

pub(crate) fn extract_first_quoted_literal(s: &str) -> Option<String> {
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

pub(crate) fn record_common_ast_node(node: Node<'_>, src: &[u8], stats: &mut WalkStats) {
    let kind = node.kind();
    if matches!(kind, "comment" | "line_comment" | "block_comment") {
        check_comment_protection(node_text(node, src), &mut stats.protected_aspects);
    }
    if is_decision_node(kind) {
        stats.branch_points += 1;
    }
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

pub(crate) fn add_param_surface(node: Node<'_>, stats: &mut WalkStats) {
    if let Some(params) = node.child_by_field_name("parameters") {
        stats.exported_surface += params.named_child_count() as u64;
    }
}

pub(crate) fn is_tiny_forwarder(text: &str) -> bool {
    let lines: Vec<&str> = text
        .lines()
        .map(str::trim)
        .filter(|l| !l.is_empty() && !l.starts_with("//") && !l.starts_with('#'))
        .collect();
    if lines.len() > 5 {
        return false;
    }
    let joined = lines.join(" ");
    !joined.contains("if ")
        && !joined.contains("for ")
        && !joined.contains("while ")
        && !joined.contains("match ")
        && (joined.contains("self.")
            || joined.contains("this.")
            || joined.contains("inner.")
            || joined.contains("return new "))
}

pub(crate) fn detect_flag_call(node: Node<'_>, src: &[u8], stats: &mut WalkStats) {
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

pub(crate) fn is_decision_node(kind: &str) -> bool {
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
            | "expression_case"
            | "type_case"
            | "communication_case"
            | "catch_clause"
            | "except_clause"
            | "ternary_expression"
            | "conditional_expression"
    )
}

pub(crate) fn finalize_module(
    lang: Language,
    stats: WalkStats,
    symbols: Vec<IrSymbol>,
    top_level_refs: Vec<String>,
    top_level_external_refs: Vec<String>,
) -> ExtractedModule {
    let is_reexport_barrel = stats.reexports > 0
        && stats.concrete_bodies == 0
        && stats.port_decls == 0
        && stats.schema_decls == 0
        && stats.branch_points == 0;
    let role = if (stats.forwarding_wrappers > 0
        && stats.forwarding_wrappers >= stats.concrete_bodies
        && stats.branch_points == 0)
        || is_reexport_barrel
    {
        NodeRole::Port
    } else if stats.port_decls > 0 && stats.concrete_bodies == 0 && stats.branch_points == 0 {
        if (lang == Language::Typescript && !stats.has_value_imports) || lang == Language::Go {
            NodeRole::Schema
        } else {
            NodeRole::Port
        }
    } else if stats.schema_decls > 0 && stats.concrete_bodies == 0 && stats.branch_points == 0 {
        NodeRole::Schema
    } else {
        NodeRole::Concrete
    };

    let impl_cost = (1
        + stats.concrete_bodies
        + stats.port_decls
        + stats.schema_decls
        + stats.reexports
        + stats.branch_points)
        .max(1);
    let surface = stats.exported_surface.max(1);

    ExtractedModule {
        language: lang,
        role,
        impl_cost,
        surface,
        raw_imports: stats.imports.into_iter().collect(),
        raw_runtime_imports: stats.runtime_imports.into_iter().collect(),
        raw_star_reexports: stats.star_reexports.into_iter().collect(),
        raw_direct_imports: stats.direct_imports.into_iter().collect(),
        flag_refs: stats.flag_refs,
        protected_aspects: stats.protected_aspects.into_iter().collect(),
        is_entrypoint_hint: stats.has_main_fn,
        symbols,
        top_level_refs,
        top_level_external_refs,
        package_name: stats.package_name,
        declared_idents: stats.declared_idents.into_iter().collect(),
        local_declared_idents: stats.local_declared_idents.into_iter().collect(),
        has_init_fn: stats.has_init_fn,
        is_reexport_barrel,
        exported_decl_count: stats.exported_decl_count.max(1),
        reexport_stmts: stats.reexports,
        reexport_counts: stats.reexport_counts.into_iter().collect(),
    }
}

pub(crate) fn clean_join(base: &Path, rel: &str) -> String {
    let joined = if base.as_os_str().is_empty() {
        PathBuf::from(rel)
    } else {
        base.join(rel)
    };
    let mut parts: Vec<String> = Vec::new();
    for comp in joined.components() {
        match comp {
            Component::CurDir => {}
            Component::ParentDir => {
                parts.pop();
            }
            Component::Normal(os) => parts.push(os.to_string_lossy().into_owned()),
            Component::RootDir | Component::Prefix(_) => {}
        }
    }
    parts.join("/")
}
