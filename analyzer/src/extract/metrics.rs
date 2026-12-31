pub(crate) use crate::extract::ast_util::{
    add_param_surface, clean_join, collect_type_refs, detect_flag_call,
    extract_first_quoted_literal, is_decision_node, is_tiny_forwarder, node_text,
    record_common_ast_node, strip_quotes,
};
use crate::ir::{FlagRef, IrSymbol, IrTypeDecl, Language, NodeRole, ProtectedAspect};
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};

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
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub type_decls: Vec<IrTypeDecl>,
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

pub(crate) struct RawTypeDecl {
    pub name: String,
    pub surface: u64,
    pub refs: BTreeSet<String>,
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
    pub reexport_counts: BTreeMap<String, u64>,
    pub raw_type_decls: Vec<RawTypeDecl>,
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
    let type_decls = finalize_type_decls(stats.raw_type_decls, &symbols);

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
        type_decls,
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

fn finalize_type_decls(raw: Vec<RawTypeDecl>, symbols: &[IrSymbol]) -> Vec<IrTypeDecl> {
    if raw.is_empty() {
        return Vec::new();
    }
    let mut by_name: BTreeMap<String, RawTypeDecl> = BTreeMap::new();
    for td in raw {
        by_name
            .entry(td.name.clone())
            .and_modify(|existing| {
                existing.surface = existing.surface.saturating_add(td.surface);
                existing.refs.extend(td.refs.iter().cloned());
            })
            .or_insert(td);
    }
    let mut local_names: BTreeSet<String> = by_name.keys().cloned().collect();
    for s in symbols {
        local_names.insert(s.name.clone());
    }
    by_name
        .into_values()
        .map(|td| {
            let local_refs = td
                .refs
                .into_iter()
                .filter(|r| r != &td.name && local_names.contains(r))
                .collect();
            IrTypeDecl {
                name: td.name,
                surface: td.surface.max(1),
                local_refs,
            }
        })
        .collect()
}
