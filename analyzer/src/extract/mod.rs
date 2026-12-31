pub mod ast_util;
pub mod git;
pub mod go;
pub mod metrics;
pub mod python;
pub mod rust;
pub mod symbols;
pub mod typescript;

pub use metrics::ExtractedModule;

use crate::cache::{CachedFile, RepoCache};
use crate::config::{
    ComplexityMap, IGNORE_FILE, ResolvedSpec, glob_matches, is_ignored_path, load_ignore_patterns,
    target_matches_file,
};
use crate::extract::git::GitSignals;
use crate::extract::go::parse_go;
use crate::extract::go::project::GoProject;
use crate::extract::go::resolve::{GoPackageIndex, is_internal_go_path};
use crate::extract::metrics::detect_language;
use crate::extract::python::{
    collect_python_imported_symbols, is_top_level_python_pkg_init, parse_python,
    resolve_python_import,
};
use crate::extract::rust::parse_rust;
use crate::extract::rust::resolve::{
    collect_rust_descendant_refs, detect_rust_crate_name, resolve_rust_import,
};
use crate::extract::typescript::project::TsProject;
use crate::extract::typescript::{parse_typescript, resolve_ts_import};
use crate::ir::{
    BoundaryMode, ComplexityIr, Confidence, IR_SCHEMA_VERSION, IrNode, Language, ProtectedAspect,
};
use anyhow::Result;
use ignore::WalkBuilder;
use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::{Path, PathBuf};

pub struct IncrementalExtractOutcome {
    pub full_hit: bool,
    pub composite_hash: String,
    pub ir: ComplexityIr,
    pub parsed_files: usize,
    pub total_files: usize,
}

struct ScannedFile {
    abs_path: PathBuf,
    blake3_hex: String,
}

fn parse_module(path: &str, source: &str) -> Result<Option<ExtractedModule>> {
    let in_test_file = is_test_code_file(path);
    match detect_language(path) {
        Some(Language::Typescript) => Ok(Some(parse_typescript(path, source, in_test_file)?)),
        Some(Language::Rust) => Ok(Some(parse_rust(path, source, in_test_file)?)),
        Some(Language::Python) => Ok(Some(parse_python(path, source)?)),
        Some(Language::Go) => parse_go(path, source),
        None => Ok(None),
    }
}

fn resolve_imports(
    from_id: &str,
    lang: Language,
    raw_imports: &[String],
    all_ids: &BTreeSet<String>,
    rust_crate_name: Option<&str>,
    ts_project: &TsProject,
    go_project: &GoProject,
    go_index: &GoPackageIndex,
) -> Vec<String> {
    let mut resolved = BTreeSet::new();
    let parent = Path::new(from_id).parent().unwrap_or_else(|| Path::new(""));
    for raw in raw_imports {
        match lang {
            Language::Typescript => {
                resolve_ts_import(from_id, parent, raw, all_ids, ts_project, &mut resolved)
            }
            Language::Rust => {
                resolve_rust_import(from_id, parent, raw, all_ids, rust_crate_name, &mut resolved)
            }
            Language::Python => {
                resolve_python_import(from_id, parent, raw, all_ids, &mut resolved)
            }
            Language::Go => go_index.resolve_import(from_id, raw, go_project, &mut resolved),
        }
    }
    resolved.into_iter().collect()
}

fn is_manifest_file(rel: &str) -> bool {
    let file_name = Path::new(rel)
        .file_name()
        .and_then(|s| s.to_str())
        .unwrap_or("");
    matches!(
        file_name,
        "tsconfig.json" | "package.json" | "Cargo.toml" | "pyproject.toml" | "go.mod" | "go.work"
    )
}

fn scan_repo_files(
    canonical_root: &Path,
) -> (BTreeMap<String, ScannedFile>, BTreeMap<String, String>, u64, usize) {
    let mut files: BTreeMap<String, ScannedFile> = BTreeMap::new();
    let mut manifests: BTreeMap<String, String> = BTreeMap::new();
    let mut ops_cost: u64 = 0;
    let mut ignored_files: usize = 0;
    let ignore_patterns = load_ignore_patterns(canonical_root);

    let mut walker = WalkBuilder::new(canonical_root);
    walker.hidden(false).filter_entry(|entry| {
        let name = entry.file_name().to_string_lossy();
        !matches!(
            name.as_ref(),
            ".git" | ".lake" | "target" | "node_modules" | "dist" | "__pycache__" | ".venv" | "vendor"
        )
    });

    for entry in walker.build().flatten() {
        if !entry.file_type().map(|ft| ft.is_file()).unwrap_or(false) {
            continue;
        }
        let abs_path = entry.path().to_path_buf();
        let Ok(rel) = abs_path.strip_prefix(canonical_root) else {
            continue;
        };
        let rel_str = normalize_rel(rel);
        ops_cost += ops_weight_for_path(&rel_str);

        if (is_manifest_file(&rel_str) || rel_str == IGNORE_FILE)
            && !is_non_code_excluded(&rel_str)
            && !is_test_code_file(&rel_str)
        {
            if let Ok(bytes) = fs::read(&abs_path) {
                manifests.insert(rel_str.clone(), blake3::hash(&bytes).to_hex().to_string());
            }
        }

        if is_non_code_excluded(&rel_str) || detect_language(&rel_str).is_none() {
            continue;
        }
        if !ignore_patterns.is_empty() && is_ignored_path(&rel_str, &ignore_patterns) {
            ignored_files += 1;
            continue;
        }
        if let Ok(bytes) = fs::read(&abs_path) {
            let blake3_hex = blake3::hash(&bytes).to_hex().to_string();
            files.insert(
                rel_str,
                ScannedFile {
                    abs_path,
                    blake3_hex,
                },
            );
        }
    }
    (files, manifests, ops_cost, ignored_files)
}

fn compute_composite_hash(
    scanned: &BTreeMap<String, ScannedFile>,
    manifests: &BTreeMap<String, String>,
    ops_cost: u64,
    cfg_hash: &str,
) -> String {
    let mut hasher = blake3::Hasher::new();
    hasher.update(cfg_hash.as_bytes());
    hasher.update(&ops_cost.to_le_bytes());
    for (rel, hex) in manifests {
        hasher.update(b"M:");
        hasher.update(rel.as_bytes());
        hasher.update(b"\0");
        hasher.update(hex.as_bytes());
        hasher.update(b"\n");
    }
    for (rel, sf) in scanned {
        hasher.update(rel.as_bytes());
        hasher.update(b"\0");
        hasher.update(sf.blake3_hex.as_bytes());
        hasher.update(b"\n");
    }
    hasher.finalize().to_hex().to_string()
}

fn extract_modules_incremental(
    scanned: &BTreeMap<String, ScannedFile>,
    cache: &mut RepoCache,
) -> Result<(BTreeMap<String, ExtractedModule>, usize)> {
    let mut extracted: BTreeMap<String, ExtractedModule> = BTreeMap::new();
    let mut new_cache_files: BTreeMap<String, CachedFile> = BTreeMap::new();
    let mut parsed_files = 0usize;

    for (rel, sf) in scanned {
        if let Some(cached) = cache.files.get(rel) {
            if cached.blake3_hex == sf.blake3_hex {
                extracted.insert(rel.clone(), cached.module.clone());
                new_cache_files.insert(rel.clone(), cached.clone());
                continue;
            }
        }
        if let Ok(source) = fs::read_to_string(&sf.abs_path) {
            if let Some(module) = parse_module(rel, &source)? {
                parsed_files += 1;
                new_cache_files.insert(
                    rel.clone(),
                    CachedFile {
                        blake3_hex: sf.blake3_hex.clone(),
                        module: module.clone(),
                    },
                );
                extracted.insert(rel.clone(), module);
            }
        }
    }

    cache.files = new_cache_files;
    Ok((extracted, parsed_files))
}

fn apply_spec_mappings(
    id: &str,
    spec: &ResolvedSpec,
    map: &ComplexityMap,
    protected: &mut BTreeSet<ProtectedAspect>,
    volatility: &mut u64,
) {
    let delegated_ids = map.delegated_ids();
    for mapping in &map.mappings {
        if !target_matches_file(&mapping.target, id) {
            continue;
        }
        for req_id in &mapping.satisfies {
            if delegated_ids.contains(req_id.as_str()) {
                continue;
            }
            if let Some(req) = spec.requirements.get(req_id) {
                protected.extend(req.protects.iter().copied());
                if let Some(v) = req.volatility {
                    *volatility = (*volatility).max(v);
                }
            }
        }
    }
}

/// Incremental extraction backed by a `RepoCache` (per-file BLAKE3 + Git HEAD + composite hash).
pub fn extract_repo_incremental(
    repo_root: &Path,
    spec: &ResolvedSpec,
    map: &ComplexityMap,
    cache: &mut RepoCache,
    cfg_hash: &str,
    head_sha: Option<String>,
) -> Result<IncrementalExtractOutcome> {
    let canonical_root = repo_root
        .canonicalize()
        .unwrap_or_else(|_| repo_root.to_path_buf());
    let (scanned, manifests, ops_cost, ignored_files) = scan_repo_files(&canonical_root);
    let total_files = scanned.len();
    let composite_hash = compute_composite_hash(&scanned, &manifests, ops_cost, cfg_hash);

    if cache.composite_hash.as_deref() == Some(composite_hash.as_str()) {
        if let Some(ir) = cache.ir.clone() {
            return Ok(IncrementalExtractOutcome {
                full_hit: true,
                composite_hash,
                ir,
                parsed_files: 0,
                total_files,
            });
        }
    }

    let (extracted, parsed_files) = extract_modules_incremental(&scanned, cache)?;
    let git_signals = if head_sha.is_some() && cache.git_head == head_sha {
        cache.git_signals.clone()
    } else {
        let fresh = GitSignals::collect(&canonical_root, 200);
        cache.git_head = head_sha;
        cache.git_signals = fresh.clone();
        fresh
    };

    let ir = build_ir(
        &canonical_root,
        &extracted,
        ops_cost,
        ignored_files,
        &git_signals,
        spec,
        map,
    );
    Ok(IncrementalExtractOutcome {
        full_hit: false,
        composite_hash,
        ir,
        parsed_files,
        total_files,
    })
}

/// Extract a language-agnostic `ComplexityIr` from `repo_root` using Tree-sitter + Git
/// and applying resolved requirements from `.complexity/spec.yaml` via `.complexity/map.yaml`.
pub fn extract_repo(
    repo_root: &Path,
    spec: &ResolvedSpec,
    map: &ComplexityMap,
) -> Result<ComplexityIr> {
    let mut ephemeral = RepoCache::default();
    let out = extract_repo_incremental(repo_root, spec, map, &mut ephemeral, "", None)?;
    Ok(out.ir)
}

/// Extract a `ComplexityIr` from `snapshot_root` while sourcing Git churn/leakiness history
/// from `git_repo_root` at `git_ref` (used for accurate Git-ref `cx diff` comparisons).
pub fn extract_repo_at_ref(
    snapshot_root: &Path,
    git_repo_root: &Path,
    git_ref: Option<&str>,
    spec: &ResolvedSpec,
    map: &ComplexityMap,
) -> Result<ComplexityIr> {
    let canonical_root = snapshot_root
        .canonicalize()
        .unwrap_or_else(|_| snapshot_root.to_path_buf());
    let (scanned, _manifests, ops_cost, ignored_files) = scan_repo_files(&canonical_root);
    let mut ephemeral = RepoCache::default();
    let (extracted, _) = extract_modules_incremental(&scanned, &mut ephemeral)?;
    let git_signals = GitSignals::collect_at_ref(git_repo_root, git_ref, 200);
    Ok(build_ir(
        &canonical_root,
        &extracted,
        ops_cost,
        ignored_files,
        &git_signals,
        spec,
        map,
    ))
}

fn build_ir(
    canonical_root: &Path,
    extracted: &BTreeMap<String, ExtractedModule>,
    ops_cost: u64,
    ignored_files: usize,
    git_signals: &GitSignals,
    spec: &ResolvedSpec,
    map: &ComplexityMap,
) -> ComplexityIr {
    let mut prod_extracted: BTreeMap<String, ExtractedModule> = BTreeMap::new();
    let mut test_extracted: BTreeMap<String, ExtractedModule> = BTreeMap::new();
    for (id, m) in extracted {
        if is_test_code_file(id) {
            test_extracted.insert(id.clone(), m.clone());
        } else {
            prod_extracted.insert(id.clone(), m.clone());
        }
    }

    let prod_ids: BTreeSet<String> = prod_extracted.keys().cloned().collect();
    let all_ids: BTreeSet<String> = extracted.keys().cloned().collect();
    let rust_crate_name = detect_rust_crate_name(canonical_root);
    let ts_project = TsProject::load(canonical_root);
    let go_project = GoProject::load(canonical_root, &all_ids);
    let go_index_prod = GoPackageIndex::build(&prod_extracted);
    let go_index_all = GoPackageIndex::build(extracted);
    let py_imported_syms_prod = collect_python_imported_symbols(&prod_extracted);

    let mut nodes: Vec<IrNode> = Vec::with_capacity(prod_extracted.len());
    for (id, m) in &prod_extracted {
        nodes.push(build_single_node(
            id,
            m,
            &prod_extracted,
            &prod_ids,
            rust_crate_name.as_deref(),
            &ts_project,
            &go_project,
            &go_index_prod,
            &py_imported_syms_prod,
            git_signals,
            spec,
            map,
        ));
    }

    propagate_reexport_surfaces(
        &mut nodes,
        &prod_extracted,
        &prod_ids,
        rust_crate_name.as_deref(),
        &ts_project,
        &go_project,
        &go_index_prod,
    );

    let (test_nodes, test_roots) = build_test_stratum(
        &test_extracted,
        extracted,
        &all_ids,
        rust_crate_name.as_deref(),
        &ts_project,
        &go_project,
        &go_index_all,
        git_signals,
        spec,
        map,
    );

    let boundary_mode = infer_boundary_mode(canonical_root, &prod_extracted, spec);
    let roots = infer_roots(&prod_extracted, &nodes, map, boundary_mode, &ts_project);

    ComplexityIr {
        schema_version: IR_SCHEMA_VERSION.to_string(),
        root: canonical_root.display().to_string(),
        boundary_mode,
        confidence: Confidence::ModuleGraph,
        roots,
        ops_cost,
        ignored_files,
        nodes,
        test_roots,
        test_nodes,
    }
}

#[allow(clippy::too_many_arguments)]
fn build_single_node(
    id: &str,
    m: &ExtractedModule,
    scope_extracted: &BTreeMap<String, ExtractedModule>,
    resolve_ids: &BTreeSet<String>,
    rust_crate_name: Option<&str>,
    ts_project: &TsProject,
    go_project: &GoProject,
    go_index: &GoPackageIndex,
    py_imported_syms: &BTreeSet<String>,
    git_signals: &GitSignals,
    spec: &ResolvedSpec,
    map: &ComplexityMap,
) -> IrNode {
    let mut deps_set: BTreeSet<String> = resolve_imports(
        id,
        m.language,
        &m.raw_imports,
        resolve_ids,
        rust_crate_name,
        ts_project,
        go_project,
        go_index,
    )
    .into_iter()
    .collect();
    let runtime_deps: BTreeSet<String> = resolve_imports(
        id,
        m.language,
        &m.raw_runtime_imports,
        resolve_ids,
        rust_crate_name,
        ts_project,
        go_project,
        go_index,
    )
    .into_iter()
    .collect();
    if m.language == Language::Go {
        deps_set.extend(go_index.sibling_deps(id, m));
    }
    let deps: Vec<String> = deps_set.into_iter().collect();
    let type_only_deps: Vec<String> = deps
        .iter()
        .filter(|d| !runtime_deps.contains(d.as_str()))
        .cloned()
        .collect();
    let star_reexports = resolve_imports(
        id,
        m.language,
        &m.raw_star_reexports,
        resolve_ids,
        rust_crate_name,
        ts_project,
        go_project,
        go_index,
    );
    let direct_import_deps = resolve_imports(
        id,
        m.language,
        &m.raw_direct_imports,
        resolve_ids,
        rust_crate_name,
        ts_project,
        go_project,
        go_index,
    );
    let reexport_raws: Vec<String> =
        m.reexport_counts.iter().map(|(raw, _)| raw.clone()).collect();
    let reexport_targets = if m.is_reexport_barrel || reexport_raws.is_empty() {
        Vec::new()
    } else {
        resolve_imports(
            id,
            m.language,
            &reexport_raws,
            resolve_ids,
            rust_crate_name,
            ts_project,
            go_project,
            go_index,
        )
    };
    let mut volatility = git_signals.volatility_for(id);
    let leaky = m.is_reexport_barrel || git_signals.is_leaky(id, &deps);
    let mut protected: BTreeSet<ProtectedAspect> = m.protected_aspects.iter().copied().collect();
    apply_spec_mappings(id, spec, map, &mut protected, &mut volatility);

    let mut top_level_refs = m.top_level_refs.clone();
    if m.language == Language::Python {
        top_level_refs.extend(
            m.symbols
                .iter()
                .filter(|s| py_imported_syms.contains(&s.name))
                .map(|s| s.name.clone()),
        );
    } else if m.language == Language::Rust {
        top_level_refs.extend(collect_rust_descendant_refs(id, m, scope_extracted));
    } else if m.language == Language::Go {
        top_level_refs.extend(go_index.sibling_referenced_symbols(id, m));
    }

    IrNode {
        id: id.to_string(),
        path: id.to_string(),
        language: m.language,
        role: m.role,
        impl_cost: m.impl_cost,
        surface: m.surface,
        volatility,
        leaky,
        deps,
        type_only_deps,
        star_reexports,
        protected_aspects: protected.into_iter().collect(),
        flag_refs: m.flag_refs.clone(),
        symbols: m.symbols.clone(),
        type_decls: m.type_decls.clone(),
        top_level_refs,
        top_level_external_refs: m.top_level_external_refs.clone(),
        is_reexport_barrel: m.is_reexport_barrel,
        declared_idents: m.declared_idents.clone(),
        local_declared_idents: m.local_declared_idents.clone(),
        reexport_targets,
        direct_import_deps,
        reexport_surface: 0,
        reexport_impl_cost: if m.is_reexport_barrel { 0 } else { m.reexport_stmts },
    }
}

#[allow(clippy::too_many_arguments)]
fn build_test_stratum(
    test_extracted: &BTreeMap<String, ExtractedModule>,
    all_extracted: &BTreeMap<String, ExtractedModule>,
    all_ids: &BTreeSet<String>,
    rust_crate_name: Option<&str>,
    ts_project: &TsProject,
    go_project: &GoProject,
    go_index_all: &GoPackageIndex,
    git_signals: &GitSignals,
    spec: &ResolvedSpec,
    map: &ComplexityMap,
) -> (Vec<IrNode>, Vec<String>) {
    let empty_py = BTreeSet::new();
    let mut test_nodes = Vec::with_capacity(test_extracted.len());
    let mut test_roots = Vec::new();
    for (id, m) in test_extracted {
        if is_test_root_file(id, m) {
            test_roots.push(id.clone());
        }
        test_nodes.push(build_single_node(
            id,
            m,
            all_extracted,
            all_ids,
            rust_crate_name,
            ts_project,
            go_project,
            go_index_all,
            &empty_py,
            git_signals,
            spec,
            map,
        ));
    }
    (test_nodes, test_roots)
}

#[allow(clippy::too_many_arguments)]
fn collect_reexport_target_counts(
    extracted: &BTreeMap<String, ExtractedModule>,
    all_ids: &BTreeSet<String>,
    rust_crate_name: Option<&str>,
    ts_project: &TsProject,
    go_project: &GoProject,
    go_index: &GoPackageIndex,
) -> BTreeMap<String, BTreeMap<String, u64>> {
    let mut out: BTreeMap<String, BTreeMap<String, u64>> = BTreeMap::new();
    for (id, m) in extracted {
        if m.reexport_counts.is_empty() {
            continue;
        }
        let mut counts: BTreeMap<String, u64> = BTreeMap::new();
        for (raw, cnt) in &m.reexport_counts {
            let targets = resolve_imports(
                id,
                m.language,
                std::slice::from_ref(raw),
                all_ids,
                rust_crate_name,
                ts_project,
                go_project,
                go_index,
            );
            for t in targets {
                counts
                    .entry(t)
                    .and_modify(|c| *c = c.saturating_add(*cnt))
                    .or_insert(*cnt);
            }
        }
        if !counts.is_empty() {
            out.insert(id.clone(), counts);
        }
    }
    out
}

#[allow(clippy::too_many_arguments)]
fn propagate_reexport_surfaces(
    nodes: &mut [IrNode],
    extracted: &BTreeMap<String, ExtractedModule>,
    all_ids: &BTreeSet<String>,
    rust_crate_name: Option<&str>,
    ts_project: &TsProject,
    go_project: &GoProject,
    go_index: &GoPackageIndex,
) {
    let reexport_target_counts = collect_reexport_target_counts(
        extracted,
        all_ids,
        rust_crate_name,
        ts_project,
        go_project,
        go_index,
    );
    if reexport_target_counts.is_empty() {
        return;
    }

    let base_surface: BTreeMap<String, u64> =
        nodes.iter().map(|n| (n.id.clone(), n.surface)).collect();

    // Fixpoint pass (handles stacked barrels and hybrid re-exporters) so pass-through
    // re-exports cannot claim fake surface compression while forwarding symbols verbatim.
    for _ in 0..6 {
        let snap_surface: BTreeMap<String, u64> =
            nodes.iter().map(|n| (n.id.clone(), n.surface)).collect();
        let mut changed = false;
        for node in nodes.iter_mut() {
            let Some(tcounts) = reexport_target_counts.get(&node.id) else {
                continue;
            };
            let pass_through = compute_barrel_pass_through(tcounts, &snap_surface, extracted);
            let base = base_surface.get(&node.id).copied().unwrap_or(node.surface);
            let target_surface = if node.is_reexport_barrel {
                base.max(pass_through)
            } else {
                node.reexport_surface = pass_through;
                base.saturating_add(pass_through)
            };
            if target_surface != node.surface {
                node.surface = target_surface;
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }
}

fn compute_barrel_pass_through(
    tcounts: &BTreeMap<String, u64>,
    snap_surface: &BTreeMap<String, u64>,
    extracted: &BTreeMap<String, ExtractedModule>,
) -> u64 {
    tcounts
        .iter()
        .map(|(target_id, &reexp_cnt)| {
            let t_surf = snap_surface.get(target_id).copied().unwrap_or(0);
            let t_decls = extracted
                .get(target_id)
                .map_or(1, |m| m.exported_decl_count.max(1));
            let k = reexp_cnt.min(t_decls);
            t_surf.saturating_mul(k).div_ceil(t_decls)
        })
        .fold(0u64, |a, b| a.saturating_add(b))
}

fn normalize_rel(p: &Path) -> String {
    p.to_string_lossy().replace('\\', "/")
}

fn ops_weight_for_path(rel: &str) -> u64 {
    let lower = rel.to_ascii_lowercase();
    let file_name = Path::new(&lower)
        .file_name()
        .and_then(|s| s.to_str())
        .unwrap_or("");
    if file_name.starts_with("dockerfile") || file_name.starts_with("docker-compose") {
        5
    } else if lower.ends_with(".tf") {
        6
    } else if lower.starts_with(".github/workflows/")
        && (lower.ends_with(".yml") || lower.ends_with(".yaml"))
    {
        3
    } else if (lower.contains("k8s/") || lower.contains("helm/") || lower.contains("deploy/"))
        && (lower.ends_with(".yml") || lower.ends_with(".yaml"))
    {
        5
    } else {
        0
    }
}

fn infer_boundary_mode(
    repo_root: &Path,
    extracted: &BTreeMap<String, ExtractedModule>,
    spec: &ResolvedSpec,
) -> BoundaryMode {
    if let Some(explicit) = spec.boundary_mode {
        return explicit;
    }

    if repo_root.join("Cargo.toml").exists() {
        let has_lib = extracted.contains_key("src/lib.rs");
        let has_main = extracted.contains_key("src/main.rs");
        if has_lib && !has_main {
            return BoundaryMode::OpenWorld;
        }
        return BoundaryMode::ClosedWorld;
    }

    if let Ok(pkg_raw) = fs::read_to_string(repo_root.join("package.json")) {
        if let Ok(pkg) = serde_json::from_str::<serde_json::Value>(&pkg_raw) {
            let has_exports = pkg.get("exports").is_some() || pkg.get("main").is_some();
            let has_bin = pkg.get("bin").is_some();
            if has_exports && !has_bin {
                return BoundaryMode::OpenWorld;
            }
        }
    }

    if repo_root.join("pyproject.toml").exists() || repo_root.join("setup.py").exists() {
        let has_pkg_init = extracted.keys().any(|k| is_top_level_python_pkg_init(k));
        let has_main = extracted
            .keys()
            .any(|k| k == "main.py" || k.ends_with("/__main__.py"));
        if has_pkg_init && !has_main {
            return BoundaryMode::OpenWorld;
        }
    }

    if repo_root.join("go.mod").exists() {
        let has_go_main = extracted
            .values()
            .any(|m| m.language == Language::Go && m.is_entrypoint_hint);
        if !has_go_main {
            return BoundaryMode::OpenWorld;
        }
        return BoundaryMode::ClosedWorld;
    }

    BoundaryMode::ClosedWorld
}

fn is_open_world_root(n: &IrNode) -> bool {
    let file = Path::new(&n.id)
        .file_name()
        .and_then(|s| s.to_str())
        .unwrap_or("");
    match n.language {
        Language::Python => is_top_level_python_pkg_init(&n.id) || !file.starts_with('_'),
        Language::Rust => matches!(file, "lib.rs" | "main.rs"),
        Language::Typescript => matches!(file, "index.ts" | "index.tsx"),
        Language::Go => !is_internal_go_path(&n.id) && n.symbols.iter().any(|s| s.exported),
    }
}

fn is_closed_world_entrypoint(id: &str, m: &ExtractedModule, ts_project: &TsProject) -> bool {
    let file = Path::new(id)
        .file_name()
        .and_then(|s| s.to_str())
        .unwrap_or("");
    m.is_entrypoint_hint
        || ts_project.is_framework_entrypoint(id)
        || matches!(
            file,
            "main.rs"
                | "lib.rs"
                | "index.ts"
                | "index.tsx"
                | "main.ts"
                | "app.ts"
                | "server.ts"
                | "cli.ts"
                | "main.py"
                | "__main__.py"
                | "app.py"
        )
        || is_top_level_python_pkg_init(id)
}

fn zero_in_degree_roots(nodes: &[IrNode]) -> Vec<String> {
    let referenced: BTreeSet<&str> = nodes
        .iter()
        .flat_map(|n| n.deps.iter().map(String::as_str))
        .collect();
    nodes
        .iter()
        .filter(|n| !referenced.contains(n.id.as_str()))
        .map(|n| n.id.clone())
        .collect()
}

fn expand_entry_patterns(patterns: &[String], all_ids: &BTreeSet<&str>) -> BTreeSet<String> {
    let mut matched = BTreeSet::new();
    for pat in patterns {
        if pat.contains('*') {
            for &id in all_ids {
                if glob_matches(pat, id) {
                    matched.insert(id.to_string());
                }
            }
        } else if all_ids.contains(pat.as_str()) {
            matched.insert(pat.clone());
        }
    }
    matched
}

fn infer_roots(
    extracted: &BTreeMap<String, ExtractedModule>,
    nodes: &[IrNode],
    map: &ComplexityMap,
    boundary_mode: BoundaryMode,
    ts_project: &TsProject,
) -> Vec<String> {
    let all_ids: BTreeSet<&str> = nodes.iter().map(|n| n.id.as_str()).collect();

    if !map.entry_points.is_empty() {
        let explicit = expand_entry_patterns(&map.entry_points, &all_ids);
        if !explicit.is_empty() {
            return explicit.into_iter().collect();
        }
    }

    let extra = expand_entry_patterns(&map.extra_entry_points, &all_ids);

    if boundary_mode == BoundaryMode::OpenWorld {
        let mut open_roots: BTreeSet<String> = nodes
            .iter()
            .filter(|n| is_open_world_root(n))
            .map(|n| n.id.clone())
            .collect();
        open_roots.extend(extra.clone());
        if !open_roots.is_empty() {
            return open_roots.into_iter().collect();
        }
    }

    let mut closed_roots: BTreeSet<String> = extracted
        .iter()
        .filter(|(id, m)| is_closed_world_entrypoint(id, m, ts_project))
        .map(|(id, _)| id.clone())
        .collect();
    closed_roots.extend(extra);
    if !closed_roots.is_empty() {
        return closed_roots.into_iter().collect();
    }

    zero_in_degree_roots(nodes)
}

fn is_non_code_excluded(rel: &str) -> bool {
    let lower = rel.to_ascii_lowercase();
    let file = Path::new(&lower)
        .file_name()
        .and_then(|s| s.to_str())
        .unwrap_or("");
    let excluded_prefix = [
        "testdata/",
        "examples/",
        "example/",
        "docs/",
        "doc/",
        "benches/",
        "bench/",
        "fixtures/",
        "playwright/",
    ];
    excluded_prefix
        .iter()
        .any(|p| lower.starts_with(p) || lower.contains(&format!("/{p}")))
        || file.ends_with(".d.ts")
}

fn is_test_code_file(rel: &str) -> bool {
    let lower = rel.to_ascii_lowercase();
    let file = Path::new(&lower)
        .file_name()
        .and_then(|s| s.to_str())
        .unwrap_or("");
    let test_dirs = ["test/", "tests/", "test-d/"];
    test_dirs
        .iter()
        .any(|p| lower.starts_with(p) || lower.contains(&format!("/{p}")))
        || lower.contains("/__tests__/")
        || file.ends_with(".test.ts")
        || file.ends_with(".test.tsx")
        || file.ends_with(".spec.ts")
        || file.ends_with(".spec.tsx")
        || (file.starts_with("test_") && file.ends_with(".py"))
        || file.ends_with("_test.py")
        || file == "conftest.py"
        || file.ends_with("_test.go")
}

fn is_test_root_file(rel: &str, m: &ExtractedModule) -> bool {
    let lower = rel.to_ascii_lowercase();
    let file = Path::new(&lower)
        .file_name()
        .and_then(|s| s.to_str())
        .unwrap_or("");
    match m.language {
        Language::Rust => m.symbols.iter().any(|s| s.is_test),
        Language::Go => file.ends_with("_test.go"),
        Language::Typescript => {
            file.ends_with(".test.ts")
                || file.ends_with(".test.tsx")
                || file.ends_with(".spec.ts")
                || file.ends_with(".spec.tsx")
        }
        Language::Python => {
            file.starts_with("test_") || file.ends_with("_test.py") || file == "conftest.py"
        }
    }
}
