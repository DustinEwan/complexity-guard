pub mod ast_util;
pub(crate) mod boundary;
pub mod cpp;
pub mod git;
pub mod go;
pub mod metrics;
pub mod python;
pub mod rust;
pub(crate) mod scan;
pub mod symbols;
pub mod typescript;

pub use metrics::ExtractedModule;

use crate::cache::{FileStamp, RepoCache};
use crate::config::{
    ComplexityMap, ResolvedProjectScope, ResolvedSpec, deepest_project_index, target_matches_file,
};
use crate::extract::boundary::{infer_boundary_mode, infer_roots};
use crate::extract::cpp::is_c_or_cpp_lang;
use crate::extract::cpp::project::CppProject;
use crate::extract::cpp::resolve::CppLinkerIndex;
use crate::extract::git::GitSignals;
use crate::extract::go::project::GoProject;
use crate::extract::go::resolve::GoPackageIndex;
use crate::extract::python::resolve::{PythonPackageIndex, resolve_python_import};
use crate::extract::rust::resolve::{
    collect_rust_descendant_refs, detect_rust_crate_name, resolve_rust_import,
};
use crate::extract::scan::{
    extract_uncached_parallel, is_test_code_file, is_test_root_file, parallel_map_ordered,
    scan_and_extract_incremental, verify_stamps_unchanged, walk_repo_files,
};
use crate::extract::typescript::project::TsProject;
use crate::extract::typescript::resolve_ts_import;
use crate::ir::{ComplexityIr, Confidence, IR_SCHEMA_VERSION, IrNode, Language, ProtectedAspect};
use anyhow::Result;
use std::collections::{BTreeMap, BTreeSet, HashSet};
use std::path::{Path, PathBuf};

pub(crate) struct RepoWalk {
    pub canonical_root: PathBuf,
    pub candidates: Vec<(String, PathBuf)>,
    pub manifests: BTreeMap<String, String>,
    pub ops_cost: u64,
    pub ignored_files: usize,
}

pub(crate) fn walk_repo(repo_root: &Path) -> RepoWalk {
    let canonical_root = repo_root
        .canonicalize()
        .unwrap_or_else(|_| repo_root.to_path_buf());
    let (candidates, manifests, ops_cost, ignored_files) = walk_repo_files(&canonical_root);
    RepoWalk {
        canonical_root,
        candidates,
        manifests,
        ops_cost,
        ignored_files,
    }
}

pub(crate) fn verify_walk_unchanged(
    walk: &RepoWalk,
    cfg_hash: &str,
    stamps: &BTreeMap<String, FileStamp>,
    saved_at_secs: i64,
) -> Option<String> {
    verify_stamps_unchanged(
        &walk.candidates,
        &walk.manifests,
        walk.ops_cost,
        cfg_hash,
        stamps,
        saved_at_secs,
    )
}

pub struct IncrementalExtractOutcome {
    pub full_hit: bool,
    pub composite_hash: String,
    pub ir: ComplexityIr,
    pub parsed_files: usize,
    pub total_files: usize,
}

#[allow(clippy::too_many_arguments)]
fn resolve_imports(
    from_id: &str,
    lang: Language,
    raw_imports: &[String],
    all_ids: &BTreeSet<String>,
    rust_crate_name: Option<&str>,
    ts_project: &TsProject,
    go_project: &GoProject,
    go_index: &GoPackageIndex,
    cpp_project: &CppProject,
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
            Language::C | Language::Cpp => {
                if let Some(hit) = cpp_project.resolve_include(from_id, raw, all_ids) {
                    resolved.insert(hit);
                }
            }
        }
    }
    resolved.into_iter().collect()
}

fn apply_spec_mappings(
    id: &str,
    spec: &ResolvedSpec,
    map: &ComplexityMap,
    project_scopes: &[ResolvedProjectScope],
    delegated_ids: &HashSet<&str>,
    protected: &mut BTreeSet<ProtectedAspect>,
    volatility: &mut u64,
) {
    let apply_reqs = |reqs: &[String],
                      protected: &mut BTreeSet<ProtectedAspect>,
                      volatility: &mut u64| {
        for req_id in reqs {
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
    };
    for mapping in &map.mappings {
        if target_matches_file(&mapping.target, id) {
            apply_reqs(&mapping.satisfies, protected, volatility);
        }
    }
    if let Some(idx) = deepest_project_index(project_scopes, id) {
        let scope = &project_scopes[idx];
        apply_reqs(&scope.satisfies, protected, volatility);
        for mapping in &scope.mappings {
            if target_matches_file(&mapping.target, id) {
                apply_reqs(&mapping.satisfies, protected, volatility);
            }
        }
    }
}

/// Incremental extraction backed by a `RepoCache` (per-file BLAKE3 + Git HEAD + composite hash)
/// reusing a pre-computed `RepoWalk`.
pub(crate) fn extract_repo_incremental_from_walk(
    walk: &RepoWalk,
    spec: &ResolvedSpec,
    map: &ComplexityMap,
    cache: &mut RepoCache,
    cfg_hash: &str,
    head_sha: Option<String>,
) -> Result<IncrementalExtractOutcome> {
    let (composite_hash, parsed_files, total_files) = scan_and_extract_incremental(
        &walk.candidates,
        &walk.manifests,
        walk.ops_cost,
        cfg_hash,
        cache,
    )?;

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

    let git_signals = if head_sha.is_some() && cache.git_head == head_sha {
        cache.git_signals.clone()
    } else {
        let fresh = GitSignals::collect(&walk.canonical_root, 200);
        cache.git_head = head_sha;
        cache.git_signals = fresh.clone();
        fresh
    };

    let extracted_refs: BTreeMap<&str, &ExtractedModule> = cache
        .files
        .iter()
        .map(|(k, v)| (k.as_str(), &v.module))
        .collect();
    let ir = build_ir(
        &walk.canonical_root,
        &extracted_refs,
        walk.ops_cost,
        walk.ignored_files,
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
    let canonical_root = repo_root
        .canonicalize()
        .unwrap_or_else(|_| repo_root.to_path_buf());
    let (candidates, _manifests, ops_cost, ignored_files) = walk_repo_files(&canonical_root);
    let extracted = extract_uncached_parallel(&candidates)?;
    let git_signals = GitSignals::collect(&canonical_root, 200);
    let extracted_refs: BTreeMap<&str, &ExtractedModule> =
        extracted.iter().map(|(k, v)| (k.as_str(), v)).collect();
    Ok(build_ir(
        &canonical_root,
        &extracted_refs,
        ops_cost,
        ignored_files,
        &git_signals,
        spec,
        map,
    ))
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
    let (candidates, _manifests, ops_cost, ignored_files) = walk_repo_files(&canonical_root);
    let extracted = extract_uncached_parallel(&candidates)?;
    let git_signals = GitSignals::collect_at_ref(git_repo_root, git_ref, 200);
    let extracted_refs: BTreeMap<&str, &ExtractedModule> =
        extracted.iter().map(|(k, v)| (k.as_str(), v)).collect();
    Ok(build_ir(
        &canonical_root,
        &extracted_refs,
        ops_cost,
        ignored_files,
        &git_signals,
        spec,
        map,
    ))
}

fn go_testing_helper_packages<'a>(
    extracted: &BTreeMap<&'a str, &'a ExtractedModule>,
) -> HashSet<(&'a str, &'a str)> {
    let mut pkgs: HashSet<(&'a str, &'a str)> = HashSet::new();
    for (&id, &m) in extracted {
        if m.language != Language::Go || is_test_code_file(id) {
            continue;
        }
        if m.raw_imports.iter().any(|r| r == "testing") {
            let dir = id.rsplit_once('/').map_or("", |(d, _)| d);
            if let Some(pkg) = m.package_name.as_deref() {
                pkgs.insert((dir, pkg));
            }
        }
    }
    pkgs
}

fn is_go_testing_helper(
    id: &str,
    m: &ExtractedModule,
    go_testing_pkgs: &HashSet<(&str, &str)>,
) -> bool {
    if m.language != Language::Go || go_testing_pkgs.is_empty() {
        return false;
    }
    let dir = id.rsplit_once('/').map_or("", |(d, _)| d);
    m.package_name
        .as_deref()
        .is_some_and(|pkg| go_testing_pkgs.contains(&(dir, pkg)))
}

fn build_ir<'a>(
    canonical_root: &Path,
    extracted: &BTreeMap<&'a str, &'a ExtractedModule>,
    ops_cost: u64,
    ignored_files: usize,
    git_signals: &GitSignals,
    spec: &ResolvedSpec,
    map: &ComplexityMap,
) -> ComplexityIr {
    let go_testing_pkgs = go_testing_helper_packages(extracted);
    let mut prod_extracted: BTreeMap<&'a str, &'a ExtractedModule> = BTreeMap::new();
    let mut test_extracted: BTreeMap<&'a str, &'a ExtractedModule> = BTreeMap::new();
    for (&id, &m) in extracted {
        if is_test_code_file(id)
            || is_go_testing_helper(id, m, &go_testing_pkgs)
            || map.matches_test_path(id)
        {
            test_extracted.insert(id, m);
        } else {
            prod_extracted.insert(id, m);
        }
    }

    let prod_ids: BTreeSet<String> = prod_extracted.keys().map(|&k| k.to_string()).collect();
    let all_ids: BTreeSet<String> = extracted.keys().map(|&k| k.to_string()).collect();
    let rust_crate_name = detect_rust_crate_name(canonical_root);
    let ts_project = TsProject::load(canonical_root);
    let go_project = GoProject::load(canonical_root, &all_ids);
    let go_index_prod = GoPackageIndex::build(&prod_extracted);
    let go_index_all = GoPackageIndex::build(extracted);
    let cpp_project = CppProject::load(canonical_root, &all_ids);
    let cpp_index_prod = CppLinkerIndex::build(&prod_extracted, &prod_ids, &cpp_project);
    let cpp_index_all = CppLinkerIndex::build(extracted, &all_ids, &cpp_project);
    let py_index_prod = PythonPackageIndex::build(&prod_extracted);
    let project_scopes = map.flattened_projects();
    let delegated_ids = map.delegated_ids();

    let prod_list: Vec<(&'a str, &'a ExtractedModule)> =
        prod_extracted.iter().map(|(&id, &m)| (id, m)).collect();
    let mut nodes: Vec<IrNode> = parallel_map_ordered(&prod_list, |&(id, m)| {
        build_single_node(
            id,
            m,
            &prod_extracted,
            &prod_ids,
            rust_crate_name.as_deref(),
            &ts_project,
            &go_project,
            &go_index_prod,
            &cpp_project,
            &cpp_index_prod,
            &py_index_prod,
            git_signals,
            spec,
            map,
            &project_scopes,
            &delegated_ids,
        )
    });

    propagate_reexport_surfaces(
        &mut nodes,
        &prod_extracted,
        &prod_ids,
        rust_crate_name.as_deref(),
        &ts_project,
        &go_project,
        &go_index_prod,
        &cpp_project,
    );

    let (test_nodes, test_roots) = build_test_stratum(
        &test_extracted,
        extracted,
        &all_ids,
        rust_crate_name.as_deref(),
        &ts_project,
        &go_project,
        &go_index_all,
        &cpp_project,
        &cpp_index_all,
        git_signals,
        spec,
        map,
        &project_scopes,
        &delegated_ids,
    );

    let boundary_mode = infer_boundary_mode(canonical_root, &prod_extracted, spec);
    let roots = infer_roots(
        &prod_extracted,
        &nodes,
        map,
        &project_scopes,
        boundary_mode,
        &ts_project,
        &cpp_index_prod,
    );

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
fn build_single_node<'a>(
    id: &str,
    m: &ExtractedModule,
    scope_extracted: &BTreeMap<&'a str, &'a ExtractedModule>,
    resolve_ids: &BTreeSet<String>,
    rust_crate_name: Option<&str>,
    ts_project: &TsProject,
    go_project: &GoProject,
    go_index: &GoPackageIndex<'_>,
    cpp_project: &CppProject,
    cpp_index: &CppLinkerIndex,
    py_index: &PythonPackageIndex,
    git_signals: &GitSignals,
    spec: &ResolvedSpec,
    map: &ComplexityMap,
    project_scopes: &[ResolvedProjectScope],
    delegated_ids: &HashSet<&str>,
) -> IrNode {
    let import_deps: BTreeSet<String> = if m.raw_imports.is_empty() {
        BTreeSet::new()
    } else {
        resolve_imports(
            id,
            m.language,
            &m.raw_imports,
            resolve_ids,
            rust_crate_name,
            ts_project,
            go_project,
            go_index,
            cpp_project,
        )
        .into_iter()
        .collect()
    };
    let same_runtime = m.raw_runtime_imports == m.raw_imports;
    let runtime_owned: Option<BTreeSet<String>> = if same_runtime {
        None
    } else {
        Some(
            resolve_imports(
                id,
                m.language,
                &m.raw_runtime_imports,
                resolve_ids,
                rust_crate_name,
                ts_project,
                go_project,
                go_index,
                cpp_project,
            )
            .into_iter()
            .collect(),
        )
    };
    let mut deps_set = import_deps.clone();
    let mut cpp_linker = BTreeSet::new();
    if m.language == Language::Go {
        deps_set.extend(go_index.sibling_deps(id, m));
    } else if is_c_or_cpp_lang(m.language) {
        cpp_linker = cpp_index.linker_deps(id, m, &import_deps, resolve_ids);
        deps_set.extend(cpp_linker.iter().cloned());
    }
    let runtime_deps = runtime_owned.as_ref().unwrap_or(&import_deps);
    let cpp_type_only = if is_c_or_cpp_lang(m.language) {
        cpp_index.compile_time_header_deps(id, &deps_set, scope_extracted)
    } else {
        BTreeSet::new()
    };
    let deps: Vec<String> = deps_set.into_iter().collect();
    let type_only_deps: Vec<String> = if same_runtime && m.language != Language::Go && cpp_type_only.is_empty() {
        Vec::new()
    } else {
        deps.iter()
            .filter(|d| {
                (!runtime_deps.contains(d.as_str()) && !cpp_linker.contains(d.as_str()))
                    || cpp_type_only.contains(d.as_str())
            })
            .cloned()
            .collect()
    };
    let star_reexports = if m.raw_star_reexports.is_empty() {
        Vec::new()
    } else {
        resolve_imports(
            id,
            m.language,
            &m.raw_star_reexports,
            resolve_ids,
            rust_crate_name,
            ts_project,
            go_project,
            go_index,
            cpp_project,
        )
    };
    let direct_import_deps = if m.raw_direct_imports.is_empty() {
        Vec::new()
    } else {
        resolve_imports(
            id,
            m.language,
            &m.raw_direct_imports,
            resolve_ids,
            rust_crate_name,
            ts_project,
            go_project,
            go_index,
            cpp_project,
        )
    };
    let reexport_targets = if m.is_reexport_barrel || m.reexport_counts.is_empty() {
        Vec::new()
    } else {
        let reexport_raws: Vec<String> =
            m.reexport_counts.iter().map(|(raw, _)| raw.clone()).collect();
        resolve_imports(
            id,
            m.language,
            &reexport_raws,
            resolve_ids,
            rust_crate_name,
            ts_project,
            go_project,
            go_index,
            cpp_project,
        )
    };
    let mut volatility = git_signals.volatility_for(id);
    let leaky = m.is_reexport_barrel || git_signals.is_leaky(id, &deps);
    let mut protected: BTreeSet<ProtectedAspect> = m.protected_aspects.iter().copied().collect();
    apply_spec_mappings(
        id,
        spec,
        map,
        project_scopes,
        delegated_ids,
        &mut protected,
        &mut volatility,
    );

    let mut top_level_refs = m.top_level_refs.clone();
    if m.language == Language::Python {
        top_level_refs.extend(py_index.referenced_symbols(id, m));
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
fn build_test_stratum<'a>(
    test_extracted: &BTreeMap<&'a str, &'a ExtractedModule>,
    all_extracted: &BTreeMap<&'a str, &'a ExtractedModule>,
    all_ids: &BTreeSet<String>,
    rust_crate_name: Option<&str>,
    ts_project: &TsProject,
    go_project: &GoProject,
    go_index_all: &GoPackageIndex<'_>,
    cpp_project: &CppProject,
    cpp_index_all: &CppLinkerIndex,
    git_signals: &GitSignals,
    spec: &ResolvedSpec,
    map: &ComplexityMap,
    project_scopes: &[ResolvedProjectScope],
    delegated_ids: &HashSet<&str>,
) -> (Vec<IrNode>, Vec<String>) {
    let empty_py = PythonPackageIndex::default();
    let test_list: Vec<(&'a str, &'a ExtractedModule)> =
        test_extracted.iter().map(|(&id, &m)| (id, m)).collect();
    let test_roots: Vec<String> = test_list
        .iter()
        .filter(|&&(id, m)| is_test_root_file(id, m))
        .map(|&(id, _)| id.to_string())
        .collect();
    let test_nodes = parallel_map_ordered(&test_list, |&(id, m)| {
        build_single_node(
            id,
            m,
            all_extracted,
            all_ids,
            rust_crate_name,
            ts_project,
            go_project,
            go_index_all,
            cpp_project,
            cpp_index_all,
            &empty_py,
            git_signals,
            spec,
            map,
            project_scopes,
            delegated_ids,
        )
    });
    (test_nodes, test_roots)
}

#[allow(clippy::too_many_arguments)]
fn collect_reexport_target_counts<'a>(
    extracted: &BTreeMap<&'a str, &'a ExtractedModule>,
    all_ids: &BTreeSet<String>,
    rust_crate_name: Option<&str>,
    ts_project: &TsProject,
    go_project: &GoProject,
    go_index: &GoPackageIndex<'_>,
    cpp_project: &CppProject,
) -> BTreeMap<String, BTreeMap<String, u64>> {
    let mut out: BTreeMap<String, BTreeMap<String, u64>> = BTreeMap::new();
    for (&id, &m) in extracted {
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
                cpp_project,
            );
            for t in targets {
                counts
                    .entry(t)
                    .and_modify(|c| *c = c.saturating_add(*cnt))
                    .or_insert(*cnt);
            }
        }
        if !counts.is_empty() {
            out.insert(id.to_string(), counts);
        }
    }
    out
}

#[allow(clippy::too_many_arguments)]
fn propagate_reexport_surfaces<'a>(
    nodes: &mut [IrNode],
    extracted: &BTreeMap<&'a str, &'a ExtractedModule>,
    all_ids: &BTreeSet<String>,
    rust_crate_name: Option<&str>,
    ts_project: &TsProject,
    go_project: &GoProject,
    go_index: &GoPackageIndex<'_>,
    cpp_project: &CppProject,
) {
    let reexport_target_counts = collect_reexport_target_counts(
        extracted,
        all_ids,
        rust_crate_name,
        ts_project,
        go_project,
        go_index,
        cpp_project,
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

fn compute_barrel_pass_through<'a>(
    tcounts: &BTreeMap<String, u64>,
    snap_surface: &BTreeMap<String, u64>,
    extracted: &BTreeMap<&'a str, &'a ExtractedModule>,
) -> u64 {
    tcounts
        .iter()
        .map(|(target_id, &reexp_cnt)| {
            let t_surf = snap_surface.get(target_id).copied().unwrap_or(0);
            let t_decls = extracted
                .get(target_id.as_str())
                .map_or(1, |m| m.exported_decl_count.max(1));
            let k = reexp_cnt.min(t_decls);
            t_surf.saturating_mul(k).div_ceil(t_decls)
        })
        .fold(0u64, |a, b| a.saturating_add(b))
}

