pub mod git;
pub mod lang;
pub mod ts_project;

use crate::cache::{CachedFile, RepoCache};
use crate::config::{ComplexityMap, ResolvedSpec, glob_matches, target_matches_file};
use crate::extract::git::GitSignals;
use crate::extract::lang::{ExtractedModule, parse_module};
use crate::extract::ts_project::TsProject;
use crate::ir::{
    BoundaryMode, ComplexityIr, Confidence, IR_SCHEMA_VERSION, IrNode, Language, ProtectedAspect,
};
use anyhow::Result;
use ignore::WalkBuilder;
use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::{Component, Path, PathBuf};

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

fn scan_repo_files(canonical_root: &Path) -> (BTreeMap<String, ScannedFile>, u64) {
    let mut files: BTreeMap<String, ScannedFile> = BTreeMap::new();
    let mut ops_cost: u64 = 0;

    let mut walker = WalkBuilder::new(canonical_root);
    walker.hidden(false).filter_entry(|entry| {
        let name = entry.file_name().to_string_lossy();
        !matches!(
            name.as_ref(),
            ".git" | ".lake" | "target" | "node_modules" | "dist" | "__pycache__" | ".venv"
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

        if is_test_file(&rel_str) || lang::detect_language(&rel_str).is_none() {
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
    (files, ops_cost)
}

fn compute_composite_hash(
    canonical_root: &Path,
    scanned: &BTreeMap<String, ScannedFile>,
    ops_cost: u64,
    cfg_hash: &str,
) -> String {
    let mut hasher = blake3::Hasher::new();
    hasher.update(cfg_hash.as_bytes());
    hasher.update(&ops_cost.to_le_bytes());
    for manifest in ["tsconfig.json", "package.json", "Cargo.toml", "pyproject.toml"] {
        if let Ok(bytes) = fs::read(canonical_root.join(manifest)) {
            hasher.update(manifest.as_bytes());
            hasher.update(&bytes);
        }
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

fn collect_python_imported_symbols(
    extracted: &BTreeMap<String, ExtractedModule>,
) -> BTreeSet<String> {
    let mut syms: BTreeSet<String> = BTreeSet::new();
    for m in extracted.values().filter(|m| m.language == Language::Python) {
        for raw in &m.raw_imports {
            let Some((_, rhs)) = raw.split_once(" import ") else {
                continue;
            };
            for part in rhs.split([',', '(', ')', '\n']) {
                let name = part.split(" as ").next().unwrap_or("").trim();
                if !name.is_empty() && name != "*" {
                    syms.insert(name.to_string());
                }
            }
        }
    }
    syms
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
    let (scanned, ops_cost) = scan_repo_files(&canonical_root);
    let total_files = scanned.len();
    let composite_hash = compute_composite_hash(&canonical_root, &scanned, ops_cost, cfg_hash);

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

    let ir = build_ir(&canonical_root, &extracted, ops_cost, &git_signals, spec, map);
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

fn build_ir(
    canonical_root: &Path,
    extracted: &BTreeMap<String, ExtractedModule>,
    ops_cost: u64,
    git_signals: &GitSignals,
    spec: &ResolvedSpec,
    map: &ComplexityMap,
) -> ComplexityIr {
    let all_ids: BTreeSet<String> = extracted.keys().cloned().collect();
    let rust_crate_name = detect_rust_crate_name(canonical_root);
    let ts_project = TsProject::load(canonical_root);
    let py_imported_syms = collect_python_imported_symbols(extracted);

    let mut nodes: Vec<IrNode> = Vec::with_capacity(extracted.len());
    for (id, m) in extracted {
        let deps = resolve_imports(
            id,
            m.language,
            &m.raw_imports,
            &all_ids,
            rust_crate_name.as_deref(),
            &ts_project,
        );
        let runtime_deps: BTreeSet<String> = resolve_imports(
            id,
            m.language,
            &m.raw_runtime_imports,
            &all_ids,
            rust_crate_name.as_deref(),
            &ts_project,
        )
        .into_iter()
        .collect();
        let type_only_deps: Vec<String> = deps
            .iter()
            .filter(|d| !runtime_deps.contains(d.as_str()))
            .cloned()
            .collect();
        let star_reexports = resolve_imports(
            id,
            m.language,
            &m.raw_star_reexports,
            &all_ids,
            rust_crate_name.as_deref(),
            &ts_project,
        );
        let mut volatility = git_signals.volatility_for(id);
        let leaky = git_signals.is_leaky(id, &deps);
        let mut protected: BTreeSet<ProtectedAspect> =
            m.protected_aspects.iter().copied().collect();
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
            top_level_refs.extend(collect_rust_descendant_refs(id, m, extracted));
        }

        nodes.push(IrNode {
            id: id.clone(),
            path: id.clone(),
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
            top_level_refs,
            top_level_external_refs: m.top_level_external_refs.clone(),
        });
    }

    let boundary_mode = infer_boundary_mode(canonical_root, extracted, spec);
    let roots = infer_roots(extracted, &nodes, map, boundary_mode, &ts_project);

    ComplexityIr {
        schema_version: IR_SCHEMA_VERSION.to_string(),
        root: canonical_root.display().to_string(),
        boundary_mode,
        confidence: Confidence::ModuleGraph,
        roots,
        ops_cost,
        nodes,
    }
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
    } else if lower.starts_with(".github/workflows/") && (lower.ends_with(".yml") || lower.ends_with(".yaml")) {
        3
    } else if (lower.contains("k8s/") || lower.contains("helm/") || lower.contains("deploy/"))
        && (lower.ends_with(".yml") || lower.ends_with(".yaml"))
    {
        5
    } else {
        0
    }
}

/// Infer `open_world` (public library/SDK) vs. `closed_world` (application/CLI) from
/// project manifests when `.complexity/spec.yaml` does not explicitly specify `boundary_mode`.
fn infer_boundary_mode(
    repo_root: &Path,
    extracted: &BTreeMap<String, ExtractedModule>,
    spec: &ResolvedSpec,
) -> BoundaryMode {
    if let Some(explicit) = spec.boundary_mode {
        return explicit;
    }

    // Rust library crate: has src/lib.rs and no src/main.rs
    if repo_root.join("Cargo.toml").exists() {
        let has_lib = extracted.contains_key("src/lib.rs");
        let has_main = extracted.contains_key("src/main.rs");
        if has_lib && !has_main {
            return BoundaryMode::OpenWorld;
        }
        return BoundaryMode::ClosedWorld;
    }

    // TypeScript/JS library: package.json defines `exports` or `main` without `bin`
    if let Ok(pkg_raw) = fs::read_to_string(repo_root.join("package.json")) {
        if let Ok(pkg) = serde_json::from_str::<serde_json::Value>(&pkg_raw) {
            let has_exports = pkg.get("exports").is_some() || pkg.get("main").is_some();
            let has_bin = pkg.get("bin").is_some();
            if has_exports && !has_bin {
                return BoundaryMode::OpenWorld;
            }
        }
    }

    // Python library: pyproject.toml / setup.py with top-level package `__init__.py`
    // and no top-level `main.py` / `__main__.py`.
    if repo_root.join("pyproject.toml").exists() || repo_root.join("setup.py").exists() {
        let has_pkg_init = extracted.keys().any(|k| is_top_level_python_pkg_init(k));
        let has_main = extracted
            .keys()
            .any(|k| k == "main.py" || k.ends_with("/__main__.py"));
        if has_pkg_init && !has_main {
            return BoundaryMode::OpenWorld;
        }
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

fn is_top_level_python_pkg_init(rel: &str) -> bool {
    let parts: Vec<&str> = rel.split('/').collect();
    match parts.as_slice() {
        [_, "__init__.py"] => true,
        ["src", _, "__init__.py"] => true,
        _ => false,
    }
}

fn is_test_file(rel: &str) -> bool {
    let lower = rel.to_ascii_lowercase();
    let file = Path::new(&lower)
        .file_name()
        .and_then(|s| s.to_str())
        .unwrap_or("");
    let excluded_prefix = [
        "test/",
        "tests/",
        "test-d/",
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
        || lower.contains("/__tests__/")
        || file.ends_with(".test.ts")
        || file.ends_with(".test.tsx")
        || file.ends_with(".spec.ts")
        || file.ends_with(".spec.tsx")
        || file.ends_with(".d.ts")
        || file.starts_with("test_")
        || file.ends_with("_test.py")
}

fn detect_rust_crate_name(repo_root: &Path) -> Option<String> {
    let cargo_toml = fs::read_to_string(repo_root.join("Cargo.toml")).ok()?;
    for line in cargo_toml.lines() {
        let trimmed = line.trim();
        if let Some(rest) = trimmed.strip_prefix("name") {
            let rest = rest.trim_start();
            if let Some(val) = rest.strip_prefix('=') {
                let cleaned = val.trim().trim_matches('"').trim_matches('\'');
                if !cleaned.is_empty() {
                    return Some(cleaned.replace('-', "_"));
                }
            }
        }
    }
    None
}

fn try_insert_ts_base(
    from_id: &str,
    base: &str,
    all_ids: &BTreeSet<String>,
    resolved: &mut BTreeSet<String>,
) -> bool {
    let stripped = base
        .strip_suffix(".js")
        .or_else(|| base.strip_suffix(".jsx"))
        .or_else(|| base.strip_suffix(".mjs"))
        .or_else(|| base.strip_suffix(".cjs"))
        .unwrap_or(base);
    for candidate in [
        format!("{stripped}.ts"),
        format!("{stripped}.tsx"),
        format!("{stripped}/index.ts"),
        format!("{stripped}/index.tsx"),
        stripped.to_string(),
    ] {
        if all_ids.contains(&candidate) && candidate != from_id {
            resolved.insert(candidate);
            return true;
        }
    }
    false
}

fn resolve_ts_import(
    from_id: &str,
    parent: &Path,
    raw: &str,
    all_ids: &BTreeSet<String>,
    ts_project: &TsProject,
    resolved: &mut BTreeSet<String>,
) {
    if raw.starts_with('.') {
        let base = clean_join(parent, raw);
        try_insert_ts_base(from_id, &base, all_ids, resolved);
        return;
    }
    for base in ts_project.resolve_non_relative_bases(raw) {
        let normalized = clean_join(Path::new(""), &base);
        if try_insert_ts_base(from_id, &normalized, all_ids, resolved) {
            return;
        }
    }
}

fn rust_child_module_prefix(id: &str) -> Option<String> {
    if let Some(dir) = id.strip_suffix("/mod.rs") {
        return Some(format!("{dir}/"));
    }
    if id == "src/lib.rs" || id == "src/main.rs" || id == "lib.rs" || id == "main.rs" {
        return None;
    }
    id.strip_suffix(".rs").map(|stem| format!("{stem}/"))
}

fn collect_rust_descendant_refs(
    id: &str,
    m: &ExtractedModule,
    extracted: &BTreeMap<String, ExtractedModule>,
) -> Vec<String> {
    let Some(prefix) = rust_child_module_prefix(id) else {
        return Vec::new();
    };
    let mut desc_idents: BTreeSet<&str> = BTreeSet::new();
    for (other_id, om) in extracted {
        if other_id == id || om.language != Language::Rust || !other_id.starts_with(&prefix) {
            continue;
        }
        for r in &om.top_level_external_refs {
            desc_idents.insert(r.as_str());
        }
        for sym in &om.symbols {
            for r in &sym.external_refs {
                desc_idents.insert(r.as_str());
            }
        }
    }
    m.symbols
        .iter()
        .filter(|s| desc_idents.contains(s.name.as_str()))
        .map(|s| s.name.clone())
        .collect()
}

fn resolve_rust_mod_decl(
    from_id: &str,
    parent: &Path,
    mod_name: &str,
    all_ids: &BTreeSet<String>,
    resolved: &mut BTreeSet<String>,
) {
    let mut candidates = vec![
        clean_join(parent, &format!("{mod_name}.rs")),
        clean_join(parent, &format!("{mod_name}/mod.rs")),
    ];
    // Rust 2018+ module layout: `src/auth.rs` declaring `mod two_factor;` resolves in `src/auth/`.
    if let Some(stem) = from_id.strip_suffix(".rs") {
        let file_name = Path::new(from_id)
            .file_name()
            .and_then(|s| s.to_str())
            .unwrap_or("");
        if !matches!(file_name, "mod.rs" | "lib.rs" | "main.rs") {
            candidates.push(format!("{stem}/{mod_name}.rs"));
            candidates.push(format!("{stem}/{mod_name}/mod.rs"));
        }
    }
    for candidate in candidates {
        if all_ids.contains(&candidate) && candidate != from_id {
            resolved.insert(candidate);
            return;
        }
    }
}

fn resolve_imports(
    from_id: &str,
    lang: Language,
    raw_imports: &[String],
    all_ids: &BTreeSet<String>,
    rust_crate_name: Option<&str>,
    ts_project: &TsProject,
) -> Vec<String> {
    let mut resolved = BTreeSet::new();
    let parent = Path::new(from_id).parent().unwrap_or_else(|| Path::new(""));

    for raw in raw_imports {
        match lang {
            Language::Typescript => {
                resolve_ts_import(from_id, parent, raw, all_ids, ts_project, &mut resolved)
            }
            Language::Rust => {
                if let Some(mod_name) = raw.strip_prefix("mod::") {
                    resolve_rust_mod_decl(from_id, parent, mod_name, all_ids, &mut resolved);
                } else {
                    resolve_rust_use(from_id, parent, raw, all_ids, rust_crate_name, &mut resolved);
                }
            }
            Language::Python => {
                resolve_python_import(from_id, parent, raw, all_ids, &mut resolved);
            }
        }
    }

    resolved.into_iter().collect()
}

fn expand_rust_use_tree(prefix: &str, expr: &str, out: &mut Vec<String>) {
    let trimmed = expr.trim();
    if trimmed.is_empty() {
        return;
    }
    let Some(open) = trimmed.find('{') else {
        let leaf = trimmed.split(" as ").next().unwrap_or(trimmed).trim();
        if leaf == "self" {
            if !prefix.is_empty() {
                out.push(prefix.to_string());
            }
        } else if prefix.is_empty() {
            out.push(leaf.to_string());
        } else {
            out.push(format!("{prefix}::{leaf}"));
        }
        return;
    };
    let head = trimmed[..open].trim().trim_end_matches("::");
    let new_prefix = if prefix.is_empty() {
        head.to_string()
    } else if head.is_empty() {
        prefix.to_string()
    } else {
        format!("{prefix}::{head}")
    };
    let close = trimmed.rfind('}').unwrap_or(trimmed.len());
    let inner = &trimmed[open + 1..close];
    for part in split_top_level_commas(inner) {
        expand_rust_use_tree(&new_prefix, part, out);
    }
}

fn split_top_level_commas(s: &str) -> Vec<&str> {
    let mut parts = Vec::new();
    let mut depth = 0usize;
    let mut start = 0usize;
    for (i, ch) in s.char_indices() {
        match ch {
            '{' => depth += 1,
            '}' => depth = depth.saturating_sub(1),
            ',' if depth == 0 => {
                parts.push(&s[start..i]);
                start = i + 1;
            }
            _ => {}
        }
    }
    if start < s.len() {
        parts.push(&s[start..]);
    }
    parts
}

fn resolve_single_rust_use_path(
    from_id: &str,
    parent: &Path,
    path_str: &str,
    all_ids: &BTreeSet<String>,
    rust_crate_name: Option<&str>,
    resolved: &mut BTreeSet<String>,
) {
    let segments: Vec<&str> = path_str
        .split("::")
        .map(str::trim)
        .filter(|s| !s.is_empty() && *s != "*")
        .collect();
    if segments.is_empty() {
        return;
    }

    let (base_dir, rest): (PathBuf, &[&str]) = if segments[0] == "crate"
        || rust_crate_name.is_some_and(|c| c == segments[0])
    {
        (find_rust_src_root(from_id), &segments[1..])
    } else if segments[0] == "super" {
        (
            parent.parent().unwrap_or_else(|| Path::new("")).to_path_buf(),
            &segments[1..],
        )
    } else if segments[0] == "self" {
        (parent.to_path_buf(), &segments[1..])
    } else {
        return;
    };

    for len in (1..=rest.len()).rev() {
        let rel = rest[..len].join("/");
        for candidate in [
            clean_join(&base_dir, &format!("{rel}.rs")),
            clean_join(&base_dir, &format!("{rel}/mod.rs")),
        ] {
            if all_ids.contains(&candidate) && candidate != from_id {
                resolved.insert(candidate);
                return;
            }
        }
    }
}

fn resolve_rust_use(
    from_id: &str,
    parent: &Path,
    raw: &str,
    all_ids: &BTreeSet<String>,
    rust_crate_name: Option<&str>,
    resolved: &mut BTreeSet<String>,
) {
    let mut expanded = Vec::new();
    expand_rust_use_tree("", raw, &mut expanded);
    for path_str in expanded {
        resolve_single_rust_use_path(from_id, parent, &path_str, all_ids, rust_crate_name, resolved);
    }
}

fn find_rust_src_root(from_id: &str) -> PathBuf {
    if let Some(idx) = from_id.find("/src/") {
        PathBuf::from(&from_id[..idx + 4])
    } else if from_id.starts_with("src/") {
        PathBuf::from("src")
    } else {
        PathBuf::new()
    }
}

fn resolve_python_import(
    from_id: &str,
    parent: &Path,
    raw: &str,
    all_ids: &BTreeSet<String>,
    resolved: &mut BTreeSet<String>,
) {
    // Handle `from foo.bar import baz` and `import foo.bar`.
    let module_part = if let Some(rest) = raw.strip_prefix("from ") {
        rest.split(" import ").next().unwrap_or("").trim()
    } else if let Some(rest) = raw.strip_prefix("import ") {
        rest.split(',').next().unwrap_or("").split(" as ").next().unwrap_or("").trim()
    } else {
        return;
    };

    if module_part.is_empty() {
        return;
    }

    let (base_dir, trimmed) = if let Some(rel) = module_part.strip_prefix("..") {
        (parent.parent().unwrap_or_else(|| Path::new("")), rel)
    } else if let Some(rel) = module_part.strip_prefix('.') {
        (parent, rel)
    } else {
        (Path::new(""), module_part)
    };

    let rel_path = trimmed.replace('.', "/");
    if rel_path.is_empty() {
        return;
    }

    for candidate in [
        clean_join(base_dir, &format!("{rel_path}.py")),
        clean_join(base_dir, &format!("{rel_path}/__init__.py")),
        clean_join(Path::new("src"), &format!("{rel_path}.py")),
        clean_join(Path::new("src"), &format!("{rel_path}/__init__.py")),
        clean_join(parent, &format!("{rel_path}.py")),
    ] {
        if all_ids.contains(&candidate) && candidate != from_id {
            resolved.insert(candidate);
            return;
        }
    }
}

fn clean_join(base: &Path, rel: &str) -> String {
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
