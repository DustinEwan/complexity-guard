pub mod git;
pub mod lang;

use crate::config::{ComplexityMap, ResolvedSpec};
use crate::extract::git::GitSignals;
use crate::extract::lang::{ExtractedModule, parse_module};
use crate::ir::{
    BoundaryMode, ComplexityIr, Confidence, IR_SCHEMA_VERSION, IrNode, Language, ProtectedAspect,
};
use anyhow::Result;
use ignore::WalkBuilder;
use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::{Component, Path, PathBuf};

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

    let mut extracted: BTreeMap<String, ExtractedModule> = BTreeMap::new();
    let mut ops_cost: u64 = 0;

    let mut walker = WalkBuilder::new(&canonical_root);
    walker
        .hidden(false)
        .filter_entry(|entry| {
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
        let abs_path = entry.path();
        let Ok(rel) = abs_path.strip_prefix(&canonical_root) else {
            continue;
        };
        let rel_str = normalize_rel(rel);

        // Count operational / deployment topology complexity (`MultiAxis.ops`).
        ops_cost += ops_weight_for_path(&rel_str);

        if is_test_file(&rel_str) || lang::detect_language(&rel_str).is_none() {
            continue;
        }
        let Ok(source) = fs::read_to_string(abs_path) else {
            continue;
        };
        if let Some(module) = parse_module(&rel_str, &source)? {
            extracted.insert(rel_str, module);
        }
    }

    let all_ids: BTreeSet<String> = extracted.keys().cloned().collect();
    let rust_crate_name = detect_rust_crate_name(&canonical_root);
    let git_signals = GitSignals::collect(&canonical_root, 200);

    // Collect symbol names explicitly imported by sibling Python modules so package-internal
    // `_helper` functions imported across files (e.g. `from .utils import _safecall`) are live.
    let mut py_imported_syms: BTreeSet<String> = BTreeSet::new();
    for m in extracted.values() {
        if m.language == Language::Python {
            for raw in &m.raw_imports {
                if let Some((_, rhs)) = raw.split_once(" import ") {
                    for part in rhs.split([',', '(', ')', '\n']) {
                        let name = part.split(" as ").next().unwrap_or("").trim();
                        if !name.is_empty() && name != "*" {
                            py_imported_syms.insert(name.to_string());
                        }
                    }
                }
            }
        }
    }

    let mut nodes: Vec<IrNode> = Vec::with_capacity(extracted.len());
    for (id, m) in &extracted {
        let deps = resolve_imports(
            id,
            m.language,
            &m.raw_imports,
            &all_ids,
            rust_crate_name.as_deref(),
        );

        let mut volatility = git_signals.volatility_for(id);
        let leaky = git_signals.is_leaky(id, &deps);

        // Merge Tree-sitter protection hints with any active requirements mapped to this
        // module (or any symbol `id::*` inside it) via `.complexity/map.yaml`.
        let mut protected: BTreeSet<ProtectedAspect> =
            m.protected_aspects.iter().copied().collect();
        let sym_prefix = format!("{id}::");
        for mapping in &map.mappings {
            if mapping.target == *id || mapping.target.starts_with(&sym_prefix) {
                for req_id in &mapping.satisfies {
                    if let Some(req) = spec.requirements.get(req_id) {
                        protected.extend(req.protects.iter().copied());
                        if let Some(v) = req.volatility {
                            volatility = volatility.max(v);
                        }
                    }
                }
            }
        }

        let mut top_level_refs = m.top_level_refs.clone();
        if m.language == Language::Python {
            for s in &m.symbols {
                if py_imported_syms.contains(&s.name) {
                    top_level_refs.push(s.name.clone());
                }
            }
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
            protected_aspects: protected.into_iter().collect(),
            flag_refs: m.flag_refs.clone(),
            symbols: m.symbols.clone(),
            top_level_refs,
        });
    }

    let boundary_mode = infer_boundary_mode(&canonical_root, &extracted, spec);
    let roots = infer_roots(&extracted, &nodes, map, boundary_mode);

    Ok(ComplexityIr {
        schema_version: IR_SCHEMA_VERSION.to_string(),
        root: canonical_root.display().to_string(),
        boundary_mode,
        confidence: Confidence::ModuleGraph,
        roots,
        ops_cost,
        nodes,
    })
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

fn infer_roots(
    extracted: &BTreeMap<String, ExtractedModule>,
    nodes: &[IrNode],
    map: &ComplexityMap,
    boundary_mode: BoundaryMode,
) -> Vec<String> {
    let all_ids: BTreeSet<&str> = nodes.iter().map(|n| n.id.as_str()).collect();

    // 1. Explicit entry points from `.complexity/map.yaml` always win.
    if !map.entry_points.is_empty() {
        let mut roots: Vec<String> = map
            .entry_points
            .iter()
            .filter(|ep| all_ids.contains(ep.as_str()))
            .cloned()
            .collect();
        if !roots.is_empty() {
            roots.sort();
            roots.dedup();
            return roots;
        }
    }

    let mut roots: BTreeSet<String> = BTreeSet::new();

    // 2. Open-world library mode: distinguish PUBLIC library entry modules from PRIVATE
    // internal modules (so dead private modules are still caught!).
    if boundary_mode == BoundaryMode::OpenWorld {
        for n in nodes {
            let file = Path::new(&n.id)
                .file_name()
                .and_then(|s| s.to_str())
                .unwrap_or("");
            match n.language {
                Language::Python => {
                    // Public Python submodules (non-`_` prefixed) and package `__init__.py`
                    // are part of the library's external observation boundary; `_foo.py` are private.
                    if is_top_level_python_pkg_init(&n.id) || !file.starts_with('_') {
                        roots.insert(n.id.clone());
                    }
                }
                Language::Rust => {
                    if matches!(file, "lib.rs" | "main.rs") {
                        roots.insert(n.id.clone());
                    }
                }
                Language::Typescript => {
                    if matches!(file, "index.ts" | "index.tsx") {
                        roots.insert(n.id.clone());
                    }
                }
            }
        }
        if !roots.is_empty() {
            return roots.into_iter().collect();
        }
    }

    // 3. Closed-world auto-inference: entry-point filenames (`main.*`, `lib.rs`, `index.ts`,
    // `app.*`, `__main__.py`, or files defining `main()`).
    for (id, m) in extracted {
        let file = Path::new(id)
            .file_name()
            .and_then(|s| s.to_str())
            .unwrap_or("");
        if m.is_entrypoint_hint
            || matches!(
                file,
                "main.rs"
                    | "lib.rs"
                    | "index.ts"
                    | "index.tsx"
                    | "main.ts"
                    | "app.ts"
                    | "server.ts"
                    | "main.py"
                    | "__main__.py"
                    | "app.py"
            )
            || is_top_level_python_pkg_init(id)
        {
            roots.insert(id.clone());
        }
    }

    // 4. Fallback: if no conventional entry point exists, treat all nodes with in-degree 0
    // that have outgoing dependencies (or all nodes if graph has no edges) as roots.
    if roots.is_empty() {
        let mut referenced: BTreeSet<&str> = BTreeSet::new();
        for n in nodes {
            for d in &n.deps {
                referenced.insert(d.as_str());
            }
        }
        for n in nodes {
            if !referenced.contains(n.id.as_str()) {
                roots.insert(n.id.clone());
            }
        }
    }

    roots.into_iter().collect()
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

fn resolve_imports(
    from_id: &str,
    lang: Language,
    raw_imports: &[String],
    all_ids: &BTreeSet<String>,
    rust_crate_name: Option<&str>,
) -> Vec<String> {
    let mut resolved = BTreeSet::new();
    let parent = Path::new(from_id).parent().unwrap_or_else(|| Path::new(""));

    for raw in raw_imports {
        match lang {
            Language::Typescript => {
                if raw.starts_with('.') {
                    // Handle TypeScript ESM imports that use `.js`/`.jsx`/`.mjs`/`.cjs` extensions.
                    let stripped = raw
                        .strip_suffix(".js")
                        .or_else(|| raw.strip_suffix(".jsx"))
                        .or_else(|| raw.strip_suffix(".mjs"))
                        .or_else(|| raw.strip_suffix(".cjs"))
                        .unwrap_or(raw);
                    let base = clean_join(parent, stripped);
                    for candidate in [
                        format!("{base}.ts"),
                        format!("{base}.tsx"),
                        format!("{base}/index.ts"),
                        format!("{base}/index.tsx"),
                        base.clone(),
                    ] {
                        if all_ids.contains(&candidate) && candidate != from_id {
                            resolved.insert(candidate);
                            break;
                        }
                    }
                }
            }
            Language::Rust => {
                if let Some(mod_name) = raw.strip_prefix("mod::") {
                    for candidate in [
                        clean_join(parent, &format!("{mod_name}.rs")),
                        clean_join(parent, &format!("{mod_name}/mod.rs")),
                    ] {
                        if all_ids.contains(&candidate) && candidate != from_id {
                            resolved.insert(candidate);
                            break;
                        }
                    }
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

fn resolve_rust_use(
    from_id: &str,
    parent: &Path,
    raw: &str,
    all_ids: &BTreeSet<String>,
    rust_crate_name: Option<&str>,
    resolved: &mut BTreeSet<String>,
) {
    // Strip brace groups like `crate::extract::{git, lang}` -> prefix `crate::extract`.
    let head = raw.split('{').next().unwrap_or(raw).trim().trim_end_matches("::");
    let segments: Vec<&str> = head.split("::").filter(|s| !s.is_empty()).collect();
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

    // Try progressively shorter prefixes to match module file paths (since trailing segment
    // may be a struct/function symbol inside the module).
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
