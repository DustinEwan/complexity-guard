use crate::ir::map::{
    ComplexityMap, ProjectScope, ResolvedProjectScope, deepest_project_index, glob_matches,
};
use crate::ir::schema::spec::ResolvedSpec;
use crate::extract::cpp::resolve::CppLinkerIndex;
use crate::extract::cpp::{is_c_header_path, is_c_or_cpp_lang};
use crate::extract::go::resolve::is_internal_go_path;
use crate::extract::metrics::ExtractedModule;
use crate::extract::python::resolve::is_top_level_python_pkg_init;
use guard_resolve::TsProject;
use crate::ir::{BoundaryMode, ComplexityIr, IrNode, Language};
use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::Path;

pub(crate) fn infer_boundary_mode<'a>(
    repo_root: &Path,
    extracted: &BTreeMap<&'a str, &'a ExtractedModule>,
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
        let has_pkg_init = extracted.keys().any(|&k| is_top_level_python_pkg_init(k));
        let has_main = extracted
            .keys()
            .any(|&k| k == "main.py" || k.ends_with("/__main__.py"));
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

    if repo_root.join("CMakeLists.txt").exists() || repo_root.join("meson.build").exists() {
        let has_cpp = extracted.values().any(|m| is_c_or_cpp_lang(m.language));
        let has_cpp_main = extracted
            .values()
            .any(|m| is_c_or_cpp_lang(m.language) && m.is_entrypoint_hint);
        if has_cpp && !has_cpp_main {
            return BoundaryMode::OpenWorld;
        }
    }

    BoundaryMode::ClosedWorld
}

fn rel_to_scope<'a>(id: &'a str, scope_path: &str) -> &'a str {
    if scope_path.is_empty() {
        id
    } else {
        id.strip_prefix(scope_path)
            .and_then(|rest| rest.strip_prefix('/'))
            .unwrap_or(id)
    }
}

fn is_public_cpp_header(rel: &str, has_include_dir: bool) -> bool {
    if !is_c_header_path(rel) {
        return false;
    }
    let lower = rel.to_ascii_lowercase();
    if lower.starts_with("internal/")
        || lower.contains("/internal/")
        || lower.starts_with("detail/")
        || lower.contains("/detail/")
        || lower.starts_with("private/")
        || lower.contains("/private/")
    {
        return false;
    }
    if has_include_dir {
        lower.starts_with("include/") || lower.starts_with("inc/")
    } else {
        true
    }
}

fn scope_has_cpp_include_dir(nodes: &[&IrNode], scope_path: &str) -> bool {
    nodes.iter().any(|n| {
        if !is_c_or_cpp_lang(n.language) {
            return false;
        }
        let lower = rel_to_scope(&n.id, scope_path).to_ascii_lowercase();
        lower.starts_with("include/") || lower.starts_with("inc/")
    })
}

fn is_open_world_root(
    n: &IrNode,
    scope_path: &str,
    has_cpp_include_dir: bool,
    cpp_index: Option<&CppLinkerIndex>,
) -> bool {
    let rel = rel_to_scope(&n.id, scope_path);
    let file = Path::new(rel)
        .file_name()
        .and_then(|s| s.to_str())
        .unwrap_or("");
    match n.language {
        Language::Python => is_top_level_python_pkg_init(rel) || !file.starts_with('_'),
        Language::Rust => matches!(file, "lib.rs" | "main.rs"),
        Language::Typescript => matches!(
            file,
            "index.ts" | "index.tsx" | "index.js" | "index.jsx" | "index.mjs" | "index.cjs"
        ),
        Language::Go => !is_internal_go_path(rel) && n.symbols.iter().any(|s| s.exported),
        Language::C | Language::Cpp => {
            is_public_cpp_header(rel, has_cpp_include_dir)
                || cpp_index.is_some_and(|idx| {
                    idx.implements_any_header(&n.id, |hdr| {
                        is_public_cpp_header(rel_to_scope(hdr, scope_path), has_cpp_include_dir)
                    })
                })
        }
    }
}

fn is_closed_world_entrypoint(
    id: &str,
    scope_path: &str,
    m: &ExtractedModule,
    ts_project: &TsProject,
) -> bool {
    let rel = rel_to_scope(id, scope_path);
    let file = Path::new(rel)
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
                | "index.js"
                | "index.jsx"
                | "index.mjs"
                | "index.cjs"
                | "main.ts"
                | "main.js"
                | "main.mjs"
                | "app.ts"
                | "app.js"
                | "server.ts"
                | "server.js"
                | "cli.ts"
                | "cli.js"
                | "main.py"
                | "__main__.py"
                | "app.py"
                | "main.c"
                | "main.cc"
                | "main.cpp"
                | "main.cxx"
        )
        || is_top_level_python_pkg_init(rel)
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

#[allow(clippy::too_many_arguments)]
fn infer_scope_roots<'a>(
    extracted: &BTreeMap<&'a str, &'a ExtractedModule>,
    scope_nodes: &[&IrNode],
    entry_points: &[String],
    extra_entry_points: &[String],
    boundary_mode: BoundaryMode,
    scope_path: &str,
    ts_project: &TsProject,
    cpp_index: &CppLinkerIndex,
) -> BTreeSet<String> {
    let scope_ids: BTreeSet<&str> = scope_nodes.iter().map(|n| n.id.as_str()).collect();
    let extra = expand_entry_patterns(extra_entry_points, &scope_ids);

    if !entry_points.is_empty() {
        let mut explicit = expand_entry_patterns(entry_points, &scope_ids);
        explicit.extend(extra.clone());
        if !explicit.is_empty() {
            return explicit;
        }
    }

    if boundary_mode == BoundaryMode::OpenWorld {
        let has_cpp_inc = scope_has_cpp_include_dir(scope_nodes, scope_path);
        let mut open_roots: BTreeSet<String> = scope_nodes
            .iter()
            .filter(|n| is_open_world_root(n, scope_path, has_cpp_inc, Some(cpp_index)))
            .map(|n| n.id.clone())
            .collect();
        open_roots.extend(extra);
        return open_roots;
    }

    let mut closed_roots: BTreeSet<String> = scope_nodes
        .iter()
        .filter(|n| {
            extracted
                .get(n.id.as_str())
                .is_some_and(|m| is_closed_world_entrypoint(&n.id, scope_path, m, ts_project))
        })
        .map(|n| n.id.clone())
        .collect();
    closed_roots.extend(extra);
    closed_roots
}

pub(crate) fn infer_roots<'a>(
    extracted: &BTreeMap<&'a str, &'a ExtractedModule>,
    nodes: &[IrNode],
    map: &ComplexityMap,
    project_scopes: &[ResolvedProjectScope],
    boundary_mode: BoundaryMode,
    ts_project: &TsProject,
    cpp_index: &CppLinkerIndex,
) -> Vec<String> {
    if project_scopes.is_empty() {
        let all_refs: Vec<&IrNode> = nodes.iter().collect();
        let roots = infer_scope_roots(
            extracted,
            &all_refs,
            &map.entry_points,
            &map.extra_entry_points,
            boundary_mode,
            "",
            ts_project,
            cpp_index,
        );
        if !roots.is_empty() {
            return roots.into_iter().collect();
        }
        return zero_in_degree_roots(nodes);
    }

    let mut root_nodes: Vec<&IrNode> = Vec::new();
    let mut by_project: Vec<Vec<&IrNode>> = vec![Vec::new(); project_scopes.len()];
    for n in nodes {
        match deepest_project_index(project_scopes, &n.id) {
            Some(idx) => by_project[idx].push(n),
            None => root_nodes.push(n),
        }
    }

    let mut combined = infer_scope_roots(
        extracted,
        &root_nodes,
        &map.entry_points,
        &map.extra_entry_points,
        boundary_mode,
        "",
        ts_project,
        cpp_index,
    );
    for (idx, scope) in project_scopes.iter().enumerate() {
        if by_project[idx].is_empty() {
            continue;
        }
        let scope_mode = scope.boundary_mode.unwrap_or(boundary_mode);
        let sub_roots = infer_scope_roots(
            extracted,
            &by_project[idx],
            &scope.entry_points,
            &scope.extra_entry_points,
            scope_mode,
            &scope.path,
            ts_project,
            cpp_index,
        );
        combined.extend(sub_roots);
    }

    if !combined.is_empty() {
        combined.into_iter().collect()
    } else {
        zero_in_degree_roots(nodes)
    }
}

/// Auto-discover nested subprojects (directories beneath `repo_root` with their own language
/// manifest whose inferred boundary mode differs from the repository root — e.g., an `open_world`
/// SDK crate/Go module/Python package inside a `closed_world` app) for `cx extract-spec`.
pub(crate) fn discover_nested_projects(repo_root: &Path, ir: &ComplexityIr) -> Vec<ProjectScope> {
    let mut candidate_dirs: BTreeSet<String> = BTreeSet::new();
    for node in &ir.nodes {
        let mut cur = Path::new(&node.id).parent();
        while let Some(dir) = cur {
            if dir.as_os_str().is_empty() {
                break;
            }
            let dir_str = dir.to_string_lossy().replace('\\', "/");
            if candidate_dirs.contains(&dir_str) {
                break;
            }
            let abs = repo_root.join(dir);
            if has_package_manifest(&abs) {
                candidate_dirs.insert(dir_str);
            }
            cur = dir.parent();
        }
    }

    let mut out: Vec<ProjectScope> = Vec::new();
    for dir in candidate_dirs {
        let abs = repo_root.join(&dir);
        let prefix = format!("{dir}/");
        let sub_nodes: Vec<&IrNode> = ir
            .nodes
            .iter()
            .filter(|n| n.id.starts_with(&prefix))
            .collect();
        if sub_nodes.is_empty() {
            continue;
        }
        let Some(mode) = infer_nested_manifest_mode(&abs, &dir, &sub_nodes) else {
            continue;
        };
        let has_cpp_inc = scope_has_cpp_include_dir(&sub_nodes, &dir);
        if mode == BoundaryMode::OpenWorld
            && !sub_nodes
                .iter()
                .any(|n| is_open_world_root(n, &dir, has_cpp_inc, None))
        {
            continue;
        }
        let parent_mode = out
            .iter()
            .rev()
            .find(|p| dir.starts_with(&format!("{}/", p.path)))
            .and_then(|p| p.boundary_mode)
            .unwrap_or(ir.boundary_mode);
        if mode != parent_mode {
            out.push(ProjectScope {
                path: dir,
                boundary_mode: Some(mode),
                ..Default::default()
            });
        }
    }
    out
}

fn has_package_manifest(abs: &Path) -> bool {
    abs.join("go.mod").exists()
        || abs.join("Cargo.toml").exists()
        || abs.join("pyproject.toml").exists()
        || abs.join("setup.py").exists()
        || abs.join("package.json").exists()
        || abs.join("CMakeLists.txt").exists()
        || abs.join("meson.build").exists()
}

fn infer_nested_manifest_mode(
    abs_dir: &Path,
    rel_dir: &str,
    sub_nodes: &[&IrNode],
) -> Option<BoundaryMode> {
    if abs_dir.join("Cargo.toml").exists() {
        let has_lib = sub_nodes
            .iter()
            .any(|n| rel_to_scope(&n.id, rel_dir) == "src/lib.rs");
        let has_main = sub_nodes
            .iter()
            .any(|n| rel_to_scope(&n.id, rel_dir) == "src/main.rs");
        return Some(if has_lib && !has_main {
            BoundaryMode::OpenWorld
        } else {
            BoundaryMode::ClosedWorld
        });
    }
    if let Ok(pkg_raw) = fs::read_to_string(abs_dir.join("package.json")) {
        if let Ok(pkg) = serde_json::from_str::<serde_json::Value>(&pkg_raw) {
            let has_exports = pkg.get("exports").is_some() || pkg.get("main").is_some();
            let has_bin = pkg.get("bin").is_some();
            if has_exports && !has_bin {
                return Some(BoundaryMode::OpenWorld);
            }
            if has_bin {
                return Some(BoundaryMode::ClosedWorld);
            }
        }
    }
    if abs_dir.join("pyproject.toml").exists() || abs_dir.join("setup.py").exists() {
        let has_pkg_init = sub_nodes
            .iter()
            .any(|n| is_top_level_python_pkg_init(rel_to_scope(&n.id, rel_dir)));
        let has_main = sub_nodes.iter().any(|n| {
            let r = rel_to_scope(&n.id, rel_dir);
            r == "main.py" || r.ends_with("/__main__.py")
        });
        if has_pkg_init && !has_main {
            return Some(BoundaryMode::OpenWorld);
        }
    }
    if abs_dir.join("go.mod").exists() {
        return infer_go_nested_mode(rel_dir, sub_nodes);
    }
    if abs_dir.join("CMakeLists.txt").exists() || abs_dir.join("meson.build").exists() {
        return infer_cpp_nested_mode(sub_nodes);
    }
    None
}

fn infer_go_nested_mode(rel_dir: &str, sub_nodes: &[&IrNode]) -> Option<BoundaryMode> {
    let go_nodes: Vec<&IrNode> = sub_nodes
        .iter()
        .copied()
        .filter(|n| n.language == Language::Go)
        .collect();
    if go_nodes.is_empty() {
        return None;
    }
    let has_root_exported_lib = go_nodes.iter().any(|n| {
        let r = rel_to_scope(&n.id, rel_dir);
        !r.contains('/')
            && n.symbols.iter().any(|s| s.exported)
            && !n.symbols.iter().any(|s| s.name == "main")
    });
    let has_go_main = go_nodes
        .iter()
        .any(|n| n.symbols.iter().any(|s| s.name == "main"));
    Some(if has_root_exported_lib || !has_go_main {
        BoundaryMode::OpenWorld
    } else {
        BoundaryMode::ClosedWorld
    })
}

fn infer_cpp_nested_mode(sub_nodes: &[&IrNode]) -> Option<BoundaryMode> {
    let cpp_nodes: Vec<&IrNode> = sub_nodes
        .iter()
        .copied()
        .filter(|n| is_c_or_cpp_lang(n.language))
        .collect();
    if cpp_nodes.is_empty() {
        return None;
    }
    let has_cpp_main = cpp_nodes
        .iter()
        .any(|n| n.symbols.iter().any(|s| s.name == "main"));
    Some(if has_cpp_main {
        BoundaryMode::ClosedWorld
    } else {
        BoundaryMode::OpenWorld
    })
}
