use crate::extract::lang::ExtractedModule;
use crate::extract::ts_project::TsProject;
use crate::ir::Language;
use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::{Component, Path, PathBuf};

pub(crate) fn detect_rust_crate_name(repo_root: &Path) -> Option<String> {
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

pub(crate) fn collect_rust_descendant_refs(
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

pub(crate) fn resolve_imports(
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
