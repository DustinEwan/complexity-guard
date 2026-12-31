use crate::extract::metrics::{ExtractedModule, clean_join};
use crate::ir::Language;
use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::{Path, PathBuf};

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

fn rust_child_module_prefix(id: &str) -> Option<String> {
    if let Some(dir) = id.strip_suffix("/mod.rs") {
        return Some(format!("{dir}/"));
    }
    if id == "src/lib.rs" || id == "src/main.rs" || id == "lib.rs" || id == "main.rs" {
        return None;
    }
    id.strip_suffix(".rs").map(|stem| format!("{stem}/"))
}

pub(crate) fn collect_rust_descendant_refs<'a>(
    id: &str,
    m: &ExtractedModule,
    extracted: &BTreeMap<&'a str, &'a ExtractedModule>,
) -> Vec<String> {
    let Some(prefix) = rust_child_module_prefix(id) else {
        return Vec::new();
    };
    let mut desc_idents: BTreeSet<&str> = BTreeSet::new();
    for (&other_id, &om) in extracted {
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

pub(crate) fn resolve_rust_import(
    from_id: &str,
    parent: &Path,
    raw: &str,
    all_ids: &BTreeSet<String>,
    rust_crate_name: Option<&str>,
    resolved: &mut BTreeSet<String>,
) {
    if let Some(mod_name) = raw.strip_prefix("mod::") {
        resolve_rust_mod_decl(from_id, parent, mod_name, all_ids, resolved);
    } else {
        resolve_rust_use(from_id, parent, raw, all_ids, rust_crate_name, resolved);
    }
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

fn find_rust_src_root(from_id: &str) -> PathBuf {
    if let Some(idx) = from_id.find("/src/") {
        PathBuf::from(&from_id[..idx + 4])
    } else if from_id.starts_with("src/") {
        PathBuf::from("src")
    } else if let Some(idx) = from_id.find("/tests/") {
        PathBuf::from(format!("{}/src", &from_id[..idx]))
    } else if from_id.starts_with("tests/") {
        PathBuf::from("src")
    } else {
        PathBuf::new()
    }
}
