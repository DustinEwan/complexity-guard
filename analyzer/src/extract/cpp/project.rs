use crate::extract::metrics::clean_join;
use std::collections::BTreeSet;
use std::fs;
use std::path::Path;

/// C/C++ project include search roots discovered from standard layouts (`include/`, `inc/`,
/// `src/`), `CMakeLists.txt` (`include_directories` / `target_include_directories`), and
/// `compile_commands.json` (`-I` / `-isystem` flags).
#[derive(Debug, Clone, Default)]
pub(crate) struct CppProject {
    include_roots: Vec<String>,
}

impl CppProject {
    pub(crate) fn load(repo_root: &Path, all_ids: &BTreeSet<String>) -> Self {
        let mut roots: BTreeSet<String> = BTreeSet::new();
        for standard in ["include", "inc", "src"] {
            if repo_root.join(standard).is_dir() {
                roots.insert(standard.to_string());
            }
        }
        collect_subproject_include_roots(all_ids, &mut roots);
        parse_cmake_include_dirs(repo_root, "", &mut roots);
        parse_compile_commands_includes(repo_root, &mut roots);

        Self {
            include_roots: roots.into_iter().collect(),
        }
    }

    pub(crate) fn resolve_include(
        &self,
        from_id: &str,
        raw_include: &str,
        all_ids: &BTreeSet<String>,
    ) -> Option<String> {
        let cleaned = raw_include.trim().replace('\\', "/");
        if cleaned.is_empty() {
            return None;
        }
        // 1. Relative to the including file's directory (`#include "local.h"`).
        let parent = Path::new(from_id).parent().unwrap_or_else(|| Path::new(""));
        let rel = clean_join(parent, &cleaned);
        if all_ids.contains(&rel) && rel != from_id {
            return Some(rel);
        }
        // 2. Relative to repository root.
        let from_root = clean_join(Path::new(""), &cleaned);
        if all_ids.contains(&from_root) && from_root != from_id {
            return Some(from_root);
        }
        // 3. Relative to discovered include search roots (`include/`, `src/`, CMake, etc.).
        for root in &self.include_roots {
            let candidate = clean_join(Path::new(root), &cleaned);
            if all_ids.contains(&candidate) && candidate != from_id {
                return Some(candidate);
            }
        }
        None
    }
}

fn collect_subproject_include_roots(all_ids: &BTreeSet<String>, out: &mut BTreeSet<String>) {
    for id in all_ids {
        for marker in ["/include/", "/inc/", "/src/"] {
            if let Some(pos) = id.find(marker) {
                let prefix = &id[..pos + marker.len() - 1];
                out.insert(prefix.to_string());
            }
        }
    }
}

fn parse_cmake_include_dirs(repo_root: &Path, rel_dir: &str, out: &mut BTreeSet<String>) {
    let cmake_path = if rel_dir.is_empty() {
        repo_root.join("CMakeLists.txt")
    } else {
        repo_root.join(rel_dir).join("CMakeLists.txt")
    };
    let Ok(raw) = fs::read_to_string(&cmake_path) else {
        return;
    };
    let mut subdirs: Vec<String> = Vec::new();
    for call in extract_cmake_calls(&raw) {
        let lower_name = call.0.to_ascii_lowercase();
        if lower_name == "include_directories" || lower_name == "target_include_directories" {
            let skip_first = lower_name == "target_include_directories";
            collect_cmake_dir_tokens(&call.1, skip_first, rel_dir, out);
        } else if lower_name == "add_subdirectory" {
            if let Some(sub) = first_cmake_path_token(&call.1) {
                subdirs.push(clean_join(Path::new(rel_dir), &sub));
            }
        }
    }
    if rel_dir.is_empty() {
        for sub in subdirs {
            parse_cmake_include_dirs(repo_root, &sub, out);
        }
    }
}

fn extract_cmake_calls(raw: &str) -> Vec<(String, String)> {
    let mut cleaned = String::with_capacity(raw.len());
    for line in raw.lines() {
        let code = line.split('#').next().unwrap_or("");
        cleaned.push_str(code);
        cleaned.push('\n');
    }
    let bytes = cleaned.as_bytes();
    let mut out = Vec::new();
    let mut i = 0usize;
    while i < bytes.len() {
        if let Some((name, body, next_i)) = scan_one_cmake_call(&cleaned, i) {
            out.push((name, body));
            i = next_i;
        } else {
            i += 1;
        }
    }
    out
}

fn scan_one_cmake_call(text: &str, start: usize) -> Option<(String, String, usize)> {
    let rest = &text[start..];
    let first = rest.chars().next()?;
    if !first.is_ascii_alphabetic() && first != '_' {
        return None;
    }
    let name_len = rest
        .find(|c: char| !c.is_ascii_alphanumeric() && c != '_')
        .unwrap_or(rest.len());
    let name = &rest[..name_len];
    let after_name = &rest[name_len..];
    let ws_len = after_name
        .find(|c: char| !c.is_ascii_whitespace())
        .unwrap_or(after_name.len());
    if !after_name[ws_len..].starts_with('(') {
        return None;
    }
    let body_start = start + name_len + ws_len + 1;
    let body_end = find_matching_paren(text, body_start)?;
    Some((
        name.to_string(),
        text[body_start..body_end].to_string(),
        body_end + 1,
    ))
}

fn find_matching_paren(text: &str, start: usize) -> Option<usize> {
    let mut depth = 1usize;
    for (offset, ch) in text[start..].char_indices() {
        match ch {
            '(' => depth += 1,
            ')' => {
                depth -= 1;
                if depth == 0 {
                    return Some(start + offset);
                }
            }
            _ => {}
        }
    }
    None
}

fn collect_cmake_dir_tokens(
    args: &str,
    skip_first: bool,
    rel_dir: &str,
    out: &mut BTreeSet<String>,
) {
    let mut first_seen = false;
    for raw_tok in args.split_whitespace() {
        let tok = raw_tok.trim_matches('"').trim_matches('\'');
        if tok.is_empty() {
            continue;
        }
        if skip_first && !first_seen {
            first_seen = true;
            continue;
        }
        if matches!(
            tok,
            "PUBLIC" | "PRIVATE" | "INTERFACE" | "SYSTEM" | "BEFORE" | "AFTER"
        ) {
            continue;
        }
        let unwrapped = unwrap_cmake_build_interface(tok);
        let Some(path_tok) = unwrapped else {
            continue;
        };
        if let Some(normalized) = normalize_cmake_path(path_tok, rel_dir) {
            out.insert(normalized);
        }
    }
}

fn unwrap_cmake_build_interface(tok: &str) -> Option<&str> {
    if let Some(inner) = tok
        .strip_prefix("$<BUILD_INTERFACE:")
        .and_then(|s| s.strip_suffix('>'))
    {
        return Some(inner);
    }
    if tok.starts_with("$<") {
        return None;
    }
    Some(tok)
}

fn first_cmake_path_token(args: &str) -> Option<String> {
    args.split_whitespace()
        .map(|t| t.trim_matches('"').trim_matches('\''))
        .find(|t| !t.is_empty() && !t.starts_with('$'))
        .map(str::to_string)
}

fn normalize_cmake_path(tok: &str, rel_dir: &str) -> Option<String> {
    let replaced = tok
        .replace("${CMAKE_CURRENT_SOURCE_DIR}/", "")
        .replace("${CMAKE_CURRENT_SOURCE_DIR}", "")
        .replace("${PROJECT_SOURCE_DIR}/", "")
        .replace("${CMAKE_SOURCE_DIR}/", "");
    if replaced.contains('$') {
        return None;
    }
    let joined = if tok.contains("${PROJECT_SOURCE_DIR}") || tok.contains("${CMAKE_SOURCE_DIR}") {
        clean_join(Path::new(""), &replaced)
    } else {
        clean_join(Path::new(rel_dir), &replaced)
    };
    if joined.is_empty() {
        None
    } else {
        Some(joined)
    }
}

fn parse_compile_commands_includes(repo_root: &Path, out: &mut BTreeSet<String>) {
    let Ok(raw) = fs::read_to_string(repo_root.join("compile_commands.json")) else {
        return;
    };
    let Ok(entries) = serde_json::from_str::<Vec<serde_json::Value>>(&raw) else {
        return;
    };
    for entry in entries.iter().take(256) {
        let dir = entry
            .get("directory")
            .and_then(|v| v.as_str())
            .unwrap_or("");
        let tokens = extract_compile_cmd_tokens(entry);
        collect_flag_include_dirs(&tokens, Path::new(dir), repo_root, out);
    }
}

fn extract_compile_cmd_tokens(entry: &serde_json::Value) -> Vec<String> {
    if let Some(arr) = entry.get("arguments").and_then(|v| v.as_array()) {
        return arr
            .iter()
            .filter_map(|v| v.as_str().map(str::to_string))
            .collect();
    }
    if let Some(cmd) = entry.get("command").and_then(|v| v.as_str()) {
        return cmd
            .split_whitespace()
            .map(|t| t.trim_matches('"').to_string())
            .collect();
    }
    Vec::new()
}

fn collect_flag_include_dirs(
    tokens: &[String],
    cmd_dir: &Path,
    repo_root: &Path,
    out: &mut BTreeSet<String>,
) {
    let mut i = 0usize;
    while i < tokens.len() {
        let (inc_path, step) = next_include_flag(tokens, i);
        if let Some(p) = inc_path {
            record_canonical_include_dir(p, cmd_dir, repo_root, out);
        }
        i += step;
    }
}

fn next_include_flag<'a>(tokens: &'a [String], i: usize) -> (Option<&'a str>, usize) {
    let tok = &tokens[i];
    if let Some(rest) = tok.strip_prefix("-I") {
        return if !rest.is_empty() {
            (Some(rest), 1)
        } else {
            (tokens.get(i + 1).map(String::as_str), 2)
        };
    }
    if tok == "-isystem" {
        return (tokens.get(i + 1).map(String::as_str), 2);
    }
    (None, 1)
}

fn record_canonical_include_dir(
    p: &str,
    cmd_dir: &Path,
    repo_root: &Path,
    out: &mut BTreeSet<String>,
) {
    let abs = if Path::new(p).is_absolute() {
        Path::new(p).to_path_buf()
    } else {
        cmd_dir.join(p)
    };
    let Ok(canon) = abs.canonicalize() else {
        return;
    };
    let Ok(rel) = canon.strip_prefix(repo_root) else {
        return;
    };
    let s = rel.to_string_lossy().replace('\\', "/");
    if !s.is_empty() {
        out.insert(s);
    }
}
