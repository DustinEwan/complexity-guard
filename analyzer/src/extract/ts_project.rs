use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::Path;

/// TypeScript/JS project resolution context parsed from `tsconfig.json`, `package.json`,
/// and local workspace packages (`packages/*`, `apps/*`, `libs/*`).
#[derive(Debug, Default)]
pub struct TsProject {
    pub base_url: Option<String>,
    pub path_aliases: Vec<(String, Vec<String>)>,
    pub workspace_pkgs: BTreeMap<String, String>,
    pub uses_nextjs: bool,
    pub script_entrypoints: BTreeSet<String>,
}

impl TsProject {
    pub fn load(repo_root: &Path) -> Self {
        let mut proj = Self::default();
        proj.load_tsconfig(repo_root);
        proj.load_root_package_json(repo_root);
        proj.discover_workspace_packages(repo_root);
        proj
    }

    fn load_tsconfig(&mut self, repo_root: &Path) {
        let path = repo_root.join("tsconfig.json");
        let Ok(raw) = fs::read_to_string(path) else {
            return;
        };
        let cleaned = strip_jsonc(&raw);
        let Ok(val) = serde_json::from_str::<serde_json::Value>(&cleaned) else {
            return;
        };
        let Some(opts) = val.get("compilerOptions") else {
            return;
        };
        if let Some(base) = opts.get("baseUrl").and_then(|v| v.as_str()) {
            let trimmed = base.trim().trim_start_matches("./").trim_end_matches('/');
            self.base_url = Some(trimmed.to_string());
        }
        if let Some(paths_obj) = opts.get("paths").and_then(|v| v.as_object()) {
            for (pattern, targets_val) in paths_obj {
                let Some(arr) = targets_val.as_array() else {
                    continue;
                };
                let targets: Vec<String> = arr
                    .iter()
                    .filter_map(|v| v.as_str().map(String::from))
                    .collect();
                if !targets.is_empty() {
                    self.path_aliases.push((pattern.clone(), targets));
                }
            }
        }
    }

    fn load_root_package_json(&mut self, repo_root: &Path) {
        let Ok(raw) = fs::read_to_string(repo_root.join("package.json")) else {
            return;
        };
        let Ok(pkg) = serde_json::from_str::<serde_json::Value>(&raw) else {
            return;
        };
        let has_dep = |section: &str, name: &str| {
            pkg.get(section)
                .and_then(|v| v.as_object())
                .is_some_and(|m| m.contains_key(name))
        };
        self.uses_nextjs = has_dep("dependencies", "next") || has_dep("devDependencies", "next");

        if let Some(scripts) = pkg.get("scripts").and_then(|v| v.as_object()) {
            for cmd_val in scripts.values() {
                if let Some(cmd) = cmd_val.as_str() {
                    extract_ts_paths_from_cmd(cmd, &mut self.script_entrypoints);
                }
            }
        }
    }

    fn discover_workspace_packages(&mut self, repo_root: &Path) {
        for container in ["packages", "apps", "libs"] {
            let dir = repo_root.join(container);
            let Ok(entries) = fs::read_dir(&dir) else {
                continue;
            };
            for entry in entries.flatten() {
                let pkg_dir = entry.path();
                if !pkg_dir.is_dir() {
                    continue;
                }
                let pkg_json = pkg_dir.join("package.json");
                let Ok(raw) = fs::read_to_string(&pkg_json) else {
                    continue;
                };
                let Ok(val) = serde_json::from_str::<serde_json::Value>(&raw) else {
                    continue;
                };
                let Some(name) = val.get("name").and_then(|v| v.as_str()) else {
                    continue;
                };
                let folder = entry.file_name().to_string_lossy().into_owned();
                self.workspace_pkgs
                    .insert(name.to_string(), format!("{container}/{folder}"));
            }
        }
    }

    /// Resolve a non-relative TypeScript import (`@/...`, workspace package, or `baseUrl`)
    /// into candidate repo-relative module prefixes (without extension).
    pub fn resolve_non_relative_bases(&self, raw: &str) -> Vec<String> {
        let mut bases = Vec::new();
        let base_prefix = self.base_url.as_deref().unwrap_or("");

        // 1. tsconfig.json `compilerOptions.paths`
        for (pattern, targets) in &self.path_aliases {
            if let Some(matched) = match_path_pattern(pattern, raw) {
                for target in targets {
                    let expanded = expand_path_target(target, matched);
                    bases.push(join_base(base_prefix, &expanded));
                }
            }
        }

        // 2. Local monorepo workspace packages (exact or subpath)
        for (pkg_name, pkg_dir) in &self.workspace_pkgs {
            if raw == pkg_name {
                bases.push(format!("{pkg_dir}/src/index"));
                bases.push(format!("{pkg_dir}/index"));
            } else if let Some(sub) = raw.strip_prefix(&format!("{pkg_name}/")) {
                bases.push(format!("{pkg_dir}/src/{sub}"));
                bases.push(format!("{pkg_dir}/{sub}"));
            }
        }

        // 3. Explicit `baseUrl` fallback
        if let Some(base) = &self.base_url {
            bases.push(join_base(base, raw));
        }

        bases
    }

    /// Check whether `rel_path` is a framework-invoked or manifest-declared TS/JS entry point.
    pub fn is_framework_entrypoint(&self, rel_path: &str) -> bool {
        if self.script_entrypoints.contains(rel_path) {
            return true;
        }
        if self.is_config_ts(rel_path) {
            return true;
        }
        if self.uses_nextjs && is_nextjs_entrypoint(rel_path) {
            return true;
        }
        false
    }

    fn is_config_ts(&self, rel_path: &str) -> bool {
        if !rel_path.ends_with(".config.ts") {
            return false;
        }
        if !rel_path.contains('/') {
            return true;
        }
        self.workspace_pkgs.values().any(|dir| {
            rel_path
                .strip_prefix(&format!("{dir}/"))
                .is_some_and(|rest| !rest.contains('/'))
        })
    }
}

fn match_path_pattern<'a>(pattern: &str, raw: &'a str) -> Option<&'a str> {
    if let Some((prefix, suffix)) = pattern.split_once('*') {
        raw.strip_prefix(prefix)?.strip_suffix(suffix)
    } else if pattern == raw {
        Some("")
    } else {
        None
    }
}

fn expand_path_target(target: &str, matched: &str) -> String {
    if let Some((prefix, suffix)) = target.split_once('*') {
        format!("{prefix}{matched}{suffix}")
    } else {
        target.to_string()
    }
}

fn join_base(base: &str, rel: &str) -> String {
    let clean_rel = rel.trim_start_matches("./");
    if base.is_empty() || base == "." {
        clean_rel.to_string()
    } else {
        format!("{base}/{clean_rel}")
    }
}

fn extract_ts_paths_from_cmd(cmd: &str, out: &mut BTreeSet<String>) {
    for tok in cmd.split_whitespace() {
        let cleaned = tok
            .trim_matches(|c| matches!(c, '"' | '\'' | ';' | ','))
            .trim_start_matches("./");
        if (cleaned.ends_with(".ts") || cleaned.ends_with(".tsx"))
            && !cleaned.starts_with('-')
            && !cleaned.contains('*')
        {
            out.insert(cleaned.to_string());
        }
    }
}

fn is_nextjs_entrypoint(rel_path: &str) -> bool {
    if matches!(
        rel_path,
        "middleware.ts"
            | "src/middleware.ts"
            | "proxy.ts"
            | "src/proxy.ts"
            | "instrumentation.ts"
            | "src/instrumentation.ts"
    ) {
        return true;
    }
    if rel_path.starts_with("src/pages/") || rel_path.starts_with("pages/") {
        return true;
    }
    if !(rel_path.starts_with("src/app/") || rel_path.starts_with("app/")) {
        return false;
    }
    let file = Path::new(rel_path)
        .file_name()
        .and_then(|s| s.to_str())
        .unwrap_or("");
    matches!(
        file,
        "page.tsx"
            | "page.ts"
            | "layout.tsx"
            | "layout.ts"
            | "route.ts"
            | "route.tsx"
            | "loading.tsx"
            | "loading.ts"
            | "error.tsx"
            | "error.ts"
            | "global-error.tsx"
            | "global-error.ts"
            | "not-found.tsx"
            | "not-found.ts"
            | "template.tsx"
            | "template.ts"
            | "default.tsx"
            | "default.ts"
            | "robots.ts"
            | "sitemap.ts"
            | "opengraph-image.tsx"
            | "icon.tsx"
    )
}

/// Strip `//` line comments, `/* ... */` block comments, and trailing commas from JSONC
/// (e.g. `tsconfig.json`) while preserving string literals intact.
fn strip_jsonc(input: &str) -> String {
    let no_comments = strip_jsonc_comments(input);
    strip_trailing_commas(&no_comments)
}

fn strip_jsonc_comments(input: &str) -> String {
    let bytes = input.as_bytes();
    let mut out = String::with_capacity(input.len());
    let mut i = 0;
    let mut in_str = false;

    while i < bytes.len() {
        if in_str {
            let c = bytes[i] as char;
            out.push(c);
            if c == '\\' && i + 1 < bytes.len() {
                out.push(bytes[i + 1] as char);
                i += 2;
                continue;
            }
            if c == '"' {
                in_str = false;
            }
            i += 1;
            continue;
        }
        if bytes[i] == b'"' {
            in_str = true;
            out.push('"');
            i += 1;
        } else if i + 1 < bytes.len() && bytes[i] == b'/' && bytes[i + 1] == b'/' {
            i = skip_until_newline(bytes, i + 2);
        } else if i + 1 < bytes.len() && bytes[i] == b'/' && bytes[i + 1] == b'*' {
            i = skip_block_comment(bytes, i + 2);
        } else {
            out.push(bytes[i] as char);
            i += 1;
        }
    }
    out
}

fn skip_until_newline(bytes: &[u8], mut i: usize) -> usize {
    while i < bytes.len() && bytes[i] != b'\n' {
        i += 1;
    }
    i
}

fn skip_block_comment(bytes: &[u8], mut i: usize) -> usize {
    while i + 1 < bytes.len() && !(bytes[i] == b'*' && bytes[i + 1] == b'/') {
        i += 1;
    }
    (i + 2).min(bytes.len())
}

fn strip_trailing_commas(input: &str) -> String {
    let bytes = input.as_bytes();
    let mut out = String::with_capacity(input.len());
    let mut i = 0;
    let mut in_str = false;

    while i < bytes.len() {
        let c = bytes[i] as char;
        if in_str {
            out.push(c);
            if c == '\\' && i + 1 < bytes.len() {
                out.push(bytes[i + 1] as char);
                i += 2;
                continue;
            }
            if c == '"' {
                in_str = false;
            }
            i += 1;
            continue;
        }
        if c == '"' {
            in_str = true;
            out.push(c);
            i += 1;
        } else if c == ',' && next_non_ws_is_closing(bytes, i + 1) {
            i += 1;
        } else {
            out.push(c);
            i += 1;
        }
    }
    out
}

fn next_non_ws_is_closing(bytes: &[u8], mut i: usize) -> bool {
    while i < bytes.len() && bytes[i].is_ascii_whitespace() {
        i += 1;
    }
    i < bytes.len() && matches!(bytes[i], b'}' | b']')
}
