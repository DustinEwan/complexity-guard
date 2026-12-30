use crate::extract::metrics::clean_join;
use std::collections::BTreeSet;
use std::fs;
use std::path::Path;

#[derive(Debug, Default)]
pub(crate) struct GoProject {
    /// `(module_path, repo_relative_dir)` sorted by descending `module_path.len()`.
    modules: Vec<(String, String)>,
}

impl GoProject {
    pub(crate) fn load(repo_root: &Path, all_ids: &BTreeSet<String>) -> Self {
        let mut candidate_dirs: BTreeSet<String> = BTreeSet::new();
        candidate_dirs.insert(String::new());
        collect_go_work_dirs(repo_root, &mut candidate_dirs);
        collect_nested_go_mod_dirs(repo_root, all_ids, &mut candidate_dirs);

        let mut modules = Vec::new();
        for rel_dir in candidate_dirs {
            let mod_file = if rel_dir.is_empty() {
                repo_root.join("go.mod")
            } else {
                repo_root.join(&rel_dir).join("go.mod")
            };
            if let Some(mod_path) = parse_go_mod_path(&mod_file) {
                modules.push((mod_path, rel_dir));
            }
        }
        modules.sort_by(|a, b| b.0.len().cmp(&a.0.len()).then_with(|| a.0.cmp(&b.0)));
        Self { modules }
    }

    pub(crate) fn import_to_pkg_dir(&self, import_path: &str) -> Option<String> {
        for (mod_path, rel_dir) in &self.modules {
            if import_path == mod_path {
                return Some(rel_dir.clone());
            }
            let prefix = format!("{mod_path}/");
            if let Some(suffix) = import_path.strip_prefix(&prefix) {
                return Some(if rel_dir.is_empty() {
                    suffix.to_string()
                } else {
                    format!("{rel_dir}/{suffix}")
                });
            }
        }
        None
    }
}

fn collect_go_work_dirs(repo_root: &Path, out: &mut BTreeSet<String>) {
    let Ok(content) = fs::read_to_string(repo_root.join("go.work")) else {
        return;
    };
    let mut in_use_block = false;
    for raw_line in content.lines() {
        let line = raw_line.split("//").next().unwrap_or("").trim();
        if line.is_empty() {
            continue;
        }
        if in_use_block {
            if line.starts_with(')') {
                in_use_block = false;
            } else {
                push_work_dir(line, out);
            }
            continue;
        }
        if let Some(rest) = line.strip_prefix("use") {
            let rest = rest.trim();
            if rest.starts_with('(') {
                in_use_block = true;
            } else if !rest.is_empty() {
                push_work_dir(rest, out);
            }
        }
    }
}

fn push_work_dir(token: &str, out: &mut BTreeSet<String>) {
    let cleaned = token.trim().trim_matches('"').trim_matches('`');
    out.insert(clean_join(Path::new(""), cleaned));
}

fn collect_nested_go_mod_dirs(
    repo_root: &Path,
    all_ids: &BTreeSet<String>,
    out: &mut BTreeSet<String>,
) {
    let mut checked: BTreeSet<String> = BTreeSet::new();
    for id in all_ids.iter().filter(|id| id.ends_with(".go")) {
        scan_ancestor_go_mods(repo_root, id, &mut checked, out);
    }
}

fn scan_ancestor_go_mods(
    repo_root: &Path,
    id: &str,
    checked: &mut BTreeSet<String>,
    out: &mut BTreeSet<String>,
) {
    let mut cur = Path::new(id).parent();
    while let Some(dir) = cur {
        let dir_str = dir.to_string_lossy().replace('\\', "/");
        if !checked.insert(dir_str.clone()) {
            break;
        }
        let mod_path = if dir_str.is_empty() {
            repo_root.join("go.mod")
        } else {
            repo_root.join(&dir_str).join("go.mod")
        };
        if mod_path.is_file() {
            out.insert(dir_str);
        }
        cur = dir.parent();
    }
}

fn parse_go_mod_path(mod_file: &Path) -> Option<String> {
    let content = fs::read_to_string(mod_file).ok()?;
    for raw_line in content.lines() {
        let line = raw_line.split("//").next().unwrap_or("").trim();
        if let Some(rest) = line.strip_prefix("module ") {
            let path = rest.trim().trim_matches('"').trim_matches('`');
            if !path.is_empty() {
                return Some(path.to_string());
            }
        }
    }
    None
}
