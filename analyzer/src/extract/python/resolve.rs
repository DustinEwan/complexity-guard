use crate::extract::metrics::{ExtractedModule, clean_join};
use crate::ir::Language;
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::path::Path;

/// Precomputed cross-file reference index for Python packages so package-internal `_private`
/// helpers and `_PrivateClass` methods called by sibling modules in the same Python package
/// are recognized as live, while genuinely unused local helpers remain flagged as `DeadSymbol`.
#[derive(Default)]
pub(crate) struct PythonPackageIndex {
    imported_syms: BTreeSet<String>,
    pkg_ref_counts: HashMap<String, HashMap<String, usize>>,
    file_pkg_root: HashMap<String, String>,
}

impl PythonPackageIndex {
    pub(crate) fn build<'a>(extracted: &BTreeMap<&'a str, &'a ExtractedModule>) -> Self {
        let mut imported_syms: BTreeSet<String> = BTreeSet::new();
        let mut pkg_ref_counts: HashMap<String, HashMap<String, usize>> = HashMap::new();
        let mut file_pkg_root: HashMap<String, String> = HashMap::new();

        for (&id, &m) in extracted {
            if m.language != Language::Python {
                continue;
            }
            collect_imported_names_from_module(m, &mut imported_syms);
            let pkg = find_python_package_root(id, extracted);
            let counts = pkg_ref_counts.entry(pkg.clone()).or_default();
            for ident in collect_module_external_refs(m) {
                *counts.entry(ident.to_string()).or_insert(0) += 1;
            }
            file_pkg_root.insert(id.to_string(), pkg);
        }

        Self {
            imported_syms,
            pkg_ref_counts,
            file_pkg_root,
        }
    }

    pub(crate) fn referenced_symbols(&self, id: &str, m: &ExtractedModule) -> Vec<String> {
        let counts = self
            .file_pkg_root
            .get(id)
            .and_then(|p| self.pkg_ref_counts.get(p));
        let self_refs = collect_module_external_refs(m);
        let mut out = Vec::new();
        for s in &m.symbols {
            if s.exported || s.is_test {
                continue;
            }
            if self.imported_syms.contains(&s.name) {
                out.push(s.name.clone());
                continue;
            }
            let short = s
                .name
                .rsplit_once('.')
                .map_or(s.name.as_str(), |(_, meth)| meth);
            let total = counts.and_then(|c| c.get(short)).copied().unwrap_or(0);
            if total > usize::from(self_refs.contains(short)) {
                out.push(s.name.clone());
            }
        }
        out
    }
}

fn collect_imported_names_from_module(m: &ExtractedModule, out: &mut BTreeSet<String>) {
    for raw in &m.raw_imports {
        if let Some((_, rhs)) = raw.split_once(" import ") {
            out.extend(parse_python_imported_names(rhs));
        }
    }
}

fn collect_module_external_refs(m: &ExtractedModule) -> HashSet<&str> {
    let mut refs: HashSet<&str> = HashSet::new();
    for r in &m.top_level_external_refs {
        refs.insert(r.as_str());
    }
    for sym in &m.symbols {
        for r in &sym.external_refs {
            refs.insert(r.as_str());
        }
    }
    refs
}

fn find_python_package_root<'a>(
    id: &str,
    extracted: &BTreeMap<&'a str, &'a ExtractedModule>,
) -> String {
    let mut cur = Path::new(id).parent().unwrap_or_else(|| Path::new(""));
    let mut highest_pkg: Option<String> = None;
    loop {
        let init = clean_join(cur, "__init__.py");
        if extracted.contains_key(init.as_str()) {
            highest_pkg = Some(cur.to_string_lossy().replace('\\', "/"));
            match cur.parent() {
                Some(p) if !p.as_os_str().is_empty() => cur = p,
                _ => break,
            }
        } else {
            break;
        }
    }
    highest_pkg.unwrap_or_else(|| {
        Path::new(id)
            .parent()
            .map(|p| p.to_string_lossy().replace('\\', "/"))
            .unwrap_or_default()
    })
}

pub(crate) fn resolve_python_import(
    from_id: &str,
    parent: &Path,
    raw: &str,
    all_ids: &BTreeSet<String>,
    resolved: &mut BTreeSet<String>,
) {
    if let Some(rest) = raw.strip_prefix("from ") {
        resolve_python_from_import(from_id, parent, rest, all_ids, resolved);
    } else if let Some(rest) = raw.strip_prefix("import ") {
        for part in rest.split(',') {
            let mod_name = part.split(" as ").next().unwrap_or("").trim();
            if !mod_name.is_empty() {
                let rel_path = mod_name.replace('.', "/");
                insert_python_candidates(
                    from_id,
                    parent,
                    Path::new(""),
                    &rel_path,
                    true,
                    all_ids,
                    resolved,
                );
            }
        }
    }
}

fn resolve_python_from_import(
    from_id: &str,
    parent: &Path,
    rest: &str,
    all_ids: &BTreeSet<String>,
    resolved: &mut BTreeSet<String>,
) {
    let Some((lhs, rhs)) = rest.split_once(" import ") else {
        return;
    };
    let module_part = lhs.trim();
    if module_part.is_empty() {
        return;
    }

    let dots = module_part.bytes().take_while(|&b| b == b'.').count();
    let base_dir = python_relative_base(parent, dots);
    let rel_path = module_part[dots..].replace('.', "/");
    let is_abs = dots == 0;
    let names = parse_python_imported_names(rhs);

    if rel_path.is_empty() {
        let mut matched_init = false;
        for name in &names {
            if !insert_python_candidates(from_id, parent, base_dir, name, false, all_ids, resolved)
                && !matched_init
            {
                let init = clean_join(base_dir, "__init__.py");
                if all_ids.contains(&init) && init != from_id {
                    resolved.insert(init);
                    matched_init = true;
                }
            }
        }
        return;
    }

    insert_python_candidates(
        from_id, parent, base_dir, &rel_path, is_abs, all_ids, resolved,
    );
    for name in &names {
        let sub_rel = format!("{rel_path}/{name}");
        insert_python_candidates(
            from_id, parent, base_dir, &sub_rel, is_abs, all_ids, resolved,
        );
    }
}

fn python_relative_base(parent: &Path, dots: usize) -> &Path {
    if dots == 0 {
        return Path::new("");
    }
    let mut dir = parent;
    for _ in 1..dots {
        dir = dir.parent().unwrap_or_else(|| Path::new(""));
    }
    dir
}

pub(crate) fn parse_python_imported_names(rhs: &str) -> Vec<String> {
    let mut out = Vec::new();
    for line in rhs.lines() {
        let no_comment = line.split('#').next().unwrap_or("");
        for part in no_comment.split([',', '(', ')']) {
            let name = part.split(" as ").next().unwrap_or("").trim();
            if !name.is_empty() && name != "*" {
                out.push(name.to_string());
            }
        }
    }
    out
}

fn insert_python_candidates(
    from_id: &str,
    parent: &Path,
    base_dir: &Path,
    rel_path: &str,
    search_ancestors: bool,
    all_ids: &BTreeSet<String>,
    resolved: &mut BTreeSet<String>,
) -> bool {
    let py_file = format!("{rel_path}.py");
    let pkg_init = format!("{rel_path}/__init__.py");
    for root in [base_dir, Path::new("src"), parent] {
        if !search_ancestors && root != base_dir {
            continue;
        }
        for leaf in [&py_file, &pkg_init] {
            let candidate = clean_join(root, leaf);
            if all_ids.contains(&candidate) && candidate != from_id {
                resolved.insert(candidate);
                return true;
            }
        }
    }
    if search_ancestors {
        for anc in parent.ancestors().skip(1) {
            for leaf in [&py_file, &pkg_init] {
                let candidate = clean_join(anc, leaf);
                if all_ids.contains(&candidate) && candidate != from_id {
                    resolved.insert(candidate);
                    return true;
                }
            }
        }
    }
    false
}

pub(crate) fn is_top_level_python_pkg_init(rel: &str) -> bool {
    let parts: Vec<&str> = rel.split('/').collect();
    match parts.as_slice() {
        [_, "__init__.py"] => true,
        ["src", _, "__init__.py"] => true,
        _ => false,
    }
}
