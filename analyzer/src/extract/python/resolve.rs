use crate::extract::metrics::{ExtractedModule, clean_join};
use crate::ir::Language;
pub(crate) use guard_resolve::{
    is_top_level_python_pkg_init, parse_python_imported_names, resolve_python_import,
};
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
