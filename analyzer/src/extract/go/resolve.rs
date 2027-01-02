use guard_resolve::GoProject;
use crate::extract::metrics::ExtractedModule;

pub(crate) fn is_go_exported(name: &str) -> bool {
    name.chars().next().is_some_and(char::is_uppercase)
}
use crate::ir::{Language, SymbolKind};
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};

#[derive(Default)]
struct GoSamePkgInfo<'a> {
    init_files: Vec<&'a str>,
    decl_to_files: HashMap<&'a str, Vec<&'a str>>,
    used_idents: HashMap<&'a str, Vec<&'a str>>,
    /// Maps receiver type name -> sibling files attaching exported methods to that type
    /// (models Go's structural interface satisfaction across sibling files in a package).
    method_files_by_receiver: HashMap<&'a str, Vec<&'a str>>,
}

#[derive(Default)]
struct GoDirInfo<'a> {
    files: Vec<&'a str>,
    non_main_files: Vec<&'a str>,
    init_files: Vec<&'a str>,
    exported_decl_to_files: HashMap<&'a str, Vec<&'a str>>,
    by_package: HashMap<&'a str, GoSamePkgInfo<'a>>,
}

#[derive(Default)]
pub(crate) struct GoPackageIndex<'a> {
    dirs: HashMap<&'a str, GoDirInfo<'a>>,
    file_refs: HashMap<&'a str, HashSet<&'a str>>,
}

impl<'a> GoPackageIndex<'a> {
    pub(crate) fn build(extracted: &BTreeMap<&'a str, &'a ExtractedModule>) -> Self {
        let mut index = Self::default();
        for (&id, &m) in extracted {
            if m.language != Language::Go {
                continue;
            }
            let refs = collect_file_refs(m);
            let dir_info = index.dirs.entry(go_pkg_dir(id)).or_default();
            record_dir_file(dir_info, id, m, &refs);
            index.file_refs.insert(id, refs);
        }
        index
    }

    pub(crate) fn resolve_import(
        &self,
        from_id: &str,
        raw: &str,
        project: &GoProject,
        resolved: &mut BTreeSet<String>,
    ) {
        let (is_blank, import_path) = match raw.strip_prefix("_ ") {
            Some(rest) => (true, rest.trim()),
            None => (false, raw.trim()),
        };
        let Some(pkg_dir) = project.import_to_pkg_dir(import_path) else {
            return;
        };
        let Some(dir_info) = self.dirs.get(pkg_dir.as_str()) else {
            return;
        };

        let mut matched: HashSet<&str> = HashSet::new();
        extend_non_self(&mut matched, &dir_info.init_files, from_id);
        if !is_blank {
            if let Some(refs) = self.file_refs.get(from_id) {
                extend_from_ident_set(
                    &mut matched,
                    refs,
                    &dir_info.exported_decl_to_files,
                    from_id,
                );
            }
        }
        if matched.is_empty() {
            let fallback = if dir_info.non_main_files.is_empty() {
                &dir_info.files
            } else {
                &dir_info.non_main_files
            };
            extend_non_self(&mut matched, fallback, from_id);
        }
        for f in matched {
            resolved.insert(f.to_string());
        }
    }

    pub(crate) fn sibling_deps(&self, from_id: &str, m: &ExtractedModule) -> Vec<String> {
        let Some(same_pkg) = self.lookup_same_pkg(from_id, m) else {
            return Vec::new();
        };

        let mut out: HashSet<&str> = HashSet::new();
        if let Some(refs) = self.file_refs.get(from_id) {
            extend_from_ident_set(&mut out, refs, &same_pkg.decl_to_files, from_id);
        }
        if m.is_entrypoint_hint {
            extend_non_self(&mut out, &same_pkg.init_files, from_id);
        }
        extend_from_ident_slice(
            &mut out,
            &m.declared_idents,
            &same_pkg.method_files_by_receiver,
            from_id,
        );
        let mut sorted: Vec<String> = out.into_iter().map(str::to_string).collect();
        sorted.sort();
        sorted
    }

    pub(crate) fn sibling_referenced_symbols(
        &self,
        id: &str,
        m: &ExtractedModule,
    ) -> Vec<String> {
        let Some(same_pkg) = self.lookup_same_pkg(id, m) else {
            return Vec::new();
        };
        m.symbols
            .iter()
            .filter(|sym| {
                let short = sym
                    .name
                    .rsplit_once('.')
                    .map_or(sym.name.as_str(), |(_, tail)| tail);
                same_pkg
                    .used_idents
                    .get(short)
                    .is_some_and(|users| users.iter().any(|&u| u != id))
            })
            .map(|sym| sym.name.clone())
            .collect()
    }

    fn lookup_same_pkg(&self, id: &str, m: &ExtractedModule) -> Option<&GoSamePkgInfo<'a>> {
        let pkg = m.package_name.as_deref()?;
        self.dirs.get(go_pkg_dir(id))?.by_package.get(pkg)
    }
}

fn extend_non_self<'a>(out: &mut HashSet<&'a str>, files: &[&'a str], from_id: &str) {
    for &f in files {
        if f != from_id {
            out.insert(f);
        }
    }
}

fn extend_from_ident_set<'a>(
    out: &mut HashSet<&'a str>,
    idents: &HashSet<&str>,
    table: &HashMap<&str, Vec<&'a str>>,
    from_id: &str,
) {
    for &ident in idents {
        if let Some(targets) = table.get(ident) {
            extend_non_self(out, targets, from_id);
        }
    }
}

fn extend_from_ident_slice<'a>(
    out: &mut HashSet<&'a str>,
    idents: &[String],
    table: &HashMap<&str, Vec<&'a str>>,
    from_id: &str,
) {
    for ident in idents {
        if let Some(targets) = table.get(ident.as_str()) {
            extend_non_self(out, targets, from_id);
        }
    }
}

fn record_dir_file<'a>(
    dir_info: &mut GoDirInfo<'a>,
    id: &'a str,
    m: &'a ExtractedModule,
    refs: &HashSet<&'a str>,
) {
    dir_info.files.push(id);
    if m.package_name.as_deref() != Some("main") {
        dir_info.non_main_files.push(id);
    }
    if m.has_init_fn {
        dir_info.init_files.push(id);
    }
    for decl in m.declared_idents.iter().filter(|d| is_go_exported(d)) {
        dir_info
            .exported_decl_to_files
            .entry(decl.as_str())
            .or_default()
            .push(id);
    }
    if let Some(pkg) = m.package_name.as_deref() {
        record_same_pkg(dir_info, pkg, id, m, refs);
    }
}

fn record_same_pkg<'a>(
    dir_info: &mut GoDirInfo<'a>,
    pkg: &'a str,
    id: &'a str,
    m: &'a ExtractedModule,
    refs: &HashSet<&'a str>,
) {
    let same_pkg = dir_info.by_package.entry(pkg).or_default();
    if m.has_init_fn {
        same_pkg.init_files.push(id);
    }
    for decl in &m.declared_idents {
        same_pkg
            .decl_to_files
            .entry(decl.as_str())
            .or_default()
            .push(id);
    }
    for &r in refs {
        same_pkg.used_idents.entry(r).or_default().push(id);
    }
    record_receiver_methods(same_pkg, id, m);
}

fn record_receiver_methods<'a>(
    same_pkg: &mut GoSamePkgInfo<'a>,
    id: &'a str,
    m: &'a ExtractedModule,
) {
    for sym in m
        .symbols
        .iter()
        .filter(|s| s.kind == SymbolKind::Method && s.exported)
    {
        if let Some((recv_type, _)) = sym.name.split_once('.') {
            same_pkg
                .method_files_by_receiver
                .entry(recv_type)
                .or_default()
                .push(id);
        }
    }
}

fn collect_file_refs<'a>(m: &'a ExtractedModule) -> HashSet<&'a str> {
    let mut refs: HashSet<&'a str> = m
        .top_level_external_refs
        .iter()
        .map(String::as_str)
        .collect();
    for sym in &m.symbols {
        refs.extend(sym.external_refs.iter().map(String::as_str));
    }
    refs
}

fn go_pkg_dir(id: &str) -> &str {
    id.rsplit_once('/').map_or("", |(dir, _)| dir)
}

pub(crate) fn is_internal_go_path(id: &str) -> bool {
    id == "internal"
        || id.starts_with("internal/")
        || id.contains("/internal/")
        || id.starts_with("cmd/")
        || id.contains("/cmd/")
}
