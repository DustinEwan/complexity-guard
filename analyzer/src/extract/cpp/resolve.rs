use guard_resolve::CppProject;
use guard_scan::is_c_header_path;
use crate::extract::metrics::ExtractedModule;
use crate::ir::{Language, NodeRole};
use std::collections::{BTreeMap, BTreeSet, HashMap, VecDeque};
use std::path::Path;

pub(crate) fn is_c_or_cpp_lang(lang: Language) -> bool {
    matches!(lang, Language::C | Language::Cpp)
}

/// Cross-translation-unit linker index for C/C++:
/// pairs `.h`/`.hpp` headers with their implementing `.c`/`.cpp` translation units so
/// callers that `#include` a header and invoke a symbol defined in an implementing `.c`/`.cpp`
/// file receive an exact linker dependency (`caller -> impl`) without introducing artificial
/// `.h <-> .cpp` dependency cycles.
#[derive(Debug, Default)]
pub(crate) struct CppLinkerIndex {
    /// Header ID -> direct included header IDs.
    header_includes: HashMap<String, Vec<String>>,
    /// Header ID -> implementing `.c`/`.cpp` files paired with the exact shared exported symbols
    /// declared in that header and defined in that `.c`/`.cpp` unit.
    header_to_impls: HashMap<String, Vec<(String, BTreeSet<String>)>>,
    /// Implementing `.c`/`.cpp` file ID -> headers it backs (marked compile-time `type_only`).
    impl_backed_headers: HashMap<String, BTreeSet<String>>,
}

impl CppLinkerIndex {
    pub(crate) fn build<'a>(
        extracted: &BTreeMap<&'a str, &'a ExtractedModule>,
        all_ids: &BTreeSet<String>,
        project: &CppProject,
    ) -> Self {
        let mut index = Self::default();
        let mut header_decls: HashMap<String, BTreeSet<String>> = HashMap::new();
        let mut impl_includes: Vec<(String, Vec<String>)> = Vec::new();

        let mut impl_exported: HashMap<String, BTreeSet<String>> = HashMap::new();
        for (&id, &m) in extracted {
            if !is_c_or_cpp_lang(m.language) {
                continue;
            }
            let resolved: Vec<String> = m
                .raw_imports
                .iter()
                .filter_map(|raw| project.resolve_include(id, raw, all_ids))
                .collect();
            if is_c_header_path(id) {
                index.header_includes.insert(id.to_string(), resolved);
                let decls: BTreeSet<String> = m.declared_idents.iter().cloned().collect();
                header_decls.insert(id.to_string(), decls);
            } else {
                let exported = collect_impl_exported_idents(m);
                impl_exported.insert(id.to_string(), exported);
                impl_includes.push((id.to_string(), resolved));
            }
        }

        for (impl_id, includes) in impl_includes {
            let Some(exported) = impl_exported.get(&impl_id) else {
                continue;
            };
            let impl_stem = file_stem_str(&impl_id);
            for hdr_id in includes {
                if !is_c_header_path(&hdr_id) {
                    continue;
                }
                let shared: BTreeSet<String> = header_decls
                    .get(&hdr_id)
                    .map(|decls| decls.intersection(exported).cloned().collect())
                    .unwrap_or_default();
                let shares_stem = !impl_stem.is_empty() && file_stem_str(&hdr_id) == impl_stem;
                if shares_stem || !shared.is_empty() {
                    let match_syms = if shared.is_empty() {
                        exported.clone()
                    } else {
                        shared
                    };
                    index
                        .header_to_impls
                        .entry(hdr_id.clone())
                        .or_default()
                        .push((impl_id.clone(), match_syms));
                    index
                        .impl_backed_headers
                        .entry(impl_id.clone())
                        .or_default()
                        .insert(hdr_id);
                }
            }
        }

        index
    }

    /// Compute linker-level dependencies from `caller_id` to `.c`/`.cpp` translation units
    /// whose symbols are declared in transitively included headers and referenced by `caller_id`.
    pub(crate) fn linker_deps(
        &self,
        caller_id: &str,
        m: &ExtractedModule,
        direct_includes: &BTreeSet<String>,
        resolve_ids: &BTreeSet<String>,
    ) -> BTreeSet<String> {
        if !is_c_or_cpp_lang(m.language) || direct_includes.is_empty() {
            return BTreeSet::new();
        }
        let reachable_headers = self.transitive_headers(direct_includes);
        let caller_refs = collect_caller_refs(m);
        let mut out = BTreeSet::new();
        for hdr in reachable_headers {
            let Some(impls) = self.header_to_impls.get(&hdr) else {
                continue;
            };
            for (impl_id, shared_syms) in impls {
                if impl_id == caller_id || !resolve_ids.contains(impl_id) {
                    continue;
                }
                if shared_syms.iter().any(|sym| caller_matches_sym(&caller_refs, sym)) {
                    out.insert(impl_id.clone());
                }
            }
        }
        out
    }

    /// True when `file_id` is a `.c`/`.cpp` implementation unit backing any header that
    /// matches `is_public_header` (keeps library implementation units live in `open_world` mode).
    pub(crate) fn implements_any_header<F>(&self, file_id: &str, is_public_header: F) -> bool
    where
        F: Fn(&str) -> bool,
    {
        self.impl_backed_headers
            .get(file_id)
            .is_some_and(|hdrs| hdrs.iter().any(|h| is_public_header(h)))
    }

    /// Headers that a `.c`/`.cpp` unit implements (or pure declaration `Schema` headers) are
    /// compile-time declaration includes rather than runtime cyclic coupling edges.
    pub(crate) fn compile_time_header_deps<'a>(
        &self,
        file_id: &str,
        deps: &BTreeSet<String>,
        extracted: &BTreeMap<&'a str, &'a ExtractedModule>,
    ) -> BTreeSet<String> {
        let backed = self.impl_backed_headers.get(file_id);
        let mut type_only = BTreeSet::new();
        for d in deps {
            if !is_c_header_path(d) {
                continue;
            }
            let is_backed = backed.is_some_and(|set| set.contains(d));
            let is_pure_schema = extracted
                .get(d.as_str())
                .is_some_and(|hm| hm.role == NodeRole::Schema);
            if is_backed || is_pure_schema {
                type_only.insert(d.clone());
            }
        }
        type_only
    }

    fn transitive_headers(&self, direct: &BTreeSet<String>) -> BTreeSet<String> {
        let mut visited = BTreeSet::new();
        let mut queue = VecDeque::new();
        for h in direct {
            if is_c_header_path(h) && visited.insert(h.clone()) {
                queue.push_back(h.clone());
            }
        }
        while let Some(cur) = queue.pop_front() {
            if let Some(nexts) = self.header_includes.get(&cur) {
                for nxt in nexts {
                    if is_c_header_path(nxt) && visited.insert(nxt.clone()) {
                        queue.push_back(nxt.clone());
                    }
                }
            }
        }
        visited
    }

}

fn caller_matches_sym(caller_refs: &BTreeSet<&str>, sym: &str) -> bool {
    if caller_refs.contains(sym) {
        return true;
    }
    // For qualified `Class::method`, require the caller to reference BOTH the owning class
    // type and the method (not an unrelated type's `size`/`init`/`reset` method).
    if let Some((owner, method)) = sym.rsplit_once("::") {
        let owner_leaf = owner.rsplit("::").next().unwrap_or(owner);
        return caller_refs.contains(owner_leaf) && caller_refs.contains(method);
    }
    false
}

fn collect_impl_exported_idents(m: &ExtractedModule) -> BTreeSet<String> {
    let mut out: BTreeSet<String> = m.declared_idents.iter().cloned().collect();
    for s in &m.symbols {
        if s.exported && !s.is_test {
            out.insert(s.name.clone());
            if let Some((owner, _method)) = s.name.rsplit_once("::") {
                if !owner.is_empty() {
                    let owner_leaf = owner.rsplit("::").next().unwrap_or(owner);
                    out.insert(owner.to_string());
                    out.insert(owner_leaf.to_string());
                }
            }
        }
    }
    out
}

fn collect_caller_refs(m: &ExtractedModule) -> BTreeSet<&str> {
    let mut refs: BTreeSet<&str> = BTreeSet::new();
    for s in &m.symbols {
        for r in &s.external_refs {
            refs.insert(r.as_str());
        }
        for r in &s.local_refs {
            refs.insert(r.as_str());
        }
    }
    for r in &m.top_level_external_refs {
        refs.insert(r.as_str());
    }
    for r in &m.top_level_refs {
        refs.insert(r.as_str());
    }
    refs
}

fn file_stem_str(path: &str) -> &str {
    Path::new(path)
        .file_stem()
        .and_then(|s| s.to_str())
        .unwrap_or("")
}
