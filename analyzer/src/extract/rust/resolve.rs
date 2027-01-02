use crate::extract::metrics::ExtractedModule;
use crate::ir::Language;
pub(crate) use guard_resolve::{detect_rust_crate_name, resolve_rust_import};
use std::collections::{BTreeMap, BTreeSet};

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
