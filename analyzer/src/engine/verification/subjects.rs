use crate::engine::trace::short_ident;
use crate::ir::{ComplexityIr, IrNode, Language, NodeRole};
use std::collections::{BTreeSet, HashMap, HashSet, VecDeque};
use std::path::Path;

/// Production subject lookup & DAG dominance index backing `TestSuiteGraph`
/// (`formal/CodeComplexity/Models/Verification.lean`).
pub(crate) struct ProdSubjectIndex<'a> {
    pub(crate) prod_nodes: HashMap<&'a str, &'a IrNode>,
    ident_to_mods: HashMap<&'a str, BTreeSet<&'a str>>,
    unique_stem_to_mod: HashMap<String, &'a str>,
    prod_reaches: HashMap<&'a str, HashSet<&'a str>>,
}

impl<'a> ProdSubjectIndex<'a> {
    pub(crate) fn build(ir: &'a ComplexityIr) -> Self {
        let prod_nodes: HashMap<&'a str, &'a IrNode> =
            ir.nodes.iter().map(|n| (n.id.as_str(), n)).collect();
        let mut ident_to_mods: HashMap<&'a str, BTreeSet<&'a str>> = HashMap::new();
        let mut stem_candidates: HashMap<String, BTreeSet<&'a str>> = HashMap::new();

        for node in &ir.nodes {
            for sym in &node.symbols {
                if !sym.exported || sym.is_test {
                    continue;
                }
                ident_to_mods
                    .entry(sym.name.as_str())
                    .or_default()
                    .insert(node.id.as_str());
                let short = short_ident(&sym.name);
                if short != sym.name {
                    ident_to_mods
                        .entry(short)
                        .or_default()
                        .insert(node.id.as_str());
                }
            }
            for td in &node.type_decls {
                ident_to_mods
                    .entry(td.name.as_str())
                    .or_default()
                    .insert(node.id.as_str());
            }
            if let Some(stem) = module_stem(&node.id) {
                stem_candidates
                    .entry(stem)
                    .or_default()
                    .insert(node.id.as_str());
            }
        }

        let unique_stem_to_mod: HashMap<String, &'a str> = stem_candidates
            .into_iter()
            .filter_map(|(stem, mods)| {
                if mods.len() == 1 {
                    mods.into_iter().next().map(|m| (stem, m))
                } else {
                    None
                }
            })
            .collect();

        let prod_reaches = compute_prod_reachability(ir, &prod_nodes);
        Self {
            prod_nodes,
            ident_to_mods,
            unique_stem_to_mod,
            prod_reaches,
        }
    }

    pub(crate) fn allowed_prod_scope(&self, tn: &IrNode) -> HashSet<&'a str> {
        if tn.language == Language::Rust {
            return self.prod_nodes.keys().copied().collect();
        }
        let mut scope: HashSet<&'a str> = HashSet::new();
        let mut q: VecDeque<&'a str> = VecDeque::new();
        for d in &tn.deps {
            if let Some((&k, _)) = self.prod_nodes.get_key_value(d.as_str()) {
                if scope.insert(k) {
                    q.push_back(k);
                }
            }
        }
        while let Some(cur) = q.pop_front() {
            let Some(&node) = self.prod_nodes.get(cur) else {
                continue;
            };
            for next in reexported_prod_deps(node) {
                if let Some((&k, _)) = self.prod_nodes.get_key_value(next) {
                    if scope.insert(k) {
                        q.push_back(k);
                    }
                }
            }
        }
        scope
    }

    pub(crate) fn symbol_subjects(
        &self,
        direct_deps: &HashSet<&str>,
        allowed_scope: &HashSet<&'a str>,
        ext_refs: &[String],
    ) -> BTreeSet<&'a str> {
        let mut out = BTreeSet::new();
        for r in ext_refs {
            if let Some(mods) = self.ident_to_mods.get(r.as_str()) {
                let direct: Vec<&'a str> = mods
                    .iter()
                    .copied()
                    .filter(|m| direct_deps.contains(*m))
                    .collect();
                if !direct.is_empty() {
                    out.extend(direct);
                } else {
                    let in_scope: Vec<&'a str> = mods
                        .iter()
                        .copied()
                        .filter(|m| allowed_scope.contains(m))
                        .collect();
                    if in_scope.len() == 1 {
                        out.extend(in_scope);
                    }
                }
            }
            if let Some(&m) = self.unique_stem_to_mod.get(r.as_str()) {
                if allowed_scope.contains(m) {
                    out.insert(m);
                }
            }
        }
        out
    }

    /// Strict DAG-maximal subjects (`maximalSubjects` in `Verification.lean`).
    pub(crate) fn maximal_subjects(&self, raw: &BTreeSet<&'a str>) -> BTreeSet<&'a str> {
        let mut out = BTreeSet::new();
        for &m in raw {
            let dominated = raw.iter().any(|&other| {
                other != m
                    && self
                        .prod_reaches
                        .get(other)
                        .is_some_and(|r| r.contains(m))
                    && !self
                        .prod_reaches
                        .get(m)
                        .is_some_and(|r| r.contains(other))
            });
            if !dominated {
                out.insert(m);
            }
        }
        out
    }

    pub(crate) fn compute_setup_hubs(
        &self,
        per_test_max: &[BTreeSet<&'a str>],
    ) -> BTreeSet<&'a str> {
        let mut co_occur: HashMap<&'a str, BTreeSet<&'a str>> = HashMap::new();
        for subs in per_test_max {
            if subs.len() < 2 {
                continue;
            }
            for &m in subs {
                let entry = co_occur.entry(m).or_default();
                for &other in subs {
                    if other != m {
                        entry.insert(other);
                    }
                }
            }
        }
        co_occur
            .into_iter()
            .filter_map(|(m, others)| {
                let is_schema = self
                    .prod_nodes
                    .get(m)
                    .is_some_and(|n| n.role == NodeRole::Schema);
                if is_schema || others.len() >= 2 {
                    Some(m)
                } else {
                    None
                }
            })
            .collect()
    }
}

fn reexported_prod_deps(node: &IrNode) -> Vec<&str> {
    if node.is_reexport_barrel {
        node.deps.iter().map(String::as_str).collect()
    } else {
        node.star_reexports
            .iter()
            .chain(node.reexport_targets.iter())
            .map(String::as_str)
            .collect()
    }
}

fn module_stem(id: &str) -> Option<String> {
    let p = Path::new(id);
    let stem = p.file_stem()?.to_str()?;
    if matches!(stem, "mod" | "index" | "lib" | "main" | "__init__") {
        let parent = p.parent()?.file_name()?.to_str()?;
        if matches!(parent, "src" | "lib" | "") {
            return None;
        }
        return Some(parent.to_string());
    }
    Some(stem.to_string())
}

fn compute_prod_reachability<'a>(
    ir: &'a ComplexityIr,
    prod_nodes: &HashMap<&'a str, &'a IrNode>,
) -> HashMap<&'a str, HashSet<&'a str>> {
    let mut out = HashMap::new();
    for node in &ir.nodes {
        let mut visited: HashSet<&'a str> = HashSet::new();
        let mut q: VecDeque<&'a str> = VecDeque::from([node.id.as_str()]);
        visited.insert(node.id.as_str());
        while let Some(cur) = q.pop_front() {
            let Some(&cn) = prod_nodes.get(cur) else {
                continue;
            };
            for dep in &cn.deps {
                if let Some((&k, _)) = prod_nodes.get_key_value(dep.as_str()) {
                    if visited.insert(k) {
                        q.push_back(k);
                    }
                }
            }
        }
        out.insert(node.id.as_str(), visited);
    }
    out
}
