use crate::engine::cohesion::partition::BitReachability;
use crate::engine::trace::short_ident;
use crate::ir::{ComplexityIr, IrNode, Language, NodeRole};
use std::collections::{BTreeSet, HashMap, HashSet, VecDeque};
use std::path::Path;

/// Allowed production module scope for symbol-to-subject matching (avoids cloning
/// all prod IDs per Rust test file and avoids BFS queues when no direct dep re-exports).
pub(crate) enum AllowedScope<'a> {
    All,
    Subset(HashSet<&'a str>),
}

impl<'a> AllowedScope<'a> {
    fn contains(&self, id: &str) -> bool {
        match self {
            AllowedScope::All => true,
            AllowedScope::Subset(set) => set.contains(id),
        }
    }
}

/// Production subject lookup & DAG dominance index backing `TestSuiteGraph`
/// (`formal/CodeComplexity/Models/Verification.lean`).
pub(crate) struct ProdSubjectIndex<'a> {
    pub(crate) prod_nodes: HashMap<&'a str, &'a IrNode>,
    prod_idx: HashMap<&'a str, usize>,
    ident_to_mods: HashMap<&'a str, BTreeSet<&'a str>>,
    unique_stem_to_mod: HashMap<String, &'a str>,
    prod_reaches: BitReachability,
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

        let prod_idx: HashMap<&'a str, usize> = ir
            .nodes
            .iter()
            .enumerate()
            .map(|(i, n)| (n.id.as_str(), i))
            .collect();
        let prod_reaches = compute_prod_reachability(ir, &prod_idx);
        Self {
            prod_nodes,
            prod_idx,
            ident_to_mods,
            unique_stem_to_mod,
            prod_reaches,
        }
    }

    pub(crate) fn allowed_prod_scope(&self, tn: &IrNode) -> AllowedScope<'a> {
        if tn.language == Language::Rust {
            return AllowedScope::All;
        }
        let mut scope: HashSet<&'a str> = HashSet::new();
        let mut has_reexporter = false;
        for d in &tn.deps {
            if let Some((&k, &node)) = self.prod_nodes.get_key_value(d.as_str()) {
                scope.insert(k);
                has_reexporter |= has_reexports(node);
            }
        }
        if !has_reexporter {
            return AllowedScope::Subset(scope);
        }
        let mut q: VecDeque<&'a str> = scope.iter().copied().collect();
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
        AllowedScope::Subset(scope)
    }

    pub(crate) fn symbol_subjects(
        &self,
        direct_deps: &HashSet<&str>,
        allowed_scope: &AllowedScope<'a>,
        ext_refs: &[String],
    ) -> BTreeSet<&'a str> {
        let mut out = BTreeSet::new();
        for r in ext_refs {
            if let Some(mods) = self.ident_to_mods.get(r.as_str()) {
                insert_matching_mods(mods, direct_deps, allowed_scope, &mut out);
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
            let Some(&mi) = self.prod_idx.get(m) else {
                out.insert(m);
                continue;
            };
            let dominated = raw.iter().any(|&other| {
                other != m
                    && self.prod_idx.get(other).is_some_and(|&oi| {
                        self.prod_reaches.reaches(oi, mi) && !self.prod_reaches.reaches(mi, oi)
                    })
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

fn has_reexports(node: &IrNode) -> bool {
    node.is_reexport_barrel
        || !node.star_reexports.is_empty()
        || !node.reexport_targets.is_empty()
}

fn insert_matching_mods<'a>(
    mods: &BTreeSet<&'a str>,
    direct_deps: &HashSet<&str>,
    allowed_scope: &AllowedScope<'a>,
    out: &mut BTreeSet<&'a str>,
) {
    let mut matched_direct = false;
    for &m in mods {
        if direct_deps.contains(m) {
            out.insert(m);
            matched_direct = true;
        }
    }
    if matched_direct {
        return;
    }
    let mut single: Option<&'a str> = None;
    for &m in mods {
        if allowed_scope.contains(m) {
            if single.is_some() {
                return;
            }
            single = Some(m);
        }
    }
    if let Some(m) = single {
        out.insert(m);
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
    prod_idx: &HashMap<&'a str, usize>,
) -> BitReachability {
    let mut adj: Vec<Vec<usize>> = vec![Vec::new(); ir.nodes.len()];
    for (u, node) in ir.nodes.iter().enumerate() {
        for dep in &node.deps {
            if let Some(&v) = prod_idx.get(dep.as_str()) {
                if u != v {
                    adj[u].push(v);
                }
            }
        }
    }
    BitReachability::compute(ir.nodes.len(), &adj)
}
