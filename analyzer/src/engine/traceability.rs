use crate::ir::map::ComplexityMap;
use crate::ir::schema::spec::ResolvedSpec;
use crate::engine::detect::enqueue_if_live;
use crate::ir::{CertifiedFinding, ComplexityIr, Confidence, FindingKind, IrNode};
use std::collections::{BTreeSet, HashMap, HashSet, VecDeque};

pub(crate) fn detect_retired_flags(
    working: &ComplexityIr,
    spec: &ResolvedSpec,
    accepted_ids: &HashSet<&str>,
    confidence: Confidence,
    findings: &mut Vec<CertifiedFinding>,
) -> Vec<String> {
    let active_spec_flags = spec.active_flags();
    let mut active_flags_set: BTreeSet<String> = BTreeSet::new();
    for node in &working.nodes {
        for flag in &node.flag_refs {
            if !spec.is_defined || active_spec_flags.contains(&flag.name) {
                active_flags_set.insert(flag.name.clone());
            } else {
                let fid = format!("retired-flag:{}:{}", flag.name, node.id);
                findings.push(CertifiedFinding {
                    accepted: accepted_ids.contains(fid.as_str()),
                    id: fid,
                    kind: FindingKind::RetiredFeatureFlag,
                    node_id: node.id.clone(),
                    line: None,
                    savings: flag.branch_cost,
                    confidence,
                    reason: format!(
                        "Feature flag '{}' has no active requirement in spec.yaml; specializing removes {} units of extrinsic branching.",
                        flag.name, flag.branch_cost
                    ),
                });
            }
        }
    }
    active_flags_set.into_iter().collect()
}

pub(crate) fn is_locally_active(spec: &ResolvedSpec, delegated_ids: &HashSet<&str>, req_id: &str) -> bool {
    spec.requirements.contains_key(req_id) && !delegated_ids.contains(req_id)
}

fn detect_orphaned_delegations(
    spec: &ResolvedSpec,
    map: &ComplexityMap,
    accepted_ids: &HashSet<&str>,
    confidence: Confidence,
    findings: &mut Vec<CertifiedFinding>,
) {
    for d in &map.delegated {
        if spec.requirements.contains_key(&d.requirement) {
            continue;
        }
        let fid = format!("orphaned-delegated:{}", d.requirement);
        findings.push(CertifiedFinding {
            accepted: accepted_ids.contains(fid.as_str()),
            id: fid,
            kind: FindingKind::OrphanedRequirement,
            node_id: d.requirement.clone(),
            line: None,
            savings: 1,
            confidence,
            reason: format!(
                "Delegated requirement '{}' (layer: '{}') is no longer present in spec.yaml; remove stale delegation.",
                d.requirement, d.layer
            ),
        });
    }
}

pub(crate) fn detect_orphaned_mappings(
    working: &ComplexityIr,
    spec: &ResolvedSpec,
    map: &ComplexityMap,
    accepted_ids: &HashSet<&str>,
    confidence: Confidence,
    findings: &mut Vec<CertifiedFinding>,
) {
    if !spec.is_defined {
        return;
    }
    detect_orphaned_delegations(spec, map, accepted_ids, confidence, findings);
    detect_orphaned_project_scopes(working, spec, map, accepted_ids, confidence, findings);

    let delegated_ids = map.delegated_ids();
    let work_map: HashMap<&str, &IrNode> =
        working.nodes.iter().map(|n| (n.id.as_str(), n)).collect();
    for mapping in &map.mappings {
        if mapping.target.contains('*') {
            let fid = format!("glob-disallowed:{}", mapping.target);
            findings.push(CertifiedFinding {
                accepted: accepted_ids.contains(fid.as_str()),
                id: fid,
                kind: FindingKind::OrphanedRequirement,
                node_id: mapping.target.clone(),
                line: None,
                savings: 1,
                confidence,
                reason: format!(
                    "Wildcard target '{}' is not allowed in mappings; map explicit files or file::symbol targets so requirement attribution stays exact.",
                    mapping.target
                ),
            });
            continue;
        }
        if mapping.satisfies.is_empty() {
            continue;
        }
        let has_active_req = mapping
            .satisfies
            .iter()
            .any(|req_id| is_locally_active(spec, &delegated_ids, req_id));
        if !has_active_req {
            let savings = estimate_target_savings(&mapping.target, &work_map);
            let fid = format!("orphaned-req:{}", mapping.target);
            findings.push(CertifiedFinding {
                accepted: accepted_ids.contains(fid.as_str()),
                id: fid,
                kind: FindingKind::OrphanedRequirement,
                node_id: mapping.target.clone(),
                line: None,
                savings,
                confidence,
                reason: format!(
                    "Target '{}' maps only to retired, missing, or externally delegated requirement(s) [{}]; complexity does not belong in this layer.",
                    mapping.target,
                    mapping.satisfies.join(", ")
                ),
            });
            continue;
        }
        for req_id in &mapping.satisfies {
            if delegated_ids.contains(req_id.as_str()) {
                let fid = format!("delegated-conflict:{}::{req_id}", mapping.target);
                findings.push(CertifiedFinding {
                    accepted: accepted_ids.contains(fid.as_str()),
                    id: fid,
                    kind: FindingKind::OrphanedRequirement,
                    node_id: mapping.target.clone(),
                    line: None,
                    savings: 1,
                    confidence,
                    reason: format!(
                        "Target '{}' claims requirement '{}' which is declared delegated to another layer in map.yaml (mutually exclusive).",
                        mapping.target, req_id
                    ),
                });
            }
        }
    }
}

fn estimate_target_savings(target: &str, work_map: &HashMap<&str, &IrNode>) -> u64 {
    if let Some((file_part, sym_name)) = target.split_once("::") {
        work_map
            .get(file_part)
            .and_then(|n| n.symbols.iter().find(|s| s.name == sym_name))
            .map(|s| s.cyclomatic)
            .unwrap_or(1)
    } else if let Some(n) = work_map.get(target) {
        n.impl_cost
    } else {
        5
    }
}

fn detect_orphaned_project_scopes(
    working: &ComplexityIr,
    spec: &ResolvedSpec,
    map: &ComplexityMap,
    accepted_ids: &HashSet<&str>,
    confidence: Confidence,
    findings: &mut Vec<CertifiedFinding>,
) {
    if map.projects.is_empty() {
        return;
    }
    let delegated_ids = map.delegated_ids();
    for scope in map.flattened_projects() {
        let has_nodes = working
            .nodes
            .iter()
            .any(|n| crate::ir::map::scope_contains_file(&scope.path, &n.id));
        if !has_nodes {
            let fid = format!("orphaned-project:{}", scope.path);
            findings.push(CertifiedFinding {
                accepted: accepted_ids.contains(fid.as_str()),
                id: fid,
                kind: FindingKind::OrphanedRequirement,
                node_id: scope.path.clone(),
                line: None,
                savings: 1,
                confidence,
                reason: format!(
                    "Project scope '{}' in map.yaml matches zero production files.",
                    scope.path
                ),
            });
            continue;
        }
        for req_id in &scope.satisfies {
            if delegated_ids.contains(req_id.as_str()) {
                let fid = format!("delegated-conflict:{}::{req_id}", scope.path);
                findings.push(CertifiedFinding {
                    accepted: accepted_ids.contains(fid.as_str()),
                    id: fid,
                    kind: FindingKind::OrphanedRequirement,
                    node_id: scope.path.clone(),
                    line: None,
                    savings: 1,
                    confidence,
                    reason: format!(
                        "Project '{}' claims requirement '{}' which is declared delegated in map.yaml (mutually exclusive).",
                        scope.path, req_id
                    ),
                });
            } else if !spec.requirements.contains_key(req_id) {
                let fid = format!("orphaned-req:{}::{req_id}", scope.path);
                findings.push(CertifiedFinding {
                    accepted: accepted_ids.contains(fid.as_str()),
                    id: fid,
                    kind: FindingKind::OrphanedRequirement,
                    node_id: scope.path.clone(),
                    line: None,
                    savings: 1,
                    confidence,
                    reason: format!(
                        "Project '{}' references unknown or retired requirement '{}' in satisfies.",
                        scope.path, req_id
                    ),
                });
            }
        }
    }
}

fn target_exists_in_ir(target: &str, ir: &ComplexityIr) -> bool {
    if target.contains('*') {
        false
    } else if let Some((file_part, sym_name)) = target.split_once("::") {
        ir.nodes
            .iter()
            .find(|n| n.id == file_part)
            .is_some_and(|n| n.symbols.iter().any(|s| s.name == sym_name))
    } else if ir.nodes.iter().any(|n| n.id == target) {
        true
    } else {
        // Allow infra/ops file mappings (e.g. `k8s/deploy.yaml`) that live on disk outside AST nodes.
        std::path::Path::new(&ir.root).join(target).exists()
    }
}

/// Detect requirements declared in `.complexity/spec.yaml` (or imported packs) that have
/// no implementing target mapped in `.complexity/map.yaml` (nor an active flag in code).
/// Mirrors the faithfulness deficit (`¬ Satisfies i P`) in `Core.lean`.
pub(crate) fn detect_unmapped_requirements(
    working: &ComplexityIr,
    spec: &ResolvedSpec,
    map: &ComplexityMap,
    active_flags: &[String],
    accepted_ids: &HashSet<&str>,
    confidence: Confidence,
    findings: &mut Vec<CertifiedFinding>,
) {
    if !spec.is_defined {
        return;
    }
    let active_flag_set: HashSet<&str> = active_flags.iter().map(String::as_str).collect();
    let delegated_ids = map.delegated_ids();
    let mut covered_reqs: HashSet<&str> = HashSet::new();
    for m in &map.mappings {
        if target_exists_in_ir(&m.target, working) {
            for req_id in &m.satisfies {
                if !delegated_ids.contains(req_id.as_str()) {
                    covered_reqs.insert(req_id.as_str());
                }
            }
        }
    }

    for (req_id, req) in &spec.requirements {
        let has_child_req = spec
            .requirements
            .keys()
            .any(|other| other.starts_with(&format!("{req_id}.")));
        let covered_by_flag = req
            .flag
            .as_deref()
            .is_some_and(|f| active_flag_set.contains(f));
        if covered_reqs.contains(req_id.as_str())
            || delegated_ids.contains(req_id.as_str())
            || covered_by_flag
            || has_child_req
        {
            continue;
        }
        let fid = format!("unmapped-req:{req_id}");
        findings.push(CertifiedFinding {
            accepted: accepted_ids.contains(fid.as_str()),
            id: fid,
            kind: FindingKind::UnmappedRequirement,
            node_id: req_id.clone(),
            line: None,
            savings: 1,
            confidence,
            reason: format!(
                "Requirement '{}' ({}) is declared in spec.yaml but has neither a local target in mappings nor an external layer entry in delegated.",
                req_id, req.summary
            ),
        });
    }
}

/// Compute modules reachable downward from locally active mapped targets in `map.yaml`.
fn reachable_from_mapped_modules(
    working: &ComplexityIr,
    spec: &ResolvedSpec,
    map: &ComplexityMap,
) -> HashSet<String> {
    let delegated_ids = map.delegated_ids();
    let node_map: HashMap<&str, &IrNode> =
        working.nodes.iter().map(|n| (n.id.as_str(), n)).collect();
    let mut visited: HashSet<String> = HashSet::new();
    let mut queue: VecDeque<String> = VecDeque::new();

    for m in &map.mappings {
        let is_active = m
            .satisfies
            .iter()
            .any(|r| is_locally_active(spec, &delegated_ids, r));
        if !is_active || m.target.contains('*') {
            continue;
        }
        let file_id = m.target.split_once("::").map_or(m.target.as_str(), |(f, _)| f);
        if node_map.contains_key(file_id) && visited.insert(file_id.to_string()) {
            queue.push_back(file_id.to_string());
        }
    }

    while let Some(u) = queue.pop_front() {
        let Some(node) = node_map.get(u.as_str()) else {
            continue;
        };
        for dep in &node.deps {
            if node_map.contains_key(dep.as_str()) && visited.insert(dep.clone()) {
                queue.push_back(dep.clone());
            }
        }
    }
    visited
}

/// Detect modules and exported symbols not reachable from any active mapped requirement
/// (`SpecExcess` / gold-plating). Only runs when both `spec.yaml` and `map.yaml` are populated.
pub(crate) fn detect_unmapped_targets_and_symbols(
    working: &ComplexityIr,
    spec: &ResolvedSpec,
    map: &ComplexityMap,
    accepted_ids: &HashSet<&str>,
    confidence: Confidence,
    findings: &mut Vec<CertifiedFinding>,
) {
    if !spec.is_defined || (map.mappings.is_empty() && map.delegated.is_empty()) {
        return;
    }

    // 1. Module-level SpecExcess: modules not reachable from any active mapped target.
    let justified_mods = reachable_from_mapped_modules(working, spec, map);
    let already_flagged_nodes: HashSet<String> = findings
        .iter()
        .filter(|f| {
            matches!(
                f.kind,
                FindingKind::DeadModule | FindingKind::OrphanedRequirement
            )
        })
        .map(|f| f.node_id.clone())
        .collect();

    for node in &working.nodes {
        if !node.protected_aspects.is_empty()
            || justified_mods.contains(&node.id)
            || already_flagged_nodes.contains(&node.id)
        {
            continue;
        }
        let fid = format!("unmapped-target:{}", node.id);
        findings.push(CertifiedFinding {
            accepted: accepted_ids.contains(fid.as_str()),
            id: fid,
            kind: FindingKind::UnmappedTarget,
            node_id: node.id.clone(),
            line: None,
            savings: node.impl_cost,
            confidence,
            reason: format!(
                "Module '{}' is not reachable from any active mapped requirement in map.yaml (spec-excess / unjustified complexity).",
                node.id
            ),
        });
    }

    // 2. Symbol-level SpecExcess: in files with explicit symbol mappings (and no whole-file
    // mapping), flag exported symbols not reachable from any active mapped symbol in that file.
    detect_unmapped_symbols_in_mapped_files(working, spec, map, accepted_ids, confidence, findings);
}

fn collect_symbol_mapping_sets<'a>(
    spec: &ResolvedSpec,
    map: &'a ComplexityMap,
) -> (HashSet<&'a str>, HashMap<&'a str, HashSet<&'a str>>) {
    let delegated_ids = map.delegated_ids();
    let mut whole_file_mapped: HashSet<&str> = HashSet::new();
    let mut file_mapped_syms: HashMap<&str, HashSet<&str>> = HashMap::new();

    for m in &map.mappings {
        let is_active = m
            .satisfies
            .iter()
            .any(|r| is_locally_active(spec, &delegated_ids, r));
        if !is_active || m.target.contains('*') {
            continue;
        }
        if let Some((f, sym)) = m.target.split_once("::") {
            file_mapped_syms.entry(f).or_default().insert(sym);
        } else {
            whole_file_mapped.insert(m.target.as_str());
        }
    }
    (whole_file_mapped, file_mapped_syms)
}

fn detect_unmapped_symbols_in_mapped_files(
    working: &ComplexityIr,
    spec: &ResolvedSpec,
    map: &ComplexityMap,
    accepted_ids: &HashSet<&str>,
    confidence: Confidence,
    findings: &mut Vec<CertifiedFinding>,
) {
    let (whole_file_mapped, file_mapped_syms) = collect_symbol_mapping_sets(spec, map);

    for node in &working.nodes {
        if !node.protected_aspects.is_empty() || whole_file_mapped.contains(node.id.as_str()) {
            continue;
        }
        let Some(seed_syms) = file_mapped_syms.get(node.id.as_str()) else {
            continue;
        };
        let reachable_syms = reachable_symbols_from_seeds(node, seed_syms);
        for s in &node.symbols {
            if s.exported && !reachable_syms.contains(s.name.as_str()) {
                let fid = format!("unmapped-symbol:{}", s.id);
                findings.push(CertifiedFinding {
                    accepted: accepted_ids.contains(fid.as_str()),
                    id: fid,
                    kind: FindingKind::UnmappedSymbol,
                    node_id: s.id.clone(),
                    line: None,
                    savings: s.cyclomatic,
                    confidence,
                    reason: format!(
                        "Exported symbol '{}' is not reachable from any active mapped symbol in '{}' (symbol-level spec-excess).",
                        s.id, node.id
                    ),
                });
            }
        }
    }
}

fn reachable_symbols_from_seeds<'a>(
    node: &'a IrNode,
    seeds: &HashSet<&str>,
) -> HashSet<&'a str> {
    let sym_map: HashMap<&'a str, &'a crate::ir::IrSymbol> = node
        .symbols
        .iter()
        .map(|s| (s.name.as_str(), s))
        .collect();
    let mut live: HashSet<&'a str> = HashSet::new();
    let mut q: VecDeque<&'a str> = VecDeque::new();
    for &seed in seeds {
        enqueue_if_live(seed, &sym_map, &mut live, &mut q);
    }
    while let Some(cur) = q.pop_front() {
        let Some(sym) = sym_map.get(cur) else {
            continue;
        };
        for r in &sym.local_refs {
            enqueue_if_live(r.as_str(), &sym_map, &mut live, &mut q);
        }
    }
    live
}
