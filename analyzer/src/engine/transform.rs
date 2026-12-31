use crate::ir::{ComplexityIr, IrNode, NodeRole};
use std::collections::{BTreeSet, HashMap, HashSet};

/// Check `ArchGraph.IsInlineablePort`: active pure `Port`, non-root, non-self-looping,
/// carrying no non-functional protection aspects, and delegating to at least one active
/// downstream dependency (`M >= 1` — leaf type/constant modules are not forwarding wrappers).
pub fn is_inlineable_port(ir: &ComplexityIr, port_id: &str) -> bool {
    let Some(node) = ir.nodes.iter().find(|n| n.id == port_id) else {
        return false;
    };
    let active: HashSet<&str> = ir.nodes.iter().map(|n| n.id.as_str()).collect();
    let has_active_target = node
        .deps
        .iter()
        .any(|d| d != port_id && active.contains(d.as_str()));
    node.role == NodeRole::Port
        && has_active_target
        && node.protected_aspects.is_empty()
        && !ir.roots.iter().any(|r| r == port_id)
        && !node.deps.iter().any(|d| d == port_id)
}

/// Exact port-inlining transformation (`ArchGraph.inlinePort`).
/// For pure re-export barrels (`is_reexport_barrel`), each consumer is rewired only to the
/// subset of target files whose declared/exported identifiers it actually references
/// (falling back to all barrel targets when no specific identifier match is found).
pub fn inline_port(ir: &ComplexityIr, port_id: &str) -> ComplexityIr {
    let active: HashSet<&str> = ir.nodes.iter().map(|n| n.id.as_str()).collect();
    let port_node = ir.nodes.iter().find(|n| n.id == port_id);
    let is_barrel = port_node.is_some_and(|p| p.is_reexport_barrel);
    let port_targets: Vec<String> = port_node
        .map(|p| {
            p.deps
                .iter()
                .filter(|d| active.contains(d.as_str()))
                .cloned()
                .collect()
        })
        .unwrap_or_default();
    let target_decls: HashMap<&str, HashSet<&str>> = if is_barrel {
        build_target_decl_sets(ir, &port_targets)
    } else {
        HashMap::new()
    };

    let mut new_nodes: Vec<IrNode> = Vec::with_capacity(ir.nodes.len());
    for n in &ir.nodes {
        if n.id == port_id {
            continue;
        }
        let mut updated = n.clone();
        if updated.deps.iter().any(|d| d == port_id) {
            let mut dep_set: BTreeSet<String> = updated
                .deps
                .into_iter()
                .filter(|d| d != port_id)
                .collect();
            let chosen = if is_barrel {
                select_barrel_targets_for_caller(n, &port_targets, &target_decls)
            } else {
                port_targets.clone()
            };
            for t in chosen {
                if t != updated.id {
                    dep_set.insert(t);
                }
            }
            updated.deps = dep_set.into_iter().collect();
        }
        new_nodes.push(updated);
    }

    let mut next = ir.clone();
    next.nodes = new_nodes;
    next
}

/// Check `ArchGraph.HasReexportTargets` (`formal/CodeComplexity/Models/Architecture.lean`):
/// active non-root, non-barrel concrete module carrying pass-through re-export targets
/// with no non-functional protection aspects.
pub fn is_bypassable_reexporter(ir: &ComplexityIr, node_id: &str) -> bool {
    let Some(node) = ir.nodes.iter().find(|n| n.id == node_id) else {
        return false;
    };
    let active: HashSet<&str> = ir.nodes.iter().map(|n| n.id.as_str()).collect();
    let has_active_target = node
        .reexport_targets
        .iter()
        .any(|d| d != node_id && active.contains(d.as_str()));
    node.role == NodeRole::Concrete
        && !node.is_reexport_barrel
        && has_active_target
        && node.protected_aspects.is_empty()
        && !ir.roots.iter().any(|r| r == node_id)
}

/// Exact hybrid re-export bypass transformation (`ArchGraph.bypassReexports` in
/// `formal/CodeComplexity/Models/Architecture.lean`).
/// Keeps `node_id` and its local concrete logic intact while stripping its pass-through
/// re-export surface/statements and rewiring consumers directly to the defining modules.
pub fn bypass_reexports(ir: &ComplexityIr, node_id: &str) -> ComplexityIr {
    let active: HashSet<&str> = ir.nodes.iter().map(|n| n.id.as_str()).collect();
    let Some(host) = ir.nodes.iter().find(|n| n.id == node_id) else {
        return ir.clone();
    };
    let targets: Vec<String> = host
        .reexport_targets
        .iter()
        .filter(|d| d.as_str() != node_id && active.contains(d.as_str()))
        .cloned()
        .collect();
    let target_set: HashSet<&str> = targets.iter().map(String::as_str).collect();
    let direct_imports: HashSet<&str> = host.direct_import_deps.iter().map(String::as_str).collect();
    let target_decls = build_target_decl_sets(ir, &targets);
    let host_local_decls = build_local_decl_set(host);

    let new_nodes = ir
        .nodes
        .iter()
        .map(|n| {
            if n.id == node_id {
                strip_host_reexports(n, &target_set, &direct_imports)
            } else if n.deps.iter().any(|d| d == node_id) {
                rewire_caller_bypass(n, node_id, &targets, &target_decls, &host_local_decls)
            } else {
                n.clone()
            }
        })
        .collect();

    let mut next = ir.clone();
    next.nodes = new_nodes;
    next
}

/// Remove a single dead node from the IR (used sequentially in `ReductionChain`).
pub(crate) fn remove_node(ir: &ComplexityIr, node_id: &str) -> ComplexityIr {
    let mut next = ir.clone();
    next.nodes.retain(|n| n.id != node_id);
    for n in &mut next.nodes {
        n.deps.retain(|d| d != node_id);
    }
    next
}

fn build_target_decl_sets<'a>(
    ir: &'a ComplexityIr,
    targets: &[String],
) -> HashMap<&'a str, HashSet<&'a str>> {
    let target_set: HashSet<&str> = targets.iter().map(String::as_str).collect();
    let mut map: HashMap<&'a str, HashSet<&'a str>> = HashMap::new();
    for n in &ir.nodes {
        if !target_set.contains(n.id.as_str()) {
            continue;
        }
        let mut decls: HashSet<&str> = n.declared_idents.iter().map(String::as_str).collect();
        for s in &n.symbols {
            if s.exported {
                decls.insert(s.name.as_str());
                if let Some((_, tail)) = s.name.rsplit_once('.') {
                    decls.insert(tail);
                }
            }
        }
        map.insert(n.id.as_str(), decls);
    }
    map
}

fn select_barrel_targets_for_caller(
    caller: &IrNode,
    port_targets: &[String],
    target_decls: &HashMap<&str, HashSet<&str>>,
) -> Vec<String> {
    let refs = collect_caller_external_refs(caller);
    let matched: Vec<String> = port_targets
        .iter()
        .filter(|t| {
            target_decls
                .get(t.as_str())
                .is_some_and(|decls| decls.iter().any(|d| refs.contains(d)))
        })
        .cloned()
        .collect();
    if matched.is_empty() {
        port_targets.to_vec()
    } else {
        matched
    }
}

fn build_local_decl_set(node: &IrNode) -> HashSet<&str> {
    let mut decls: HashSet<&str> = node.local_declared_idents.iter().map(String::as_str).collect();
    for s in &node.symbols {
        if s.exported {
            decls.insert(s.name.as_str());
            if let Some((_, tail)) = s.name.rsplit_once('.') {
                decls.insert(tail);
            }
        }
    }
    decls
}

fn strip_host_reexports(
    host: &IrNode,
    target_set: &HashSet<&str>,
    direct_imports: &HashSet<&str>,
) -> IrNode {
    let mut updated = host.clone();
    updated
        .deps
        .retain(|d| !target_set.contains(d.as_str()) || direct_imports.contains(d.as_str()));
    updated.surface = updated.surface.saturating_sub(updated.reexport_surface).max(1);
    updated.impl_cost = updated
        .impl_cost
        .saturating_sub(updated.reexport_impl_cost)
        .max(1);
    updated.reexport_targets.clear();
    updated.reexport_surface = 0;
    updated.reexport_impl_cost = 0;
    updated
}

fn rewire_caller_bypass(
    caller: &IrNode,
    host_id: &str,
    targets: &[String],
    target_decls: &HashMap<&str, HashSet<&str>>,
    host_local_decls: &HashSet<&str>,
) -> IrNode {
    let refs = collect_caller_external_refs(caller);
    let matched_targets: Vec<&String> = targets
        .iter()
        .filter(|t| {
            target_decls
                .get(t.as_str())
                .is_some_and(|decls| decls.iter().any(|d| refs.contains(d)))
        })
        .collect();
    let uses_host_local = host_local_decls.iter().any(|d| refs.contains(d));

    let mut dep_set: BTreeSet<String> = caller.deps.iter().cloned().collect();
    for t in &matched_targets {
        if t.as_str() != caller.id {
            dep_set.insert((*t).clone());
        }
    }
    if !matched_targets.is_empty() && !uses_host_local {
        dep_set.remove(host_id);
    }

    let mut updated = caller.clone();
    updated.deps = dep_set.into_iter().collect();
    updated
}

fn collect_caller_external_refs(caller: &IrNode) -> HashSet<&str> {
    let mut refs: HashSet<&str> = caller
        .top_level_external_refs
        .iter()
        .map(String::as_str)
        .collect();
    for s in &caller.symbols {
        refs.extend(s.external_refs.iter().map(String::as_str));
    }
    refs
}
