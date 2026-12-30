use crate::config::{ComplexityMap, ResolvedSpec};
use crate::engine::trace::trace_target;
use crate::ir::{CertifiedFinding, ComplexityIr, Confidence, FindingKind, IrNode, NodeRole};
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet, VecDeque};

/// Detect "kitchen-sink" modules hosting multiple independent, non-collaborating
/// responsibility clusters (after factoring out shared local utility leaves and thin
/// top-level dispatchers). In Mode A, also reports disjoint requirement domains.
pub(crate) fn detect_mixed_responsibility_modules(
    working: &ComplexityIr,
    spec: &ResolvedSpec,
    map: &ComplexityMap,
    accepted_ids: &HashSet<&str>,
    findings: &mut Vec<CertifiedFinding>,
) {
    for node in &working.nodes {
        if node.role != NodeRole::Concrete
            || !node.protected_aspects.is_empty()
            || node.symbols.len() < 6
        {
            continue;
        }
        let all_clusters = find_module_symbol_clusters(node);
        let substantial: Vec<&SymbolCluster> = all_clusters
            .iter()
            .filter(|c| c.names.len() >= 4 && c.cognitive >= 25)
            .collect();
        let disjoint_reqs = count_disjoint_symbol_req_clusters(&all_clusters, working, spec, map, &node.id);
        let triggers_mode_a = spec.is_defined && !map.mappings.is_empty() && disjoint_reqs >= 2;
        let triggers_structural = substantial.len() >= 2;
        if !triggers_mode_a && !triggers_structural {
            continue;
        }
        let shown: Vec<&SymbolCluster> = if triggers_structural {
            substantial
        } else {
            all_clusters.iter().collect()
        };
        let cluster_desc = format_symbol_clusters(&shown, working, spec, map, &node.id);
        let savings = (shown.len() as u64 - 1) * 5;
        let fid = format!("mixed-module:{}", node.id);
        findings.push(CertifiedFinding {
            accepted: accepted_ids.contains(fid.as_str()),
            id: fid,
            kind: FindingKind::MixedResponsibilityModule,
            node_id: node.id.clone(),
            savings,
            confidence: Confidence::HeuristicSyntax,
            reason: format!(
                "Module '{}' hosts {} independent responsibility clusters ({}); splitting by responsibility reduces coupled surface and change blast radius.",
                node.id,
                shown.len(),
                cluster_desc
            ),
        });
    }
}

struct SymbolCluster {
    names: Vec<String>,
    cognitive: u64,
}

fn find_module_symbol_clusters(node: &IrNode) -> Vec<SymbolCluster> {
    let syms: HashMap<&str, &crate::ir::IrSymbol> =
        node.symbols.iter().map(|s| (s.name.as_str(), s)).collect();
    let mut in_deg: HashMap<&str, usize> = HashMap::new();
    let mut out_deg: HashMap<&str, usize> = HashMap::new();

    for s in &node.symbols {
        for r in &s.local_refs {
            if syms.contains_key(r.as_str()) && r != &s.name {
                *out_deg.entry(s.name.as_str()).or_insert(0) += 1;
                *in_deg.entry(r.as_str()).or_insert(0) += 1;
            }
        }
    }

    // Factor out shared local utility leaves (in_deg >= 3, out_deg <= 1) and top-level
    // entry dispatchers (in_deg == 0, out_deg >= 3, cognitive <= 5).
    let keep: BTreeSet<&str> = node
        .symbols
        .iter()
        .filter(|s| {
            let ind = in_deg.get(s.name.as_str()).copied().unwrap_or(0);
            let outd = out_deg.get(s.name.as_str()).copied().unwrap_or(0);
            let is_glue_leaf = ind >= 3 && outd <= 1;
            let is_top_dispatcher = ind == 0 && outd >= 3 && s.cognitive <= 5;
            !is_glue_leaf && !is_top_dispatcher
        })
        .map(|s| s.name.as_str())
        .collect();

    let mut adj: HashMap<&str, Vec<&str>> = HashMap::new();
    for &u in &keep {
        for r in &syms[u].local_refs {
            if keep.contains(r.as_str()) && r.as_str() != u {
                adj.entry(u).or_default().push(r.as_str());
                adj.entry(r.as_str()).or_default().push(u);
            }
        }
    }

    let mut seen: HashSet<&str> = HashSet::new();
    let mut clusters: Vec<SymbolCluster> = Vec::new();
    for &start in &keep {
        if !seen.insert(start) {
            continue;
        }
        let comp = bfs_undirected(start, &adj, &mut seen);
        let cognitive: u64 = comp.iter().map(|&n| syms[n].cognitive).sum();
        if comp.len() >= 2 && cognitive >= 10 {
            clusters.push(SymbolCluster {
                names: comp.into_iter().map(String::from).collect(),
                cognitive,
            });
        }
    }
    clusters.sort_by(|a, b| {
        b.names
            .len()
            .cmp(&a.names.len())
            .then_with(|| b.cognitive.cmp(&a.cognitive))
    });
    clusters
}

fn count_disjoint_symbol_req_clusters(
    clusters: &[SymbolCluster],
    working: &ComplexityIr,
    spec: &ResolvedSpec,
    map: &ComplexityMap,
    file_id: &str,
) -> usize {
    if !spec.is_defined || map.mappings.is_empty() {
        return 0;
    }
    let mut used: BTreeSet<String> = BTreeSet::new();
    let mut disjoint = 0usize;
    for c in clusters {
        let doms = cluster_requirement_domains(&c.names, working, spec, map, file_id);
        if !doms.is_empty() && doms.is_disjoint(&used) {
            disjoint += 1;
            used.extend(doms);
        }
    }
    disjoint
}

fn bfs_undirected<'a>(
    start: &'a str,
    adj: &HashMap<&'a str, Vec<&'a str>>,
    seen: &mut HashSet<&'a str>,
) -> Vec<&'a str> {
    let mut comp = Vec::new();
    let mut q = VecDeque::from([start]);
    while let Some(u) = q.pop_front() {
        comp.push(u);
        if let Some(neighbors) = adj.get(u) {
            for &v in neighbors {
                if seen.insert(v) {
                    q.push_back(v);
                }
            }
        }
    }
    comp.sort_unstable();
    comp
}

fn format_symbol_clusters(
    clusters: &[&SymbolCluster],
    working: &ComplexityIr,
    spec: &ResolvedSpec,
    map: &ComplexityMap,
    file_id: &str,
) -> String {
    clusters
        .iter()
        .take(4)
        .map(|c| {
            let preview: Vec<&str> = c.names.iter().take(3).map(String::as_str).collect();
            let req_tag = if spec.is_defined && !map.mappings.is_empty() {
                let domains = cluster_requirement_domains(&c.names, working, spec, map, file_id);
                if domains.is_empty() {
                    String::new()
                } else {
                    format!(" [reqs: {}]", domains.into_iter().take(2).collect::<Vec<_>>().join(", "))
                }
            } else {
                String::new()
            };
            format!(
                "[{} syms, cog={}: {}]{req_tag}",
                c.names.len(),
                c.cognitive,
                preview.join(", ")
            )
        })
        .collect::<Vec<_>>()
        .join("; ")
}

fn cluster_requirement_domains(
    sym_names: &[String],
    working: &ComplexityIr,
    spec: &ResolvedSpec,
    map: &ComplexityMap,
    file_id: &str,
) -> BTreeSet<String> {
    let mut domains = BTreeSet::new();
    for s in sym_names.iter().take(4) {
        let tr = trace_target(working, spec, map, &format!("{file_id}::{s}"));
        for r in tr.requirements {
            let dom = r
                .requirement_id
                .split('.')
                .next()
                .unwrap_or(&r.requirement_id);
            domains.insert(dom.to_string());
        }
    }
    domains
}

/// Detect "kitchen-sink" flat directories hosting multiple independent feature/responsibility
/// clusters (e.g. an `adapters/` folder mixing billing, automation, checklists, and trackers).
/// - Mode A (spec defined): flags when >= 2 non-trivial clusters serve disjoint requirement domains.
/// - Mode B (spec-free): flags when >= 3 non-trivial multi-file clusters exist after factoring
///   out shared local utility leaves.
pub(crate) fn detect_mixed_responsibility_directories(
    working: &ComplexityIr,
    spec: &ResolvedSpec,
    map: &ComplexityMap,
    accepted_ids: &HashSet<&str>,
    findings: &mut Vec<CertifiedFinding>,
) {
    let mut by_dir: BTreeMap<String, Vec<&IrNode>> = BTreeMap::new();
    for node in &working.nodes {
        let dir = parent_dir(&node.id);
        by_dir.entry(dir).or_default().push(node);
    }

    for (dir, nodes) in by_dir {
        if nodes.len() < 4 {
            continue;
        }
        let clusters = find_directory_clusters(&nodes);
        if clusters.len() < 2 {
            continue;
        }

        let disjoint_domains =
            count_disjoint_requirement_clusters(&clusters, working, spec, map);
        let triggers_mode_a = spec.is_defined && !map.mappings.is_empty() && disjoint_domains >= 2;
        let triggers_mode_b = nodes.len() >= 10 && clusters.len() >= 3;

        if !triggers_mode_a && !triggers_mode_b {
            continue;
        }

        let desc: Vec<String> = clusters
            .iter()
            .take(5)
            .map(|c| {
                let names: Vec<&str> = c
                    .files
                    .iter()
                    .take(3)
                    .map(|f| f.rsplit('/').next().unwrap_or(f.as_str()))
                    .collect();
                format!("[{} files, cog={}: {}]", c.files.len(), c.cognitive, names.join(", "))
            })
            .collect();
        let savings = (clusters.len() as u64 - 1) * 5;
        let fid = format!("mixed-dir:{dir}");
        findings.push(CertifiedFinding {
            accepted: accepted_ids.contains(fid.as_str()),
            id: fid,
            kind: FindingKind::MixedResponsibilityDirectory,
            node_id: dir.clone(),
            savings,
            confidence: Confidence::HeuristicSyntax,
            reason: format!(
                "Directory '{dir}/' ({} files) mixes {} independent feature/responsibility clusters ({}); consider organizing into feature sub-directories.",
                nodes.len(),
                clusters.len(),
                desc.join("; ")
            ),
        });
    }
}

fn parent_dir(path: &str) -> String {
    match path.rsplit_once('/') {
        Some((d, _)) if !d.is_empty() => d.to_string(),
        _ => ".".to_string(),
    }
}

struct DirCluster {
    files: Vec<String>,
    cognitive: u64,
}

fn find_directory_clusters(nodes: &[&IrNode]) -> Vec<DirCluster> {
    let nmap: HashMap<&str, &IrNode> = nodes.iter().map(|n| (n.id.as_str(), *n)).collect();
    let mut in_deg: HashMap<&str, usize> = HashMap::new();
    let mut out_deg: HashMap<&str, usize> = HashMap::new();

    for &n in nodes {
        for dep in &n.deps {
            if nmap.contains_key(dep.as_str()) && dep != &n.id {
                *out_deg.entry(n.id.as_str()).or_insert(0) += 1;
                *in_deg.entry(dep.as_str()).or_insert(0) += 1;
            }
        }
    }

    // Factor out shared local leaf utilities inside the directory (e.g. `http-fetch.ts`, `database.ts`).
    let keep: BTreeSet<&str> = nodes
        .iter()
        .filter(|n| {
            let ind = in_deg.get(n.id.as_str()).copied().unwrap_or(0);
            let outd = out_deg.get(n.id.as_str()).copied().unwrap_or(0);
            !(ind >= 4 && outd <= 1)
        })
        .map(|n| n.id.as_str())
        .collect();

    let mut adj: HashMap<&str, Vec<&str>> = HashMap::new();
    for &u in &keep {
        for dep in &nmap[u].deps {
            if keep.contains(dep.as_str()) && dep.as_str() != u {
                adj.entry(u).or_default().push(dep.as_str());
                adj.entry(dep.as_str()).or_default().push(u);
            }
        }
    }

    let mut seen: HashSet<&str> = HashSet::new();
    let mut clusters: Vec<DirCluster> = Vec::new();
    for &start in &keep {
        if !seen.insert(start) {
            continue;
        }
        let comp = bfs_undirected(start, &adj, &mut seen);
        let cognitive: u64 = comp
            .iter()
            .map(|&f| nmap[f].symbols.iter().map(|s| s.cognitive).sum::<u64>())
            .sum();
        if comp.len() >= 2 && cognitive >= 15 {
            clusters.push(DirCluster {
                files: comp.into_iter().map(String::from).collect(),
                cognitive,
            });
        }
    }
    clusters.sort_by(|a, b| {
        b.files
            .len()
            .cmp(&a.files.len())
            .then_with(|| b.cognitive.cmp(&a.cognitive))
    });
    clusters
}

fn count_disjoint_requirement_clusters(
    clusters: &[DirCluster],
    working: &ComplexityIr,
    spec: &ResolvedSpec,
    map: &ComplexityMap,
) -> usize {
    if !spec.is_defined || map.mappings.is_empty() {
        return 0;
    }
    let cluster_domains: Vec<BTreeSet<String>> = clusters
        .iter()
        .map(|c| {
            let mut doms = BTreeSet::new();
            for f in &c.files {
                let tr = trace_target(working, spec, map, f);
                for r in tr.requirements {
                    let dom = r
                        .requirement_id
                        .split('.')
                        .next()
                        .unwrap_or(&r.requirement_id);
                    doms.insert(dom.to_string());
                }
            }
            doms
        })
        .filter(|d| !d.is_empty())
        .collect();

    // Count pairwise-disjoint requirement domain sets (greedily selecting independent domains).
    let mut used: BTreeSet<String> = BTreeSet::new();
    let mut disjoint = 0usize;
    for doms in cluster_domains {
        if doms.is_disjoint(&used) {
            disjoint += 1;
            used.extend(doms);
        }
    }
    disjoint
}
