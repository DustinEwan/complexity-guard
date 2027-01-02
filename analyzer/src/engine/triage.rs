use crate::ir::schema::policy::ComplexityPolicy;
use guard_scan::is_test_code_file;
use crate::ir::{
    AnalysisReport, AnomalyKind, CertifiedFinding, DirTopology, DomainMatrixRow, DominoStage,
    FindingKind, HotspotBucket, KindCount, KindTriageBucket, ReadabilityTriage, SeverityBucket,
    TriageAnomaly, TriageReport, TriageScope,
};
use std::collections::{BTreeMap, HashMap, HashSet};

#[derive(Debug, Clone, Copy)]
pub struct TriageOptions {
    pub include_all: bool,
    pub top: usize,
}

impl Default for TriageOptions {
    fn default() -> Self {
        Self {
            include_all: false,
            top: 10,
        }
    }
}

/// Build a deterministic triage summary over an `AnalysisReport` (histograms, clustered config
/// anomalies, readability severity buckets, stacked package/file hotspots, and domino order).
pub fn build_triage_report(
    report: &AnalysisReport,
    policy: &ComplexityPolicy,
    opts: TriageOptions,
) -> TriageReport {
    let permanent_ids: HashSet<&str> = policy
        .accepted
        .iter()
        .map(|w| w.id.as_str())
        .collect();
    let mut actionable_count = 0usize;
    let mut deferred_count = 0usize;
    let mut waived_count = 0usize;
    for f in &report.findings {
        if permanent_ids.contains(f.id.as_str()) {
            waived_count += 1;
        } else if !f.accepted {
            actionable_count += 1;
        } else {
            deferred_count += 1;
        }
    }

    let (scope, triaged) = select_triaged(
        &report.findings,
        &permanent_ids,
        actionable_count,
        deferred_count,
        opts.include_all,
    );

    let topo_by_dir: HashMap<&str, &DirTopology> = report
        .dir_topology
        .iter()
        .map(|t| (t.dir.as_str(), t))
        .collect();
    let by_kind = build_kind_buckets(&triaged);
    let domain_matrix = build_domain_matrix(&triaged, &topo_by_dir);
    let certified_count = triaged
        .iter()
        .filter(|f| !f.kind.is_policy_check())
        .count();
    let readability_count = triaged.len() - certified_count;
    let test_count = triaged.iter().filter(|f| is_test_finding(f)).count();
    let prod_count = triaged.len() - test_count;

    let anomalies = detect_anomalies(&triaged);
    let readability = build_readability_triage(&triaged);
    let (bottom_up_directories, top_directories) =
        build_directory_views(&triaged, &topo_by_dir, opts.top);
    let top_files = build_file_hotspots(&triaged, opts.top);
    let domino_order = build_domino_order(&triaged, &anomalies, &readability);

    TriageReport {
        root: report.root.clone(),
        scope,
        total_findings: report.findings.len(),
        triaged_findings: triaged.len(),
        actionable_count,
        deferred_count,
        waived_count,
        certified_count,
        readability_count,
        prod_count,
        test_count,
        max_cognitive_cap: policy.max_cognitive,
        max_cyclomatic_cap: policy.max_cyclomatic,
        by_kind,
        domain_matrix,
        anomalies,
        readability,
        bottom_up_directories,
        top_directories,
        top_files,
        domino_order,
        deferred_bundles: report.deferred_bundles.clone(),
    }
}

fn select_triaged<'a>(
    findings: &'a [CertifiedFinding],
    permanent_ids: &HashSet<&str>,
    actionable_count: usize,
    deferred_count: usize,
    include_all: bool,
) -> (TriageScope, Vec<&'a CertifiedFinding>) {
    if include_all {
        let items = findings
            .iter()
            .filter(|f| !permanent_ids.contains(f.id.as_str()))
            .collect();
        return (TriageScope::AllActive, items);
    }
    if actionable_count > 0 {
        let items = findings
            .iter()
            .filter(|f| !f.accepted && !permanent_ids.contains(f.id.as_str()))
            .collect();
        return (TriageScope::Actionable, items);
    }
    if deferred_count > 0 {
        let items = findings
            .iter()
            .filter(|f| f.accepted && !permanent_ids.contains(f.id.as_str()))
            .collect();
        return (TriageScope::DeferredBacklog, items);
    }
    (TriageScope::Actionable, Vec::new())
}

fn finding_file_path(f: &CertifiedFinding) -> Option<&str> {
    if matches!(
        f.kind,
        FindingKind::OrphanedRequirement
            | FindingKind::UnmappedRequirement
            | FindingKind::MixedResponsibilityRequirement
            | FindingKind::MixedResponsibilityDirectory
    ) {
        return None;
    }
    let path = f
        .node_id
        .split_once("::")
        .map_or(f.node_id.as_str(), |(file, _)| file);
    if path.is_empty() { None } else { Some(path) }
}

fn finding_dir_path(f: &CertifiedFinding) -> Option<String> {
    if f.kind == FindingKind::MixedResponsibilityDirectory {
        return Some(f.node_id.trim_end_matches('/').to_string());
    }
    let file = finding_file_path(f)?;
    let dir = file.rsplit_once('/').map_or(".", |(d, _)| d);
    Some(dir.to_string())
}

fn is_test_finding(f: &CertifiedFinding) -> bool {
    if matches!(f.kind, FindingKind::OrphanedTest | FindingKind::DeadTestModule) {
        return true;
    }
    if f.reason.starts_with("Test ") {
        return true;
    }
    finding_file_path(f).is_some_and(|p| is_test_code_file(p, &[]))
}

fn kind_key(kind: FindingKind) -> &'static str {
    match kind {
        FindingKind::DeadModule => "dead_module",
        FindingKind::DeadSymbol => "dead_symbol",
        FindingKind::DeadTestModule => "dead_test_module",
        FindingKind::OrphanedTest => "orphaned_test",
        FindingKind::ShallowPort => "shallow_port",
        FindingKind::PassThroughReexport => "pass_through_reexport",
        FindingKind::RetiredFeatureFlag => "retired_feature_flag",
        FindingKind::CyclicCoupling => "cyclic_coupling",
        FindingKind::HighCognitive => "high_cognitive",
        FindingKind::HighCyclomatic => "high_cyclomatic",
        FindingKind::OrphanedRequirement => "orphaned_requirement",
        FindingKind::UnmappedRequirement => "unmapped_requirement",
        FindingKind::UnmappedTarget => "unmapped_target",
        FindingKind::UnmappedSymbol => "unmapped_symbol",
        FindingKind::MixedResponsibilityModule => "mixed_responsibility_module",
        FindingKind::MixedResponsibilityDirectory => "mixed_responsibility_directory",
        FindingKind::MixedResponsibilityRequirement => "mixed_responsibility_requirement",
        FindingKind::OverFragmentedModule => "over_fragmented_module",
        FindingKind::MisplacedModule => "misplaced_module",
    }
}

fn build_kind_buckets(triaged: &[&CertifiedFinding]) -> Vec<KindTriageBucket> {
    let mut map: BTreeMap<&'static str, KindTriageBucket> = BTreeMap::new();
    for f in triaged {
        let entry = map.entry(kind_key(f.kind)).or_insert(KindTriageBucket {
            kind: f.kind,
            is_policy_check: f.kind.is_policy_check(),
            total: 0,
            prod: 0,
            test: 0,
            savings: 0,
        });
        entry.total += 1;
        if is_test_finding(f) {
            entry.test += 1;
        } else {
            entry.prod += 1;
        }
        if !f.kind.is_policy_check() {
            entry.savings = entry.savings.saturating_add(f.savings);
        }
    }
    let mut out: Vec<KindTriageBucket> = map.into_values().collect();
    out.sort_by(|a, b| {
        b.total
            .cmp(&a.total)
            .then_with(|| b.savings.cmp(&a.savings))
            .then_with(|| kind_key(a.kind).cmp(kind_key(b.kind)))
    });
    out
}

fn finding_top_domain(f: &CertifiedFinding) -> String {
    if let Some(dir) = finding_dir_path(f) {
        if dir == "." || dir.is_empty() {
            "(root)".to_string()
        } else {
            dir.split('/').next().unwrap_or("(root)").to_string()
        }
    } else {
        "(spec)".to_string()
    }
}

fn apply_domain_topology(
    row: &mut DomainMatrixRow,
    dirs: &HashSet<String>,
    topo_by_dir: &HashMap<&str, &DirTopology>,
) {
    let topos: Vec<&DirTopology> = dirs
        .iter()
        .filter_map(|d| topo_by_dir.get(d.as_str()).copied())
        .collect();
    if topos.is_empty() {
        return;
    }
    row.has_topology = true;
    row.inbound_dirs = topos.iter().map(|t| t.inbound_dirs).sum();
    let prod_topos: Vec<&DirTopology> = topos.iter().copied().filter(|t| !t.is_test_only).collect();
    let layer_source = if prod_topos.is_empty() {
        row.is_test_only = true;
        &topos
    } else {
        &prod_topos
    };
    row.min_layer = layer_source.iter().map(|t| t.layer).min().unwrap_or(0);
    row.max_layer = layer_source.iter().map(|t| t.layer).max().unwrap_or(0);
}

fn domain_sort_rank(row: &DomainMatrixRow) -> (u8, usize, usize, usize, &str) {
    let stratum = if !row.has_topology {
        2
    } else if row.is_test_only {
        1
    } else {
        0
    };
    (stratum, row.min_layer, row.max_layer, row.total, row.domain.as_str())
}

fn build_domain_matrix(
    triaged: &[&CertifiedFinding],
    topo_by_dir: &HashMap<&str, &DirTopology>,
) -> Vec<DomainMatrixRow> {
    let mut rows: BTreeMap<String, DomainMatrixRow> = BTreeMap::new();
    let mut domain_dirs: HashMap<String, HashSet<String>> = HashMap::new();
    for f in triaged {
        let domain = finding_top_domain(f);
        if let Some(dir) = finding_dir_path(f) {
            domain_dirs.entry(domain.clone()).or_default().insert(dir);
        }
        let entry = rows.entry(domain.clone()).or_insert(DomainMatrixRow {
            domain,
            has_topology: false,
            min_layer: 0,
            max_layer: 0,
            is_test_only: false,
            inbound_dirs: 0,
            dead_p0: 0,
            structure_p1: 0,
            readability_p2: 0,
            total: 0,
        });
        entry.total += 1;
        if f.kind.is_policy_check() {
            entry.readability_p2 += 1;
        } else if matches!(
            f.kind,
            FindingKind::DeadModule
                | FindingKind::DeadSymbol
                | FindingKind::RetiredFeatureFlag
                | FindingKind::DeadTestModule
                | FindingKind::OrphanedTest
        ) {
            entry.dead_p0 += 1;
        } else {
            entry.structure_p1 += 1;
        }
    }
    let mut out: Vec<DomainMatrixRow> = rows
        .into_values()
        .map(|mut row| {
            if let Some(dirs) = domain_dirs.get(&row.domain) {
                apply_domain_topology(&mut row, dirs, topo_by_dir);
            }
            row
        })
        .collect();
    if out.iter().any(|r| r.has_topology) {
        out.sort_by(|a, b| domain_sort_rank(a).cmp(&domain_sort_rank(b)));
    } else {
        out.sort_by(|a, b| b.total.cmp(&a.total).then_with(|| a.domain.cmp(&b.domain)));
    }
    out
}

fn subtree_bucket_key(path: &str) -> String {
    let dir = path.rsplit_once('/').map_or(".", |(d, _)| d);
    let mut parts = dir.split('/');
    let first = parts.next().unwrap_or(".");
    match parts.next() {
        Some(second) => format!("{first}/{second}"),
        None => first.to_string(),
    }
}

fn longest_common_dir(paths: &[&str]) -> String {
    let dirs: Vec<Vec<&str>> = paths
        .iter()
        .map(|p| {
            p.rsplit_once('/')
                .map_or(Vec::new(), |(d, _)| d.split('/').collect())
        })
        .collect();
    let Some(first) = dirs.first() else {
        return ".".to_string();
    };
    let mut prefix_len = first.len();
    for d in &dirs[1..] {
        let mut common = 0usize;
        while common < prefix_len && common < d.len() && first[common] == d[common] {
            common += 1;
        }
        prefix_len = common;
    }
    if prefix_len == 0 {
        ".".to_string()
    } else {
        first[..prefix_len].join("/")
    }
}

fn detect_anomalies(triaged: &[&CertifiedFinding]) -> Vec<TriageAnomaly> {
    let mut anomalies = Vec::new();
    let dead_prefixes = detect_dead_subtree_anomalies(triaged, &mut anomalies);
    detect_orphaned_test_anomalies(triaged, &dead_prefixes, &mut anomalies);
    detect_readability_outliers(triaged, &mut anomalies);
    anomalies
}

fn detect_dead_subtree_anomalies(
    triaged: &[&CertifiedFinding],
    out: &mut Vec<TriageAnomaly>,
) -> HashSet<String> {
    let mut dead_by_bucket: BTreeMap<String, Vec<&str>> = BTreeMap::new();
    let mut test_by_bucket: HashMap<String, usize> = HashMap::new();
    let mut total_dead = 0usize;
    for f in triaged {
        if f.kind == FindingKind::DeadModule {
            if let Some(p) = finding_file_path(f) {
                total_dead += 1;
                dead_by_bucket
                    .entry(subtree_bucket_key(p))
                    .or_default()
                    .push(p);
            }
        } else if matches!(f.kind, FindingKind::OrphanedTest | FindingKind::DeadTestModule) {
            if let Some(p) = finding_file_path(f) {
                *test_by_bucket.entry(subtree_bucket_key(p)).or_default() += 1;
            }
        }
    }

    let mut clustered: Vec<(String, String, usize, usize)> = Vec::new();
    let mut flagged_buckets = HashSet::new();
    for (bucket, paths) in dead_by_bucket {
        let count = paths.len();
        let significant = count >= 4 || (count >= 3 && count * 4 >= total_dead);
        if significant {
            let target = longest_common_dir(&paths);
            let cascade = test_by_bucket.get(&bucket).copied().unwrap_or(0);
            flagged_buckets.insert(bucket.clone());
            clustered.push((bucket, target, count, cascade));
        }
    }
    clustered.sort_by(|a, b| b.2.cmp(&a.2).then_with(|| a.1.cmp(&b.1)));

    for (_, target, count, cascade) in clustered.into_iter().take(6) {
        let cascade_note = if cascade > 0 {
            format!(" (+ {cascade} test findings under the same prefix)")
        } else {
            String::new()
        };
        out.push(TriageAnomaly {
            kind: AnomalyKind::DeadSubtreeCluster,
            target: format!("{target}/"),
            count,
            cascading_test_count: cascade,
            hint: format!(
                "{count} dead_module findings clustered here{cascade_note}: check if this is an exported SDK/CLI/plugin missing from extra_entry_points, a test-helper dir for test_paths, generated code for .complexityignore, or a dead subtree to delete."
            ),
        });
    }
    flagged_buckets
}

fn detect_orphaned_test_anomalies(
    triaged: &[&CertifiedFinding],
    dead_buckets: &HashSet<String>,
    out: &mut Vec<TriageAnomaly>,
) {
    let mut by_bucket: BTreeMap<String, Vec<&str>> = BTreeMap::new();
    for f in triaged {
        if matches!(f.kind, FindingKind::OrphanedTest | FindingKind::DeadTestModule) {
            if let Some(p) = finding_file_path(f) {
                let bucket = subtree_bucket_key(p);
                if !dead_buckets.contains(&bucket) {
                    by_bucket.entry(bucket).or_default().push(p);
                }
            }
        }
    }
    let mut clustered: Vec<(String, usize)> = by_bucket
        .into_values()
        .filter(|paths| paths.len() >= 4)
        .map(|paths| (longest_common_dir(&paths), paths.len()))
        .collect();
    clustered.sort_by(|a, b| b.1.cmp(&a.1).then_with(|| a.0.cmp(&b.0)));

    for (target, count) in clustered.into_iter().take(4) {
        out.push(TriageAnomaly {
            kind: AnomalyKind::OrphanedTestCluster,
            target: format!("{target}/"),
            count,
            cascading_test_count: 0,
            hint: format!(
                "{count} orphaned/dead test findings clustered here: check if their production target is missing from extra_entry_points or if this test suite is obsolete."
            ),
        });
    }
}

fn detect_readability_outliers(triaged: &[&CertifiedFinding], out: &mut Vec<TriageAnomaly>) {
    let mut per_file: BTreeMap<&str, (usize, u64)> = BTreeMap::new();
    for f in triaged {
        if f.kind.is_policy_check() {
            if let Some(file) = finding_file_path(f) {
                let e = per_file.entry(file).or_insert((0, 0));
                e.0 += 1;
                e.1 = e.1.max(f.savings);
            }
        }
    }
    let mut outliers: Vec<(&str, usize, u64)> = per_file
        .into_iter()
        .filter(|(_, (count, _))| *count >= 8)
        .map(|(file, (count, max_excess))| (file, count, max_excess))
        .collect();
    outliers.sort_by(|a, b| b.1.cmp(&a.1).then_with(|| b.2.cmp(&a.2)));

    for (file, count, max_excess) in outliers.into_iter().take(5) {
        out.push(TriageAnomaly {
            kind: AnomalyKind::ReadabilityFileOutlier,
            target: file.to_string(),
            count,
            cascading_test_count: 0,
            hint: format!(
                "{count} readability findings in one file (worst excess +{max_excess} over cap): check if generated/vendored or an in-tree third-party port (NOTICE / THIRD_PARTY_NOTICES* / SPDX-FileCopyrightText) for .complexityignore, otherwise treat as a top single-file refactor hotspot."
            ),
        });
    }
}

fn build_readability_triage(triaged: &[&CertifiedFinding]) -> ReadabilityTriage {
    let mut rt = ReadabilityTriage::default();
    let labels = [
        "borderline (+1..+10)",
        "moderate (+11..+30)",
        "heavy (+31..+80)",
        "extreme (+81+)",
    ];
    let mut counts = [(0usize, 0usize); 4]; // (prod, test)

    for f in triaged {
        if !f.kind.is_policy_check() {
            continue;
        }
        rt.total += 1;
        let is_test = is_test_finding(f);
        if is_test {
            rt.test += 1;
        } else {
            rt.prod += 1;
        }
        match f.kind {
            FindingKind::HighCognitive => rt.cognitive_total += 1,
            FindingKind::HighCyclomatic => rt.cyclomatic_total += 1,
            _ => {}
        }
        let idx = match f.savings {
            0..=10 => 0,
            11..=30 => 1,
            31..=80 => 2,
            _ => 3,
        };
        if is_test {
            counts[idx].1 += 1;
        } else {
            counts[idx].0 += 1;
        }
    }

    if rt.total > 0 {
        for (i, label) in labels.iter().enumerate() {
            let (prod, test) = counts[i];
            rt.severity_buckets.push(SeverityBucket {
                label: (*label).to_string(),
                total: prod + test,
                prod,
                test,
            });
        }
    }
    rt
}

fn build_directory_views(
    triaged: &[&CertifiedFinding],
    topo_by_dir: &HashMap<&str, &DirTopology>,
    top: usize,
) -> (Vec<HotspotBucket>, Vec<HotspotBucket>) {
    let mut groups: BTreeMap<String, Vec<&CertifiedFinding>> = BTreeMap::new();
    for f in triaged {
        if let Some(dir) = finding_dir_path(f) {
            groups.entry(dir).or_default().push(f);
        }
    }
    let mut buckets = collect_hotspot_buckets(groups, Some(topo_by_dir));

    let mut bottom_up = buckets.clone();
    bottom_up.sort_by(|a, b| {
        a.is_test_only
            .cmp(&b.is_test_only)
            .then_with(|| {
                a.layer
                    .unwrap_or(usize::MAX)
                    .cmp(&b.layer.unwrap_or(usize::MAX))
            })
            .then_with(|| b.inbound_dirs.cmp(&a.inbound_dirs))
            .then_with(|| a.total.cmp(&b.total))
            .then_with(|| a.target.cmp(&b.target))
    });
    bottom_up.truncate(top);

    sort_hotspots_by_volume(&mut buckets, top);
    (bottom_up, buckets)
}

fn build_file_hotspots(triaged: &[&CertifiedFinding], top: usize) -> Vec<HotspotBucket> {
    let mut groups: BTreeMap<String, Vec<&CertifiedFinding>> = BTreeMap::new();
    for f in triaged {
        if let Some(file) = finding_file_path(f) {
            groups.entry(file.to_string()).or_default().push(f);
        }
    }
    let mut buckets = collect_hotspot_buckets(groups, None);
    sort_hotspots_by_volume(&mut buckets, top);
    buckets
}

fn build_hotspot_bucket(
    target: String,
    items: Vec<&CertifiedFinding>,
    topo: Option<&DirTopology>,
) -> HotspotBucket {
    let mut by_kind: BTreeMap<&'static str, (FindingKind, usize)> = BTreeMap::new();
    let mut savings = 0u64;
    let mut has_mixed_module = false;
    let mut test_count = 0usize;
    for f in &items {
        let entry = by_kind.entry(kind_key(f.kind)).or_insert((f.kind, 0));
        entry.1 += 1;
        if !f.kind.is_policy_check() {
            savings = savings.saturating_add(f.savings);
        }
        if f.kind == FindingKind::MixedResponsibilityModule {
            has_mixed_module = true;
        }
        if is_test_finding(f) {
            test_count += 1;
        }
    }
    let mut kinds: Vec<KindCount> = by_kind
        .into_values()
        .map(|(kind, count)| KindCount { kind, count })
        .collect();
    kinds.sort_by(|a, b| {
        b.count
            .cmp(&a.count)
            .then_with(|| kind_key(a.kind).cmp(kind_key(b.kind)))
    });
    let total = items.len();
    HotspotBucket {
        target,
        total,
        prod_count: total - test_count,
        test_count,
        savings,
        distinct_kinds: kinds.len(),
        has_mixed_module,
        layer: topo.map(|t| t.layer),
        is_test_only: topo.is_some_and(|t| t.is_test_only),
        inbound_dirs: topo.map_or(0, |t| t.inbound_dirs),
        kinds,
    }
}

fn collect_hotspot_buckets(
    groups: BTreeMap<String, Vec<&CertifiedFinding>>,
    topo_by_dir: Option<&HashMap<&str, &DirTopology>>,
) -> Vec<HotspotBucket> {
    groups
        .into_iter()
        .map(|(target, items)| {
            let topo = topo_by_dir.and_then(|m| m.get(target.as_str()).copied());
            build_hotspot_bucket(target, items, topo)
        })
        .collect()
}

fn sort_hotspots_by_volume(buckets: &mut Vec<HotspotBucket>, top: usize) {
    buckets.sort_by(|a, b| {
        b.total
            .cmp(&a.total)
            .then_with(|| b.distinct_kinds.cmp(&a.distinct_kinds))
            .then_with(|| b.savings.cmp(&a.savings))
            .then_with(|| a.target.cmp(&b.target))
    });
    buckets.truncate(top);
}

fn build_domino_order(
    triaged: &[&CertifiedFinding],
    anomalies: &[TriageAnomaly],
    readability: &ReadabilityTriage,
) -> Vec<DominoStage> {
    let mut stages = Vec::new();
    let mut next_stage = 1usize;

    let anomaly_findings: usize = anomalies
        .iter()
        .filter(|a| a.kind != AnomalyKind::ReadabilityFileOutlier)
        .map(|a| a.count + a.cascading_test_count)
        .sum();
    if !anomalies.is_empty() {
        let count = if anomaly_findings > 0 {
            anomaly_findings
        } else {
            anomalies.iter().map(|a| a.count).sum()
        };
        stages.push(DominoStage {
            stage: next_stage,
            title: "Fix config / boundary anomalies first".to_string(),
            finding_count: count,
            action: "Verify clustered dead subtrees (projects / extra_entry_points / test_paths), outlier files, and third-party ports (NOTICE / THIRD_PARTY_NOTICES* / non-author SPDX-FileCopyrightText) for .complexityignore, then re-run `cx triage` before deferring or refactoring.".to_string(),
        });
        next_stage += 1;
    }

    let structural_count = triaged
        .iter()
        .filter(|f| !f.kind.is_policy_check() && f.kind != FindingKind::MixedResponsibilityModule)
        .count();
    if structural_count > 0 {
        stages.push(DominoStage {
            stage: next_stage,
            title: "Clear structural & hygiene debt".to_string(),
            finding_count: structural_count,
            action: "Delete/wire dead_module, dead_symbol, orphaned_test, shallow_port, cyclic_coupling, mixed_directory, and misplaced_module findings; deletions cascade-clear dependent findings.".to_string(),
        });
        next_stage += 1;
    }

    let mixed_files: HashSet<&str> = triaged
        .iter()
        .filter(|f| f.kind == FindingKind::MixedResponsibilityModule)
        .filter_map(|f| finding_file_path(f))
        .collect();
    if !mixed_files.is_empty() {
        let stacked_in_mixed = triaged
            .iter()
            .filter(|f| {
                f.kind != FindingKind::MixedResponsibilityModule
                    && finding_file_path(f).is_some_and(|p| mixed_files.contains(p))
            })
            .count();
        stages.push(DominoStage {
            stage: next_stage,
            title: "Split mixed-responsibility modules bottom-up".to_string(),
            finding_count: mixed_files.len(),
            action: format!(
                "Follow Bottom-Up Burn-Down Order (L0 leaf packages first, prod files before *_test.* files) and run `cx explain-cohesion <file>` to split + simplify in one pass ({stacked_in_mixed} stacked findings share these files)."
            ),
        });
        next_stage += 1;
    }

    if readability.total > 0 {
        let heavy_plus: usize = readability
            .severity_buckets
            .iter()
            .skip(2)
            .map(|b| b.total)
            .sum();
        stages.push(DominoStage {
            stage: next_stage,
            title: "Batch remaining readability findings bottom-up".to_string(),
            finding_count: readability.total,
            action: format!(
                "Prod={}, Test={} ({heavy_plus} heavy/extreme). Clean production files before sibling tests within each package and leave cross-package test/ suites last, or align policy max_cognitive/max_cyclomatic with the user.",
                readability.prod, readability.test
            ),
        });
    }

    stages
}
