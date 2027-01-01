use code_complexity_analyzer::ir::{
    AnomalyKind, DomainMatrixRow, FindingKind, HotspotBucket, TriageReport, TriageScope,
};

pub(crate) fn print_triage_report(t: &TriageReport, top: usize) {
    let scope_label = match t.scope {
        TriageScope::Actionable => "actionable",
        TriageScope::DeferredBacklog => "deferred backlog (0 actionable)",
        TriageScope::AllActive => "all active (actionable + deferred)",
    };
    println!("Triage:      {} [scope: {scope_label}]", t.root);
    println!(
        "Totals:      {} triaged (actionable={}, deferred={}, waived={}) | certified={}, readability={} | prod={}, test={}",
        t.triaged_findings,
        t.actionable_count,
        t.deferred_count,
        t.waived_count,
        t.certified_count,
        t.readability_count,
        t.prod_count,
        t.test_count
    );

    if t.triaged_findings == 0 {
        println!("Status:      Clean — no findings to triage.");
        return;
    }

    print_triage_kinds(t);
    print_triage_domain_matrix(t, top);
    print_triage_anomalies(t);
    print_triage_readability(t);
    print_triage_bottom_up(t);
    print_triage_hotspots("Top Batching Directories", &t.top_directories);
    print_triage_hotspots("Top Stacked Files", &t.top_files);
    print_triage_domino(t);
    print_triage_bundles(t, top);
}

fn print_triage_kinds(t: &TriageReport) {
    println!("\nBy Finding Kind:");
    for b in &t.by_kind {
        let kind_str = kind_label(b.kind);
        let cat = if b.is_policy_check { "policy" } else { "cert  " };
        let debt = if b.is_policy_check {
            String::new()
        } else {
            format!(" | debt={}", b.savings)
        };
        println!(
            "  [{cat}] {kind_str:<32} {:>5}  (prod={:<4} test={:<4}){debt}",
            b.total, b.prod, b.test
        );
    }
}

fn domain_layer_label(row: &DomainMatrixRow) -> String {
    if !row.has_topology {
        return "-".to_string();
    }
    if row.is_test_only {
        return "test".to_string();
    }
    if row.min_layer == row.max_layer {
        format!("L{}", row.min_layer)
    } else {
        format!("L{}-L{}", row.min_layer, row.max_layer)
    }
}

fn dir_layer_badge(h: &HotspotBucket) -> String {
    let Some(layer) = h.layer else {
        return String::new();
    };
    let tag = if h.is_test_only {
        "test".to_string()
    } else {
        format!("L{layer}")
    };
    format!("[{tag:<4} in={:<3}] ", h.inbound_dirs)
}

fn print_triage_domain_matrix(t: &TriageReport, top: usize) {
    if t.domain_matrix.is_empty() {
        return;
    }
    let limit = top.max(1);
    let has_topo = t.domain_matrix.iter().any(|r| r.has_topology);
    let header_note = if has_topo { " (Bottom-Up Order)" } else { "" };
    println!("\nDomain x Complexity-Class Matrix{header_note}:");
    println!(
        "  {:<24} {:<8} {:>5} {:>9} {:>12} {:>14} {:>7}",
        "Domain / Package", "Layer", "In", "Dead (p0)", "Struct (p1)", "Readabil (p2)", "Total"
    );
    let shown = t.domain_matrix.len().min(limit);
    for row in &t.domain_matrix[..shown] {
        let layer = domain_layer_label(row);
        let inbound = if row.has_topology {
            row.inbound_dirs.to_string()
        } else {
            "-".to_string()
        };
        println!(
            "  {:<24} {:<8} {:>5} {:>9} {:>12} {:>14} {:>7}",
            row.domain, layer, inbound, row.dead_p0, row.structure_p1, row.readability_p2, row.total
        );
    }
    if t.domain_matrix.len() > shown {
        let rest = &t.domain_matrix[shown..];
        let o_dead: usize = rest.iter().map(|r| r.dead_p0).sum();
        let o_struct: usize = rest.iter().map(|r| r.structure_p1).sum();
        let o_read: usize = rest.iter().map(|r| r.readability_p2).sum();
        let o_tot: usize = rest.iter().map(|r| r.total).sum();
        println!(
            "  {:<24} {:<8} {:>5} {:>9} {:>12} {:>14} {:>7}",
            format!("Other ({} domains)", rest.len()),
            "-",
            "-",
            o_dead,
            o_struct,
            o_read,
            o_tot
        );
    }
    let tot_dead: usize = t.domain_matrix.iter().map(|r| r.dead_p0).sum();
    let tot_struct: usize = t.domain_matrix.iter().map(|r| r.structure_p1).sum();
    let tot_read: usize = t.domain_matrix.iter().map(|r| r.readability_p2).sum();
    let tot_all: usize = t.domain_matrix.iter().map(|r| r.total).sum();
    println!(
        "  {:<24} {:<8} {:>5} {:>9} {:>12} {:>14} {:>7}",
        "Total", "", "", tot_dead, tot_struct, tot_read, tot_all
    );
}

fn print_triage_anomalies(t: &TriageReport) {
    if t.anomalies.is_empty() {
        return;
    }
    println!("\nSuspected Config / Boundary Anomalies (Fix the Lens First):");
    for a in &t.anomalies {
        let tag = match a.kind {
            AnomalyKind::DeadSubtreeCluster => "DEAD-SUBTREE",
            AnomalyKind::OrphanedTestCluster => "TEST-CLUSTER",
            AnomalyKind::ReadabilityFileOutlier => "OUTLIER-FILE",
        };
        println!("  [{tag}] {} — {}", a.target, a.hint);
    }
}

fn print_triage_readability(t: &TriageReport) {
    if t.readability.total == 0 {
        return;
    }
    println!(
        "\nReadability Distribution (caps: max_cognitive={}, max_cyclomatic={}; total={}, cog={}, cyc={}, prod={}, test={}):",
        t.max_cognitive_cap,
        t.max_cyclomatic_cap,
        t.readability.total,
        t.readability.cognitive_total,
        t.readability.cyclomatic_total,
        t.readability.prod,
        t.readability.test
    );
    for sb in &t.readability.severity_buckets {
        println!(
            "  {:<22} {:>5}  (prod={:<4} test={:<4})",
            sb.label, sb.total, sb.prod, sb.test
        );
    }
}

fn print_triage_bottom_up(t: &TriageReport) {
    if t.bottom_up_directories.is_empty() {
        return;
    }
    println!("\nBottom-Up Burn-Down Order (Lowest Layer First — Prod Before Tests):");
    for h in &t.bottom_up_directories {
        let badge = dir_layer_badge(h);
        let breakdown: Vec<String> = h
            .kinds
            .iter()
            .take(4)
            .map(|k| format!("{}×{}", k.count, short_kind_label(k.kind)))
            .collect();
        let note = if h.is_test_only {
            " [clean prod deps first]"
        } else if h.has_mixed_module && h.total > 1 {
            " [split mixed_module first]"
        } else {
            ""
        };
        println!(
            "  {badge}{:>4}  {:<42} (prod={}, test={} | {}){note}",
            h.total,
            h.target,
            h.prod_count,
            h.test_count,
            breakdown.join(", ")
        );
    }
}

fn print_triage_hotspots(title: &str, hotspots: &[HotspotBucket]) {
    if hotspots.is_empty() {
        return;
    }
    println!("\n{title}:");
    for h in hotspots {
        let badge = dir_layer_badge(h);
        let breakdown: Vec<String> = h
            .kinds
            .iter()
            .take(4)
            .map(|k| format!("{}×{}", k.count, short_kind_label(k.kind)))
            .collect();
        let cascade = if h.has_mixed_module && h.total > 1 {
            " [split mixed_module first]"
        } else {
            ""
        };
        println!(
            "  {badge}{:>4}  {:<46} ({}){cascade}",
            h.total,
            h.target,
            breakdown.join(", ")
        );
    }
}

fn print_triage_domino(t: &TriageReport) {
    if t.domino_order.is_empty() {
        return;
    }
    println!("\nRecommended Domino Order:");
    for d in &t.domino_order {
        println!("  {}. {} ({}) — {}", d.stage, d.title, d.finding_count, d.action);
    }
}

fn print_triage_bundles(t: &TriageReport, top: usize) {
    if t.deferred_bundles.is_empty() {
        return;
    }
    let mut sorted: Vec<_> = t.deferred_bundles.iter().collect();
    sorted.sort_by(|a, b| {
        b.focused
            .cmp(&a.focused)
            .then_with(|| b.expired.cmp(&a.expired))
            .then_with(|| a.priority.cmp(&b.priority))
            .then_with(|| b.active_count.cmp(&a.active_count))
            .then_with(|| a.id.cmp(&b.id))
    });
    let shown = sorted.len().min(top.max(1));
    println!(
        "\nDeferred Bundles ({} total, showing top {shown} by priority):",
        sorted.len()
    );
    for b in &sorted[..shown] {
        let exp = if b.expired {
            format!("EXPIRED {}", b.expires.as_deref().unwrap_or(""))
        } else if b.focused {
            "FOCUSED".to_string()
        } else {
            b.expires.clone().unwrap_or_else(|| "no expiry".to_string())
        };
        println!(
            "  • {} [{}, {}] — {}/{} active (cert_debt={}, policy_checks={})",
            b.id, b.priority, exp, b.active_count, b.total_listed, b.certified_savings, b.policy_violations
        );
    }
    if sorted.len() > shown {
        println!(
            "  ... and {} more bundles (pass `--top N` or `--json` to see all).",
            sorted.len() - shown
        );
    }
}

fn kind_label(kind: FindingKind) -> &'static str {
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

fn short_kind_label(kind: FindingKind) -> &'static str {
    match kind {
        FindingKind::DeadModule => "dead",
        FindingKind::DeadSymbol => "dead_sym",
        FindingKind::DeadTestModule => "dead_test",
        FindingKind::OrphanedTest => "orphan_test",
        FindingKind::ShallowPort => "shallow",
        FindingKind::PassThroughReexport => "reexport",
        FindingKind::RetiredFeatureFlag => "retired_flag",
        FindingKind::CyclicCoupling => "cycle",
        FindingKind::HighCognitive => "cog",
        FindingKind::HighCyclomatic => "cyc",
        FindingKind::OrphanedRequirement => "orphan_req",
        FindingKind::UnmappedRequirement => "unmapped_req",
        FindingKind::UnmappedTarget => "unmapped_mod",
        FindingKind::UnmappedSymbol => "unmapped_sym",
        FindingKind::MixedResponsibilityModule => "mixed_mod",
        FindingKind::MixedResponsibilityDirectory => "mixed_dir",
        FindingKind::MixedResponsibilityRequirement => "mixed_req",
        FindingKind::OverFragmentedModule => "over_frag",
        FindingKind::MisplacedModule => "misplaced",
    }
}
