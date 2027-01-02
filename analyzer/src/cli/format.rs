use crate::ir::{
    AnalysisReport, CertifiedFinding, ChildRequirementRollup, RequirementAttribution,
    RequirementQueryMatch, SymbolQueryMatch,
};
use std::collections::HashMap;

pub fn print_analysis_report(report: &AnalysisReport) {
    println!("ComplexityGuard (cx)");
    println!("Root:        {}", report.root);
    println!(
        "Modules:     {} total ({} reachable from roots)",
        report.node_count, report.reachable_count
    );
    if report.test_node_count > 0 {
        println!(
            "Tests:       {} total ({} live)",
            report.test_node_count, report.live_test_count
        );
    }
    if report.ignored_files > 0 {
        println!(
            "Ignored:     {} file(s) excluded via .complexityignore",
            report.ignored_files
        );
    }
    println!(
        "Structural:  {} (arch={}, co-location={} | axes: code={}, ops={}, cognitive={}, scalar={})",
        report.total_structural_cost,
        report.total_arch_cost,
        report.intra_colocation,
        report.axes.code,
        report.axes.ops,
        report.axes.cognitive,
        report.scalar_cost
    );
    if report.deferred_savings > 0 || !report.deferred_bundles.is_empty() {
        println!(
            "Debt:        certified={} (waived={}, deferred={}, actionable={}, allowance={}) | policy_checks={} (actionable={})",
            report.total_certified_savings,
            report.accepted_savings,
            report.deferred_savings,
            report.actionable_savings,
            report.allowance,
            report.policy_violations,
            report.actionable_policy_violations
        );
    } else {
        println!(
            "Debt:        certified={} (accepted={}, actionable={}, allowance={}) | policy_checks={} (actionable={})",
            report.total_certified_savings,
            report.accepted_savings,
            report.actionable_savings,
            report.allowance,
            report.policy_violations,
            report.actionable_policy_violations
        );
    }
    print_deferred_summary(report);
    println!(
        "Policy Gate: {}",
        if report.passes_policy { "PASS" } else { "FAIL" }
    );
    if !report.protected_ports.is_empty() {
        println!("Protected Ports: {}", report.protected_ports.join(", "));
    }
    if !report.active_flags.is_empty() {
        println!("Active Intrinsic Flags: {}", report.active_flags.join(", "));
    }
    let tag_map = build_finding_bundle_tags(report);
    let certified: Vec<_> = report
        .findings
        .iter()
        .filter(|f| !f.kind.is_policy_check())
        .collect();
    let policy_checks: Vec<_> = report
        .findings
        .iter()
        .filter(|f| f.kind.is_policy_check())
        .collect();
    if !certified.is_empty() {
        println!("\nCertified Findings (ReductionChain):");
        for f in certified {
            let tag = finding_tag(f, &tag_map);
            let loc = f.line.map_or(String::new(), |l| format!(" [line {l}]"));
            println!("  {tag} {}{loc} (savings={}) — {}", f.id, f.savings, f.reason);
        }
    }
    if !policy_checks.is_empty() {
        println!("\nStructural Policy Checks (Readability Invariants):");
        for f in policy_checks {
            let tag = finding_tag(f, &tag_map);
            let loc = f.line.map_or(String::new(), |l| format!(" [line {l}]"));
            println!("  {tag} {}{loc} — {}", f.id, f.reason);
        }
    }
}

fn print_deferred_summary(report: &AnalysisReport) {
    if report.deferred_bundles.is_empty() {
        return;
    }
    let parts: Vec<String> = report
        .deferred_bundles
        .iter()
        .map(|b| {
            let state = if b.expired {
                format!("EXPIRED {}", b.expires.as_deref().unwrap_or(""))
            } else if b.focused {
                "FOCUSED".to_string()
            } else if let Some(exp) = &b.expires {
                format!("expires {exp}")
            } else {
                "no expiry".to_string()
            };
            format!(
                "{} [{}, {}, {}/{} active, {} debt]",
                b.id, b.priority, state, b.active_count, b.total_listed, b.certified_savings
            )
        })
        .collect();
    println!("Deferred:    {}", parts.join(" | "));
    let total_stale: usize = report.deferred_bundles.iter().map(|b| b.stale_count).sum();
    if total_stale > 0 {
        println!(
            "Ratchet Tip: {total_stale} resolved entry(ies) in deferred bundles — run `cx policy prune` to tighten."
        );
    }
    if !report.expired_bundles.is_empty() {
        println!(
            "Expired:     {} bundle(s) lapsed as of {} ({}) — fix or extend expiry in .complexity/policy.yaml.",
            report.expired_bundles.len(),
            report.as_of,
            report.expired_bundles.join(", ")
        );
    }
}

fn build_finding_bundle_tags(report: &AnalysisReport) -> HashMap<&str, String> {
    let mut map: HashMap<&str, String> = HashMap::new();
    for b in &report.deferred_bundles {
        let label = if b.expired {
            format!("[EXPIRED:{}]", b.id)
        } else if b.focused {
            format!("[FOCUS:{}]", b.id)
        } else {
            format!("[DEFERRED:{}]", b.id)
        };
        for fid in &b.finding_ids {
            map.entry(fid.as_str()).or_insert_with(|| label.clone());
        }
    }
    map
}

fn finding_tag(f: &CertifiedFinding, tag_map: &HashMap<&str, String>) -> String {
    if let Some(lbl) = tag_map.get(f.id.as_str()) {
        return lbl.clone();
    }
    if f.accepted {
        "[WAIVED]".to_string()
    } else {
        "[ACTIONABLE]".to_string()
    }
}

pub fn print_requirement_query_match(m: &RequirementQueryMatch, top_items: usize) {
    println!("\n{} — {}", m.requirement_id, m.summary);
    if let Some(layer) = &m.delegated_layer {
        println!("  delegated: {layer} (complexity lives outside this layer)");
        return;
    }
    if m.children.is_empty() {
        println!(
            "  complexity: self(cyclomatic={}, cognitive={}) | total(cyclomatic={}, cognitive={})",
            m.self_cyclomatic, m.self_cognitive, m.total_cyclomatic, m.total_cognitive
        );
    } else {
        println!(
            "  complexity: own(cyclomatic={}, cognitive={}) | subtree(cyclomatic={}, cognitive={}) | total(cyclomatic={}, cognitive={})",
            m.self_cyclomatic,
            m.self_cognitive,
            m.subtree_cyclomatic,
            m.subtree_cognitive,
            m.total_cyclomatic,
            m.total_cognitive
        );
        print_child_requirement_rollups(&m.children);
    }
    print_truncated_list("direct targets", &m.direct_targets, top_items, "--top N or --all");
    print_truncated_list(
        "transitive modules",
        &m.transitive_modules,
        top_items,
        "--top N or --all",
    );
    if !m.symbols.is_empty() {
        let shown = m.symbols.len().min(top_items);
        println!("  symbols ({}, sorted by cognitive):", m.symbols.len());
        for s in &m.symbols[..shown] {
            println!(
                "    • {} [{:?}, cyclomatic={}, cognitive={}]",
                s.id, s.kind, s.cyclomatic, s.cognitive
            );
        }
        if m.symbols.len() > shown {
            println!(
                "    Showing {} of {} symbols. Use --top N, --all, or --target <pat> to see more.",
                shown,
                m.symbols.len()
            );
        }
    }
}

fn print_child_requirement_rollups(children: &[ChildRequirementRollup]) {
    println!("  sub-requirements ({}):", children.len());
    for c in children {
        if let Some(layer) = &c.delegated_layer {
            println!("    • {} [delegated: {layer}]", c.requirement_id);
        } else if c.self_cyclomatic == c.subtree_cyclomatic
            && c.self_cognitive == c.subtree_cognitive
        {
            println!(
                "    • {} [self: cyc={}, cog={} | total: cyc={}, cog={}, syms={}]",
                c.requirement_id,
                c.self_cyclomatic,
                c.self_cognitive,
                c.total_cyclomatic,
                c.total_cognitive,
                c.symbol_count
            );
        } else {
            println!(
                "    • {} [own: cyc={}, cog={} | subtree: cyc={}, cog={} | total: cyc={}, cog={}, syms={}]",
                c.requirement_id,
                c.self_cyclomatic,
                c.self_cognitive,
                c.subtree_cyclomatic,
                c.subtree_cognitive,
                c.total_cyclomatic,
                c.total_cognitive,
                c.symbol_count
            );
        }
    }
}

fn print_truncated_list(label: &str, items: &[String], top_items: usize, hint_flags: &str) {
    if items.is_empty() {
        println!("  {label}: none");
        return;
    }
    let shown = items.len().min(top_items);
    println!("  {label} ({}):", items.len());
    for item in &items[..shown] {
        println!("    • {item}");
    }
    if items.len() > shown {
        println!(
            "    Showing {} of {} {label}. Use {hint_flags} to see more.",
            shown,
            items.len()
        );
    }
}

pub fn print_query_match(m: &SymbolQueryMatch, top_paths: usize) {
    println!(
        "\n{} [{:?}, exported={}, reachable={}, cyclomatic={}, cognitive={}]",
        m.id, m.kind, m.exported, m.reachable_from_roots, m.cyclomatic, m.cognitive
    );
    if !m.callees.is_empty() {
        let shown = m.callees.len().min(top_paths);
        println!("  callees ({}): {}", m.callees.len(), m.callees[..shown].join(", "));
        if m.callees.len() > shown {
            println!(
                "    Showing {} of {} callees. Use --top N or --all to see more.",
                shown,
                m.callees.len()
            );
        }
    }
    print_requirement_attributions(
        &m.requirements,
        &m.unattributed_callers,
        &m.test_callers,
        m.reachable_from_roots,
        top_paths,
    );
}

pub fn print_requirement_attributions(
    requirements: &[RequirementAttribution],
    unattributed: &[String],
    test_callers: &[String],
    reachable_from_roots: bool,
    top_paths: usize,
) {
    if requirements.is_empty() {
        println!("  requirements: none (NOT attributed to any active requirement)");
    } else {
        println!("  requirements ({}):", requirements.len());
        for attr in requirements {
            println!("    • {} — {}", attr.requirement_id, attr.summary);
            let shown = attr.via_paths.len().min(top_paths);
            for path in &attr.via_paths[..shown] {
                if path.is_empty() {
                    println!("        (direct mapping)");
                } else {
                    println!("        <- {}", path.join(" <- "));
                }
            }
            if attr.via_paths.len() > shown {
                println!(
                    "        Showing {} of {} caller paths. Use --top N, --all, or --req <id> to see more.",
                    shown,
                    attr.via_paths.len()
                );
            }
        }
    }
    if !unattributed.is_empty() {
        let shown = unattributed.len().min(top_paths);
        println!("  unattributed callers ({}):", unattributed.len());
        for c in &unattributed[..shown] {
            println!("    <- {c}");
        }
        if unattributed.len() > shown {
            println!(
                "    Showing {} of {} unattributed callers. Use --top N or --all to see more.",
                shown,
                unattributed.len()
            );
        }
    }
    print_test_callers(test_callers, reachable_from_roots, top_paths);
}

fn print_test_callers(test_callers: &[String], reachable_from_roots: bool, top_paths: usize) {
    if test_callers.is_empty() {
        if !reachable_from_roots {
            println!("  test callers: none (0 production callers, 0 test callers)");
        }
        return;
    }
    let shown = test_callers.len().min(top_paths);
    let hint = if !reachable_from_roots {
        " (test-only — move into a test file)"
    } else {
        ""
    };
    println!("  test callers ({}){hint}:", test_callers.len());
    for tc in &test_callers[..shown] {
        println!("    <- {tc}");
    }
    if test_callers.len() > shown {
        println!(
            "    Showing {} of {} test callers. Use --top N or --all to see more.",
            shown,
            test_callers.len()
        );
    }
}

