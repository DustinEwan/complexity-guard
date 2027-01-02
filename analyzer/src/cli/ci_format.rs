use crate::ir::{AnalysisReport, CertifiedFinding, DiffReport, FindingKind, ParetoDiffVerdict};
use serde_json::{Value, json};
use std::collections::BTreeMap;

fn rule_id_for_kind(kind: FindingKind) -> &'static str {
    match kind {
        FindingKind::DeadModule => "cx/dead-module",
        FindingKind::DeadSymbol => "cx/dead-symbol",
        FindingKind::DeadTestModule => "cx/dead-test-module",
        FindingKind::OrphanedTest => "cx/orphaned-test",
        FindingKind::ShallowPort => "cx/shallow-port",
        FindingKind::PassThroughReexport => "cx/pass-through-reexport",
        FindingKind::RetiredFeatureFlag => "cx/retired-feature-flag",
        FindingKind::CyclicCoupling => "cx/cyclic-coupling",
        FindingKind::HighCognitive => "cx/high-cognitive",
        FindingKind::HighCyclomatic => "cx/high-cyclomatic",
        FindingKind::OrphanedRequirement => "cx/orphaned-requirement",
        FindingKind::UnmappedRequirement => "cx/unmapped-requirement",
        FindingKind::UnmappedTarget => "cx/unmapped-target",
        FindingKind::UnmappedSymbol => "cx/unmapped-symbol",
        FindingKind::MixedResponsibilityModule => "cx/mixed-responsibility-module",
        FindingKind::MixedResponsibilityDirectory => "cx/mixed-responsibility-directory",
        FindingKind::MixedResponsibilityRequirement => "cx/mixed-responsibility-requirement",
        FindingKind::OverFragmentedModule => "cx/over-fragmented-module",
        FindingKind::MisplacedModule => "cx/misplaced-module",
    }
}

fn finding_file_uri(f: &CertifiedFinding) -> Option<&str> {
    if matches!(
        f.kind,
        FindingKind::OrphanedRequirement
            | FindingKind::UnmappedRequirement
            | FindingKind::MixedResponsibilityRequirement
    ) {
        return None;
    }
    let path = f
        .node_id
        .split_once("::")
        .map_or(f.node_id.as_str(), |(file, _)| file)
        .trim_end_matches('/');
    if path.is_empty() { None } else { Some(path) }
}

/// Emit GitHub Actions workflow commands (`::error ...::` / `::notice::`) so actionable
/// complexity findings appear inline on pull request diffs.
pub fn format_github_annotations(report: &AnalysisReport) -> String {
    let mut diagnostics: Vec<guard_output::Diagnostic> = report
        .findings
        .iter()
        .filter(|f| !f.accepted)
        .map(|f| guard_output::Diagnostic {
            id: f.id.clone(),
            rule: rule_id_for_kind(f.kind).to_string(),
            severity: guard_output::Severity::Error,
            file: finding_file_uri(f).map(str::to_string),
            line: f.line,
            message: format!("{} — {}", f.id, f.reason),
            help: None,
        })
        .collect();
    for exp in &report.expired_bundles {
        diagnostics.push(guard_output::Diagnostic {
            id: format!("expired:{exp}"),
            rule: "cx/expired-bundle".to_string(),
            severity: guard_output::Severity::Error,
            file: None,
            line: None,
            message: format!(
                "Deferred bundle '{exp}' expired (as of {}).",
                report.as_of
            ),
            help: None,
        });
    }
    let gate = if report.passes_policy { "PASS" } else { "FAIL" };
    diagnostics.push(guard_output::Diagnostic {
        id: "summary".to_string(),
        rule: "ComplexityGuard".to_string(),
        severity: guard_output::Severity::Note,
        file: None,
        line: None,
        message: format!(
            "Policy Gate: {gate} | Structural={} | Debt: certified={} (actionable={}), policy_checks={} (actionable={})",
            report.total_structural_cost,
            report.total_certified_savings,
            report.actionable_savings,
            report.policy_violations,
            report.actionable_policy_violations
        ),
        help: None,
    });
    guard_output::format_github_annotations(&diagnostics)
}

/// Emit a standards-compliant SARIF 2.1.0 report for GitHub Code Scanning and IDE integrations.
pub fn format_sarif_report(report: &AnalysisReport) -> Value {
    let mut rule_map: BTreeMap<&'static str, FindingKind> = BTreeMap::new();
    let mut results: Vec<Value> = Vec::new();

    for f in &report.findings {
        let rule_id = rule_id_for_kind(f.kind);
        rule_map.entry(rule_id).or_insert(f.kind);
        let level = if f.accepted { "note" } else { "error" };
        let locations = build_sarif_locations(f);
        results.push(json!({
            "ruleId": rule_id,
            "level": level,
            "message": { "text": format!("{} — {}", f.id, f.reason) },
            "locations": locations,
            "properties": {
                "finding_id": f.id,
                "savings": f.savings,
                "accepted": f.accepted,
                "is_policy_check": f.kind.is_policy_check(),
            }
        }));
    }

    let rules: Vec<Value> = rule_map
        .keys()
        .map(|&rule_id| {
            json!({
                "id": rule_id,
                "shortDescription": { "text": rule_id }
            })
        })
        .collect();

    json!({
        "$schema": "https://json.schemastore.org/sarif-2.1.0.json",
        "version": "2.1.0",
        "runs": [{
            "tool": {
                "driver": {
                    "name": "ComplexityGuard",
                    "version": env!("CARGO_PKG_VERSION"),
                    "informationUri": "https://github.com/DustinEwan/complexity-guard",
                    "rules": rules
                }
            },
            "results": results
        }]
    })
}

fn build_sarif_locations(f: &CertifiedFinding) -> Vec<Value> {
    let Some(uri) = finding_file_uri(f) else {
        return Vec::new();
    };
    let mut phys = json!({
        "artifactLocation": { "uri": uri }
    });
    if let Some(line) = f.line {
        phys["region"] = json!({ "startLine": line });
    }
    vec![json!({ "physicalLocation": phys })]
}

fn format_delta(d: i64) -> String {
    if d > 0 {
        format!("+{d}")
    } else {
        format!("{d}")
    }
}

/// Emit a clean GitHub Pull Request Markdown summary for `cx diff --markdown`.
pub fn format_diff_markdown(diff: &DiffReport) -> String {
    let verdict_label = match diff.pareto_verdict {
        ParetoDiffVerdict::ParetoImprovement => "Pareto Improvement",
        ParetoDiffVerdict::ParetoRegression => "Pareto Regression",
        ParetoDiffVerdict::ComplexityShiftingTradeoff => "Complexity-Shifting Tradeoff",
        ParetoDiffVerdict::NoChange => "No Change",
    };
    let gate = if diff.head_passes_policy { "PASS" } else { "FAIL" };

    let mut out = String::new();
    out.push_str(&format!(
        "### ComplexityGuard Diff — **{verdict_label}** (`Policy Gate: {gate}`)\n\n"
    ));
    out.push_str("| Metric | Base | Head | Delta |\n");
    out.push_str("|---|---:|---:|---:|\n");
    out.push_str(&format!(
        "| **Total Structural Cost** | `{}` | `{}` | `{}` |\n",
        diff.base_structural_cost,
        diff.head_structural_cost,
        format_delta(diff.structural_cost_delta)
    ));
    out.push_str(&format!(
        "| Inter-Module Arch Cost | `{}` | `{}` | `{}` |\n",
        diff.base_arch_cost,
        diff.head_arch_cost,
        format_delta(diff.arch_cost_delta)
    ));
    let coloc_delta = diff.head_colocation as i64 - diff.base_colocation as i64;
    out.push_str(&format!(
        "| Intra-Module Co-Location | `{}` | `{}` | `{}` |\n",
        diff.base_colocation,
        diff.head_colocation,
        format_delta(coloc_delta)
    ));
    out.push_str(&format!(
        "| Weighted Scalar Cost | `{}` | `{}` | `{}` |\n",
        diff.base_scalar_cost,
        diff.head_scalar_cost,
        format_delta(diff.scalar_delta)
    ));
    out.push_str(&format!(
        "| Axes (`code` / `ops` / `cognitive`) | `{}/{}/{}` | `{}/{}/{}` | `{}/{}/{}` |\n",
        diff.base_axes.code,
        diff.base_axes.ops,
        diff.base_axes.cognitive,
        diff.head_axes.code,
        diff.head_axes.ops,
        diff.head_axes.cognitive,
        format_delta(diff.head_axes.code as i64 - diff.base_axes.code as i64),
        format_delta(diff.head_axes.ops as i64 - diff.base_axes.ops as i64),
        format_delta(diff.head_axes.cognitive as i64 - diff.base_axes.cognitive as i64),
    ));

    if !diff.expired_bundles.is_empty() {
        out.push_str(&format!(
            "\n> **Expired deferred bundles** (as of `{}`): {}\n",
            diff.as_of,
            diff.expired_bundles.join(", ")
        ));
    }
    if !diff.new_unwaived_finding_ids.is_empty() {
        out.push_str(&format!(
            "\n**New actionable findings ({}):**\n",
            diff.new_unwaived_finding_ids.len()
        ));
        for id in diff.new_unwaived_finding_ids.iter().take(20) {
            out.push_str(&format!("- `{id}`\n"));
        }
    }
    if !diff.resolved_finding_ids.is_empty() {
        out.push_str(&format!(
            "\n**Resolved findings ({}):**\n",
            diff.resolved_finding_ids.len()
        ));
        for id in diff.resolved_finding_ids.iter().take(20) {
            out.push_str(&format!("- `{id}`\n"));
        }
    }
    out
}
