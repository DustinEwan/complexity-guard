use crate::cache::{
    run_cached_analysis, run_cached_report_with_options, update_cached_policy_report,
};
use crate::config::{
    ComplexityMap, DeferredBundle, DeferredPriority, ResolvedSpec, glob_matches, load_map,
    load_policy, load_spec, parse_iso_date, resolve_spec, save_policy,
};
use crate::engine::{self, AnalyzeOptions};
use crate::ir::{CertifiedFinding, ComplexityIr};
use anyhow::{Result, bail};
use serde::Serialize;
use std::collections::HashSet;
use std::path::Path;

pub struct DeferRequest {
    pub bundle_id: String,
    pub reason: String,
    pub priority: DeferredPriority,
    pub expires: Option<String>,
    pub owner: Option<String>,
    pub matches: Vec<String>,
    pub kinds: Vec<String>,
    pub req: Option<String>,
    pub all: bool,
}

#[derive(Debug, Serialize)]
pub struct DeferOutcome {
    pub saved: String,
    pub bundle_id: String,
    pub priority: String,
    pub expires: Option<String>,
    pub matched_findings: usize,
    pub finding_ids: Vec<String>,
}

#[derive(Debug, Serialize)]
pub struct PruneOutcome {
    pub saved: String,
    pub pruned_findings: usize,
    pub removed_bundles: usize,
    pub remaining_bundles: usize,
}

/// Freeze matching currently-actionable findings into a named, prioritized, optionally expiring
/// `deferred:` bundle in `.complexity/policy.yaml` (`ScheduledPolicy` in `Policy.lean`).
pub fn defer_findings(repo_root: &Path, req: DeferRequest) -> Result<DeferOutcome> {
    if req.bundle_id.trim().is_empty() {
        bail!("bundle ID must not be empty");
    }
    if let Some(exp) = &req.expires {
        if parse_iso_date(exp).is_none() {
            bail!("invalid --expires date '{exp}' (expected ISO YYYY-MM-DD)");
        }
    }
    if !req.all && req.matches.is_empty() && req.kinds.is_empty() && req.req.is_none() {
        bail!(
            "specify at least one selector (--match <glob>, --kind <kind>, --req <pattern>, or --all)"
        );
    }
    if req.all && (!req.matches.is_empty() || !req.kinds.is_empty() || req.req.is_some()) {
        bail!(
            "--all cannot be combined with --match, --kind, or --req; omit --all to defer only the filtered findings"
        );
    }

    let spec = resolve_spec(repo_root, &load_spec(repo_root)?)?;
    let map = load_map(repo_root)?;
    let mut policy = load_policy(repo_root)?;
    let (ir_opt, mut report) = if req.req.is_some() {
        let cached = run_cached_analysis(repo_root, &spec, &map, &policy, true)?;
        (Some(cached.ir), cached.report)
    } else {
        let cached = run_cached_report_with_options(
            repo_root,
            &spec,
            &map,
            &policy,
            true,
            AnalyzeOptions::default(),
        )?;
        (None, cached.report)
    };

    let selected: Vec<String> = report
        .findings
        .iter()
        .filter(|f| !f.accepted && finding_matches_request(f, &req, ir_opt.as_ref(), &spec, &map))
        .map(|f| f.id.clone())
        .collect();

    if selected.is_empty() {
        bail!("no actionable findings matched the given selector(s)");
    }

    let mut findings = policy
        .deferred
        .iter()
        .find(|b| b.id == req.bundle_id)
        .map(|b| b.findings.clone())
        .unwrap_or_default();
    findings.extend(selected.iter().cloned());
    findings.sort();
    findings.dedup();

    policy.allowance = 0;
    policy.upsert_deferred(DeferredBundle {
        id: req.bundle_id.clone(),
        reason: req.reason,
        priority: req.priority,
        expires: req.expires.clone(),
        owner: req.owner,
        findings: findings.clone(),
    });
    let saved = save_policy(repo_root, &policy)?;
    update_cached_policy_report(repo_root, &policy, &mut report);

    Ok(DeferOutcome {
        saved: saved.display().to_string(),
        bundle_id: req.bundle_id,
        priority: req.priority.to_string(),
        expires: req.expires,
        matched_findings: selected.len(),
        finding_ids: findings,
    })
}

/// Remove resolved finding IDs from `deferred:` bundles (and drop empty bundles) so fixed
/// complexity stays fixed (`prune_preserves_passes_zero_allowance` in `Policy.lean`).
pub fn prune_policy(repo_root: &Path) -> Result<PruneOutcome> {
    let spec = resolve_spec(repo_root, &load_spec(repo_root)?)?;
    let map = load_map(repo_root)?;
    let mut policy = load_policy(repo_root)?;
    let mut report = run_cached_report_with_options(
        repo_root,
        &spec,
        &map,
        &policy,
        true,
        AnalyzeOptions::default(),
    )?
    .report;

    let live_ids: HashSet<&str> = report.findings.iter().map(|f| f.id.as_str()).collect();
    let (pruned_findings, removed_bundles) = policy.prune_resolved(&live_ids);
    let saved = save_policy(repo_root, &policy)?;
    update_cached_policy_report(repo_root, &policy, &mut report);

    Ok(PruneOutcome {
        saved: saved.display().to_string(),
        pruned_findings,
        removed_bundles,
        remaining_bundles: policy.deferred.len(),
    })
}

fn finding_matches_request(
    f: &CertifiedFinding,
    req: &DeferRequest,
    ir: Option<&ComplexityIr>,
    spec: &ResolvedSpec,
    map: &ComplexityMap,
) -> bool {
    if req.all {
        return true;
    }
    if !req.kinds.is_empty() && !matches_any_kind(f, &req.kinds) {
        return false;
    }
    if !req.matches.is_empty() && !matches_any_pattern(f, &req.matches) {
        return false;
    }
    if let Some(req_pat) = &req.req {
        let Some(ir) = ir else {
            return false;
        };
        if !matches_requirement(f, req_pat, ir, spec, map) {
            return false;
        }
    }
    true
}

fn matches_any_kind(f: &CertifiedFinding, kinds: &[String]) -> bool {
    let serde_kind = serde_json::to_value(f.kind)
        .ok()
        .and_then(|v| v.as_str().map(str::to_string))
        .unwrap_or_default();
    let id_prefix = f.id.split(':').next().unwrap_or("");
    kinds.iter().any(|k| {
        let norm = k.trim().to_ascii_lowercase();
        norm == serde_kind || norm == id_prefix || norm.replace('-', "_") == serde_kind
    })
}

fn matches_any_pattern(f: &CertifiedFinding, patterns: &[String]) -> bool {
    let file_part = f
        .node_id
        .split_once("::")
        .map_or(f.node_id.as_str(), |(file, _)| file);
    patterns.iter().any(|raw| {
        let pat = raw.trim().trim_end_matches('/');
        if pat.contains('*') {
            glob_matches(pat, &f.node_id)
                || glob_matches(pat, file_part)
                || glob_matches(pat, &f.id)
        } else {
            f.id == pat
                || f.node_id == pat
                || file_part == pat
                || file_part.starts_with(&format!("{pat}/"))
        }
    })
}

fn matches_requirement(
    f: &CertifiedFinding,
    req_pat: &str,
    ir: &ComplexityIr,
    spec: &ResolvedSpec,
    map: &ComplexityMap,
) -> bool {
    let pat = req_pat.trim().trim_end_matches(".*").trim_end_matches('*');
    if f.node_id == pat || f.node_id.starts_with(&format!("{pat}.")) {
        return true;
    }
    let tr = engine::trace_target(ir, spec, map, &f.node_id);
    tr.requirements.iter().any(|r| {
        r.requirement_id == pat || r.requirement_id.starts_with(&format!("{pat}."))
    })
}
