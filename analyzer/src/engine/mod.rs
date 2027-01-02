pub mod cohesion;
pub mod detect;
pub mod graph;
pub mod layout;
pub mod query;
pub mod topology;
pub mod trace;
pub mod traceability;
pub mod transform;
pub mod triage;
pub mod verification;

pub use cohesion::explain::explain_cohesion;
pub use cohesion::symbol::total_intra_module_colocation;
pub use graph::{
    arch_cost, multi_axis_cost, propagated_volatility, reachable_nodes,
    strongly_connected_components, unified_multi_axis_cost,
};
pub use topology::compute_dir_topology;
pub use transform::{
    bypass_reexports, inline_port, is_bypassable_reexporter, is_inlineable_port,
};
pub use query::{
    QUERY_TRACE_GUARD_LIMIT, query_requirements, query_symbols, query_symbols_guarded,
};
pub use trace::trace_target;
pub use triage::{TriageOptions, build_triage_report};

use crate::ir::map::{ComplexityMap, TraceMapping};
use crate::ir::schema::policy::{ComplexityPolicy, is_date_expired, today_iso_date};
use crate::ir::schema::spec::{ComplexitySpec, Requirement, ResolvedSpec};
use crate::engine::cohesion::dir_req::{
    detect_mixed_responsibility_directories, detect_mixed_responsibility_requirements,
};
use crate::engine::cohesion::symbol::detect_mixed_responsibility_modules;
use crate::engine::detect::{
    detect_complex_symbols, detect_cyclic_sccs, detect_dead_modules, detect_dead_symbols,
    detect_hybrid_reexports, detect_shallow_ports,
};
use crate::engine::layout::detect_over_fragmented_modules;
use crate::engine::layout::relocate::detect_misplaced_modules;
use crate::engine::traceability::{
    detect_orphaned_mappings, detect_retired_flags, detect_unmapped_requirements,
    detect_unmapped_targets_and_symbols,
};
use crate::engine::verification::analyze_test_stratum;
use crate::ir::{
    AnalysisReport, BoundaryExplanation, BoundaryVerdict, CertifiedFinding, ComplexityIr,
    DeferredBundleSummary, DiffReport, NodeRole, ParetoDiffVerdict, SpecContext,
};
use std::collections::{BTreeSet, HashMap, HashSet};

/// Options controlling scheduled policy evaluation (`Policy.lean`: `ScheduledPolicy`).
#[derive(Debug, Clone, Copy, Default)]
pub struct AnalyzeOptions<'a> {
    /// Override evaluation ISO date (`YYYY-MM-DD`); defaults to current UTC date.
    pub as_of: Option<&'a str>,
    /// Temporarily treat a specific deferred bundle as actionable to work through it.
    pub focus_bundle: Option<&'a str>,
}

/// Run the full certified analysis and evaluate `ComplexityPolicy` (`Policy.lean`).
pub fn analyze(
    ir: &ComplexityIr,
    spec: &ResolvedSpec,
    map: &ComplexityMap,
    policy: &ComplexityPolicy,
) -> AnalysisReport {
    analyze_with_options(ir, spec, map, policy, AnalyzeOptions::default())
}

/// Clone only the production stratum of `ir` for the sequential `ReductionChain`
/// (`analyze_test_stratum` reads `ir.test_nodes` / `ir.test_roots` directly from `&ir`).
fn clone_prod_ir(ir: &ComplexityIr) -> ComplexityIr {
    ComplexityIr {
        schema_version: ir.schema_version.clone(),
        root: ir.root.clone(),
        boundary_mode: ir.boundary_mode,
        confidence: ir.confidence,
        roots: ir.roots.clone(),
        ops_cost: ir.ops_cost,
        ignored_files: ir.ignored_files,
        nodes: ir.nodes.clone(),
        test_roots: Vec::new(),
        test_nodes: Vec::new(),
    }
}

/// Run the full certified analysis with explicit `AnalyzeOptions` (`as_of`, `focus_bundle`).
///
/// Findings are constructed along a sequential **composable `ReductionChain`** so savings
/// never double-count overlapping simplifications and obey exact Three-Way Debt Conservation:
/// `accepted_savings + deferred_savings + actionable_savings == total_certified_savings`.
pub fn analyze_with_options(
    ir: &ComplexityIr,
    spec: &ResolvedSpec,
    map: &ComplexityMap,
    policy: &ComplexityPolicy,
    opts: AnalyzeOptions<'_>,
) -> AnalysisReport {
    let resolved_map = map.resolve_for_roots(&ir.roots);
    let map = resolved_map.as_ref();
    let as_of = opts
        .as_of
        .map(str::to_string)
        .unwrap_or_else(today_iso_date);
    let initial_arch_cost = arch_cost(ir);
    let initial_colocation = total_intra_module_colocation(ir);
    let initial_structural_cost = initial_arch_cost.saturating_add(initial_colocation);
    let initial_axes = unified_multi_axis_cost(ir, initial_colocation);
    let initial_scalar = initial_axes.scalarize(&policy.axis_weights);
    let initial_reachable = reachable_nodes(ir);
    let effective = policy.resolve_effective_waivers(&as_of, opts.focus_bundle);
    let accepted_ids = &effective.all_active_ids;
    let mapped_targets: HashSet<&str> = map.mappings.iter().map(|m| m.target.as_str()).collect();

    let mut working = clone_prod_ir(ir);
    let mut findings: Vec<CertifiedFinding> = Vec::new();
    let mut protected_ports: Vec<String> = Vec::new();

    detect_dead_modules(
        &mut working,
        &initial_reachable,
        accepted_ids,
        ir.confidence,
        &mut findings,
    );
    detect_shallow_ports(
        &mut working,
        accepted_ids,
        ir.confidence,
        &mut findings,
        &mut protected_ports,
    );
    detect_hybrid_reexports(&mut working, accepted_ids, ir.confidence, &mut findings);
    detect_cyclic_sccs(&working, accepted_ids, ir.confidence, &mut findings);
    detect_dead_symbols(
        &working,
        &mapped_targets,
        accepted_ids,
        ir.confidence,
        &mut findings,
    );
    detect_complex_symbols(&working, policy, accepted_ids, &mut findings);
    let active_flags = detect_retired_flags(
        &working,
        spec,
        accepted_ids,
        ir.confidence,
        &mut findings,
    );
    detect_orphaned_mappings(
        &working,
        spec,
        map,
        accepted_ids,
        ir.confidence,
        &mut findings,
    );
    detect_unmapped_requirements(
        &working,
        spec,
        map,
        &active_flags,
        accepted_ids,
        ir.confidence,
        &mut findings,
    );
    detect_unmapped_targets_and_symbols(
        &working,
        spec,
        map,
        accepted_ids,
        ir.confidence,
        &mut findings,
    );
    detect_mixed_responsibility_modules(&working, spec, map, accepted_ids, &mut findings);
    detect_mixed_responsibility_directories(&working, spec, map, accepted_ids, &mut findings);
    detect_mixed_responsibility_requirements(&working, spec, map, accepted_ids, &mut findings);
    detect_over_fragmented_modules(&working, accepted_ids, &mut findings);
    detect_misplaced_modules(&working, accepted_ids, &mut findings);
    let live_test_count =
        analyze_test_stratum(ir, &initial_reachable, policy, accepted_ids, &mut findings);
    populate_finding_lines(ir, &mut findings);

    let dir_topology = compute_dir_topology(ir);

    let mut report = AnalysisReport {
        root: ir.root.clone(),
        boundary_mode: ir.boundary_mode,
        confidence: ir.confidence,
        node_count: ir.nodes.len(),
        reachable_count: initial_reachable.len(),
        test_node_count: ir.test_nodes.len(),
        live_test_count,
        ignored_files: ir.ignored_files,
        as_of: String::new(),
        total_arch_cost: initial_arch_cost,
        intra_colocation: initial_colocation,
        total_structural_cost: initial_structural_cost,
        axes: initial_axes,
        scalar_cost: initial_scalar,
        total_certified_savings: 0,
        accepted_savings: 0,
        deferred_savings: 0,
        actionable_savings: 0,
        allowance: policy.allowance,
        policy_violations: 0,
        actionable_policy_violations: 0,
        passes_policy: true,
        findings,
        deferred_bundles: Vec::new(),
        expired_bundles: Vec::new(),
        protected_ports,
        active_flags,
        dir_topology,
    };
    reapply_policy(&mut report, policy, &as_of, opts.focus_bundle);
    report
}

fn populate_finding_lines(ir: &ComplexityIr, findings: &mut [CertifiedFinding]) {
    let mut sym_line: HashMap<&str, usize> = HashMap::new();
    for node in ir.nodes.iter().chain(ir.test_nodes.iter()) {
        for sym in &node.symbols {
            if sym.line > 0 {
                sym_line.insert(sym.id.as_str(), sym.line);
            }
        }
    }
    for f in findings {
        if f.line.is_none() {
            if let Some(&line) = sym_line.get(f.node_id.as_str()) {
                f.line = Some(line);
            }
        }
    }
}

/// Re-apply policy waivers, deferred bundles, allowance, `as_of`, and `focus_bundle`
/// onto an existing `AnalysisReport` without re-running AST/graph detectors.
/// Valid whenever `ir`, `spec`, `map`, `max_cognitive`, `max_cyclomatic`, and `axis_weights`
/// are unchanged.
pub fn reapply_policy(
    report: &mut AnalysisReport,
    policy: &ComplexityPolicy,
    as_of: &str,
    focus_bundle: Option<&str>,
) {
    let effective = policy.resolve_effective_waivers(as_of, focus_bundle);
    for f in &mut report.findings {
        f.accepted = effective.all_active_ids.contains(f.id.as_str());
    }

    // Three-Way Debt Conservation (`ScheduledPolicy.three_way_debt_conservation` in `Policy.lean`):
    // certified extrinsic savings split cleanly into permanent waivers + active deferred + actionable.
    let total_certified_savings: u64 = report
        .findings
        .iter()
        .filter(|f| !f.kind.is_policy_check())
        .map(|f| f.savings)
        .sum();
    let accepted_savings: u64 = report
        .findings
        .iter()
        .filter(|f| {
            !f.kind.is_policy_check() && effective.permanent_active.contains(f.id.as_str())
        })
        .map(|f| f.savings)
        .sum();
    let deferred_savings: u64 = report
        .findings
        .iter()
        .filter(|f| {
            !f.kind.is_policy_check()
                && !effective.permanent_active.contains(f.id.as_str())
                && effective.deferred_active.contains_key(f.id.as_str())
        })
        .map(|f| f.savings)
        .sum();
    let actionable_savings: u64 = report
        .findings
        .iter()
        .filter(|f| !f.kind.is_policy_check() && !f.accepted)
        .map(|f| f.savings)
        .sum();
    debug_assert_eq!(
        accepted_savings + deferred_savings + actionable_savings,
        total_certified_savings
    );

    let policy_violations = report
        .findings
        .iter()
        .filter(|f| f.kind.is_policy_check())
        .count();
    let actionable_policy_violations = report
        .findings
        .iter()
        .filter(|f| f.kind.is_policy_check() && !f.accepted)
        .count();

    let deferred_bundles =
        summarize_deferred_bundles(policy, &report.findings, as_of, focus_bundle);
    let passes_policy = actionable_savings <= policy.allowance && actionable_policy_violations == 0;

    report.as_of = as_of.to_string();
    report.total_certified_savings = total_certified_savings;
    report.accepted_savings = accepted_savings;
    report.deferred_savings = deferred_savings;
    report.actionable_savings = actionable_savings;
    report.allowance = policy.allowance;
    report.policy_violations = policy_violations;
    report.actionable_policy_violations = actionable_policy_violations;
    report.passes_policy = passes_policy;
    report.deferred_bundles = deferred_bundles;
    report.expired_bundles = effective.expired_bundles;
}

fn summarize_deferred_bundles(
    policy: &ComplexityPolicy,
    findings: &[CertifiedFinding],
    as_of: &str,
    focus_bundle: Option<&str>,
) -> Vec<DeferredBundleSummary> {
    let by_id: HashMap<&str, &CertifiedFinding> =
        findings.iter().map(|f| (f.id.as_str(), f)).collect();
    policy
        .deferred
        .iter()
        .map(|b| {
            let expired = is_date_expired(b.expires.as_deref(), as_of);
            let focused = focus_bundle.is_some_and(|f| f == b.id);
            let mut active_count = 0usize;
            let mut certified_savings = 0u64;
            let mut policy_violations = 0usize;
            for fid in &b.findings {
                if let Some(f) = by_id.get(fid.as_str()) {
                    active_count += 1;
                    if f.kind.is_policy_check() {
                        policy_violations += 1;
                    } else {
                        certified_savings = certified_savings.saturating_add(f.savings);
                    }
                }
            }
            DeferredBundleSummary {
                id: b.id.clone(),
                reason: b.reason.clone(),
                priority: b.priority.to_string(),
                expires: b.expires.clone(),
                expired,
                focused,
                total_listed: b.findings.len(),
                active_count,
                stale_count: b.findings.len().saturating_sub(active_count),
                certified_savings,
                policy_violations,
                finding_ids: b.findings.clone(),
            }
        })
        .collect()
}

/// Inspect a single module/port and return its exact architectural metrics and verdict.
pub fn explain_boundary(ir: &ComplexityIr, node_id: &str) -> Option<BoundaryExplanation> {
    let node = ir.nodes.iter().find(|n| n.id == node_id)?;
    let eff_vol = propagated_volatility(ir);
    let active: HashSet<&str> = ir.nodes.iter().map(|n| n.id.as_str()).collect();

    let consumers_n = ir
        .nodes
        .iter()
        .filter(|u| u.id != node_id && u.deps.iter().any(|d| d == node_id))
        .count();
    let adapters_m = node
        .deps
        .iter()
        .filter(|d| active.contains(d.as_str()) && d.as_str() != node_id)
        .count();

    let current_arch_cost = arch_cost(ir);
    let prop_vol = eff_vol.get(node_id).copied().unwrap_or(node.volatility);

    if !node.protected_aspects.is_empty() {
        return Some(BoundaryExplanation {
            node_id: node.id.clone(),
            role: node.role,
            consumers_n,
            adapters_m,
            port_ceremony: node.impl_cost,
            port_surface: node.surface,
            port_volatility: node.volatility,
            propagated_volatility: prop_vol,
            leaky: node.leaky,
            protected_aspects: node.protected_aspects.clone(),
            current_arch_cost,
            inlined_arch_cost: None,
            verdict: BoundaryVerdict::ProtectedNonFunctional,
            explanation: format!(
                "Protected by non-functional boundary aspects ({:?}); functional-only inlining is disallowed.",
                node.protected_aspects
            ),
        });
    }

    if node.role == NodeRole::Schema {
        return Some(BoundaryExplanation {
            node_id: node.id.clone(),
            role: node.role,
            consumers_n,
            adapters_m,
            port_ceremony: node.impl_cost,
            port_surface: node.surface,
            port_volatility: node.volatility,
            propagated_volatility: prop_vol,
            leaky: node.leaky,
            protected_aspects: Vec::new(),
            current_arch_cost,
            inlined_arch_cost: None,
            verdict: BoundaryVerdict::DomainSchemaModule,
            explanation: format!(
                "Domain schema/type definition module (not a deletable forwarding port). N={consumers_n}, surface={}, vol={} (eff={prop_vol}), leaky={}.",
                node.surface, node.volatility, node.leaky
            ),
        });
    }

    if node.role != NodeRole::Port {
        return Some(BoundaryExplanation {
            node_id: node.id.clone(),
            role: node.role,
            consumers_n,
            adapters_m,
            port_ceremony: node.impl_cost,
            port_surface: node.surface,
            port_volatility: node.volatility,
            propagated_volatility: prop_vol,
            leaky: node.leaky,
            protected_aspects: Vec::new(),
            current_arch_cost,
            inlined_arch_cost: None,
            verdict: BoundaryVerdict::ConcreteModule,
            explanation: "Concrete module (not a pure forwarding port/interface).".to_string(),
        });
    }

    if !is_inlineable_port(ir, node_id) {
        return Some(BoundaryExplanation {
            node_id: node.id.clone(),
            role: node.role,
            consumers_n,
            adapters_m,
            port_ceremony: node.impl_cost,
            port_surface: node.surface,
            port_volatility: node.volatility,
            propagated_volatility: prop_vol,
            leaky: node.leaky,
            protected_aspects: Vec::new(),
            current_arch_cost,
            inlined_arch_cost: None,
            verdict: BoundaryVerdict::ProtectedHexagonalPort,
            explanation: "Port is an entry-point root or recursive boundary; protected from inlining."
                .to_string(),
        });
    }

    let inlined_cost = arch_cost(&inline_port(ir, node_id));
    if inlined_cost < current_arch_cost {
        let savings = current_arch_cost - inlined_cost;
        Some(BoundaryExplanation {
            node_id: node.id.clone(),
            role: node.role,
            consumers_n,
            adapters_m,
            port_ceremony: node.impl_cost,
            port_surface: node.surface,
            port_volatility: node.volatility,
            propagated_volatility: prop_vol,
            leaky: node.leaky,
            protected_aspects: Vec::new(),
            current_arch_cost,
            inlined_arch_cost: Some(inlined_cost),
            verdict: BoundaryVerdict::ShallowWrapperBloat,
            explanation: format!(
                "Inlining reduces arch_cost from {current_arch_cost} to {inlined_cost} (saves {savings}). N={consumers_n}, M={adapters_m}, ceremony={}, surface={}, leaky={}.",
                node.impl_cost, node.surface, node.leaky
            ),
        })
    } else {
        let delta = inlined_cost - current_arch_cost;
        Some(BoundaryExplanation {
            node_id: node.id.clone(),
            role: node.role,
            consumers_n,
            adapters_m,
            port_ceremony: node.impl_cost,
            port_surface: node.surface,
            port_volatility: node.volatility,
            propagated_volatility: prop_vol,
            leaky: node.leaky,
            protected_aspects: Vec::new(),
            current_arch_cost,
            inlined_arch_cost: Some(inlined_cost),
            verdict: BoundaryVerdict::ProtectedHexagonalPort,
            explanation: format!(
                "Justified architectural boundary: inlining would increase arch_cost by {delta} ({current_arch_cost} -> {inlined_cost}). N={consumers_n}, M={adapters_m}, surface={}, eff_vol={prop_vol}.",
                node.surface
            ),
        })
    }
}

/// Diff accounting between a base IR and head IR (`Delta.lean` + `MultiAxis.lean`).
#[allow(clippy::too_many_arguments)]
pub fn diff_irs(
    base_ir: &ComplexityIr,
    head_ir: &ComplexityIr,
    base_spec: &ResolvedSpec,
    head_spec: &ResolvedSpec,
    base_map: &ComplexityMap,
    head_map: &ComplexityMap,
    policy: &ComplexityPolicy,
) -> DiffReport {
    diff_irs_with_options(
        base_ir,
        head_ir,
        base_spec,
        head_spec,
        base_map,
        head_map,
        policy,
        AnalyzeOptions::default(),
    )
}

/// Diff accounting with explicit `AnalyzeOptions` (e.g., `--as-of YYYY-MM-DD`).
#[allow(clippy::too_many_arguments)]
pub fn diff_irs_with_options(
    base_ir: &ComplexityIr,
    head_ir: &ComplexityIr,
    base_spec: &ResolvedSpec,
    head_spec: &ResolvedSpec,
    base_map: &ComplexityMap,
    head_map: &ComplexityMap,
    policy: &ComplexityPolicy,
    opts: AnalyzeOptions<'_>,
) -> DiffReport {
    let base_report = analyze_with_options(base_ir, base_spec, base_map, policy, opts);
    let head_report = analyze_with_options(head_ir, head_spec, head_map, policy, opts);

    let pareto_verdict = if head_report.axes == base_report.axes {
        ParetoDiffVerdict::NoChange
    } else if head_report.axes.pareto_dominates(&base_report.axes) {
        ParetoDiffVerdict::ParetoImprovement
    } else if base_report.axes.pareto_dominates(&head_report.axes) {
        ParetoDiffVerdict::ParetoRegression
    } else {
        ParetoDiffVerdict::ComplexityShiftingTradeoff
    };

    let base_ids: HashSet<&str> = base_report
        .findings
        .iter()
        .map(|f| f.id.as_str())
        .collect();
    let head_ids: HashSet<&str> = head_report
        .findings
        .iter()
        .map(|f| f.id.as_str())
        .collect();

    let new_unwaived_finding_ids: Vec<String> = head_report
        .findings
        .iter()
        .filter(|f| !f.accepted && !base_ids.contains(f.id.as_str()))
        .map(|f| f.id.clone())
        .collect();

    let resolved_finding_ids: Vec<String> = base_report
        .findings
        .iter()
        .filter(|f| !head_ids.contains(f.id.as_str()))
        .map(|f| f.id.clone())
        .collect();

    DiffReport {
        base_arch_cost: base_report.total_arch_cost,
        head_arch_cost: head_report.total_arch_cost,
        arch_cost_delta: head_report.total_arch_cost as i64 - base_report.total_arch_cost as i64,
        base_colocation: base_report.intra_colocation,
        head_colocation: head_report.intra_colocation,
        base_structural_cost: base_report.total_structural_cost,
        head_structural_cost: head_report.total_structural_cost,
        structural_cost_delta: head_report.total_structural_cost as i64
            - base_report.total_structural_cost as i64,
        base_axes: base_report.axes,
        head_axes: head_report.axes,
        pareto_verdict,
        base_scalar_cost: base_report.scalar_cost,
        head_scalar_cost: head_report.scalar_cost,
        scalar_delta: head_report.scalar_cost as i64 - base_report.scalar_cost as i64,
        new_unwaived_finding_ids,
        resolved_finding_ids,
        as_of: head_report.as_of,
        expired_bundles: head_report.expired_bundles,
        head_passes_policy: head_report.passes_policy,
    }
}


pub fn extract_spec_context(ir: &ComplexityIr) -> SpecContext {
    let mut detected_flags = BTreeSet::new();
    let mut detected_ports = Vec::new();
    let mut high_volatility_modules = Vec::new();
    let mut protected_candidates = Vec::new();

    for n in &ir.nodes {
        for f in &n.flag_refs {
            detected_flags.insert(f.name.clone());
        }
        if n.role == NodeRole::Port {
            detected_ports.push(n.id.clone());
        }
        if n.volatility >= 3 {
            high_volatility_modules.push((n.id.clone(), n.volatility));
        }
        if !n.protected_aspects.is_empty() {
            protected_candidates.push((n.id.clone(), n.protected_aspects.clone()));
        }
    }

    let mut requirements: Vec<Requirement> = Vec::new();
    let mut mappings: Vec<TraceMapping> = Vec::new();

    // Draft pure requirements for detected flags (delete a requirement to retire its flag!)
    for f in &detected_flags {
        let req_id = format!("experiment.{f}");
        requirements.push(Requirement {
            id: req_id,
            summary: format!("Support runtime toggling for feature flag '{f}'"),
            protects: Vec::new(),
            volatility: None,
            flag: Some(f.clone()),
            verify: None,
        });
    }

    // Draft pure requirements for protected non-functional modules, mapped via map.yaml
    for (idx, (path, aspects)) in protected_candidates.iter().enumerate() {
        let req_id = format!("constraint.nonfunctional.{}", idx + 1);
        requirements.push(Requirement {
            id: req_id.clone(),
            summary: format!("Non-functional invariant ({aspects:?})"),
            protects: aspects.clone(),
            volatility: None,
            flag: None,
            verify: None,
        });
        mappings.push(TraceMapping {
            target: path.clone(),
            satisfies: vec![req_id],
        });
    }

    let draft_spec = ComplexitySpec {
        boundary_mode: Some(ir.boundary_mode),
        imports: Vec::new(),
        requirements,
    };
    let draft_projects =
        crate::extract::boundary::discover_nested_projects(std::path::Path::new(&ir.root), ir);
    let draft_map = ComplexityMap {
        entry_points: ir.roots.clone(),
        extra_entry_points: Vec::new(),
        test_paths: Vec::new(),
        projects: draft_projects,
        mappings,
        delegated: Vec::new(),
    };
    let draft_spec_yaml = serde_yaml::to_string(&draft_spec).unwrap_or_default();
    let draft_map_yaml = serde_yaml::to_string(&draft_map).unwrap_or_default();

    SpecContext {
        boundary_mode: ir.boundary_mode,
        inferred_entry_points: ir.roots.clone(),
        detected_flags,
        detected_ports,
        high_volatility_modules,
        protected_candidates,
        draft_spec_yaml,
        draft_map_yaml,
    }
}
