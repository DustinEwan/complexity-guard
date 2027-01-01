#![allow(unused_imports)]
use code_complexity_analyzer::config::{
    AcceptedWaiver, ComplexityMap, ComplexityPolicy, ComplexitySpec, DelegatedRequirement,
    Requirement, ResolvedSpec, TraceMapping, resolve_spec, save_policy, save_spec,
};
use code_complexity_analyzer::engine;
use code_complexity_analyzer::extract::extract_repo;
use code_complexity_analyzer::ir::{
    BoundaryMode, BoundaryVerdict, ComplexityIr, Confidence, FindingKind, IrNode, Language,
    NodeRole, ParetoDiffVerdict,
};
use code_complexity_analyzer::mcp;
use serde_json::json;
use std::fs;
use tempfile::TempDir;

#[test]
fn dual_cognitive_and_cyclomatic_caps_block_both_spaghetti_and_flat_switch_gaming() {
    let dir = TempDir::new().unwrap();
    let root = dir.path();
    fs::create_dir_all(root.join("src")).unwrap();

    // 1. Clean 6-arm flat match -> cognitive=1, cyclomatic=7 -> PASSES (max_cognitive=6, max_cyclomatic=10)
    // 2. Deeply nested 4-level spaghetti -> cyclomatic=5 (under 10!) BUT cognitive=1+2+3+4=10 (>6) -> HighCognitive!
    // 3. Giant 12-arm flat match -> cognitive=1 (under 6!) BUT cyclomatic=13 (>10) -> HighCyclomatic!
    fs::write(
        root.join("src/main.rs"),
        r#"
pub fn clean_dispatch(k: u32) -> u32 {
    match k {
        1 => 10,
        2 => 20,
        3 => 30,
        4 => 40,
        5 => 50,
        _ => 0,
    }
}

pub fn nested_spaghetti(a: bool, b: bool, c: bool, d: bool) -> u32 {
    if a {
        if b {
            if c {
                if d {
                    return 1;
                }
            }
        }
    }
    0
}

pub fn giant_flat_match(k: u32) -> u32 {
    match k {
        1 => 1, 2 => 2, 3 => 3, 4 => 4, 5 => 5, 6 => 6,
        7 => 7, 8 => 8, 9 => 9, 10 => 10, 11 => 11, _ => 0,
    }
}

fn main() {
    let _ = clean_dispatch(1) + nested_spaghetti(true, true, true, true) + giant_flat_match(1);
}
"#,
    )
    .unwrap();

    let spec = ResolvedSpec::default();
    let map = ComplexityMap::default();
    let policy = ComplexityPolicy {
        max_cognitive: 6,
        max_cyclomatic: 10,
        ..Default::default()
    };

    let ir = extract_repo(root, &spec, &map).unwrap();
    let report = engine::analyze(&ir, &spec, &map, &policy);

    assert!(
        !report
            .findings
            .iter()
            .any(|f| f.node_id == "src/main.rs::clean_dispatch"),
        "clean 6-arm flat match must NOT be flagged: {report:#?}"
    );
    assert!(
        report.findings.iter().any(|f| {
            f.kind == FindingKind::HighCognitive && f.node_id == "src/main.rs::nested_spaghetti"
        }),
        "nested spaghetti must be caught by HighCognitive: {report:#?}"
    );
    assert!(
        report.findings.iter().any(|f| {
            f.kind == FindingKind::HighCyclomatic && f.node_id == "src/main.rs::giant_flat_match"
        }),
        "giant flat match must be caught by HighCyclomatic ceiling: {report:#?}"
    );
}

#[test]
fn structural_policy_checks_do_not_corrupt_certified_extrinsic_debt() {
    let dir = TempDir::new().unwrap();
    let root = dir.path();
    fs::create_dir_all(root.join("src")).unwrap();

    // A single reachable, mapped function exceeding cognitive cap (> 20) with ZERO dead code / ports / cycles.
    fs::write(
        root.join("src/index.ts"),
        r#"
export function deepNested(a: boolean, b: boolean, c: boolean, d: boolean, e: boolean) {
    let x = 0;
    if (a) {
        if (b) {
            if (c) {
                if (d) {
                    if (e) { x += 1; }
                }
            }
        }
    }
    if (b) {
        if (c) {
            if (d) { x += 2; }
        }
    }
    return x;
}
"#,
    )
    .unwrap();

    let spec = ResolvedSpec::default();
    let map = ComplexityMap::default();
    let policy = ComplexityPolicy::default();
    let ir = extract_repo(root, &spec, &map).unwrap();
    let report = engine::analyze(&ir, &spec, &map, &policy);

    // Epistemic separation (`CombinedPolicy.certified_debt_independent_of_style` in `Policy.lean`):
    // `HighCognitive` is tracked in `policy_violations`, NEVER corrupting `total_certified_savings`,
    // while still failing the gate (`passes_policy == false`) until waived!
    assert_eq!(report.total_certified_savings, 0);
    assert_eq!(report.actionable_savings, 0);
    assert_eq!(report.policy_violations, 1);
    assert_eq!(report.actionable_policy_violations, 1);
    assert!(!report.passes_policy);
}

#[test]
fn complexityignore_excludes_generated_files_and_reports_ignored_count() {
    let dir = TempDir::new().unwrap();
    let root = dir.path();
    fs::create_dir_all(root.join("src/generated")).unwrap();
    fs::create_dir_all(root.join("third_party")).unwrap();

    fs::write(
        root.join(".complexityignore"),
        "# Generated protobufs & vendored files (bare, leading-slash, and basename patterns)\nsrc/generated/**\n/third_party/**\n*_generated.ts\n",
    )
    .unwrap();
    fs::write(
        root.join("src/index.ts"),
        "export function main() { return 42; }\n",
    )
    .unwrap();
    fs::write(
        root.join("src/generated/proto.ts"),
        "export function generatedDead(a: boolean, b: boolean) { if (a) { if (b) { return 1; } } return 0; }\n",
    )
    .unwrap();
    fs::write(
        root.join("src/models_generated.ts"),
        "export function nestedGenDead(a: boolean) { if (a) { return 1; } return 0; }\n",
    )
    .unwrap();
    fs::write(
        root.join("third_party/lib.ts"),
        "export function vendoredDead(a: boolean) { if (a) { return 1; } return 0; }\n",
    )
    .unwrap();

    let spec = ResolvedSpec::default();
    let map = ComplexityMap::default();
    let policy = ComplexityPolicy::default();
    let ir = extract_repo(root, &spec, &map).unwrap();
    let report = engine::analyze(&ir, &spec, &map, &policy);

    assert_eq!(report.ignored_files, 3);
    assert_eq!(report.node_count, 1);
    assert!(report.passes_policy);
    assert!(report.findings.is_empty());
}

#[test]
fn scheduled_deferment_bundles_enforce_expiry_focus_three_way_conservation_and_prune() {
    use code_complexity_analyzer::config::{DeferredPriority, load_policy};
    use code_complexity_analyzer::engine::AnalyzeOptions;
    use code_complexity_analyzer::policy_ops::{self, DeferRequest};

    let dir = TempDir::new().unwrap();
    let root = dir.path();
    fs::create_dir_all(root.join("src/billing")).unwrap();
    fs::create_dir_all(root.join("src/legacy")).unwrap();

    fs::write(
        root.join("src/index.ts"),
        "export function main() { return 1; }\n",
    )
    .unwrap();
    fs::write(
        root.join("src/billing/deadBilling.ts"),
        "export function unusedBilling(x: number) { if (x > 0) { return x; } return 0; }\n",
    )
    .unwrap();
    fs::write(
        root.join("src/legacy/deadLegacy.ts"),
        "export function unusedLegacy(x: number) { if (x > 0) { return x + 1; } return 0; }\n",
    )
    .unwrap();

    // Defer billing and legacy into two separate dated bundles.
    let out1 = policy_ops::defer_findings(
        root,
        DeferRequest {
            bundle_id: "billing-cleanup".to_string(),
            reason: "Clean up legacy billing module".to_string(),
            priority: DeferredPriority::P1,
            expires: Some("2026-06-01".to_string()),
            owner: Some("@payments".to_string()),
            matches: vec!["src/billing/**".to_string()],
            kinds: vec![],
            req: None,
            all: false,
        },
    )
    .unwrap();
    assert_eq!(out1.matched_findings, 1);

    let out2 = policy_ops::defer_findings(
        root,
        DeferRequest {
            bundle_id: "legacy-cleanup".to_string(),
            reason: "Retire legacy folder".to_string(),
            priority: DeferredPriority::P3,
            expires: Some("2026-09-01".to_string()),
            owner: None,
            matches: vec!["src/legacy/**".to_string()],
            kinds: vec![],
            req: None,
            all: false,
        },
    )
    .unwrap();
    assert_eq!(out2.matched_findings, 1);

    let spec = ResolvedSpec::default();
    let map = ComplexityMap::default();
    let policy = load_policy(root).unwrap();
    let ir = extract_repo(root, &spec, &map).unwrap();

    // 1. Before expiry: both bundles active -> PASS, Three-Way Debt Conservation holds!
    let before = engine::analyze_with_options(
        &ir,
        &spec,
        &map,
        &policy,
        AnalyzeOptions {
            as_of: Some("2026-05-15"),
            focus_bundle: None,
        },
    );
    assert!(before.passes_policy);
    assert_eq!(before.actionable_savings, 0);
    assert!(before.deferred_savings > 0);
    assert_eq!(
        before.accepted_savings + before.deferred_savings + before.actionable_savings,
        before.total_certified_savings
    );
    assert!(before.expired_bundles.is_empty());

    // 2. Focus mode (`--focus billing-cleanup`): only billing-cleanup becomes actionable!
    let focused = engine::analyze_with_options(
        &ir,
        &spec,
        &map,
        &policy,
        AnalyzeOptions {
            as_of: Some("2026-05-15"),
            focus_bundle: Some("billing-cleanup"),
        },
    );
    assert!(!focused.passes_policy);
    assert!(focused.actionable_savings > 0);
    assert!(focused.deferred_savings > 0);
    assert_eq!(
        focused.accepted_savings + focused.deferred_savings + focused.actionable_savings,
        focused.total_certified_savings
    );

    // 3. Past billing-cleanup expiry (`2026-06-02 > 2026-06-01`): hard FAIL!
    let expired = engine::analyze_with_options(
        &ir,
        &spec,
        &map,
        &policy,
        AnalyzeOptions {
            as_of: Some("2026-06-02"),
            focus_bundle: None,
        },
    );
    assert!(!expired.passes_policy);
    assert_eq!(expired.expired_bundles, vec!["billing-cleanup".to_string()]);
    assert!(expired.actionable_savings > 0);

    // 4. Reject combining `--all` with scoped filters (`--match`/`--kind`/`--req`)
    let err = policy_ops::defer_findings(
        root,
        policy_ops::DeferRequest {
            bundle_id: "bad-combo".to_string(),
            reason: "Should fail".to_string(),
            priority: DeferredPriority::P2,
            expires: None,
            owner: None,
            matches: vec!["src/billing/**".to_string()],
            kinds: vec![],
            req: None,
            all: true,
        },
    )
    .unwrap_err()
    .to_string();
    assert!(err.contains("--all cannot be combined"), "unexpected error: {err}");

    // 5. Fix deadBilling.ts and run `policy_ops::prune_policy`: billing-cleanup removed!
    fs::remove_file(root.join("src/billing/deadBilling.ts")).unwrap();
    let pruned = policy_ops::prune_policy(root).unwrap();
    assert_eq!(pruned.pruned_findings, 1);
    assert_eq!(pruned.removed_bundles, 1);
    assert_eq!(pruned.remaining_bundles, 1);
    assert!(
        code_complexity_analyzer::cache::cache_path(root).exists(),
        "policy defer/prune should populate and reuse .complexity/cache.cx"
    );

    let after_policy = load_policy(root).unwrap();
    let after_ir = extract_repo(root, &spec, &map).unwrap();
    let after = engine::analyze_with_options(
        &after_ir,
        &spec,
        &map,
        &after_policy,
        AnalyzeOptions {
            as_of: Some("2026-06-02"),
            focus_bundle: None,
        },
    );
    assert!(after.passes_policy);
    assert!(after.expired_bundles.is_empty());
}

#[test]
fn strict_yaml_rejects_unknown_fields_and_invalid_dates() {
    use code_complexity_analyzer::config::{load_map, load_policy, load_spec};

    let dir = TempDir::new().unwrap();
    let root = dir.path();
    fs::create_dir_all(root.join(".complexity")).unwrap();

    // 1. Unknown typo field in spec.yaml
    fs::write(
        root.join(".complexity/spec.yaml"),
        "requirements:\n  - id: core.run\n    summary: Run app\n    volatilty: 5\n",
    )
    .unwrap();
    let spec_err = format!("{:#}", load_spec(root).unwrap_err());
    assert!(
        spec_err.contains("volatilty") || spec_err.contains("unknown field"),
        "expected unknown field error in spec.yaml, got: {spec_err}"
    );

    // 2. Unknown typo field in map.yaml
    fs::write(
        root.join(".complexity/map.yaml"),
        "entry_point: [src/index.ts]\nmappings: []\n",
    )
    .unwrap();
    let map_err = format!("{:#}", load_map(root).unwrap_err());
    assert!(
        map_err.contains("entry_point") || map_err.contains("unknown field"),
        "expected unknown field error in map.yaml, got: {map_err}"
    );

    // 3. Unknown typo field in policy.yaml
    fs::write(
        root.join(".complexity/policy.yaml"),
        "allowance: 0\nmax_cognative: 15\n",
    )
    .unwrap();
    let pol_err = format!("{:#}", load_policy(root).unwrap_err());
    assert!(
        pol_err.contains("max_cognative") || pol_err.contains("unknown field"),
        "expected unknown field error in policy.yaml, got: {pol_err}"
    );

    // 4. Malformed YYYY-MM-DD date on deferred bundle
    fs::write(
        root.join(".complexity/policy.yaml"),
        "allowance: 0\ndeferred:\n  - id: bad-date\n    reason: test\n    priority: p2\n    expires: \"2026-13-99\"\n    findings: [dead:src/a.ts]\n",
    )
    .unwrap();
    let date_err = format!("{:#}", load_policy(root).unwrap_err());
    assert!(
        date_err.contains("2026-13-99") && date_err.contains("YYYY-MM-DD"),
        "expected invalid date error in policy.yaml, got: {date_err}"
    );

    // 5. Valid policy with max_test_cognitive / max_test_cyclomatic and valid expiry parses cleanly
    fs::write(
        root.join(".complexity/policy.yaml"),
        "allowance: 0\nmax_cognitive: 20\nmax_test_cognitive: 30\nmax_test_cyclomatic: 25\ndeferred:\n  - id: good-date\n    reason: test\n    priority: p2\n    expires: \"2026-12-31\"\n    findings: [dead:src/a.ts]\n",
    )
    .unwrap();
    let ok = load_policy(root).unwrap();
    assert_eq!(ok.effective_test_max_cognitive(), 30);
    assert_eq!(ok.effective_test_max_cyclomatic(), 25);
}

#[test]
fn separate_test_readability_caps_allow_higher_test_threshold_without_relaxing_prod() {
    let dir = TempDir::new().unwrap();
    let root = dir.path();
    fs::create_dir_all(root.join("src")).unwrap();

    // Production function with cognitive = 10 (exceeds max_cognitive = 6)
    fs::write(
        root.join("src/index.ts"),
        r#"
export function complexProd(a: boolean, b: boolean, c: boolean, d: boolean): number {
    if (a) {
        if (b) {
            if (c) {
                if (d) {
                    return 1;
                }
            }
        }
    }
    return 0;
}
"#,
    )
    .unwrap();

    // Test file with cognitive = 10 (exceeds prod cap 6, but within test cap 20)
    fs::write(
        root.join("src/index.test.ts"),
        r#"
import { complexProd } from "./index";
export function testComplexScenario(a: boolean, b: boolean, c: boolean, d: boolean): number {
    if (a) {
        if (b) {
            if (c) {
                if (d) {
                    return complexProd(a, b, c, d);
                }
            }
        }
    }
    return 0;
}
"#,
    )
    .unwrap();

    let spec = ResolvedSpec::default();
    let map = ComplexityMap::default();
    let ir = extract_repo(root, &spec, &map).unwrap();

    // 1. Default policy (no test override): both prod and test inherit max_cognitive=6 -> both flagged
    let strict_both = ComplexityPolicy {
        max_cognitive: 6,
        ..Default::default()
    };
    let rep_both = engine::analyze(&ir, &spec, &map, &strict_both);
    assert!(
        rep_both
            .findings
            .iter()
            .any(|f| f.kind == FindingKind::HighCognitive && f.node_id == "src/index.ts::complexProd"),
        "prod fn must be flagged: {rep_both:#?}"
    );
    assert!(
        rep_both
            .findings
            .iter()
            .any(|f| f.kind == FindingKind::HighCognitive
                && f.node_id == "src/index.test.ts::testComplexScenario"),
        "test fn must be flagged when no test override is set: {rep_both:#?}"
    );

    // 2. With max_test_cognitive=20: prod is STILL flagged, test passes cleanly!
    let split_caps = ComplexityPolicy {
        max_cognitive: 6,
        max_test_cognitive: Some(20),
        ..Default::default()
    };
    let rep_split = engine::analyze(&ir, &spec, &map, &split_caps);
    assert!(
        rep_split
            .findings
            .iter()
            .any(|f| f.kind == FindingKind::HighCognitive && f.node_id == "src/index.ts::complexProd"),
        "prod fn must STILL be flagged with max_test_cognitive set: {rep_split:#?}"
    );
    assert!(
        !rep_split
            .findings
            .iter()
            .any(|f| f.node_id == "src/index.test.ts::testComplexScenario"),
        "test fn must NOT be flagged under max_test_cognitive=20: {rep_split:#?}"
    );
}









