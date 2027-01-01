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
fn mcp_server_handles_initialize_list_and_analyze() {
    use code_complexity_analyzer::config::save_map;

    let dir = TempDir::new().unwrap();
    fs::write(dir.path().join("main.py"), "def main():\n    return 1\n").unwrap();
    save_spec(
        dir.path(),
        &ComplexitySpec {
            requirements: vec![Requirement {
                id: "app.main".to_string(),
                summary: "Run application entrypoint".to_string(),
                protects: vec![],
                volatility: None,
                flag: None,
                verify: None,
            }],
            ..Default::default()
        },
    )
    .unwrap();
    save_map(
        dir.path(),
        &ComplexityMap {
            entry_points: vec!["main.py".to_string()],
            extra_entry_points: vec![],
            test_paths: vec![],
            projects: vec![],
            mappings: vec![TraceMapping {
                target: "main.py::main".to_string(),
                satisfies: vec!["app.main".to_string()],
            }],
            delegated: vec![],
        },
    )
    .unwrap();
    save_policy(dir.path(), &ComplexityPolicy::default()).unwrap();

    let init = mcp::handle_request(json!(1), "initialize", &json!({}));
    assert!(init.error.is_none());
    assert!(init.result.is_some());

    let list = mcp::handle_request(json!(2), "tools/list", &json!({}));
    let tools = list.result.unwrap()["tools"].as_array().unwrap().len();
    assert_eq!(tools, 13);

    let call = mcp::handle_request(
        json!(3),
        "tools/call",
        &json!({
            "name": "analyze_repo",
            "arguments": { "path": dir.path().display().to_string() }
        }),
    );
    assert!(call.error.is_none());
    let text = call.result.unwrap()["content"][0]["text"]
        .as_str()
        .unwrap()
        .to_string();
    assert!(text.contains("\"passes_policy\": true"));

    let q_target = mcp::handle_request(
        json!(4),
        "tools/call",
        &json!({
            "name": "query_graph",
            "arguments": {
                "path": dir.path().display().to_string(),
                "target": "main"
            }
        }),
    );
    assert!(q_target.error.is_none());
    let q_text = q_target.result.unwrap()["content"][0]["text"]
        .as_str()
        .unwrap()
        .to_string();
    assert!(q_text.contains("\"app.main\""));

    let q_req = mcp::handle_request(
        json!(5),
        "tools/call",
        &json!({
            "name": "query_graph",
            "arguments": {
                "path": dir.path().display().to_string(),
                "req": "app.main"
            }
        }),
    );
    assert!(q_req.error.is_none());
    let rq_text = q_req.result.unwrap()["content"][0]["text"]
        .as_str()
        .unwrap()
        .to_string();
    assert!(rq_text.contains("\"main.py::main\""));

    let tr = mcp::handle_request(
        json!(6),
        "tools/call",
        &json!({
            "name": "trace_target",
            "arguments": {
                "path": dir.path().display().to_string(),
                "target": "main.py::main"
            }
        }),
    );
    assert!(tr.error.is_none());
    let tr_text = tr.result.unwrap()["content"][0]["text"]
        .as_str()
        .unwrap()
        .to_string();
    assert!(tr_text.contains("\"app.main\""));
}

#[test]
fn binary_blake3_cache_hits_on_unchanged_and_reparses_only_edited_file() {
    use code_complexity_analyzer::cache::{CacheHitKind, cache_path, run_cached_analysis};

    let dir = TempDir::new().unwrap();
    let root = dir.path();
    fs::create_dir_all(root.join("src")).unwrap();

    fs::write(
        root.join("src/a.ts"),
        "export function a(x: number) { return x + 1; }\n",
    )
    .unwrap();
    fs::write(
        root.join("src/b.ts"),
        "export function b(x: number) { return x * 2; }\n",
    )
    .unwrap();
    fs::write(
        root.join("src/index.ts"),
        "import { a } from \"./a\";\nimport { b } from \"./b\";\nexport function main() { return a(1) + b(2); }\n",
    )
    .unwrap();

    let spec = ResolvedSpec::default();
    let map = ComplexityMap::default();
    let policy = ComplexityPolicy::default();

    // 1. Cold run parses all 3 files and writes compact binary `.complexity/cache.cx`
    let cold = run_cached_analysis(root, &spec, &map, &policy, true).unwrap();
    assert_eq!(cold.cache_hit, CacheHitKind::Cold);
    assert_eq!(cold.parsed_files, 3);
    assert!(cache_path(root).exists());

    // 2. Unchanged second run -> Layer 3 FullHit (0 files parsed, instant!)
    let warm = run_cached_analysis(root, &spec, &map, &policy, true).unwrap();
    assert_eq!(warm.cache_hit, CacheHitKind::FullHit);
    assert_eq!(warm.parsed_files, 0);
    assert_eq!(warm.report.total_arch_cost, cold.report.total_arch_cost);

    // 3. Edit 1 file (`src/a.ts`) -> Layer 1 Incremental hit (only 1 of 3 files re-parsed!)
    fs::write(
        root.join("src/a.ts"),
        "export function a(x: number) { if (x > 0) { return x + 1; } return 0; }\n",
    )
    .unwrap();
    let inc = run_cached_analysis(root, &spec, &map, &policy, true).unwrap();
    assert_eq!(inc.cache_hit, CacheHitKind::Incremental);
    assert_eq!(inc.parsed_files, 1);
    assert!(inc.report.total_arch_cost > cold.report.total_arch_cost);

    // 4. Policy change (code unchanged!) -> invalidates FullHit, reuses ALL 3 cached ASTs (0 parsed!)
    let strict_policy = ComplexityPolicy {
        max_cognitive: 5,
        ..Default::default()
    };
    let cfg_changed = run_cached_analysis(root, &spec, &map, &strict_policy, true).unwrap();
    assert_eq!(cfg_changed.cache_hit, CacheHitKind::Incremental);
    assert_eq!(cfg_changed.parsed_files, 0);

    // 5. Running cached analysis on a subdirectory inside a configured parent must NOT
    //    litter `<subdir>/.complexity/cache.cx`.
    save_policy(root, &policy).unwrap();
    let sub = root.join("src");
    assert!(code_complexity_analyzer::cache::find_ancestor_config_root(&sub).is_some());
    let _ = run_cached_analysis(&sub, &spec, &map, &policy, true).unwrap();
    assert!(
        !sub.join(".complexity").exists(),
        "subdir run must not create stray nested .complexity/ directory"
    );
}

#[test]
fn explain_cohesion_returns_full_cluster_members_and_skills_guides_are_bundled() {
    use code_complexity_analyzer::ir::CohesionScope;
    use code_complexity_analyzer::skills;

    // 1. Verify bundled skills catalog & evergreen stub
    assert!(skills::SKILL_STUB_MD.contains("name: cx"));
    assert!(skills::SKILL_STUB_MD.contains("cx skills brownfield"));
    for name in ["overview", "specs", "findings", "brownfield"] {
        let g = skills::find_guide(name).expect("expected bundled guide");
        assert!(!g.content.trim().is_empty());
    }
    assert!(skills::find_guide("nonexistent").is_none());

    let install_dir = TempDir::new().unwrap();
    let installed = skills::install_skill_stub(install_dir.path(), false).unwrap();
    assert_eq!(
        fs::read_to_string(&installed).unwrap(),
        skills::SKILL_STUB_MD
    );

    // 2. Verify explain_cohesion returns complete cluster members (no 3-item truncation)
    let dir = TempDir::new().unwrap();
    let root = dir.path();
    fs::create_dir_all(root.join("src")).unwrap();

    let mut src = String::new();
    for (prefix, tag) in [("auth", "Auth"), ("billing", "Billing"), ("search", "Search")] {
        for i in 1..=5 {
            src.push_str(&format!(
                "function {prefix}Step{i}(a: boolean, b: boolean, c: boolean) {{\n  let n = 0;\n  if (a) {{ if (b) {{ if (c) {{ n += {i}; }} }} }}\n  if (b) {{ if (c) {{ n += 2; }} }}\n  return n;\n}}\n"
            ));
        }
        src.push_str(&format!(
            "export function run{tag}(a: boolean, b: boolean, c: boolean) {{\n  let r = {prefix}Step1(a,b,c) + {prefix}Step2(a,b,c) + {prefix}Step3(a,b,c) + {prefix}Step4(a,b,c) + {prefix}Step5(a,b,c);\n  if (a) {{ if (b) {{ r += 1; }} }}\n  return r;\n}}\n"
        ));
    }
    fs::write(root.join("src/mixed.ts"), src).unwrap();
    fs::write(
        root.join("src/index.ts"),
        "import { runAuth, runBilling, runSearch } from \"./mixed.ts\";\nexport function main() { return runAuth(true,true,true) + runBilling(true,true,true) + runSearch(true,true,true); }\n",
    )
    .unwrap();

    let spec = ResolvedSpec::default();
    let map = ComplexityMap::default();
    let ir = extract_repo(root, &spec, &map).unwrap();

    let exp = engine::explain_cohesion(&ir, &spec, &map, "src/mixed.ts")
        .expect("expected module cohesion explanation");
    assert_eq!(exp.scope, CohesionScope::Module);
    assert!(exp.is_mixed);
    assert!(exp.clusters.len() >= 2);
    let total_listed: usize = exp.clusters.iter().map(|c| c.members.len()).sum();
    assert_eq!(total_listed, 18, "all 18 symbols must be listed without truncation");

    let cohesive = engine::explain_cohesion(&ir, &spec, &map, "src/index.ts")
        .expect("expected cohesive module explanation");
    assert!(!cohesive.is_mixed);
    assert_eq!(cohesive.clusters.len(), 1);
}

#[test]
fn framed_cache_defer_prune_and_focus_avoid_reanalysis_and_preserve_full_hit() {
    use code_complexity_analyzer::cache::{CacheHitKind, run_cached_report_with_options};
    use code_complexity_analyzer::config::{DeferredPriority, load_policy, save_map, save_policy};
    use code_complexity_analyzer::engine::AnalyzeOptions;
    use code_complexity_analyzer::policy_ops::{DeferRequest, defer_findings, prune_policy};

    let dir = TempDir::new().unwrap();
    let root = dir.path();
    fs::create_dir_all(root.join("src")).unwrap();
    fs::write(
        root.join("src/index.ts"),
        "export function main(x: number) { if (x > 0) { return x + 1; } return 0; }\n",
    )
    .unwrap();
    fs::write(
        root.join("src/dead.ts"),
        "export function obsolete(x: number) { if (x > 0) { return x * 2; } return 1; }\n",
    )
    .unwrap();

    save_spec(root, &ComplexitySpec::default()).unwrap();
    save_map(root, &ComplexityMap::default()).unwrap();
    save_policy(root, &ComplexityPolicy::default()).unwrap();

    let spec = resolve_spec(root, &ComplexitySpec::default()).unwrap();
    let map = ComplexityMap::default();

    // 1. Defer the dead module finding -> updates cache.cx with the post-defer report_hash
    let deferred = defer_findings(
        root,
        DeferRequest {
            bundle_id: "legacy".to_string(),
            reason: "Cleanup next sprint".to_string(),
            priority: DeferredPriority::P2,
            expires: None,
            owner: None,
            matches: vec!["src/dead.ts".to_string()],
            kinds: vec![],
            req: None,
            all: false,
        },
    )
    .unwrap();
    assert_eq!(deferred.matched_findings, 1);

    let policy = load_policy(root).unwrap();
    // 2. Immediate default analyze after defer MUST be a FullHit (0 parsed, 0 detector re-runs)
    let after_defer = run_cached_report_with_options(
        root,
        &spec,
        &map,
        &policy,
        true,
        AnalyzeOptions::default(),
    )
    .unwrap();
    assert_eq!(after_defer.cache_hit, CacheHitKind::FullHit);
    assert!(after_defer.report.passes_policy);
    assert!(after_defer.report.deferred_savings > 0);

    // 3. Focused view (`--focus legacy`) re-applies policy without touching default cache entry
    let focused = run_cached_report_with_options(
        root,
        &spec,
        &map,
        &policy,
        true,
        AnalyzeOptions {
            as_of: None,
            focus_bundle: Some("legacy"),
        },
    )
    .unwrap();
    assert_eq!(focused.parsed_files, 0);
    assert!(!focused.report.passes_policy);
    assert!(focused.report.actionable_savings > 0);

    // Default view STILL hits FullHit after `--focus`!
    let still_full = run_cached_report_with_options(
        root,
        &spec,
        &map,
        &policy,
        true,
        AnalyzeOptions::default(),
    )
    .unwrap();
    assert_eq!(still_full.cache_hit, CacheHitKind::FullHit);
    assert!(still_full.report.passes_policy);

    // 4. Delete dead file, run `cx policy prune` -> immediate check MUST be FullHit!
    fs::remove_file(root.join("src/dead.ts")).unwrap();
    let pruned = prune_policy(root).unwrap();
    assert_eq!(pruned.pruned_findings, 1);
    assert_eq!(pruned.removed_bundles, 1);

    let policy_after_prune = load_policy(root).unwrap();
    let after_prune = run_cached_report_with_options(
        root,
        &spec,
        &map,
        &policy_after_prune,
        true,
        AnalyzeOptions::default(),
    )
    .unwrap();
    assert_eq!(after_prune.cache_hit, CacheHitKind::FullHit);
    assert!(after_prune.report.passes_policy);
    assert_eq!(after_prune.report.total_certified_savings, 0);
}

#[test]
fn triage_report_clusters_dead_subtrees_readability_buckets_and_hotspots() {
    use code_complexity_analyzer::config::{save_map, save_policy};
    use code_complexity_analyzer::engine::{TriageOptions, build_triage_report};
    use code_complexity_analyzer::ir::{AnomalyKind, TriageScope};

    let dir = TempDir::new().unwrap();
    let root = dir.path();
    fs::create_dir_all(root.join("src")).unwrap();
    fs::create_dir_all(root.join("sdk/pkg")).unwrap();

    fs::write(
        root.join("src/index.ts"),
        r#"
export function main(a: boolean, b: boolean, c: boolean, d: boolean, e: boolean) {
    let acc = 0;
    for (let i = 0; i < 4; i++) {
        if (a) {
            if (b) {
                if (c) {
                    if (d) {
                        if (e) { acc += i; }
                    }
                }
            }
        }
    }
    return acc;
}
"#,
    )
    .unwrap();

    // 4 unrooted SDK files -> should trigger DeadSubtreeCluster anomaly on `sdk/pkg/`
    for i in 1..=4 {
        fs::write(
            root.join(format!("sdk/pkg/mod{i}.ts")),
            format!("export function fn{i}(x: number) {{ if (x > 0) {{ return x + {i}; }} return 0; }}\n"),
        )
        .unwrap();
    }

    save_spec(root, &ComplexitySpec::default()).unwrap();
    save_map(
        root,
        &ComplexityMap {
            entry_points: vec!["src/index.ts".to_string()],
            ..Default::default()
        },
    )
    .unwrap();
    save_policy(
        root,
        &ComplexityPolicy {
            max_cognitive: 5,
            ..Default::default()
        },
    )
    .unwrap();

    let spec = resolve_spec(root, &ComplexitySpec::default()).unwrap();
    let map = code_complexity_analyzer::config::load_map(root).unwrap();
    let policy = code_complexity_analyzer::config::load_policy(root).unwrap();
    let ir = extract_repo(root, &spec, &map).unwrap();
    let report = engine::analyze(&ir, &spec, &map, &policy);
    let triage = build_triage_report(&report, &policy, TriageOptions::default());

    assert_eq!(triage.scope, TriageScope::Actionable);
    assert!(
        triage
            .anomalies
            .iter()
            .any(|a| a.kind == AnomalyKind::DeadSubtreeCluster && a.target == "sdk/pkg/" && a.count == 4),
        "expected DeadSubtreeCluster on sdk/pkg/, got: {:#?}",
        triage.anomalies
    );
    assert_eq!(triage.readability.total, 1);
    assert_eq!(triage.readability.prod, 1);
    assert!(!triage.domino_order.is_empty());
    assert!(
        triage
            .domain_matrix
            .iter()
            .any(|r| r.domain == "sdk" && r.dead_p0 == 4 && r.total == 4),
        "expected sdk row in domain_matrix: {:#?}",
        triage.domain_matrix
    );
    assert!(
        triage
            .domain_matrix
            .iter()
            .any(|r| r.domain == "src" && r.readability_p2 == 1 && r.total == 1),
        "expected src row in domain_matrix: {:#?}",
        triage.domain_matrix
    );

    // Also verify MCP `triage_findings` tool works end-to-end
    let mcp_resp = mcp::handle_request(
        json!(99),
        "tools/call",
        &json!({
            "name": "triage_findings",
            "arguments": { "path": root.display().to_string() }
        }),
    );
    assert!(mcp_resp.error.is_none());
    let text = mcp_resp.result.unwrap()["content"][0]["text"]
        .as_str()
        .unwrap()
        .to_string();
    assert!(text.contains("\"dead_subtree_cluster\""));
    assert!(text.contains("\"domain_matrix\""));
    assert!(text.contains("\"sdk/pkg/\""));
}

