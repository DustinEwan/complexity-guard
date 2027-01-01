use code_complexity_analyzer::config::{
    ComplexityMap, ComplexityPolicy, ComplexitySpec, load_map, load_policy, resolve_spec, save_map,
    save_policy, save_spec,
};
use code_complexity_analyzer::engine::{self, TriageOptions, build_triage_report};
use code_complexity_analyzer::extract::extract_repo;
use code_complexity_analyzer::ir::{AnomalyKind, TriageScope};
use code_complexity_analyzer::mcp;
use serde_json::json;
use std::fs;
use tempfile::TempDir;

#[test]
fn triage_report_clusters_dead_subtrees_readability_buckets_and_hotspots() {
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
            format!(
                "export function fn{i}(x: number) {{ if (x > 0) {{ return x + {i}; }} return 0; }}\n"
            ),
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
    let map = load_map(root).unwrap();
    let policy = load_policy(root).unwrap();
    let ir = extract_repo(root, &spec, &map).unwrap();
    let report = engine::analyze(&ir, &spec, &map, &policy);
    let triage = build_triage_report(&report, &policy, TriageOptions::default());

    assert_eq!(triage.scope, TriageScope::Actionable);
    assert!(
        triage.anomalies.iter().any(|a| {
            a.kind == AnomalyKind::DeadSubtreeCluster && a.target == "sdk/pkg/" && a.count == 4
        }),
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
    assert!(text.contains("\"bottom_up_directories\""));
    assert!(text.contains("\"sdk/pkg/\""));
}

#[test]
fn triage_bottom_up_topology_orders_leaves_before_callers_and_tests_last() {
    let dir = TempDir::new().unwrap();
    let root = dir.path();
    for sub in ["internal/util", "core/engine", "internal/app", "test/conformance"] {
        fs::create_dir_all(root.join(sub)).unwrap();
    }

    let complex_body = r#"
    let acc = 0;
    for (let i = 0; i < 3; i++) {
        if (a) {
            if (b) {
                if (c) {
                    if (d) { acc += i; }
                }
            }
        }
    }
    return acc;
"#;

    // L0 leaf inside `internal/` with 2 readability findings (more than `test/conformance`)
    fs::write(
        root.join("internal/util/fmt.ts"),
        format!(
            "export function fmtA(a: boolean, b: boolean, c: boolean, d: boolean) {{{complex_body}}}\n\
             export function fmtB(a: boolean, b: boolean, c: boolean, d: boolean) {{{complex_body}}}\n"
        ),
    )
    .unwrap();

    // Co-located test in L0 leaf that imports upper-layer `internal/app/main.ts` — must NOT create
    // a fake production cycle collapsing `internal/util` into L2!
    fs::write(
        root.join("internal/util/fmt.test.ts"),
        "import { main } from '../app/main';\nexport function testRoundTrip() { return main(true, false, false, false); }\n",
    )
    .unwrap();

    // L1 core imports L0 leaf
    fs::write(
        root.join("core/engine/run.ts"),
        format!(
            "import {{ fmtA, fmtB }} from '../../internal/util/fmt';\n\
             export function runEngine(a: boolean, b: boolean, c: boolean, d: boolean) {{\n\
                 const base = fmtA(a, b, c, d) + fmtB(a, b, c, d);\n\
                 {complex_body}\n\
             }}\n"
        ),
    )
    .unwrap();

    // L2 app inside `internal/` imports L1 core + L0 leaf (proves `internal/` splits cleanly by dir)
    fs::write(
        root.join("internal/app/main.ts"),
        format!(
            "import {{ fmtA }} from '../util/fmt';\n\
             import {{ runEngine }} from '../../core/engine/run';\n\
             export function main(a: boolean, b: boolean, c: boolean, d: boolean) {{\n\
                 const x = fmtA(a, b, c, d) + runEngine(a, b, c, d);\n\
                 if (x < 0) {{ return 0; }}\n\
                 {complex_body}\n\
             }}\n"
        ),
    )
    .unwrap();

    // Pure-test directory with just 1 finding — would sort first by size, must sort LAST bottom-up
    fs::write(
        root.join("test/conformance/suite.test.ts"),
        format!(
            "import {{ runEngine }} from '../../core/engine/run';\n\
             export function testEngine(a: boolean, b: boolean, c: boolean, d: boolean) {{\n\
                 const x = runEngine(a, b, c, d);\n\
                 if (x < 0) {{ return 0; }}\n\
                 {complex_body}\n\
             }}\n"
        ),
    )
    .unwrap();

    save_spec(root, &ComplexitySpec::default()).unwrap();
    save_map(
        root,
        &ComplexityMap {
            entry_points: vec!["internal/app/main.ts".to_string()],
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
    let map = load_map(root).unwrap();
    let policy = load_policy(root).unwrap();
    let ir = extract_repo(root, &spec, &map).unwrap();
    let report = engine::analyze(&ir, &spec, &map, &policy);
    let triage = build_triage_report(&report, &policy, TriageOptions::default());

    let ordered_dirs: Vec<&str> = triage
        .bottom_up_directories
        .iter()
        .map(|b| b.target.as_str())
        .collect();
    assert_eq!(
        ordered_dirs,
        vec!["internal/util", "core/engine", "internal/app", "test/conformance"],
        "expected strict bottom-up directory order (L0 -> L1 -> L2 -> test), got: {:#?}",
        triage.bottom_up_directories
    );
    assert_eq!(triage.bottom_up_directories[0].layer, Some(0));
    assert_eq!(triage.bottom_up_directories[0].inbound_dirs, 2);
    assert_eq!(triage.bottom_up_directories[1].layer, Some(1));
    assert_eq!(triage.bottom_up_directories[1].inbound_dirs, 2);
    assert_eq!(triage.bottom_up_directories[2].layer, Some(2));
    assert_eq!(triage.bottom_up_directories[2].inbound_dirs, 1);
    assert!(triage.bottom_up_directories[3].is_test_only);
    assert_eq!(triage.bottom_up_directories[3].layer, Some(3));

    // Domain matrix should reflect `internal` spanning L0..L2 and `test` strictly last
    let internal_row = triage
        .domain_matrix
        .iter()
        .find(|r| r.domain == "internal")
        .expect("internal domain row");
    assert_eq!((internal_row.min_layer, internal_row.max_layer), (0, 2));
    assert!(!internal_row.is_test_only);
    assert_eq!(
        triage
            .domain_matrix
            .last()
            .map(|r| (r.domain.as_str(), r.is_test_only)),
        Some(("test", true))
    );
}

#[test]
fn triage_bottom_up_topology_condenses_directory_cycles_cleanly() {
    let dir = TempDir::new().unwrap();
    let root = dir.path();
    for sub in ["leaf", "cyc_a", "cyc_b", "app"] {
        fs::create_dir_all(root.join(sub)).unwrap();
    }

    fs::write(root.join("leaf/base.ts"), "export function base() { return 1; }\n").unwrap();
    fs::write(
        root.join("cyc_a/a.ts"),
        "import { base } from '../leaf/base';\nimport { b } from '../cyc_b/b';\nexport function a() { return base() + (b ? 1 : 0); }\n",
    )
    .unwrap();
    fs::write(
        root.join("cyc_b/b.ts"),
        "import { a } from '../cyc_a/a';\nexport function b() { return a ? 2 : 0; }\n",
    )
    .unwrap();
    fs::write(
        root.join("app/main.ts"),
        "import { a } from '../cyc_a/a';\nexport function main() { return a(); }\n",
    )
    .unwrap();

    save_spec(root, &ComplexitySpec::default()).unwrap();
    save_map(
        root,
        &ComplexityMap {
            entry_points: vec!["app/main.ts".to_string()],
            ..Default::default()
        },
    )
    .unwrap();
    save_policy(root, &ComplexityPolicy::default()).unwrap();

    let spec = resolve_spec(root, &ComplexitySpec::default()).unwrap();
    let map = load_map(root).unwrap();
    let policy = load_policy(root).unwrap();
    let ir = extract_repo(root, &spec, &map).unwrap();
    let report = engine::analyze(&ir, &spec, &map, &policy);

    let layer_of = |d: &str| {
        report
            .dir_topology
            .iter()
            .find(|t| t.dir == d)
            .map(|t| t.layer)
            .unwrap()
    };
    assert_eq!(layer_of("leaf"), 0);
    assert_eq!(layer_of("cyc_a"), 1);
    assert_eq!(layer_of("cyc_b"), 1);
    assert_eq!(layer_of("app"), 2);
}
