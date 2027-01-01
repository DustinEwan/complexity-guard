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
fn rust_ir_verified_end_to_end_by_native_lean_cx_verify_binary() {
    use code_complexity_analyzer::lean_verify::{find_verifier_bin, verify_ir_with_lean};

    // Only run the subprocess verification if `formal/.lake/build/bin/cx-verify` has been built.
    let Ok(verifier_bin) = find_verifier_bin(None) else {
        return;
    };

    let dir = TempDir::new().unwrap();
    let root = dir.path();
    fs::create_dir_all(root.join("src")).unwrap();

    // Wide Postgres adapter + deep Hexagonal port (3 services) + shallow 1:1 mirror + dead module!
    fs::write(
        root.join("src/postgres.ts"),
        r#"
export interface PgCfg { a: string; b: number; c: boolean; d: string; e: number; f: boolean; }
export function query(sql: string, p1: any, p2: any, p3: any, p4: any): any {
    if (sql) { return p1; }
    return p2;
}
"#,
    )
    .unwrap();
    fs::write(
        root.join("src/bookPort.ts"),
        "import { query } from \"./postgres\";\nexport interface BookPort { find(id: string): void; }\n",
    )
    .unwrap();
    for i in 1..=3 {
        fs::write(
            root.join(format!("src/service{i}.ts")),
            "import { BookPort } from \"./bookPort\";\nexport function run(p: BookPort) { if (p) { p.find(\"1\"); } }\n",
        )
        .unwrap();
    }
    fs::write(
        root.join("src/helper.ts"),
        "export function fmt(x: string): string { if (x) { return x; } return \"\"; }\n",
    )
    .unwrap();
    fs::write(
        root.join("src/shallowMirror.ts"),
        "import { fmt } from \"./helper\";\nexport interface IHelper { a(x: string): string; b(x: string): string; c(x: string): string; }\n",
    )
    .unwrap();
    fs::write(
        root.join("src/deadLegacy.ts"),
        "export function oldXml(x: string) { if (x) { return x; } return \"\"; }\n",
    )
    .unwrap();
    fs::write(
        root.join("src/index.ts"),
        r#"
import { run as r1 } from "./service1";
import { run as r2 } from "./service2";
import { run as r3 } from "./service3";
import { IHelper } from "./shallowMirror";
export function main(h: IHelper) { if (h) { console.log(r1, r2, r3); } }
"#,
    )
    .unwrap();

    let raw_spec = ComplexitySpec {
        requirements: vec![Requirement {
            id: "storage.swappable".to_string(),
            summary: "Swappable storage adapter".to_string(),
            protects: vec![],
            volatility: Some(8),
            flag: None,
            verify: None,
        }],
        ..Default::default()
    };
    let map = ComplexityMap {
        entry_points: vec!["src/index.ts".to_string()],
        extra_entry_points: vec![],
        mappings: vec![TraceMapping {
            target: "src/postgres.ts".to_string(),
            satisfies: vec!["storage.swappable".to_string()],
        }],
        delegated: vec![],
        test_paths: vec![],
    projects: vec![],
    };
    let spec = resolve_spec(root, &raw_spec).unwrap();
    let ir = extract_repo(root, &spec, &map).unwrap();

    let rust_arch_cost = engine::arch_cost(&ir);
    let lean_report = verify_ir_with_lean(&ir, &verifier_bin).unwrap();

    assert_eq!(lean_report.verifier, "lean4-cx-verify");
    assert_eq!(lean_report.arch_cost, rust_arch_cost);
    assert_eq!(lean_report.verified_dead_nodes, vec!["src/deadLegacy.ts"]);
    assert!(lean_report.verified_dead_weight > 0);
    assert!(
        lean_report
            .verified_shallow_ports
            .iter()
            .any(|p| p.node_id == "src/shallowMirror.ts" && p.savings > 0),
        "Lean verifier must certify shallowMirror.ts as shallow port: {lean_report:#?}"
    );
    assert!(
        lean_report
            .verified_protected_ports
            .iter()
            .any(|p| p.node_id == "src/bookPort.ts"),
        "Lean verifier must protect justified Hexagonal bookPort.ts: {lean_report:#?}"
    );
}

#[test]
fn differential_lean_conformance_matches_rust_on_schema_dirs_and_stratified_tests() {
    let Ok(bin) = code_complexity_analyzer::lean_verify::find_verifier_bin(None) else {
        if std::env::var_os("CX_REQUIRE_LEAN_VERIFY").is_some() {
            panic!("cx-verify must be built via `cd formal && lake build cx-verify`");
        }
        return;
    };

    let dir = TempDir::new().unwrap();
    let root = dir.path();
    fs::create_dir_all(root.join("ports")).unwrap();
    fs::create_dir_all(root.join("adapters")).unwrap();
    fs::create_dir_all(root.join("tests")).unwrap();

    // Pure zero-cognitive schema/port directory spanning two disjoint domains (billing + auth).
    // Verifies canonical `module_exposure = cognitive + surface + eff_volatility` matches Lean!
    fs::write(
        root.join("ports/billing.ts"),
        r#"
export interface BillingInvoice { id: string; amount: number; currency: string; status: string; createdAt: string; }
export interface BillingCheckout { sessionId: string; planId: string; orgId: string; url: string; expiresAt: string; }
export interface BillingGateway { createCheckout(c: BillingCheckout): Promise<BillingInvoice>; refund(id: string): Promise<void>; }
"#,
    )
    .unwrap();
    fs::write(
        root.join("ports/auth.ts"),
        r#"
export interface SessionToken { token: string; userId: string; orgId: string; expiresAt: string; scopes: string[]; }
export interface OidcClaims { sub: string; email: string; issuer: string; audience: string; nonce: string; }
export interface AuthProvider { verify(t: SessionToken): Promise<OidcClaims>; revoke(id: string): Promise<void>; }
"#,
    )
    .unwrap();

    for i in 1..=5 {
        fs::write(
            root.join(format!("adapters/billing_handler_{i}.ts")),
            format!(
                "import type {{ BillingGateway }} from '../ports/billing';\nexport function handleBilling{i}(g: BillingGateway) {{ if (g) {{ return {i}; }} return 0; }}\n"
            ),
        )
        .unwrap();
        fs::write(
            root.join(format!("adapters/auth_handler_{i}.ts")),
            format!(
                "import type {{ AuthProvider }} from '../ports/auth';\nexport function handleAuth{i}(p: AuthProvider) {{ if (p) {{ return {i}; }} return 0; }}\n"
            ),
        )
        .unwrap();
    }
    fs::write(
        root.join("adapters/dead_adapter.ts"),
        "export function deadLogic(x: number) { if (x > 0) { return x * 2; } return 0; }\n",
    )
    .unwrap();
    fs::write(
        root.join("index.ts"),
        r#"
import { handleBilling1 } from './adapters/billing_handler_1';
import { handleBilling2 } from './adapters/billing_handler_2';
import { handleBilling3 } from './adapters/billing_handler_3';
import { handleBilling4 } from './adapters/billing_handler_4';
import { handleBilling5 } from './adapters/billing_handler_5';
import { handleAuth1 } from './adapters/auth_handler_1';
import { handleAuth2 } from './adapters/auth_handler_2';
import { handleAuth3 } from './adapters/auth_handler_3';
import { handleAuth4 } from './adapters/auth_handler_4';
import { handleAuth5 } from './adapters/auth_handler_5';
export function main(g: any, p: any) {
  return [handleBilling1(g), handleBilling2(g), handleBilling3(g), handleBilling4(g), handleBilling5(g),
          handleAuth1(p), handleAuth2(p), handleAuth3(p), handleAuth4(p), handleAuth5(p)];
}
"#,
    )
    .unwrap();

    // Stratified tests: live suite + live helper, orphaned suite + orphaned helper, unused helper
    fs::write(root.join("tests/live_helper.ts"), "export function mk() { return 1; }\n").unwrap();
    fs::write(
        root.join("tests/billing.test.ts"),
        "import { handleBilling1 } from '../adapters/billing_handler_1';\nimport { mk } from './live_helper';\nexport function testBilling() { return handleBilling1(mk() as any); }\n",
    )
    .unwrap();
    fs::write(root.join("tests/orph_helper.ts"), "export function bad() { return 2; }\n").unwrap();
    fs::write(
        root.join("tests/dead.test.ts"),
        "import { deadLogic } from '../adapters/dead_adapter';\nimport { bad } from './orph_helper';\nexport function testDead() { return deadLogic(bad()); }\n",
    )
    .unwrap();
    fs::write(root.join("tests/unused_helper.ts"), "export function ghost() { return 3; }\n").unwrap();

    let spec = ResolvedSpec::default();
    let map = ComplexityMap::default();
    let policy = ComplexityPolicy::default();
    let ir = extract_repo(root, &spec, &map).unwrap();
    let rust_report = engine::analyze(&ir, &spec, &map, &policy);
    let lean_report = code_complexity_analyzer::lean_verify::verify_ir_with_lean(&ir, &bin).unwrap();

    // 1. Exact production Cost & Reachability conformance
    assert_eq!(rust_report.node_count, lean_report.node_count);
    assert_eq!(rust_report.reachable_count, lean_report.reachable_count);
    assert_eq!(rust_report.total_arch_cost, lean_report.arch_cost);
    assert_eq!(lean_report.verified_dead_nodes, vec!["adapters/dead_adapter.ts"]);

    // 2. Exact Directory Cohesion PartitionGraph conformance (including zero-cognitive `ports/`!)
    let ports_lean = lean_report
        .verified_directory_colocations
        .iter()
        .find(|d| d.dir == "ports")
        .expect("expected Lean directory colocation for ports/");
    assert!(
        ports_lean.trivial_colocation > 0,
        "schema-only ports/ directory must have strictly positive surface-based colocation"
    );
    for lean_dir in &lean_report.verified_directory_colocations {
        let rust_expl = engine::explain_cohesion(&ir, &spec, &map, &lean_dir.dir)
            .expect("Rust explain_cohesion must resolve directory");
        assert_eq!(
            rust_expl.trivial_cost, lean_dir.trivial_colocation,
            "Rust vs Lean PartitionGraph trivial_colocation mismatch for directory '{}'",
            lean_dir.dir
        );
    }

    // 3. Exact StratifiedSystem test verification conformance
    assert_eq!(rust_report.test_node_count, lean_report.test_node_count);
    assert_eq!(rust_report.live_test_count, lean_report.live_test_count);
    let mut rust_orphaned: Vec<String> = rust_report
        .findings
        .iter()
        .filter(|f| f.kind == FindingKind::OrphanedTest)
        .map(|f| f.node_id.clone())
        .collect();
    rust_orphaned.sort();
    let mut lean_orphaned = lean_report.verified_orphaned_tests.clone();
    lean_orphaned.sort();
    assert_eq!(rust_orphaned, lean_orphaned);

    let mut rust_dead_tests: Vec<String> = rust_report
        .findings
        .iter()
        .filter(|f| f.kind == FindingKind::DeadTestModule)
        .map(|f| f.node_id.clone())
        .collect();
    rust_dead_tests.sort();
    let mut lean_dead_tests = lean_report.verified_dead_test_modules.clone();
    lean_dead_tests.sort();
    assert_eq!(rust_dead_tests, lean_dead_tests);

    // 3b. Exact bottom-up directory topology conformance (Scheduling.lean / compute_dir_topology)
    assert_eq!(
        rust_report.dir_topology, lean_report.verified_dir_topology,
        "Rust vs Lean bottom-up directory topology mismatch on fixture"
    );

    // 4. Also assert exact directory PartitionGraph, topology & test conformance on `analyzer/` itself!
    let self_root = std::path::Path::new(env!("CARGO_MANIFEST_DIR"));
    let self_spec = resolve_spec(self_root, &code_complexity_analyzer::config::load_spec(self_root).unwrap()).unwrap();
    let self_map = code_complexity_analyzer::config::load_map(self_root).unwrap();
    let self_policy = code_complexity_analyzer::config::load_policy(self_root).unwrap();
    let self_ir = extract_repo(self_root, &self_spec, &self_map).unwrap();
    let self_rust = engine::analyze(&self_ir, &self_spec, &self_map, &self_policy);
    let self_lean = code_complexity_analyzer::lean_verify::verify_ir_with_lean(&self_ir, &bin).unwrap();
    for lean_dir in &self_lean.verified_directory_colocations {
        let rust_expl = engine::explain_cohesion(&self_ir, &self_spec, &self_map, &lean_dir.dir)
            .expect("Rust explain_cohesion must resolve analyzer directory");
        assert_eq!(
            rust_expl.trivial_cost, lean_dir.trivial_colocation,
            "Rust vs Lean directory colocation mismatch on analyzer/'{}'",
            lean_dir.dir
        );
    }
    assert_eq!(
        self_rust.dir_topology, self_lean.verified_dir_topology,
        "Rust vs Lean bottom-up directory topology mismatch on analyzer/"
    );
    assert_eq!(self_lean.test_node_count, self_ir.test_nodes.len());
    assert_eq!(self_lean.live_test_count, self_ir.test_nodes.len());
}

