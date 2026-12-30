use code_complexity_analyzer::config::{
    AcceptedWaiver, ComplexityPolicy, ComplexitySpec, FeatureFlagSpec, FlagStatus,
    VolatilityAxisSpec, save_policy, save_spec,
};
use code_complexity_analyzer::engine;
use code_complexity_analyzer::extract::extract_repo;
use code_complexity_analyzer::ir::{
    BoundaryVerdict, FindingKind, ParetoDiffVerdict,
};
use code_complexity_analyzer::mcp;
use serde_json::json;
use std::collections::BTreeMap;
use std::fs;
use tempfile::TempDir;

#[test]
fn typescript_protects_deep_hexagonal_port_and_flags_shallow_mirror() {
    let dir = TempDir::new().unwrap();
    let root = dir.path();
    fs::create_dir_all(root.join("src")).unwrap();

    // Wide, messy Postgres adapter (high surface area)
    fs::write(
        root.join("src/postgres.ts"),
        r#"
export interface PgPoolConfig { a: string; b: number; c: boolean; d: string; e: number; f: boolean; }
export function connect(a: string, b: number, c: boolean, d: string, e: number): void {
    if (a) { console.log(b, c, d, e); }
}
export function query(sql: string, p1: any, p2: any, p3: any, p4: any): any {
    if (sql) { return p1; }
    return p2;
}
export function migrate(v1: number, v2: number, v3: number, v4: number): void {
    for (let i = 0; i < v1; i++) { console.log(v2, v3, v4); }
}
"#,
    )
    .unwrap();

    // Narrow, stable Hexagonal port hiding Postgres behind 1 method
    fs::write(
        root.join("src/bookPort.ts"),
        r#"
import { query } from "./postgres";
export interface BookPort { find(id: string): void; }
"#,
    )
    .unwrap();

    // 3 domain consumers depending on the narrow BookPort
    for i in 1..=3 {
        fs::write(
            root.join(format!("src/service{i}.ts")),
            r#"
import { BookPort } from "./bookPort";
export function run(p: BookPort): void {
    if (p) { p.find("1"); }
}
"#,
        )
        .unwrap();
    }

    // Small concrete helper + shallow 1:1 mirror wrapper with only 1 consumer
    fs::write(
        root.join("src/helper.ts"),
        r#"
export function fmt(x: string): string {
    if (x) { return x; }
    return "";
}
"#,
    )
    .unwrap();
    fs::write(
        root.join("src/shallowMirror.ts"),
        r#"
import { fmt } from "./helper";
export interface IHelper { a(x: string): string; b(x: string): string; c(x: string): string; }
"#,
    )
    .unwrap();

    // Entry point wiring services + shallow mirror
    fs::write(
        root.join("src/index.ts"),
        r#"
import { run as r1 } from "./service1";
import { run as r2 } from "./service2";
import { run as r3 } from "./service3";
import { IHelper } from "./shallowMirror";
export function main(h: IHelper) {
    if (h) { console.log(r1, r2, r3); }
}
"#,
    )
    .unwrap();

    // Declare postgres as a volatile infrastructure axis in spec.yaml
    let mut volatility_axes = BTreeMap::new();
    volatility_axes.insert(
        "src/postgres.ts".to_string(),
        VolatilityAxisSpec {
            volatility: 8,
            reason: Some("External DB driver / schema churn".to_string()),
        },
    );
    let spec = ComplexitySpec {
        volatility_axes,
        ..Default::default()
    };
    let policy = ComplexityPolicy::default();

    let ir = extract_repo(root, &spec).unwrap();
    let report = engine::analyze(&ir, &spec, &policy);

    // Justified Hexagonal port MUST be protected!
    assert!(
        report.protected_ports.iter().any(|p| p == "src/bookPort.ts"),
        "expected src/bookPort.ts to be protected, got report: {report:#?}"
    );
    let exp_good = engine::explain_boundary(&ir, "src/bookPort.ts").unwrap();
    assert_eq!(exp_good.verdict, BoundaryVerdict::ProtectedHexagonalPort);
    assert_eq!(exp_good.consumers_n, 3);

    // Shallow 1:1 mirror interface MUST be flagged!
    assert!(
        report
            .findings
            .iter()
            .any(|f| f.kind == FindingKind::ShallowPort && f.node_id == "src/shallowMirror.ts"),
        "expected src/shallowMirror.ts to be flagged as ShallowPort, got findings: {:#?}",
        report.findings
    );
    let exp_bad = engine::explain_boundary(&ir, "src/shallowMirror.ts").unwrap();
    assert_eq!(exp_bad.verdict, BoundaryVerdict::ShallowWrapperBloat);
}

#[test]
fn rust_detects_dead_module_and_protects_non_functional_module() {
    let dir = TempDir::new().unwrap();
    let root = dir.path();
    fs::create_dir_all(root.join("src")).unwrap();

    fs::write(
        root.join("src/main.rs"),
        r#"
mod active;
fn main() {
    active::work(1);
}
"#,
    )
    .unwrap();

    fs::write(
        root.join("src/active.rs"),
        r#"
pub fn work(x: i32) -> i32 {
    if x > 0 { x + 1 } else { 0 }
}
"#,
    )
    .unwrap();

    // Unreachable dead legacy module
    fs::write(
        root.join("src/dead_legacy.rs"),
        r#"
pub fn old_xml_parse(x: i32) -> i32 {
    if x > 0 { x * 2 } else { 1 }
}
"#,
    )
    .unwrap();

    // Unreachable-looking failover module explicitly protected by @cx-protect: fault_tolerance
    fs::write(
        root.join("src/failover_tmr.rs"),
        r#"
// @cx-protect: fault_tolerance
pub fn backup_controller(x: i32) -> i32 {
    if x > 0 { x } else { 0 }
}
"#,
    )
    .unwrap();

    let spec = ComplexitySpec::default();
    let policy = ComplexityPolicy::default();
    let ir = extract_repo(root, &spec).unwrap();
    let report = engine::analyze(&ir, &spec, &policy);

    assert!(
        report
            .findings
            .iter()
            .any(|f| f.kind == FindingKind::DeadModule && f.node_id == "src/dead_legacy.rs"),
        "expected src/dead_legacy.rs to be flagged as dead: {report:#?}"
    );
    assert!(
        !report
            .findings
            .iter()
            .any(|f| f.node_id == "src/failover_tmr.rs"),
        "protected failover_tmr.rs must NOT be flagged: {report:#?}"
    );
    assert!(!report.passes_policy);
}

#[test]
fn python_feature_flag_lifecycle_and_policy_ratchet() {
    let dir = TempDir::new().unwrap();
    let root = dir.path();

    fs::write(
        root.join("main.py"),
        r#"
import checkout

def main():
    return checkout.run()
"#,
    )
    .unwrap();

    fs::write(
        root.join("checkout.py"),
        r#"
def run():
    if is_enabled("ab-new-checkout"):
        return 2
    return 1
"#,
    )
    .unwrap();

    // Phase 1: Active A/B experiment -> 100% intrinsic (0 findings, policy passes)
    let mut spec = ComplexitySpec::default();
    spec.feature_flags.insert(
        "ab-new-checkout".to_string(),
        FeatureFlagSpec {
            status: FlagStatus::ActiveAb,
            active_value: None,
            owner: Some("growth".to_string()),
            expires: None,
        },
    );
    let mut policy = ComplexityPolicy::default(); // allowance = 0

    let ir = extract_repo(root, &spec).unwrap();
    let report_active = engine::analyze(&ir, &spec, &policy);
    assert!(report_active.findings.is_empty());
    assert_eq!(report_active.active_flags, vec!["ab-new-checkout"]);
    assert!(report_active.passes_policy);

    // Phase 2: Flag retired -> flips to extrinsic, strict ratchet FAILS!
    spec.feature_flags.get_mut("ab-new-checkout").unwrap().status = FlagStatus::Retired;
    let report_retired = engine::analyze(&ir, &spec, &policy);
    assert_eq!(report_retired.findings.len(), 1);
    assert_eq!(report_retired.findings[0].kind, FindingKind::RetiredFeatureFlag);
    assert!(!report_retired.passes_policy);
    assert_eq!(report_retired.actionable_savings, 3);
    assert_eq!(report_retired.accepted_savings, 0);

    // Phase 3: Temporary explicit waiver -> gate PASSES, debt honestly conserved!
    policy.upsert_waiver(AcceptedWaiver {
        id: report_retired.findings[0].id.clone(),
        reason: "Cleanup scheduled for Sprint 42".to_string(),
        adr: Some("ADR-019".to_string()),
        owner: None,
        expires: None,
    });
    let report_waived = engine::analyze(&ir, &spec, &policy);
    assert!(report_waived.passes_policy);
    assert_eq!(report_waived.accepted_savings, 3);
    assert_eq!(report_waived.actionable_savings, 0);
    assert_eq!(
        report_waived.accepted_savings + report_waived.actionable_savings,
        report_waived.total_certified_savings
    );
}

#[test]
fn diff_detects_complexity_shifting_from_code_to_ops() {
    let base = TempDir::new().unwrap();
    let head = TempDir::new().unwrap();

    // Base: more code, zero ops config
    fs::write(
        base.path().join("main.py"),
        r#"
def main(x):
    if x == 1:
        return 1
    if x == 2:
        return 2
    if x == 3:
        return 3
    return 0
"#,
    )
    .unwrap();

    // Head: slightly less code, but added Dockerfile + Terraform (complexity shifted to Ops!)
    fs::write(head.path().join("main.py"), "def main(x):\n    return x\n").unwrap();
    fs::write(head.path().join("Dockerfile"), "FROM python:3.12\n").unwrap();
    fs::write(head.path().join("infra.tf"), "resource \"aws_s3_bucket\" \"b\" {}\n").unwrap();

    let spec = ComplexitySpec::default();
    let policy = ComplexityPolicy::default();
    let base_ir = extract_repo(base.path(), &spec).unwrap();
    let head_ir = extract_repo(head.path(), &spec).unwrap();

    let diff = engine::diff_irs(&base_ir, &head_ir, &spec, &spec, &policy);
    assert_eq!(diff.pareto_verdict, ParetoDiffVerdict::ComplexityShiftingTradeoff);
    assert!(diff.head_axes.code < diff.base_axes.code);
    assert!(diff.head_axes.ops > diff.base_axes.ops);
}

#[test]
fn mcp_server_handles_initialize_list_and_analyze() {
    let dir = TempDir::new().unwrap();
    fs::write(dir.path().join("main.py"), "def main():\n    return 1\n").unwrap();
    save_spec(dir.path(), &ComplexitySpec::default()).unwrap();
    save_policy(dir.path(), &ComplexityPolicy::default()).unwrap();

    let init = mcp::handle_request(json!(1), "initialize", &json!({}));
    assert!(init.error.is_none());
    assert!(init.result.is_some());

    let list = mcp::handle_request(json!(2), "tools/list", &json!({}));
    let tools = list.result.unwrap()["tools"].as_array().unwrap().len();
    assert_eq!(tools, 6);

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
}

#[test]
fn cyclic_leaky_ports_do_not_blow_up_volatility() {
    use code_complexity_analyzer::ir::{BoundaryMode, ComplexityIr, Confidence, IrNode, Language, NodeRole};
    let ir = ComplexityIr {
        schema_version: "1.0.0".to_string(),
        root: "/tmp/cycle".to_string(),
        boundary_mode: BoundaryMode::ClosedWorld,
        confidence: Confidence::ModuleGraph,
        roots: vec!["a.ts".to_string()],
        ops_cost: 0,
        nodes: vec![
            IrNode {
                id: "a.ts".to_string(),
                path: "a.ts".to_string(),
                language: Language::Typescript,
                role: NodeRole::Schema,
                impl_cost: 2,
                surface: 3,
                volatility: 10,
                leaky: true,
                deps: vec!["b.ts".to_string()],
                protected_aspects: vec![],
                flag_refs: vec![],
            },
            IrNode {
                id: "b.ts".to_string(),
                path: "b.ts".to_string(),
                language: Language::Typescript,
                role: NodeRole::Schema,
                impl_cost: 2,
                surface: 3,
                volatility: 7,
                leaky: true,
                deps: vec!["a.ts".to_string()],
                protected_aspects: vec![],
                flag_refs: vec![],
            },
        ],
    };

    let vol = engine::propagated_volatility(&ir);
    // Each node in the 2-cycle is counted exactly once: 10 + 7 = 17 (no exponential blowup).
    assert_eq!(vol.get("a.ts"), Some(&17));
    assert_eq!(vol.get("b.ts"), Some(&17));

    // And the co-changing 2-cycle is surfaced as `CyclicCoupling`!
    let report = engine::analyze(&ir, &ComplexitySpec::default(), &ComplexityPolicy::default());
    assert!(
        report
            .findings
            .iter()
            .any(|f| f.kind == FindingKind::CyclicCoupling),
        "expected co-changing SCC to be flagged as CyclicCoupling: {report:#?}"
    );
}

#[test]
fn typescript_type_only_schema_is_not_flagged_as_shallow_port() {
    let dir = TempDir::new().unwrap();
    let root = dir.path();
    fs::create_dir_all(root.join("src")).unwrap();

    fs::write(
        root.join("src/common.ts"),
        "export type RequestId = string;\n",
    )
    .unwrap();
    // Pure type schema module using `import type` (NOT a forwarding runtime wrapper!)
    fs::write(
        root.join("src/hooks.ts"),
        r#"
import type { RequestId } from "./common";
export type Hooks = { beforeRequest?: (id: RequestId) => void };
"#,
    )
    .unwrap();
    fs::write(
        root.join("src/index.ts"),
        r#"
import type { Hooks } from "./hooks";
export function init(h: Hooks) {
    if (h.beforeRequest) { h.beforeRequest("1"); }
}
"#,
    )
    .unwrap();

    let spec = ComplexitySpec::default();
    let policy = ComplexityPolicy::default();
    let ir = extract_repo(root, &spec).unwrap();
    let report = engine::analyze(&ir, &spec, &policy);

    assert!(
        !report
            .findings
            .iter()
            .any(|f| f.kind == FindingKind::ShallowPort),
        "domain type schema must NOT be flagged as ShallowPort: {report:#?}"
    );
    let exp = engine::explain_boundary(&ir, "src/hooks.ts").unwrap();
    assert_eq!(exp.verdict, BoundaryVerdict::DomainSchemaModule);
}

#[test]
fn open_world_python_library_protects_public_submodules_and_catches_dead_private() {
    let dir = TempDir::new().unwrap();
    let root = dir.path();
    fs::create_dir_all(root.join("src/mylib")).unwrap();

    fs::write(root.join("pyproject.toml"), "[project]\nname = \"mylib\"\n").unwrap();
    fs::write(
        root.join("src/mylib/__init__.py"),
        "from .core import run\n",
    )
    .unwrap();
    fs::write(
        root.join("src/mylib/core.py"),
        "def run(x):\n    if x:\n        return x\n    return 0\n",
    )
    .unwrap();
    // Public library submodule (not imported by __init__.py, but part of public API!)
    fs::write(
        root.join("src/mylib/testing.py"),
        "def fake_runner():\n    return 1\n",
    )
    .unwrap();
    // Dead PRIVATE submodule (underscore-prefixed, unreachable from any public module!)
    fs::write(
        root.join("src/mylib/_dead_compat.py"),
        "def old_py2_shim(x):\n    if x:\n        return x\n    return None\n",
    )
    .unwrap();

    let spec = ComplexitySpec::default();
    let policy = ComplexityPolicy::default();
    let ir = extract_repo(root, &spec).unwrap();
    assert_eq!(ir.boundary_mode, code_complexity_analyzer::ir::BoundaryMode::OpenWorld);

    let report = engine::analyze(&ir, &spec, &policy);
    assert!(
        !report
            .findings
            .iter()
            .any(|f| f.node_id == "src/mylib/testing.py"),
        "public library submodule testing.py must NOT be flagged dead: {report:#?}"
    );
    assert!(
        report
            .findings
            .iter()
            .any(|f| f.kind == FindingKind::DeadModule && f.node_id == "src/mylib/_dead_compat.py"),
        "dead private module _dead_compat.py MUST still be caught: {report:#?}"
    );
}


