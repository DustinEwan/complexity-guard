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

    // Implementation-agnostic spec declares `storage.swappable` with volatility 8,
    // and map.yaml maps `src/postgres.ts` -> `storage.swappable`.
    let raw_spec = ComplexitySpec {
        requirements: vec![Requirement {
            id: "storage.swappable".to_string(),
            summary: "Support swapping external DB drivers".to_string(),
            protects: vec![],
            volatility: Some(8),
            flag: None,
            verify: None,
        }],
        ..Default::default()
    };
    let map = ComplexityMap {
        entry_points: vec![],
        extra_entry_points: vec![],
        mappings: vec![TraceMapping {
            target: "src/postgres.ts".to_string(),
            satisfies: vec!["storage.swappable".to_string()],
        }],
        delegated: vec![],
    };
    let spec = resolve_spec(root, &raw_spec).unwrap();
    let policy = ComplexityPolicy::default();

    let ir = extract_repo(root, &spec, &map).unwrap();
    let report = engine::analyze(&ir, &spec, &map, &policy);

    assert!(
        report.protected_ports.iter().any(|p| p == "src/bookPort.ts"),
        "expected src/bookPort.ts to be protected, got report: {report:#?}"
    );
    let exp_good = engine::explain_boundary(&ir, "src/bookPort.ts").unwrap();
    assert_eq!(exp_good.verdict, BoundaryVerdict::ProtectedHexagonalPort);
    assert_eq!(exp_good.consumers_n, 3);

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

    fs::write(
        root.join("src/dead_legacy.rs"),
        r#"
pub fn old_xml_parse(x: i32) -> i32 {
    if x > 0 { x * 2 } else { 1 }
}
"#,
    )
    .unwrap();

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

    let spec = ResolvedSpec::default();
    let map = ComplexityMap::default();
    let policy = ComplexityPolicy::default();
    let ir = extract_repo(root, &spec, &map).unwrap();
    let report = engine::analyze(&ir, &spec, &map, &policy);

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
fn python_feature_flag_lifecycle_by_removing_requirement_and_policy_ratchet() {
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

    // Phase 1: Requirement `checkout.ab-test` is present in spec -> 100% intrinsic!
    let raw_spec_active = ComplexitySpec {
        requirements: vec![
            Requirement {
                id: "checkout.core".to_string(),
                summary: "Run checkout flow".to_string(),
                protects: vec![],
                volatility: None,
                flag: None,
                verify: None,
            },
            Requirement {
                id: "checkout.ab-test".to_string(),
                summary: "A/B test new checkout flow".to_string(),
                protects: vec![],
                volatility: None,
                flag: Some("ab-new-checkout".to_string()),
                verify: None,
            },
        ],
        ..Default::default()
    };
    let map = ComplexityMap {
        entry_points: vec!["main.py".to_string()],
        extra_entry_points: vec![],
        mappings: vec![TraceMapping {
            target: "main.py".to_string(),
            satisfies: vec!["checkout.core".to_string()],
        }],
        delegated: vec![],
    };
    let mut policy = ComplexityPolicy::default();

    let spec_active = resolve_spec(root, &raw_spec_active).unwrap();
    let ir = extract_repo(root, &spec_active, &map).unwrap();
    let report_active = engine::analyze(&ir, &spec_active, &map, &policy);
    assert!(report_active.findings.is_empty());
    assert_eq!(report_active.active_flags, vec!["ab-new-checkout"]);
    assert!(report_active.passes_policy);

    // Phase 2: Delete `checkout.ab-test` from spec -> flag automatically flips to extrinsic!
    let raw_spec_retired = ComplexitySpec {
        requirements: vec![Requirement {
            id: "checkout.core".to_string(),
            summary: "Run checkout flow".to_string(),
            protects: vec![],
            volatility: None,
            flag: None,
            verify: None,
        }],
        ..Default::default()
    };
    let spec_retired = resolve_spec(root, &raw_spec_retired).unwrap();
    let report_retired = engine::analyze(&ir, &spec_retired, &map, &policy);
    assert_eq!(report_retired.findings.len(), 1);
    assert_eq!(
        report_retired.findings[0].kind,
        FindingKind::RetiredFeatureFlag
    );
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
    let report_waived = engine::analyze(&ir, &spec_retired, &map, &policy);
    assert!(report_waived.passes_policy);
    assert_eq!(report_waived.accepted_savings, 3);
    assert_eq!(report_waived.actionable_savings, 0);
    assert_eq!(
        report_waived.accepted_savings + report_waived.actionable_savings,
        report_waived.total_certified_savings
    );
}

#[test]
fn composable_pack_import_and_retirement_detects_orphaned_spec_excess() {
    let dir = TempDir::new().unwrap();
    let root = dir.path();
    fs::create_dir_all(root.join("src")).unwrap();

    fs::write(
        root.join("src/index.ts"),
        r#"
import { logAudit } from "./audit";
import { isolateTenant } from "./tenant";
export function main() {
    logAudit("ok");
    isolateTenant("t1");
}
"#,
    )
    .unwrap();
    fs::write(
        root.join("src/audit.ts"),
        "export function logAudit(msg: string) { if (msg) { console.log(msg); } }\n",
    )
    .unwrap();
    fs::write(
        root.join("src/tenant.ts"),
        "export function isolateTenant(t: string) { if (t) { console.log(t); } }\n",
    )
    .unwrap();

    let map = ComplexityMap {
        entry_points: vec!["src/index.ts".to_string()],
        extra_entry_points: vec![],
        mappings: vec![
            TraceMapping {
                target: "src/index.ts".to_string(),
                satisfies: vec!["multi-tenant.routing".to_string()],
            },
            TraceMapping {
                target: "src/audit.ts".to_string(),
                satisfies: vec![
                    "hipaa.audit-controls".to_string(),
                    "hipaa.access-control".to_string(),
                    "hipaa.minimum-necessary".to_string(),
                    "hipaa.automatic-logoff".to_string(),
                    "hipaa.phi-redaction".to_string(),
                    "hipaa.retention-purge".to_string(),
                ],
            },
            TraceMapping {
                target: "src/tenant.ts".to_string(),
                satisfies: vec![
                    "multi-tenant.isolation".to_string(),
                    "multi-tenant.quotas".to_string(),
                ],
            },
        ],
        delegated: vec![
            DelegatedRequirement {
                requirement: "hipaa.encryption-at-rest".to_string(),
                layer: "AWS RDS KMS".to_string(),
            },
            DelegatedRequirement {
                requirement: "hipaa.transmission-security".to_string(),
                layer: "ALB TLS".to_string(),
            },
        ],
    };
    let policy = ComplexityPolicy::default();

    // Both reusable packs imported -> everything is justified and passes!
    let spec_saas = resolve_spec(
        root,
        &ComplexitySpec {
            imports: vec!["std/hipaa@1.0".to_string(), "std/multi-tenant@1.0".to_string()],
            ..Default::default()
        },
    )
    .unwrap();
    let ir_saas = extract_repo(root, &spec_saas, &map).unwrap();
    let rep_saas = engine::analyze(&ir_saas, &spec_saas, &map, &policy);
    assert!(rep_saas.passes_policy, "expected PASS with both packs: {rep_saas:#?}");

    // Drop `std/multi-tenant` from spec (downgrade to single-tenant) -> `src/tenant.ts` flips to OrphanedRequirement!
    let spec_single = resolve_spec(
        root,
        &ComplexitySpec {
            imports: vec!["std/hipaa@1.0".to_string()],
            ..Default::default()
        },
    )
    .unwrap();
    let ir_single = extract_repo(root, &spec_single, &map).unwrap();
    let rep_single = engine::analyze(&ir_single, &spec_single, &map, &policy);
    assert!(
        rep_single
            .findings
            .iter()
            .any(|f| f.kind == FindingKind::OrphanedRequirement && f.node_id == "src/tenant.ts"),
        "expected src/tenant.ts to flip to OrphanedRequirement: {rep_single:#?}"
    );
    assert!(
        !rep_single
            .findings
            .iter()
            .any(|f| f.node_id == "src/audit.ts"),
        "src/audit.ts should remain justified by std/hipaa"
    );
}

#[test]
fn god_file_dead_helper_and_god_function_cyclomatic_caught_despite_mapping() {
    let dir = TempDir::new().unwrap();
    let root = dir.path();
    fs::create_dir_all(root.join("src")).unwrap();

    fs::write(
        root.join("src/index.ts"),
        r#"
import { searchBooks } from "./service";
export function main() { return searchBooks(1); }
"#,
    )
    .unwrap();

    // A "God file" mapped to `catalog.search` containing:
    // 1. A bloated God function (`searchBooks`) with cyclomatic complexity 8 (> max_cyclomatic=5)
    // 2. A live private helper (`liveHelper`) used by `searchBooks` (must NOT be flagged!)
    // 3. A dead private helper (`deadHelper`) never referenced anywhere (MUST be flagged!)
    fs::write(
        root.join("src/service.ts"),
        r#"
function liveHelper(x: number): number {
    return x + 1;
}

function deadHelper(x: number): number {
    if (x > 0) { return x * 2; }
    return 0;
}

export function searchBooks(x: number): number {
    let acc = liveHelper(x);
    if (x === 1) { acc += 1; }
    if (x === 2) { acc += 2; }
    if (x === 3) { acc += 3; }
    if (x === 4) { acc += 4; }
    if (x === 5) { acc += 5; }
    if (x === 6) { acc += 6; }
    if (x === 7) { acc += 7; }
    return acc;
}
"#,
    )
    .unwrap();

    let spec = resolve_spec(
        root,
        &ComplexitySpec {
            requirements: vec![Requirement {
                id: "catalog.search".to_string(),
                summary: "Search catalog".to_string(),
                protects: vec![],
                volatility: None,
                flag: None,
                verify: None,
            }],
            ..Default::default()
        },
    )
    .unwrap();
    let map = ComplexityMap {
        entry_points: vec!["src/index.ts".to_string()],
        extra_entry_points: vec![],
        mappings: vec![TraceMapping {
            target: "src/service.ts::searchBooks".to_string(),
            satisfies: vec!["catalog.search".to_string()],
        }],
        delegated: vec![],
    };
    let policy = ComplexityPolicy {
        max_cyclomatic: 5,
        ..Default::default()
    };

    let ir = extract_repo(root, &spec, &map).unwrap();
    let report = engine::analyze(&ir, &spec, &map, &policy);

    assert!(
        report.findings.iter().any(|f| {
            f.kind == FindingKind::DeadSymbol && f.node_id == "src/service.ts::deadHelper"
        }),
        "expected deadHelper inside mapped file to be caught: {report:#?}"
    );
    assert!(
        !report
            .findings
            .iter()
            .any(|f| f.node_id == "src/service.ts::liveHelper"),
        "liveHelper is used and must NOT be flagged: {report:#?}"
    );
    assert!(
        report.findings.iter().any(|f| {
            f.kind == FindingKind::HighCyclomatic && f.node_id == "src/service.ts::searchBooks"
        }),
        "expected God function searchBooks to be flagged for HighCyclomatic: {report:#?}"
    );
}

#[test]
fn diff_detects_complexity_shifting_from_code_to_ops() {
    let base = TempDir::new().unwrap();
    let head = TempDir::new().unwrap();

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

    fs::write(head.path().join("main.py"), "def main(x):\n    return x\n").unwrap();
    fs::write(head.path().join("Dockerfile"), "FROM python:3.12\n").unwrap();
    fs::write(
        head.path().join("infra.tf"),
        "resource \"aws_s3_bucket\" \"b\" {}\n",
    )
    .unwrap();

    let spec = ResolvedSpec::default();
    let map = ComplexityMap::default();
    let policy = ComplexityPolicy::default();
    let base_ir = extract_repo(base.path(), &spec, &map).unwrap();
    let head_ir = extract_repo(head.path(), &spec, &map).unwrap();

    let diff = engine::diff_irs(&base_ir, &head_ir, &spec, &spec, &map, &map, &policy);
    assert_eq!(
        diff.pareto_verdict,
        ParetoDiffVerdict::ComplexityShiftingTradeoff
    );
    assert!(diff.head_axes.code < diff.base_axes.code);
    assert!(diff.head_axes.ops > diff.base_axes.ops);
}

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
    assert_eq!(tools, 10);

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
fn cyclic_leaky_schemas_do_not_blow_up_volatility_and_flag_scc() {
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
                type_only_deps: vec![],
                star_reexports: vec![],
                protected_aspects: vec![],
                flag_refs: vec![],
                symbols: vec![],
                type_decls: vec![],
                top_level_refs: vec![],
                top_level_external_refs: vec![],
                is_reexport_barrel: false,
                declared_idents: vec![],
                local_declared_idents: vec![],
                reexport_targets: vec![],
                direct_import_deps: vec![],
                reexport_surface: 0,
                reexport_impl_cost: 0,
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
                type_only_deps: vec![],
                star_reexports: vec![],
                protected_aspects: vec![],
                flag_refs: vec![],
                symbols: vec![],
                type_decls: vec![],
                top_level_refs: vec![],
                top_level_external_refs: vec![],
                is_reexport_barrel: false,
                declared_idents: vec![],
                local_declared_idents: vec![],
                reexport_targets: vec![],
                direct_import_deps: vec![],
                reexport_surface: 0,
                reexport_impl_cost: 0,
            },
        ],
    };

    let vol = engine::propagated_volatility(&ir);
    assert_eq!(vol.get("a.ts"), Some(&17));
    assert_eq!(vol.get("b.ts"), Some(&17));

    let report = engine::analyze(
        &ir,
        &ResolvedSpec::default(),
        &ComplexityMap::default(),
        &ComplexityPolicy::default(),
    );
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

    let spec = ResolvedSpec::default();
    let map = ComplexityMap::default();
    let policy = ComplexityPolicy::default();
    let ir = extract_repo(root, &spec, &map).unwrap();
    let report = engine::analyze(&ir, &spec, &map, &policy);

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

    fs::write(
        root.join("pyproject.toml"),
        "[project]\nname = \"mylib\"\n",
    )
    .unwrap();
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
    fs::write(
        root.join("src/mylib/testing.py"),
        "def fake_runner():\n    return 1\n",
    )
    .unwrap();
    fs::write(
        root.join("src/mylib/_dead_compat.py"),
        "def old_py2_shim(x):\n    if x:\n        return x\n    return None\n",
    )
    .unwrap();

    let spec = ResolvedSpec::default();
    let map = ComplexityMap::default();
    let policy = ComplexityPolicy::default();
    let ir = extract_repo(root, &spec, &map).unwrap();
    assert_eq!(ir.boundary_mode, BoundaryMode::OpenWorld);

    let report = engine::analyze(&ir, &spec, &map, &policy);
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
fn traceability_fails_on_unmapped_requirement_unmapped_module_and_unmapped_symbol() {
    let dir = TempDir::new().unwrap();
    let root = dir.path();
    fs::create_dir_all(root.join("src")).unwrap();

    // Wired entry point referencing both justified `catalog` and unjustified `goldPlated`
    fs::write(
        root.join("src/index.ts"),
        r#"
import { searchBooks, unusedExportedXml } from "./catalog";
import { launchK8s } from "./goldPlated";
export function main() {
    searchBooks("dune");
    unusedExportedXml();
    launchK8s();
}
"#,
    )
    .unwrap();
    // Mapped at SYMBOL level (`searchBooks` only!), calls transitive helper `src/util.ts`,
    // and also sneaks in an unmapped exported symbol `unusedExportedXml`.
    fs::write(
        root.join("src/catalog.ts"),
        r#"
import { normalize } from "./util";
export function searchBooks(q: string) { return normalize(q); }
export function unusedExportedXml() { return "<xml/>"; }
"#,
    )
    .unwrap();
    // Shared helper NOT directly mapped, but transitively reachable from mapped `src/catalog.ts::searchBooks`!
    fs::write(
        root.join("src/util.ts"),
        "export function normalize(s: string) { return s.trim(); }\n",
    )
    .unwrap();
    // Gold-plated module wired into `index.ts` (NOT dead code!) yet NOT reachable from any mapped requirement!
    fs::write(
        root.join("src/goldPlated.ts"),
        "export function launchK8s() { return 42; }\n",
    )
    .unwrap();

    let raw_spec = ComplexitySpec {
        requirements: vec![
            Requirement {
                id: "catalog.search".to_string(),
                summary: "Search books".to_string(),
                protects: vec![],
                volatility: None,
                flag: None,
                verify: None,
            },
            // Declared in spec, NEVER mapped anywhere -> UnmappedRequirement!
            Requirement {
                id: "catalog.checkout".to_string(),
                summary: "Check out books".to_string(),
                protects: vec![],
                volatility: None,
                flag: None,
                verify: None,
            },
        ],
        ..Default::default()
    };
    let map = ComplexityMap {
        entry_points: vec!["src/index.ts".to_string()],
        extra_entry_points: vec![],
        mappings: vec![TraceMapping {
            target: "src/catalog.ts::searchBooks".to_string(),
            satisfies: vec!["catalog.search".to_string()],
        }],
        delegated: vec![],
    };
    let spec = resolve_spec(root, &raw_spec).unwrap();
    let policy = ComplexityPolicy::default();
    let ir = extract_repo(root, &spec, &map).unwrap();
    let report = engine::analyze(&ir, &spec, &map, &policy);

    assert!(!report.passes_policy);
    // 1. Unimplemented requirement MUST fail (`UnmappedRequirement`)
    assert!(
        report.findings.iter().any(|f| {
            f.kind == FindingKind::UnmappedRequirement && f.node_id == "catalog.checkout"
        }),
        "expected unmapped requirement catalog.checkout: {report:#?}"
    );
    // 2. Unmapped gold-plated module MUST fail (`UnmappedTarget`)
    assert!(
        report.findings.iter().any(|f| {
            f.kind == FindingKind::UnmappedTarget && f.node_id == "src/goldPlated.ts"
        }),
        "expected unmapped gold-plated module src/goldPlated.ts: {report:#?}"
    );
    // 3. Unmapped exported symbol in symbol-mapped file MUST fail (`UnmappedSymbol`)
    assert!(
        report.findings.iter().any(|f| {
            f.kind == FindingKind::UnmappedSymbol
                && f.node_id == "src/catalog.ts::unusedExportedXml"
        }),
        "expected unmapped symbol unusedExportedXml: {report:#?}"
    );
    // 4. Transitive dependency `src/util.ts` of mapped `src/catalog.ts::searchBooks` MUST NOT be flagged!
    assert!(
        !report
            .findings
            .iter()
            .any(|f| f.node_id == "src/util.ts"),
        "transitive dependency src/util.ts must be justified, not flagged: {report:#?}"
    );
}

#[test]
fn hipaa_pack_with_external_layer_delegation_and_mutual_exclusion() {
    let dir = TempDir::new().unwrap();
    let root = dir.path();
    fs::create_dir_all(root.join("src")).unwrap();

    fs::write(
        root.join("src/index.ts"),
        r#"
import { checkAccess, projectMinimum, logPhiEvent, expireSession, scrubPhi, purgeExpired } from "./hipaa";
export function main() {
    checkAccess("doc1");
    projectMinimum("rec1");
    logPhiEvent("read");
    expireSession("s1");
    scrubPhi("err");
    purgeExpired(365);
}
"#,
    )
    .unwrap();

    fs::write(
        root.join("src/hipaa.ts"),
        r#"
export function checkAccess(u: string) { return u.length > 0; }
export function projectMinimum(r: string) { return r; }
export function logPhiEvent(e: string) { return e; }
export function expireSession(s: string) { return s.length === 0; }
export function scrubPhi(msg: string) { return msg.replace("ssn", "***"); }
export function purgeExpired(days: number) { return days > 0; }
"#,
    )
    .unwrap();

    let spec = resolve_spec(
        root,
        &ComplexitySpec {
            imports: vec!["std/hipaa@1.0".to_string()],
            requirements: vec![Requirement {
                id: "app.entrypoint".to_string(),
                summary: "Wire clinical API entrypoint".to_string(),
                protects: vec![],
                volatility: None,
                flag: None,
                verify: None,
            }],
            ..Default::default()
        },
    )
    .unwrap();
    let policy = ComplexityPolicy::default();

    // 1. Clean split: 6 app-level HIPAA controls mapped locally, 2 infra controls explicitly delegated -> PASS!
    let clean_map = ComplexityMap {
        entry_points: vec!["src/index.ts".to_string()],
        extra_entry_points: vec![],
        mappings: vec![
            TraceMapping {
                target: "src/index.ts".to_string(),
                satisfies: vec!["app.entrypoint".to_string()],
            },
            TraceMapping {
                target: "src/hipaa.ts::checkAccess".to_string(),
                satisfies: vec!["hipaa.access-control".to_string()],
            },
            TraceMapping {
                target: "src/hipaa.ts::projectMinimum".to_string(),
                satisfies: vec!["hipaa.minimum-necessary".to_string()],
            },
            TraceMapping {
                target: "src/hipaa.ts::logPhiEvent".to_string(),
                satisfies: vec!["hipaa.audit-controls".to_string()],
            },
            TraceMapping {
                target: "src/hipaa.ts::expireSession".to_string(),
                satisfies: vec!["hipaa.automatic-logoff".to_string()],
            },
            TraceMapping {
                target: "src/hipaa.ts::scrubPhi".to_string(),
                satisfies: vec!["hipaa.phi-redaction".to_string()],
            },
            TraceMapping {
                target: "src/hipaa.ts::purgeExpired".to_string(),
                satisfies: vec!["hipaa.retention-purge".to_string()],
            },
        ],
        delegated: vec![
            DelegatedRequirement {
                requirement: "hipaa.encryption-at-rest".to_string(),
                layer: "AWS RDS KMS (managed infrastructure)".to_string(),
            },
            DelegatedRequirement {
                requirement: "hipaa.transmission-security".to_string(),
                layer: "API Gateway / ALB TLS termination".to_string(),
            },
        ],
    };

    let ir_clean = extract_repo(root, &spec, &clean_map).unwrap();
    let rep_clean = engine::analyze(&ir_clean, &spec, &clean_map, &policy);
    assert!(
        rep_clean.passes_policy && rep_clean.findings.is_empty(),
        "expected clean HIPAA split (local + delegated) to pass with 0 findings: {rep_clean:#?}"
    );

    // 2. Mutual exclusion: local code STILL claiming a delegated requirement MUST fail!
    fs::write(
        root.join("src/legacyCrypto.ts"),
        "export function oldEncrypt(s: string) { return s; }\n",
    )
    .unwrap();
    let mut conflict_map = clean_map.clone();
    conflict_map.mappings.push(TraceMapping {
        target: "src/legacyCrypto.ts".to_string(),
        satisfies: vec!["hipaa.encryption-at-rest".to_string()],
    });
    let ir_conflict = extract_repo(root, &spec, &conflict_map).unwrap();
    // Delegated requirement must NOT grant `protects: [crypto]` to local code!
    let legacy_node = ir_conflict
        .nodes
        .iter()
        .find(|n| n.id == "src/legacyCrypto.ts")
        .unwrap();
    assert!(
        legacy_node.protected_aspects.is_empty(),
        "delegated requirement must not protect local code: {legacy_node:#?}"
    );
    let rep_conflict = engine::analyze(&ir_conflict, &spec, &conflict_map, &policy);
    assert!(
        rep_conflict.findings.iter().any(|f| {
            f.kind == FindingKind::OrphanedRequirement && f.node_id == "src/legacyCrypto.ts"
        }),
        "local target bound to delegated requirement must fail as OrphanedRequirement: {rep_conflict:#?}"
    );

    // 3. Stale delegation: dropping `std/hipaa` from spec flags stale `delegated` entries!
    let spec_no_hipaa = resolve_spec(
        root,
        &ComplexitySpec {
            requirements: vec![Requirement {
                id: "app.entrypoint".to_string(),
                summary: "Wire API entrypoint".to_string(),
                protects: vec![],
                volatility: None,
                flag: None,
                verify: None,
            }],
            ..Default::default()
        },
    )
    .unwrap();
    let rep_stale = engine::analyze(&ir_clean, &spec_no_hipaa, &clean_map, &policy);
    assert!(
        rep_stale.findings.iter().any(|f| {
            f.kind == FindingKind::OrphanedRequirement && f.node_id == "hipaa.encryption-at-rest"
        }),
        "dropping std/hipaa must flag stale delegated entry hipaa.encryption-at-rest: {rep_stale:#?}"
    );
}

#[test]
fn nextjs_tsconfig_paths_workspace_packages_and_script_roots_resolve_cleanly() {
    let dir = TempDir::new().unwrap();
    let root = dir.path();
    fs::create_dir_all(root.join("src/app/api/health")).unwrap();
    fs::create_dir_all(root.join("src/lib")).unwrap();
    fs::create_dir_all(root.join("packages/sdk/src")).unwrap();
    fs::create_dir_all(root.join("scripts")).unwrap();

    // JSONC tsconfig with comments + trailing comma + `@/*` alias
    fs::write(
        root.join("tsconfig.json"),
        r#"{
  // Path alias pointing to src/
  "compilerOptions": {
    "paths": {
      "@/*": ["./src/*"],
    },
  },
}"#,
    )
    .unwrap();
    fs::write(
        root.join("package.json"),
        r#"{
  "name": "demo-next-app",
  "scripts": {
    "seed": "tsx scripts/seed.ts"
  },
  "dependencies": {
    "next": "16.0.0",
    "@demo/sdk": "workspace:*"
  }
}"#,
    )
    .unwrap();
    fs::write(
        root.join("packages/sdk/package.json"),
        r#"{ "name": "@demo/sdk", "main": "./dist/index.js" }"#,
    )
    .unwrap();
    fs::write(
        root.join("packages/sdk/src/index.ts"),
        "export function ping() { return 1; }\n",
    )
    .unwrap();
    fs::write(
        root.join("src/lib/db.ts"),
        "function query() { return 42; }\nexport default { query };\n",
    )
    .unwrap();
    fs::write(
        root.join("src/lib/lazy.ts"),
        "export function lazyLoad() { return 7; }\n",
    )
    .unwrap();
    fs::write(
        root.join("src/app/api/health/route.ts"),
        r#"
import db from "@/lib/db";
import { ping } from "@demo/sdk";
export async function GET() {
    const { lazyLoad } = await import("@/lib/lazy");
    return db.query() + ping() + lazyLoad();
}
"#,
    )
    .unwrap();
    fs::write(
        root.join("scripts/seed.ts"),
        r#"
import { query } from "@/lib/db";
console.log(query());
"#,
    )
    .unwrap();
    fs::write(
        root.join("src/lib/trulyDead.ts"),
        "export function obsolete(x: number) { if (x > 0) { return x; } return 0; }\n",
    )
    .unwrap();

    let spec = ResolvedSpec::default();
    let map = ComplexityMap::default();
    let policy = ComplexityPolicy::default();
    let ir = extract_repo(root, &spec, &map).unwrap();
    let report = engine::analyze(&ir, &spec, &map, &policy);

    assert!(
        !report.findings.iter().any(|f| f.node_id == "src/lib/db.ts" || f.node_id == "src/lib/db.ts::query"),
        "db.ts imported via @/ alias and exported via shorthand default object must be live: {report:#?}"
    );
    assert!(
        !report.findings.iter().any(|f| f.node_id == "src/lib/lazy.ts"),
        "dynamically imported lazy.ts must be reachable: {report:#?}"
    );
    assert!(
        !report
            .findings
            .iter()
            .any(|f| f.node_id == "packages/sdk/src/index.ts"),
        "workspace package @demo/sdk must be reachable: {report:#?}"
    );
    assert!(
        !report
            .findings
            .iter()
            .any(|f| f.node_id == "scripts/seed.ts"),
        "package.json script entry scripts/seed.ts must be reachable: {report:#?}"
    );
    assert!(
        report
            .findings
            .iter()
            .any(|f| f.kind == FindingKind::DeadModule && f.node_id == "src/lib/trulyDead.ts"),
        "truly unreferenced module src/lib/trulyDead.ts MUST still be flagged dead: {report:#?}"
    );
}

#[test]
fn type_only_import_cycle_is_not_flagged_as_runtime_cyclic_coupling() {
    let ir = ComplexityIr {
        schema_version: "1.0.0".to_string(),
        root: "/tmp/type-cycle".to_string(),
        boundary_mode: BoundaryMode::ClosedWorld,
        confidence: Confidence::ModuleGraph,
        roots: vec!["date.ts".to_string()],
        ops_cost: 0,
        nodes: vec![
            IrNode {
                id: "date.ts".to_string(),
                path: "date.ts".to_string(),
                language: Language::Typescript,
                role: NodeRole::Concrete,
                impl_cost: 3,
                surface: 3,
                volatility: 5,
                leaky: true,
                deps: vec!["types.ts".to_string()],
                type_only_deps: vec!["types.ts".to_string()],
                star_reexports: vec![],
                protected_aspects: vec![],
                flag_refs: vec![],
                symbols: vec![],
                type_decls: vec![],
                top_level_refs: vec![],
                top_level_external_refs: vec![],
                is_reexport_barrel: false,
                declared_idents: vec![],
                local_declared_idents: vec![],
                reexport_targets: vec![],
                direct_import_deps: vec![],
                reexport_surface: 0,
                reexport_impl_cost: 0,
            },
            IrNode {
                id: "types.ts".to_string(),
                path: "types.ts".to_string(),
                language: Language::Typescript,
                role: NodeRole::Schema,
                impl_cost: 2,
                surface: 3,
                volatility: 5,
                leaky: true,
                deps: vec!["date.ts".to_string()],
                type_only_deps: vec!["date.ts".to_string()],
                star_reexports: vec![],
                protected_aspects: vec![],
                flag_refs: vec![],
                symbols: vec![],
                type_decls: vec![],
                top_level_refs: vec![],
                top_level_external_refs: vec![],
                is_reexport_barrel: false,
                declared_idents: vec![],
                local_declared_idents: vec![],
                reexport_targets: vec![],
                direct_import_deps: vec![],
                reexport_surface: 0,
                reexport_impl_cost: 0,
            },
        ],
    };

    let report = engine::analyze(
        &ir,
        &ResolvedSpec::default(),
        &ComplexityMap::default(),
        &ComplexityPolicy::default(),
    );
    assert!(
        !report
            .findings
            .iter()
            .any(|f| f.kind == FindingKind::CyclicCoupling),
        "compile-time import type cycle must NOT be flagged as runtime CyclicCoupling: {report:#?}"
    );
}

#[test]
fn extra_entry_points_support_globs_while_mappings_require_explicit_targets() {
    let dir = TempDir::new().unwrap();
    let root = dir.path();
    fs::create_dir_all(root.join("src/app/api/websites")).unwrap();
    fs::create_dir_all(root.join("src/lib")).unwrap();

    fs::write(
        root.join("package.json"),
        r#"{ "name": "glob-demo", "dependencies": { "next": "16.0.0" } }"#,
    )
    .unwrap();
    fs::write(
        root.join("src/lib/store.ts"),
        "export function loadSites() { return 1; }\n",
    )
    .unwrap();
    fs::write(
        root.join("src/app/api/websites/route.ts"),
        "import { loadSites } from \"../../../lib/store\";\nexport function GET() { return loadSites(); }\n",
    )
    .unwrap();
    fs::write(
        root.join("src/app/api/websites/contract.generated.ts"),
        "export const schema = { ok: true };\n",
    )
    .unwrap();

    let spec = resolve_spec(
        root,
        &ComplexitySpec {
            requirements: vec![
                Requirement {
                    id: "api.websites".to_string(),
                    summary: "Website CRUD API".to_string(),
                    protects: vec![],
                    volatility: None,
                    flag: None,
                    verify: None,
                },
                Requirement {
                    id: "api.openapi-contracts".to_string(),
                    summary: "Generated OpenAPI route contracts".to_string(),
                    protects: vec![],
                    volatility: None,
                    flag: None,
                    verify: None,
                },
            ],
            ..Default::default()
        },
    )
    .unwrap();
    let policy = ComplexityPolicy::default();

    // 1. Glob in `extra_entry_points` + EXPLICIT targets in `mappings` -> PASS!
    let good_map = ComplexityMap {
        entry_points: vec![],
        extra_entry_points: vec!["src/app/api/**/contract*.ts".to_string()],
        mappings: vec![
            TraceMapping {
                target: "src/app/api/websites/route.ts::GET".to_string(),
                satisfies: vec!["api.websites".to_string()],
            },
            TraceMapping {
                target: "src/app/api/websites/contract.generated.ts".to_string(),
                satisfies: vec!["api.openapi-contracts".to_string()],
            },
        ],
        delegated: vec![],
    };
    let ir_good = extract_repo(root, &spec, &good_map).unwrap();
    let rep_good = engine::analyze(&ir_good, &spec, &good_map, &policy);
    assert!(
        rep_good.passes_policy && rep_good.findings.is_empty(),
        "explicit mappings + glob extra_entry_points must pass cleanly: {rep_good:#?}"
    );

    // 2. ANY wildcard glob in `mappings.target` (even scoped) MUST be rejected!
    let bad_map = ComplexityMap {
        entry_points: vec![],
        extra_entry_points: vec!["src/app/api/**/contract*.ts".to_string()],
        mappings: vec![
            TraceMapping {
                target: "src/app/api/websites/**".to_string(),
                satisfies: vec!["api.websites".to_string()],
            },
            TraceMapping {
                target: "src/app/api/**/contract*.ts".to_string(),
                satisfies: vec!["api.openapi-contracts".to_string()],
            },
        ],
        delegated: vec![],
    };
    let ir_bad = extract_repo(root, &spec, &bad_map).unwrap();
    let rep_bad = engine::analyze(&ir_bad, &spec, &bad_map, &policy);
    assert!(!rep_bad.passes_policy);
    assert!(
        rep_bad
            .findings
            .iter()
            .any(|f| f.id == "glob-disallowed:src/app/api/websites/**"),
        "wildcard target in mappings must be rejected: {rep_bad:#?}"
    );
}

#[test]
fn reverse_attribution_trace_reports_requirements_for_shared_utility_and_symbol() {
    let dir = TempDir::new().unwrap();
    let root = dir.path();
    fs::create_dir_all(root.join("src")).unwrap();

    fs::write(
        root.join("src/util.ts"),
        r#"
function clean(s: string) { return s.trim(); }
export function normalize(s: string) { return clean(s).toLowerCase(); }
function deadPrivate() { return 0; }
"#,
    )
    .unwrap();
    fs::write(
        root.join("src/search.ts"),
        r#"
import { normalize } from "./util";
export function searchBooks(q: string) { return normalize(q); }
"#,
    )
    .unwrap();
    fs::write(
        root.join("src/billing.ts"),
        r#"
import { normalize } from "./util";
export function formatInvoice(id: string) { return normalize(id); }
"#,
    )
    .unwrap();
    fs::write(
        root.join("src/index.ts"),
        r#"
import { searchBooks } from "./search";
import { formatInvoice } from "./billing";
export function main() { return searchBooks("a") + formatInvoice("b"); }
"#,
    )
    .unwrap();

    let spec = resolve_spec(
        root,
        &ComplexitySpec {
            requirements: vec![
                Requirement {
                    id: "catalog.search".to_string(),
                    summary: "Search books".to_string(),
                    protects: vec![],
                    volatility: None,
                    flag: None,
                    verify: None,
                },
                Requirement {
                    id: "billing.invoices".to_string(),
                    summary: "Format customer invoices".to_string(),
                    protects: vec![],
                    volatility: None,
                    flag: None,
                    verify: None,
                },
            ],
            ..Default::default()
        },
    )
    .unwrap();
    let map = ComplexityMap {
        entry_points: vec!["src/index.ts".to_string()],
        extra_entry_points: vec![],
        mappings: vec![
            TraceMapping {
                target: "src/search.ts::searchBooks".to_string(),
                satisfies: vec!["catalog.search".to_string()],
            },
            TraceMapping {
                target: "src/billing.ts::formatInvoice".to_string(),
                satisfies: vec!["billing.invoices".to_string()],
            },
        ],
        delegated: vec![],
    };
    let ir = extract_repo(root, &spec, &map).unwrap();

    // 1. Tracing a private utility helper `src/util.ts::clean` walks through `normalize` -> `search.ts` & `billing.ts`!
    let trace_clean = engine::trace_target(&ir, &spec, &map, "src/util.ts::clean");
    assert!(trace_clean.exists && trace_clean.reachable_from_roots);
    let req_ids: Vec<&str> = trace_clean
        .requirements
        .iter()
        .map(|r| r.requirement_id.as_str())
        .collect();
    assert_eq!(req_ids, vec!["billing.invoices", "catalog.search"]);

    // 2. Tracing the module `src/util.ts` returns both requirements with shortest chains!
    let trace_mod = engine::trace_target(&ir, &spec, &map, "src/util.ts");
    assert!(trace_mod.exists && trace_mod.reachable_from_roots);
    assert_eq!(trace_mod.requirements.len(), 2);

    // 3. Tracing a dead private symbol returns 0 requirements and reachable_from_roots == false!
    let trace_dead = engine::trace_target(&ir, &spec, &map, "src/util.ts::deadPrivate");
    assert!(trace_dead.exists);
    assert!(!trace_dead.reachable_from_roots);
    assert!(trace_dead.requirements.is_empty());
}

#[test]
fn class_method_extraction_and_exact_cross_file_symbol_tracing() {
    let dir = TempDir::new().unwrap();
    let root = dir.path();
    fs::create_dir_all(root.join("src")).unwrap();

    fs::write(
        root.join("src/totp.ts"),
        r#"
export class TotpEngine {
    generateSecret(): string { return "sec"; }
    verifyToken(t: string): boolean { return t.length > 0; }
}
export function unusedSibling(): number { return 99; }
"#,
    )
    .unwrap();
    fs::write(
        root.join("src/setup.ts"),
        r#"
import { TotpEngine } from "./totp";
export function setupTwoFactor() {
    const e = new TotpEngine();
    return e.generateSecret();
}
"#,
    )
    .unwrap();
    fs::write(
        root.join("src/disable.ts"),
        r#"
import { TotpEngine } from "./totp";
export function disableTwoFactor(t: string) {
    const e = new TotpEngine();
    return e.verifyToken(t);
}
"#,
    )
    .unwrap();
    fs::write(
        root.join("src/index.ts"),
        r#"
import { setupTwoFactor } from "./setup";
import { disableTwoFactor } from "./disable";
export function main() { return setupTwoFactor() && disableTwoFactor("123"); }
"#,
    )
    .unwrap();

    let spec = resolve_spec(
        root,
        &ComplexitySpec {
            requirements: vec![
                Requirement {
                    id: "auth.2fa-setup".to_string(),
                    summary: "Enroll 2FA".to_string(),
                    protects: vec![],
                    volatility: None,
                    flag: None,
                    verify: None,
                },
                Requirement {
                    id: "auth.2fa-disable".to_string(),
                    summary: "Disable 2FA".to_string(),
                    protects: vec![],
                    volatility: None,
                    flag: None,
                    verify: None,
                },
            ],
            ..Default::default()
        },
    )
    .unwrap();
    let map = ComplexityMap {
        entry_points: vec!["src/index.ts".to_string()],
        extra_entry_points: vec![],
        mappings: vec![
            TraceMapping {
                target: "src/setup.ts::setupTwoFactor".to_string(),
                satisfies: vec!["auth.2fa-setup".to_string()],
            },
            TraceMapping {
                target: "src/disable.ts::disableTwoFactor".to_string(),
                satisfies: vec!["auth.2fa-disable".to_string()],
            },
        ],
        delegated: vec![],
    };
    let ir = extract_repo(root, &spec, &map).unwrap();

    // 1. Tracing method `TotpEngine.generateSecret` attributes ONLY to `auth.2fa-setup` (NOT disable)!
    let t_gen = engine::trace_target(&ir, &spec, &map, "src/totp.ts::TotpEngine.generateSecret");
    assert!(t_gen.exists && t_gen.reachable_from_roots);
    assert_eq!(t_gen.requirements.len(), 1, "got: {t_gen:#?}");
    assert_eq!(t_gen.requirements[0].requirement_id, "auth.2fa-setup");
    assert_eq!(
        t_gen.requirements[0].via_paths,
        vec![vec!["src/setup.ts::setupTwoFactor"]]
    );

    // 2. Tracing method `TotpEngine.verifyToken` attributes ONLY to `auth.2fa-disable`!
    let t_ver = engine::trace_target(&ir, &spec, &map, "src/totp.ts::TotpEngine.verifyToken");
    assert_eq!(t_ver.requirements.len(), 1, "got: {t_ver:#?}");
    assert_eq!(t_ver.requirements[0].requirement_id, "auth.2fa-disable");

    // 3. Tracing unused sibling export returns 0 requirements (no false module-wide over-attribution)!
    let t_unused = engine::trace_target(&ir, &spec, &map, "src/totp.ts::unusedSibling");
    assert!(t_unused.exists);
    assert!(
        t_unused.requirements.is_empty(),
        "unused sibling export must not inherit callers of other exports: {t_unused:#?}"
    );

    // 4. Fuzzy `query_symbols` ("genSec") and typo fallback ("verfyToken") find exact targets with unified caller paths!
    let q = engine::query_symbols(&ir, &spec, &map, "genSec", None, 10, false);
    assert_eq!(q.matches.len(), 1, "expected 1 fuzzy match for genSec: {q:#?}");
    assert_eq!(q.matches[0].id, "src/totp.ts::TotpEngine.generateSecret");
    assert_eq!(q.matches[0].requirements.len(), 1);
    assert_eq!(q.matches[0].requirements[0].requirement_id, "auth.2fa-setup");
    assert_eq!(
        q.matches[0].requirements[0].via_paths,
        vec![vec!["src/setup.ts::setupTwoFactor"]]
    );

    let q_typo = engine::query_symbols(&ir, &spec, &map, "verfyToken", None, 10, false);
    assert_eq!(
        q_typo.matches.first().map(|m| m.id.as_str()),
        Some("src/totp.ts::TotpEngine.verifyToken"),
        "expected distance-ranked typo fallback to match verifyToken: {q_typo:#?}"
    );

    // 5. Intersection query (`--target TotpEngine --req 2fa-setup`) drops symbols NOT serving 2fa-setup!
    let q_inter = engine::query_symbols(&ir, &spec, &map, "TotpEngine", Some("2fa-setup"), 10, true);
    assert!(
        q_inter
            .matches
            .iter()
            .any(|m| m.id == "src/totp.ts::TotpEngine.generateSecret"),
        "expected generateSecret in 2fa-setup intersection: {q_inter:#?}"
    );
    assert!(
        !q_inter
            .matches
            .iter()
            .any(|m| m.id == "src/totp.ts::TotpEngine.verifyToken"),
        "verifyToken serves 2fa-disable, NOT 2fa-setup, so it must be dropped: {q_inter:#?}"
    );

    // 6. Requirement-side query (`--req auth.2fa-setup`) returns direct target + transitive modules + symbols!
    let rq = engine::query_requirements(&ir, &spec, &map, "auth.2fa-setup", 10, false);
    assert_eq!(rq.matches.len(), 1, "expected 1 exact req match: {rq:#?}");
    assert_eq!(rq.matches[0].requirement_id, "auth.2fa-setup");
    assert_eq!(
        rq.matches[0].direct_targets,
        vec!["src/setup.ts::setupTwoFactor"]
    );
    assert!(
        rq.matches[0]
            .transitive_modules
            .iter()
            .any(|m| m == "src/totp.ts"),
        "expected transitive module src/totp.ts under auth.2fa-setup: {rq:#?}"
    );

    // 7. Exact query returns ONLY exact matches (not noisy fuzzy matches) unless include_fuzzy=true!
    let q_caller = engine::query_symbols(&ir, &spec, &map, "setupTwoFactor", None, 10, false);
    assert_eq!(q_caller.matches.len(), 1);
    assert!(
        q_caller.matches[0]
            .callees
            .iter()
            .any(|c| c == "src/totp.ts::TotpEngine.generateSecret"),
        "expected TotpEngine.generateSecret in callees: {q_caller:#?}"
    );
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
}

#[test]
fn requirement_footprint_prunes_unrelated_barrel_reexports() {
    let dir = TempDir::new().unwrap();
    let root = dir.path();
    fs::create_dir_all(root.join("src/queries")).unwrap();

    fs::write(
        root.join("src/queries/user.ts"),
        "export function getUser(id: string) { return id; }\n",
    )
    .unwrap();
    fs::write(
        root.join("src/queries/heatmap.ts"),
        "export function getHeatmap(w: string) { return w; }\n",
    )
    .unwrap();
    // Barrel re-exporting both user and heatmap
    fs::write(
        root.join("src/queries/index.ts"),
        "export * from \"./user\";\nexport * from \"./heatmap\";\n",
    )
    .unwrap();
    fs::write(
        root.join("src/login.ts"),
        "import { getUser } from \"./queries\";\nexport function login(id: string) { return getUser(id); }\n",
    )
    .unwrap();
    fs::write(
        root.join("src/index.ts"),
        "import { login } from \"./login\";\nexport function main() { return login(\"u1\"); }\n",
    )
    .unwrap();

    let spec = resolve_spec(
        root,
        &ComplexitySpec {
            requirements: vec![Requirement {
                id: "auth.login".to_string(),
                summary: "Authenticate users".to_string(),
                protects: vec![],
                volatility: None,
                flag: None,
                verify: None,
            }],
            ..Default::default()
        },
    )
    .unwrap();
    let map = ComplexityMap {
        entry_points: vec!["src/index.ts".to_string()],
        extra_entry_points: vec![],
        mappings: vec![TraceMapping {
            target: "src/login.ts::login".to_string(),
            satisfies: vec!["auth.login".to_string()],
        }],
        delegated: vec![],
    };
    let ir = extract_repo(root, &spec, &map).unwrap();

    let rq = engine::query_requirements(&ir, &spec, &map, "auth.login", 10, false);
    assert_eq!(rq.matches.len(), 1);
    let mods = &rq.matches[0].transitive_modules;
    assert!(
        mods.iter().any(|m| m == "src/queries/user.ts"),
        "expected user.ts in auth.login footprint: {rq:#?}"
    );
    assert!(
        !mods.iter().any(|m| m == "src/queries/heatmap.ts"),
        "unrelated barrel sibling heatmap.ts must NOT leak into auth.login footprint: {rq:#?}"
    );
}

#[test]
fn rust_2018_child_module_layout_and_descendant_parent_private_refs_resolve() {
    let dir = TempDir::new().unwrap();
    let root = dir.path();
    fs::create_dir_all(root.join("src/auth")).unwrap();
    fs::create_dir_all(root.join("src/api")).unwrap();

    fs::write(root.join("Cargo.toml"), "[package]\nname = \"vw_demo\"\n").unwrap();
    fs::write(
        root.join("src/main.rs"),
        "mod auth;\nmod api;\nfn main() { auth::two_factor::check(); api::child::handle(); }\n",
    )
    .unwrap();
    fs::write(root.join("src/auth.rs"), "pub mod two_factor;\n").unwrap();
    fs::write(
        root.join("src/auth/two_factor.rs"),
        "pub fn check() -> bool { true }\n",
    )
    .unwrap();
    fs::write(
        root.join("src/api/mod.rs"),
        "pub mod child;\nfn parent_private_helper() -> u32 { 7 }\nfn truly_dead_private() -> u32 { 9 }\n",
    )
    .unwrap();
    fs::write(
        root.join("src/api/child.rs"),
        "use crate::{api::parent_private_helper, auth::two_factor::check};\npub fn handle() -> u32 { if check() { parent_private_helper() } else { 0 } }\n",
    )
    .unwrap();

    let spec = ResolvedSpec::default();
    let map = ComplexityMap::default();
    let policy = ComplexityPolicy::default();
    let ir = extract_repo(root, &spec, &map).unwrap();
    let child_node = ir
        .nodes
        .iter()
        .find(|n| n.id == "src/api/child.rs")
        .unwrap();
    assert!(
        child_node.deps.iter().any(|d| d == "src/auth/two_factor.rs"),
        "grouped `use crate::{{..., auth::two_factor::check}}` must resolve dep: {child_node:#?}"
    );
    let report = engine::analyze(&ir, &spec, &map, &policy);

    assert!(
        !report
            .findings
            .iter()
            .any(|f| f.node_id == "src/auth/two_factor.rs"),
        "Rust 2018 child module src/auth/two_factor.rs must be reachable from src/auth.rs: {report:#?}"
    );
    assert!(
        !report
            .findings
            .iter()
            .any(|f| f.node_id == "src/api/mod.rs::parent_private_helper"),
        "parent private fn called by descendant child.rs must NOT be flagged dead: {report:#?}"
    );
    assert!(
        report.findings.iter().any(|f| {
            f.kind == FindingKind::DeadSymbol && f.node_id == "src/api/mod.rs::truly_dead_private"
        }),
        "truly unreferenced private fn must still be flagged dead: {report:#?}"
    );
}

#[test]
fn responsibility_cohesion_catches_mixed_module_and_directory_without_punishing_cohesive_folder() {
    let dir = TempDir::new().unwrap();
    let root = dir.path();
    fs::create_dir_all(root.join("src/adapters")).unwrap();
    fs::create_dir_all(root.join("src/auth")).unwrap();

    // Shared leaf utility inside `src/adapters/` (in_deg >= 4, should be factored out as glue!)
    fs::write(
        root.join("src/adapters/http.ts"),
        "export function fetchJson(u: string) { return u; }\n",
    )
    .unwrap();

    // Cluster 1 in `adapters/`: Billing (7 collaborating files)
    for i in 1..=7 {
        fs::write(
            root.join(format!("src/adapters/billingPart{i}.ts")),
            format!(
                r#"
import {{ fetchJson }} from "./http";
export function billPart{i}(id: string, a: boolean, b: boolean, c: boolean) {{
    let x = 0;
    if (a) {{ if (b) {{ if (c) {{ x += 1; }} else {{ x += 2; }} }} }}
    if (b) {{ if (c) {{ x += 3; }} }}
    if (c) {{ if (a) {{ x += 4; }} }}
    return fetchJson(id) + x;
}}
export function billAux{i}(a: boolean, b: boolean, c: boolean) {{
    let x = 0;
    if (a) {{ if (b) {{ if (c) {{ x += 1; }} }} }}
    if (c) {{ if (b) {{ x += 2; }} }}
    return x;
}}
"#
            ),
        )
        .unwrap();
    }
    fs::write(
        root.join("src/adapters/billingApi.ts"),
        r#"
import { fetchJson } from "./http";
import { billPart1, billAux1 } from "./billingPart1";
import { billPart2, billAux2 } from "./billingPart2";
import { billPart3, billAux3 } from "./billingPart3";
import { billPart4, billAux4 } from "./billingPart4";
import { billPart5, billAux5 } from "./billingPart5";
import { billPart6, billAux6 } from "./billingPart6";
import { billPart7, billAux7 } from "./billingPart7";
export function handleBilling(id: string, a: boolean, b: boolean, c: boolean) {
    if (a) { if (b) { if (c) { return billPart1(id, a, b, c) + billPart2(id, a, b, c) + billPart3(id, a, b, c) + billPart4(id, a, b, c) + billPart5(id, a, b, c) + billPart6(id, a, b, c) + billPart7(id, a, b, c) + billAux1(a, b, c) + billAux2(a, b, c) + billAux3(a, b, c) + billAux4(a, b, c) + billAux5(a, b, c) + billAux6(a, b, c) + billAux7(a, b, c); } } }
    return fetchJson(id);
}
"#,
    )
    .unwrap();

    // Cluster 2 in `adapters/`: Automation (7 collaborating files, disjoint from Billing!)
    for i in 1..=7 {
        fs::write(
            root.join(format!("src/adapters/autoPart{i}.ts")),
            format!(
                r#"
import {{ fetchJson }} from "./http";
export function autoPart{i}(id: string, a: boolean, b: boolean, c: boolean) {{
    let x = 0;
    if (a) {{ if (b) {{ if (c) {{ x += 1; }} else {{ x += 2; }} }} }}
    if (b) {{ if (c) {{ x += 3; }} }}
    if (c) {{ if (a) {{ x += 4; }} }}
    return fetchJson(id) + x;
}}
export function autoAux{i}(a: boolean, b: boolean, c: boolean) {{
    let x = 0;
    if (a) {{ if (b) {{ if (c) {{ x += 1; }} }} }}
    if (c) {{ if (b) {{ x += 2; }} }}
    return x;
}}
"#
            ),
        )
        .unwrap();
    }
    fs::write(
        root.join("src/adapters/autoApi.ts"),
        r#"
import { fetchJson } from "./http";
import { autoPart1, autoAux1 } from "./autoPart1";
import { autoPart2, autoAux2 } from "./autoPart2";
import { autoPart3, autoAux3 } from "./autoPart3";
import { autoPart4, autoAux4 } from "./autoPart4";
import { autoPart5, autoAux5 } from "./autoPart5";
import { autoPart6, autoAux6 } from "./autoPart6";
import { autoPart7, autoAux7 } from "./autoPart7";
export function handleAuto(id: string, a: boolean, b: boolean, c: boolean) {
    if (a) { if (b) { if (c) { return autoPart1(id, a, b, c) + autoPart2(id, a, b, c) + autoPart3(id, a, b, c) + autoPart4(id, a, b, c) + autoPart5(id, a, b, c) + autoPart6(id, a, b, c) + autoPart7(id, a, b, c) + autoAux1(a, b, c) + autoAux2(a, b, c) + autoAux3(a, b, c) + autoAux4(a, b, c) + autoAux5(a, b, c) + autoAux6(a, b, c) + autoAux7(a, b, c); } } }
    return fetchJson(id);
}
"#,
    )
    .unwrap();

    // Cohesive folder `src/auth/` where ALL files serve the SAME single requirement `auth.2fa`!
    fs::write(
        root.join("src/auth/totp.ts"),
        r#"
export function checkTotp(a: boolean, b: boolean, c: boolean) {
    if (a) { if (b) { if (c) { return 1; } } }
    if (b) { if (c) { return 2; } }
    return 0;
}
"#,
    )
    .unwrap();
    fs::write(
        root.join("src/auth/totpRoute.ts"),
        r#"
import { checkTotp } from "./totp";
export function totpEndpoint(a: boolean, b: boolean, c: boolean) {
    if (a) { if (b) { if (c) { return checkTotp(a, b, c); } } }
    return 0;
}
"#,
    )
    .unwrap();
    fs::write(
        root.join("src/auth/webauthn.ts"),
        r#"
export function checkWebAuthn(a: boolean, b: boolean, c: boolean) {
    if (a) { if (b) { if (c) { return 1; } } }
    if (b) { if (c) { return 2; } }
    return 0;
}
"#,
    )
    .unwrap();
    fs::write(
        root.join("src/auth/webauthnRoute.ts"),
        r#"
import { checkWebAuthn } from "./webauthn";
export function webauthnEndpoint(a: boolean, b: boolean, c: boolean) {
    if (a) { if (b) { if (c) { return checkWebAuthn(a, b, c); } } }
    return 0;
}
"#,
    )
    .unwrap();

    // Kitchen-sink module mixing substantial Billing + Automation clusters inside ONE file!
    let mut sink_src = String::new();
    for (p, fname) in [("bill", "runBillingSink"), ("auto", "runAutoSink")] {
        for i in 1..=8 {
            sink_src.push_str(&format!(
                r#"
function {p}Step{i}(a: boolean, b: boolean, c: boolean) {{
    let x = 0;
    if (a) {{ if (b) {{ if (c) {{ x += {i}; }} else {{ x += 2; }} }} }}
    if (b) {{ if (c) {{ x += 3; }} }}
    return x;
}}
"#
            ));
        }
        sink_src.push_str(&format!(
            r#"
export function {fname}(a: boolean, b: boolean, c: boolean) {{
    let s = {p}Step1(a, b, c) + {p}Step2(a, b, c) + {p}Step3(a, b, c) + {p}Step4(a, b, c) + {p}Step5(a, b, c) + {p}Step6(a, b, c) + {p}Step7(a, b, c) + {p}Step8(a, b, c);
    if (a) {{ if (b) {{ if (c) {{ s += 1; }} }} }}
    return s;
}}
"#
        ));
    }
    sink_src.push_str("function unusedGlue(x: number) { return x; }\nexport function keepGlue() { return unusedGlue(1); }\n");
    fs::write(root.join("src/kitchenSink.ts"), sink_src).unwrap();

    fs::write(
        root.join("src/index.ts"),
        r#"
import { handleBilling } from "./adapters/billingApi";
import { handleAuto } from "./adapters/autoApi";
import { totpEndpoint } from "./auth/totpRoute";
import { webauthnEndpoint } from "./auth/webauthnRoute";
import { runBillingSink, runAutoSink, keepGlue } from "./kitchenSink";
export function main() {
    handleBilling("1", true, true, true);
    handleAuto("1", true, true, true);
    totpEndpoint(true, true, true);
    webauthnEndpoint(true, true, true);
    runBillingSink(true, true, true);
    runAutoSink(true, true, true);
    keepGlue();
}
"#,
    )
    .unwrap();

    let spec = resolve_spec(
        root,
        &ComplexitySpec {
            requirements: vec![
                Requirement {
                    id: "billing.invoices".to_string(),
                    summary: "Billing invoices".to_string(),
                    protects: vec![],
                    volatility: None,
                    flag: None,
                    verify: None,
                },
                Requirement {
                    id: "automation.jobs".to_string(),
                    summary: "Automation runner".to_string(),
                    protects: vec![],
                    volatility: None,
                    flag: None,
                    verify: None,
                },
                Requirement {
                    id: "auth.2fa".to_string(),
                    summary: "Two-factor auth".to_string(),
                    protects: vec![],
                    volatility: None,
                    flag: None,
                    verify: None,
                },
            ],
            ..Default::default()
        },
    )
    .unwrap();
    let map = ComplexityMap {
        entry_points: vec!["src/index.ts".to_string()],
        extra_entry_points: vec![],
        mappings: vec![
            TraceMapping {
                target: "src/adapters/billingApi.ts".to_string(),
                satisfies: vec!["billing.invoices".to_string()],
            },
            TraceMapping {
                target: "src/adapters/autoApi.ts".to_string(),
                satisfies: vec!["automation.jobs".to_string()],
            },
            TraceMapping {
                target: "src/auth/totpRoute.ts".to_string(),
                satisfies: vec!["auth.2fa".to_string()],
            },
            TraceMapping {
                target: "src/auth/webauthnRoute.ts".to_string(),
                satisfies: vec!["auth.2fa".to_string()],
            },
            TraceMapping {
                target: "src/kitchenSink.ts::runBillingSink".to_string(),
                satisfies: vec!["billing.invoices".to_string()],
            },
            TraceMapping {
                target: "src/kitchenSink.ts::runAutoSink".to_string(),
                satisfies: vec!["automation.jobs".to_string()],
            },
        ],
        delegated: vec![],
    };
    let policy = ComplexityPolicy::default();
    let ir = extract_repo(root, &spec, &map).unwrap();
    let report = engine::analyze(&ir, &spec, &map, &policy);

    assert!(
        report.findings.iter().any(|f| {
            f.kind == FindingKind::MixedResponsibilityDirectory && f.node_id == "src/adapters"
        }),
        "expected src/adapters mixing billing + automation to be flagged: {report:#?}"
    );
    assert!(
        !report.findings.iter().any(|f| {
            f.kind == FindingKind::MixedResponsibilityDirectory && f.node_id == "src/auth"
        }),
        "cohesive src/auth folder serving one requirement auth.2fa must NOT be flagged: {report:#?}"
    );
    assert!(
        report.findings.iter().any(|f| {
            f.kind == FindingKind::MixedResponsibilityModule && f.node_id == "src/kitchenSink.ts"
        }),
        "expected src/kitchenSink.ts mixing billing + automation clusters to be flagged: {report:#?}"
    );
}

#[test]
fn hierarchical_requirements_roll_up_self_total_and_satisfy_parent_coverage() {
    let dir = TempDir::new().unwrap();
    let root = dir.path();
    fs::create_dir_all(root.join("src")).unwrap();

    fs::write(
        root.join("src/shared.ts"),
        "export function trim(s: string) { if (s.length > 0) { return s.trim(); } return s; }\n",
    )
    .unwrap();
    fs::write(
        root.join("src/tsExtract.ts"),
        r#"
import { trim } from "./shared";
export function parseTs(s: string, jsx: boolean) {
    const t = trim(s);
    if (jsx) { if (t.length > 2) { return t; } }
    return t;
}
"#,
    )
    .unwrap();
    fs::write(
        root.join("src/rustExtract.ts"),
        r#"
import { trim } from "./shared";
export function parseRust(s: string, edition: number) {
    const t = trim(s);
    if (edition >= 2018) { if (t.length > 1) { return t; } }
    return t;
}
"#,
    )
    .unwrap();
    fs::write(
        root.join("src/index.ts"),
        r#"
import { parseTs } from "./tsExtract";
import { parseRust } from "./rustExtract";
export function main() {
    parseTs("a", true);
    parseRust("b", 2021);
}
"#,
    )
    .unwrap();

    let spec = resolve_spec(
        root,
        &ComplexitySpec {
            requirements: vec![
                // Parent requirement has NO direct mapping — covered by children!
                Requirement {
                    id: "cx.extract".to_string(),
                    summary: "Extract all languages".to_string(),
                    protects: vec![],
                    volatility: None,
                    flag: None,
                    verify: None,
                },
                Requirement {
                    id: "cx.extract.ts".to_string(),
                    summary: "Extract TypeScript".to_string(),
                    protects: vec![],
                    volatility: None,
                    flag: None,
                    verify: None,
                },
                Requirement {
                    id: "cx.extract.rust".to_string(),
                    summary: "Extract Rust".to_string(),
                    protects: vec![],
                    volatility: None,
                    flag: None,
                    verify: None,
                },
                Requirement {
                    id: "cx.cli".to_string(),
                    summary: "CLI entry".to_string(),
                    protects: vec![],
                    volatility: None,
                    flag: None,
                    verify: None,
                },
            ],
            ..Default::default()
        },
    )
    .unwrap();
    let map = ComplexityMap {
        entry_points: vec!["src/index.ts".to_string()],
        extra_entry_points: vec![],
        mappings: vec![
            // Parent `cx.extract` directly owns cross-cutting shared AST utility `src/shared.ts`!
            TraceMapping {
                target: "src/shared.ts".to_string(),
                satisfies: vec!["cx.extract".to_string()],
            },
            TraceMapping {
                target: "src/tsExtract.ts".to_string(),
                satisfies: vec!["cx.extract.ts".to_string()],
            },
            TraceMapping {
                target: "src/rustExtract.ts".to_string(),
                satisfies: vec!["cx.extract.rust".to_string()],
            },
            TraceMapping {
                target: "src/index.ts".to_string(),
                satisfies: vec!["cx.cli".to_string()],
            },
        ],
        delegated: vec![],
    };
    let policy = ComplexityPolicy::default();
    let ir = extract_repo(root, &spec, &map).unwrap();
    let report = engine::analyze(&ir, &spec, &map, &policy);

    assert!(
        report.passes_policy && report.total_certified_savings == 0,
        "parent requirement cx.extract with direct cross-cutting code + children must pass: {report:#?}"
    );

    // Query parent prefix `cx.extract`: own=shared.ts (cog=1), children={ts (cog=3), rust (cog=3)},
    // subtree = own + children = 1 + 3 + 3 = 7!
    let parent_q = engine::query_requirements(&ir, &spec, &map, "cx.extract", 10, false);
    assert_eq!(parent_q.matches.len(), 1);
    let m = &parent_q.matches[0];
    assert_eq!(m.requirement_id, "cx.extract");
    assert_eq!(m.children.len(), 2);
    let ts_child = m.children.iter().find(|c| c.requirement_id == "cx.extract.ts").unwrap();
    let rust_child = m.children.iter().find(|c| c.requirement_id == "cx.extract.rust").unwrap();
    assert_eq!(m.self_cognitive, 1);
    assert_eq!(ts_child.self_cognitive, 3);
    assert_eq!(rust_child.self_cognitive, 3);
    assert_eq!(
        m.subtree_cognitive,
        m.self_cognitive + ts_child.subtree_cognitive + rust_child.subtree_cognitive
    );
    assert!(m.total_cognitive >= m.subtree_cognitive);

    // Query synthetic root prefix `cx`: own=0 (no direct targets), subtree rolls up cx.extract + cx.cli
    let root_q = engine::query_requirements(&ir, &spec, &map, "cx", 10, false);
    assert_eq!(root_q.matches.len(), 1);
    assert_eq!(root_q.matches[0].requirement_id, "cx");
    assert_eq!(root_q.matches[0].self_cognitive, 0);
    assert_eq!(root_q.matches[0].children.len(), 2);
    assert_eq!(root_q.matches[0].subtree_cognitive, 7);
}

#[test]
fn mixed_responsibility_requirement_flags_coarse_god_requirement_and_clears_when_decomposed() {
    let dir = TempDir::new().unwrap();
    let root = dir.path();
    fs::create_dir_all(root.join("src")).unwrap();

    // Three independent, non-collaborating language subgraphs with substantial multi-file mass
    for (lang, prefix) in [("ts", "Ts"), ("rust", "Rust"), ("py", "Py")] {
        for part in 1..=5 {
            fs::write(
                root.join(format!("src/{lang}_parse{part}.ts")),
                format!(
                    r#"
export function parse{prefix}{part}A(a: boolean, b: boolean, c: boolean) {{
    let x = 0;
    if (a) {{ if (b) {{ if (c) {{ x += 1; }} else {{ x += 2; }} }} }}
    if (b) {{ if (c) {{ x += 3; }} }}
    return x;
}}
export function parse{prefix}{part}B(a: boolean, b: boolean, c: boolean) {{
    let x = 0;
    if (a) {{ if (b) {{ if (c) {{ x += 1; }} }} }}
    if (c) {{ if (a) {{ x += 2; }} }}
    return x;
}}
export function parse{prefix}{part}C(a: boolean, b: boolean, c: boolean) {{
    let x = 0;
    if (a) {{ if (b) {{ x += 1; }} }}
    if (b) {{ if (c) {{ x += 2; }} }}
    return x;
}}
"#
                ),
            )
            .unwrap();
        }
        fs::write(
            root.join(format!("src/{lang}_resolve.ts")),
            format!(
                r#"
import {{ parse{prefix}1A, parse{prefix}1B, parse{prefix}1C }} from "./{lang}_parse1";
import {{ parse{prefix}2A, parse{prefix}2B, parse{prefix}2C }} from "./{lang}_parse2";
import {{ parse{prefix}3A, parse{prefix}3B, parse{prefix}3C }} from "./{lang}_parse3";
import {{ parse{prefix}4A, parse{prefix}4B, parse{prefix}4C }} from "./{lang}_parse4";
import {{ parse{prefix}5A, parse{prefix}5B, parse{prefix}5C }} from "./{lang}_parse5";
export function resolve{prefix}(a: boolean, b: boolean, c: boolean) {{
    let s = parse{prefix}1A(a, b, c) + parse{prefix}1B(a, b, c) + parse{prefix}1C(a, b, c)
        + parse{prefix}2A(a, b, c) + parse{prefix}2B(a, b, c) + parse{prefix}2C(a, b, c)
        + parse{prefix}3A(a, b, c) + parse{prefix}3B(a, b, c) + parse{prefix}3C(a, b, c)
        + parse{prefix}4A(a, b, c) + parse{prefix}4B(a, b, c) + parse{prefix}4C(a, b, c)
        + parse{prefix}5A(a, b, c) + parse{prefix}5B(a, b, c) + parse{prefix}5C(a, b, c);
    if (a) {{ if (b) {{ if (c) {{ s += 1; }} }} }}
    if (c) {{ if (b) {{ s += 2; }} }}
    return s;
}}
"#
            ),
        )
        .unwrap();
    }

    fs::write(
        root.join("src/index.ts"),
        r#"
import { resolveTs } from "./ts_resolve";
import { resolveRust } from "./rust_resolve";
import { resolvePy } from "./py_resolve";
export function main() {
    resolveTs(true, true, true);
    resolveRust(true, true, true);
    resolvePy(true, true, true);
}
"#,
    )
    .unwrap();

    // 1. Coarse God Requirement: all 6 files mapped to one requirement `extract.all`
    let coarse_spec = resolve_spec(
        root,
        &ComplexitySpec {
            requirements: vec![
                Requirement {
                    id: "extract.all".to_string(),
                    summary: "Extract everything".to_string(),
                    protects: vec![],
                    volatility: None,
                    flag: None,
                    verify: None,
                },
                Requirement {
                    id: "cli.main".to_string(),
                    summary: "CLI".to_string(),
                    protects: vec![],
                    volatility: None,
                    flag: None,
                    verify: None,
                },
            ],
            ..Default::default()
        },
    )
    .unwrap();
    let coarse_map = ComplexityMap {
        entry_points: vec!["src/index.ts".to_string()],
        extra_entry_points: vec![],
        mappings: vec![
            TraceMapping {
                target: "src/index.ts".to_string(),
                satisfies: vec!["cli.main".to_string()],
            },
            TraceMapping {
                target: "src/ts_resolve.ts".to_string(),
                satisfies: vec!["extract.all".to_string()],
            },
            TraceMapping {
                target: "src/rust_resolve.ts".to_string(),
                satisfies: vec!["extract.all".to_string()],
            },
            TraceMapping {
                target: "src/py_resolve.ts".to_string(),
                satisfies: vec!["extract.all".to_string()],
            },
        ],
        delegated: vec![],
    };
    let policy = ComplexityPolicy::default();
    let ir_coarse = extract_repo(root, &coarse_spec, &coarse_map).unwrap();
    let report_coarse = engine::analyze(&ir_coarse, &coarse_spec, &coarse_map, &policy);
    assert!(
        report_coarse.findings.iter().any(|f| {
            f.kind == FindingKind::MixedResponsibilityRequirement && f.node_id == "extract.all"
        }),
        "expected coarse God Requirement extract.all to be flagged: {report_coarse:#?}"
    );

    // 1b. Adding a single token child `extract.all.meta` does NOT mask the 3 unrelated
    // subgraphs still directly owned by parent `extract.all`!
    let mut partial_spec_raw = ComplexitySpec {
        requirements: vec![
            Requirement {
                id: "extract.all".to_string(),
                summary: "Extract everything".to_string(),
                protects: vec![],
                volatility: None,
                flag: None,
                verify: None,
            },
            Requirement {
                id: "extract.all.meta".to_string(),
                summary: "Token child".to_string(),
                protects: vec![],
                volatility: None,
                flag: None,
                verify: None,
            },
            Requirement {
                id: "cli.main".to_string(),
                summary: "CLI".to_string(),
                protects: vec![],
                volatility: None,
                flag: None,
                verify: None,
            },
        ],
        ..Default::default()
    };
    let partial_spec = resolve_spec(root, &partial_spec_raw).unwrap();
    let _ = &mut partial_spec_raw;
    let ir_partial = extract_repo(root, &partial_spec, &coarse_map).unwrap();
    let report_partial = engine::analyze(&ir_partial, &partial_spec, &coarse_map, &policy);
    assert!(
        report_partial.findings.iter().any(|f| {
            f.kind == FindingKind::MixedResponsibilityRequirement && f.node_id == "extract.all"
        }),
        "adding a child must not exempt parent extract.all from mixed-req checks: {report_partial:#?}"
    );

    // 2. Decomposed into hierarchical leaves `extract.ts`, `extract.rust`, `extract.py` -> clears!
    let fine_spec = resolve_spec(
        root,
        &ComplexitySpec {
            requirements: vec![
                Requirement {
                    id: "extract".to_string(),
                    summary: "Extract all".to_string(),
                    protects: vec![],
                    volatility: None,
                    flag: None,
                    verify: None,
                },
                Requirement {
                    id: "extract.ts".to_string(),
                    summary: "TS".to_string(),
                    protects: vec![],
                    volatility: None,
                    flag: None,
                    verify: None,
                },
                Requirement {
                    id: "extract.rust".to_string(),
                    summary: "Rust".to_string(),
                    protects: vec![],
                    volatility: None,
                    flag: None,
                    verify: None,
                },
                Requirement {
                    id: "extract.py".to_string(),
                    summary: "Python".to_string(),
                    protects: vec![],
                    volatility: None,
                    flag: None,
                    verify: None,
                },
                Requirement {
                    id: "cli.main".to_string(),
                    summary: "CLI".to_string(),
                    protects: vec![],
                    volatility: None,
                    flag: None,
                    verify: None,
                },
            ],
            ..Default::default()
        },
    )
    .unwrap();
    let fine_map = ComplexityMap {
        entry_points: vec!["src/index.ts".to_string()],
        extra_entry_points: vec![],
        mappings: vec![
            TraceMapping {
                target: "src/index.ts".to_string(),
                satisfies: vec!["cli.main".to_string()],
            },
            TraceMapping {
                target: "src/ts_resolve.ts".to_string(),
                satisfies: vec!["extract.ts".to_string()],
            },
            TraceMapping {
                target: "src/rust_resolve.ts".to_string(),
                satisfies: vec!["extract.rust".to_string()],
            },
            TraceMapping {
                target: "src/py_resolve.ts".to_string(),
                satisfies: vec!["extract.py".to_string()],
            },
        ],
        delegated: vec![],
    };
    let ir_fine = extract_repo(root, &fine_spec, &fine_map).unwrap();
    let report_fine = engine::analyze(&ir_fine, &fine_spec, &fine_map, &policy);
    assert!(
        !report_fine
            .findings
            .iter()
            .any(|f| f.kind == FindingKind::MixedResponsibilityRequirement),
        "decomposed leaf requirements must not trigger MixedResponsibilityRequirement: {report_fine:#?}"
    );
}

#[test]
fn three_way_parallel_dispatch_module_is_flagged_as_mixed_responsibility() {
    let dir = TempDir::new().unwrap();
    let root = dir.path();
    fs::create_dir_all(root.join("src")).unwrap();

    // Horizontal kitchen-sink: thin dispatcher + shared helper + 3 substantial parallel language clusters
    let mut src = String::from("function helper(x: number) { return x + 1; }\n");
    for (lang, prefix) in [("ts", "Ts"), ("rust", "Rust"), ("py", "Py")] {
        for part in 1..=5 {
            src.push_str(&format!(
                r#"
function {lang}Leaf{part}(a: boolean, b: boolean, c: boolean) {{
    let s = 0;
    if (a) {{ if (b) {{ if (c) {{ s += helper({part}); }} else {{ s += 2; }} }} }}
    if (b) {{ if (a) {{ s += 3; }} }}
    return s;
}}
"#
            ));
        }
        src.push_str(&format!(
            r#"
function visit{prefix}(a: boolean, b: boolean, c: boolean) {{
    let r = {lang}Leaf1(a, b, c) + {lang}Leaf2(a, b, c) + {lang}Leaf3(a, b, c) + {lang}Leaf4(a, b, c) + {lang}Leaf5(a, b, c);
    if (a) {{ if (b) {{ r += 1; }} }}
    return r;
}}
"#
        ));
    }
    src.push_str(
        r#"
export function dispatch(lang: string, a: boolean, b: boolean, c: boolean) {
    switch (lang) {
        case "ts": return visitTs(a, b, c);
        case "rust": return visitRust(a, b, c);
        default: return visitPy(a, b, c);
    }
}
"#,
    );
    fs::write(root.join("src/visitors.ts"), src).unwrap();
    fs::write(
        root.join("src/index.ts"),
        "import { dispatch } from \"./visitors\";\nexport function main() { dispatch(\"ts\", true, true, true); }\n",
    )
    .unwrap();

    let spec = ResolvedSpec::default();
    let map = ComplexityMap::default();
    let policy = ComplexityPolicy::default();
    let ir = extract_repo(root, &spec, &map).unwrap();
    let report = engine::analyze(&ir, &spec, &map, &policy);

    assert!(
        report.findings.iter().any(|f| {
            f.kind == FindingKind::MixedResponsibilityModule && f.node_id == "src/visitors.ts"
        }),
        "expected 3-way horizontal dispatcher src/visitors.ts to be flagged: {report:#?}"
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
fn go_module_and_workspace_imports_same_package_siblings_and_dead_detection() {
    let dir = TempDir::new().unwrap();
    let root = dir.path();
    fs::create_dir_all(root.join("cmd/app")).unwrap();
    fs::create_dir_all(root.join("internal/auth")).unwrap();
    fs::create_dir_all(root.join("internal/legacy")).unwrap();
    fs::create_dir_all(root.join("pkg/initonly")).unwrap();
    fs::create_dir_all(root.join("sdk")).unwrap();
    fs::create_dir_all(root.join("internal/auth/testdata")).unwrap();

    fs::write(root.join("go.mod"), "module example.com/demo\n\ngo 1.24\n").unwrap();
    fs::write(
        root.join("go.work"),
        "go 1.24\n\nuse (\n\t.\n\t./sdk\n)\n",
    )
    .unwrap();
    fs::write(root.join("sdk/go.mod"), "module example.com/demo/sdk\n\ngo 1.24\n").unwrap();

    fs::write(
        root.join("cmd/app/main.go"),
        r#"package main

import (
	"example.com/demo/internal/auth"
	"example.com/demo/sdk"
	_ "example.com/demo/pkg/initonly"
)

func main() {
	svc := auth.NewService()
	_ = svc.Verify("tok")
	_ = sdk.Version()
}
"#,
    )
    .unwrap();
    fs::write(
        root.join("internal/auth/auth.go"),
        r#"package auth

type Service struct{}

func NewService() *Service {
	return &Service{}
}

func (s *Service) Verify(tok string) bool {
	return normalizeToken(tok) != ""
}

func unusedLocal() int {
	return 99
}
"#,
    )
    .unwrap();
    // Same-package sibling file defining unexported helper called from auth.go (no import needed!)
    fs::write(
        root.join("internal/auth/helper.go"),
        r#"package auth

func normalizeToken(s string) string {
	if s == "" {
		return ""
	}
	return s
}
"#,
    )
    .unwrap();
    // Blank-imported package with init() — must be reachable and init() must NOT be DeadSymbol
    fs::write(
        root.join("pkg/initonly/reg.go"),
        r#"package initonly

var registered bool

func init() {
	registered = true
}
"#,
    )
    .unwrap();
    // Workspace sub-module
    fs::write(
        root.join("sdk/sdk.go"),
        r#"package sdk

func Version() string {
	return "1.0.0"
}
"#,
    )
    .unwrap();
    // Genuinely unreachable Go module
    fs::write(
        root.join("internal/legacy/dead.go"),
        r#"package legacy

func Obsolete() int {
	return 42
}
"#,
    )
    .unwrap();
    // Ignored files: *_test.go, testdata/, and //go:build ignore
    fs::write(
        root.join("internal/auth/auth_test.go"),
        "package auth\nfunc TestVerify() {}\n",
    )
    .unwrap();
    fs::write(
        root.join("internal/auth/testdata/fixture.go"),
        "package fixture\nfunc Fixture() {}\n",
    )
    .unwrap();
    fs::write(
        root.join("cmd/app/gen.go"),
        "//go:build ignore\n\npackage main\nfunc main() {}\n",
    )
    .unwrap();

    let raw_spec = ComplexitySpec {
        requirements: vec![
            Requirement {
                id: "auth.verify".to_string(),
                summary: "Verify auth tokens".to_string(),
                protects: vec![],
                volatility: None,
                flag: None,
                verify: None,
            },
            Requirement {
                id: "sdk.version".to_string(),
                summary: "Expose SDK version".to_string(),
                protects: vec![],
                volatility: None,
                flag: None,
                verify: None,
            },
        ],
        ..Default::default()
    };
    let map = ComplexityMap {
        entry_points: vec![],
        extra_entry_points: vec![],
        mappings: vec![
            TraceMapping {
                target: "cmd/app/main.go".to_string(),
                satisfies: vec!["auth.verify".to_string()],
            },
            TraceMapping {
                target: "sdk/sdk.go::Version".to_string(),
                satisfies: vec!["sdk.version".to_string()],
            },
        ],
        delegated: vec![],
    };
    let spec = resolve_spec(root, &raw_spec).unwrap();
    let policy = ComplexityPolicy::default();
    let ir = extract_repo(root, &spec, &map).unwrap();
    let report = engine::analyze(&ir, &spec, &map, &policy);

    assert_eq!(ir.boundary_mode, BoundaryMode::ClosedWorld);
    assert_eq!(ir.roots, vec!["cmd/app/main.go"]);
    // Ignored files must not appear in IR
    assert!(!ir.nodes.iter().any(|n| n.id.ends_with("_test.go")));
    assert!(!ir.nodes.iter().any(|n| n.id.contains("testdata/")));
    assert!(!ir.nodes.iter().any(|n| n.id == "cmd/app/gen.go"));

    // Dead Go module & dead unexported helper caught
    assert!(
        report.findings.iter().any(|f| {
            f.kind == FindingKind::DeadModule && f.node_id == "internal/legacy/dead.go"
        }),
        "expected DeadModule for internal/legacy/dead.go: {report:#?}"
    );
    assert!(
        report.findings.iter().any(|f| {
            f.kind == FindingKind::DeadSymbol && f.node_id == "internal/auth/auth.go::unusedLocal"
        }),
        "expected DeadSymbol for unusedLocal: {report:#?}"
    );

    // Same-package sibling helper, workspace sdk, and blank-imported init() must NOT be dead
    assert!(!report.findings.iter().any(|f| f.node_id.contains("helper.go")));
    assert!(!report.findings.iter().any(|f| f.node_id.contains("initonly")));
    assert!(!report.findings.iter().any(|f| f.node_id.contains("sdk/sdk.go")));

    // Reverse trace on sibling helper traces upward through auth.go -> main.go -> auth.verify
    let tr = engine::trace_target(&ir, &spec, &map, "internal/auth/helper.go::normalizeToken");
    assert!(tr.exists && tr.reachable_from_roots);
    assert!(
        tr.requirements
            .iter()
            .any(|r| r.requirement_id == "auth.verify"),
        "expected normalizeToken to trace to auth.verify: {tr:#?}"
    );
}

#[test]
fn go_else_if_switch_complexity_and_generic_method_receivers() {
    let dir = TempDir::new().unwrap();
    let root = dir.path();
    fs::write(root.join("go.mod"), "module example.com/cx\n\ngo 1.24\n").unwrap();
    fs::write(
        root.join("main.go"),
        r#"package main

type Box[T any] struct{ val T }

func (b *Box[T]) FlatDispatch(k int) int {
	switch k {
	case 1:
		return 1
	case 2:
		return 2
	case 3:
		return 3
	case 4:
		return 4
	case 5:
		return 5
	default:
		return 0
	}
}

func ElseIfChain(x int) int {
	if x == 1 {
		return 1
	} else if x == 2 {
		return 2
	} else if x == 3 {
		return 3
	} else if x == 4 {
		return 4
	}
	return 0
}

func main() {
	b := &Box[int]{val: 1}
	_ = b.FlatDispatch(ElseIfChain(2))
}
"#,
    )
    .unwrap();

    let spec = ResolvedSpec::default();
    let map = ComplexityMap::default();
    let ir = extract_repo(root, &spec, &map).unwrap();
    let main_node = ir.nodes.iter().find(|n| n.id == "main.go").unwrap();

    let flat = main_node
        .symbols
        .iter()
        .find(|s| s.name == "Box.FlatDispatch")
        .expect("expected generic receiver method Box.FlatDispatch");
    assert!(flat.exported);
    assert_eq!(flat.cognitive, 1, "flat Go switch should have cognitive=1");
    assert_eq!(flat.cyclomatic, 6, "5 cases + base 1 = cyclomatic 6");

    let chain = main_node
        .symbols
        .iter()
        .find(|s| s.name == "ElseIfChain")
        .expect("expected ElseIfChain");
    assert_eq!(
        chain.cognitive, 4,
        "4-branch else-if chain should have linear cognitive=4, not quadratic nesting"
    );
}

#[test]
fn go_open_world_library_protects_public_packages_and_flags_unused_internal() {
    let dir = TempDir::new().unwrap();
    let root = dir.path();
    fs::create_dir_all(root.join("pkg")).unwrap();
    fs::create_dir_all(root.join("internal/used")).unwrap();
    fs::create_dir_all(root.join("internal/unused")).unwrap();

    fs::write(root.join("go.mod"), "module example.com/lib\n\ngo 1.24\n").unwrap();
    fs::write(
        root.join("pkg/api.go"),
        r#"package pkg

import "example.com/lib/internal/used"

func Run() string {
	return used.Do()
}
"#,
    )
    .unwrap();
    fs::write(
        root.join("internal/used/used.go"),
        "package used\n\nfunc Do() string { return \"ok\" }\n",
    )
    .unwrap();
    fs::write(
        root.join("internal/unused/unused.go"),
        "package unused\n\nfunc Orphan() string { return \"nope\" }\n",
    )
    .unwrap();

    let spec = ResolvedSpec::default();
    let map = ComplexityMap::default();
    let policy = ComplexityPolicy::default();
    let ir = extract_repo(root, &spec, &map).unwrap();
    let report = engine::analyze(&ir, &spec, &map, &policy);

    assert_eq!(ir.boundary_mode, BoundaryMode::OpenWorld);
    assert_eq!(ir.roots, vec!["pkg/api.go"]);
    assert!(!report.findings.iter().any(|f| f.node_id == "internal/used/used.go"));
    assert!(
        report.findings.iter().any(|f| {
            f.kind == FindingKind::DeadModule && f.node_id == "internal/unused/unused.go"
        }),
        "expected DeadModule for internal/unused/unused.go: {report:#?}"
    );
}

#[test]
fn go_method_set_attachment_doc_file_and_interface_schema_vs_wrapper_port() {
    let dir = TempDir::new().unwrap();
    let root = dir.path();
    fs::create_dir_all(root.join("cmd/app")).unwrap();
    fs::create_dir_all(root.join("pkg/msg")).unwrap();
    fs::create_dir_all(root.join("pkg/all")).unwrap();
    fs::create_dir_all(root.join("pkg/driver")).unwrap();

    fs::write(root.join("go.mod"), "module example.com/iface\n\ngo 1.24\n").unwrap();
    fs::write(
        root.join("cmd/app/main.go"),
        r#"package main

import (
	_ "example.com/iface/pkg/all"
	"example.com/iface/pkg/msg"
)

func main() {
	m := msg.NewMessage("hi")
	var _ msg.Formatter = m
	_ = m.Text
}
"#,
    )
    .unwrap();
    // Blank-import-only registration bridge (zero decls, has import) -> MUST stay live and link driver!
    fs::write(
        root.join("pkg/all/all.go"),
        "package all\n\nimport _ \"example.com/iface/pkg/driver\"\n",
    )
    .unwrap();
    fs::write(
        root.join("pkg/driver/driver.go"),
        "package driver\n\nvar loaded bool\n\nfunc init() { loaded = true }\n",
    )
    .unwrap();
    // Package doc-only file (zero declarations) -> skipped, never DeadModule
    fs::write(root.join("pkg/msg/doc.go"), "// Package msg defines messages.\npackage msg\n")
        .unwrap();
    // Pure interface + struct contract -> Schema (NOT inlineable ShallowPort!)
    fs::write(
        root.join("pkg/msg/types.go"),
        r#"package msg

type Formatter interface {
	String() string
}

type Message struct {
	Text string
}

func NewMessage(t string) Message {
	return Message{Text: t}
}
"#,
    )
    .unwrap();
    // Sibling file attaching exported String() method to Message -> live via method-set attachment!
    fs::write(
        root.join("pkg/msg/format.go"),
        r#"package msg

func (m Message) String() string {
	return m.Text
}
"#,
    )
    .unwrap();

    let spec = ResolvedSpec::default();
    let map = ComplexityMap::default();
    let policy = ComplexityPolicy::default();
    let ir = extract_repo(root, &spec, &map).unwrap();
    let report = engine::analyze(&ir, &spec, &map, &policy);

    assert!(!ir.nodes.iter().any(|n| n.id == "pkg/msg/doc.go"));
    assert!(
        !report
            .findings
            .iter()
            .any(|f| f.node_id == "pkg/driver/driver.go" || f.node_id == "pkg/all/all.go"),
        "blank-import-only registration bridge must keep driver live: {report:#?}"
    );
    assert!(
        !report
            .findings
            .iter()
            .any(|f| f.node_id == "pkg/msg/format.go"),
        "method-set sibling pkg/msg/format.go must stay live: {report:#?}"
    );
    assert!(
        !report
            .findings
            .iter()
            .any(|f| f.kind == FindingKind::ShallowPort),
        "pure Go interface/types file must not be flagged as ShallowPort: {report:#?}"
    );
}

#[test]
fn unexported_ts_class_constructor_is_live_when_class_is_instantiated() {
    let dir = TempDir::new().unwrap();
    let root = dir.path();
    fs::create_dir_all(root.join("src")).unwrap();

    fs::write(
        root.join("src/index.ts"),
        r#"
class ApiError extends Error {
  readonly status: number;
  constructor(status: number, message: string) {
    super(message);
    this.status = status;
  }
}

class UnusedInternalError extends Error {
  constructor(message: string) {
    super(message);
  }
}

export function handle(ok: boolean): string {
  if (!ok) {
    throw new ApiError(400, "bad request");
  }
  return "ok";
}
"#,
    )
    .unwrap();

    let spec = ResolvedSpec::default();
    let map = ComplexityMap::default();
    let policy = ComplexityPolicy::default();
    let ir = extract_repo(root, &spec, &map).unwrap();
    let report = engine::analyze(&ir, &spec, &map, &policy);

    assert!(
        !report
            .findings
            .iter()
            .any(|f| f.node_id == "src/index.ts::ApiError.constructor"),
        "instantiated unexported class constructor must NOT be flagged as DeadSymbol: {report:#?}"
    );
    assert!(
        report.findings.iter().any(|f| {
            f.kind == FindingKind::DeadSymbol && f.node_id == "src/index.ts::UnusedInternalError"
        }),
        "genuinely unused unexported class must still be flagged as DeadSymbol: {report:#?}"
    );
}

#[test]
fn reexport_barrel_shims_are_flagged_as_shallow_ports_while_open_world_root_is_protected() {
    let dir = TempDir::new().unwrap();
    let root = dir.path();
    fs::create_dir_all(root.join("src/billing")).unwrap();

    fs::write(
        root.join("src/billing/plan.ts"),
        r#"
export interface BillingPlan { id: string; name: string; seats: number; priceCents: number; }
export function createPlan(id: string, name: string): BillingPlan {
    return { id, name, seats: 1, priceCents: 100 };
}
"#,
    )
    .unwrap();
    fs::write(
        root.join("src/billing/checkout.ts"),
        r#"
export interface CheckoutInput { orgId: string; planId: string; returnUrl: string; }
export function startCheckout(input: CheckoutInput): string {
    return input.orgId + ":" + input.planId;
}
"#,
    )
    .unwrap();
    // Pure internal re-export barrel: zero logic, hides nothing, each caller only uses one target!
    fs::write(
        root.join("src/billing/index.ts"),
        r#"
export type { BillingPlan } from "./plan.ts";
export { createPlan } from "./plan.ts";
export type { CheckoutInput } from "./checkout.ts";
export { startCheckout } from "./checkout.ts";
"#,
    )
    .unwrap();
    fs::write(
        root.join("src/plan-caller.ts"),
        "import { createPlan } from \"./billing/index.ts\";\nexport function runPlan() { return createPlan(\"p1\", \"Pro\"); }\n",
    )
    .unwrap();
    fs::write(
        root.join("src/checkout-caller.ts"),
        "import { startCheckout } from \"./billing/index.ts\";\nexport function runCheckout() { return startCheckout({ orgId: \"o\", planId: \"p\", returnUrl: \"/\" }); }\n",
    )
    .unwrap();
    fs::write(
        root.join("src/main.ts"),
        "import { runPlan } from \"./plan-caller.ts\";\nimport { runCheckout } from \"./checkout-caller.ts\";\nexport function main() { return [runPlan(), runCheckout()]; }\n",
    )
    .unwrap();

    let spec = ResolvedSpec::default();
    let map = ComplexityMap {
        entry_points: vec!["src/main.ts".to_string()],
        ..Default::default()
    };
    let policy = ComplexityPolicy::default();
    let ir = extract_repo(root, &spec, &map).unwrap();
    let report = engine::analyze(&ir, &spec, &map, &policy);

    assert!(
        report.findings.iter().any(|f| {
            f.kind == FindingKind::ShallowPort && f.node_id == "src/billing/index.ts"
        }),
        "internal pass-through re-export barrel src/billing/index.ts must be flagged as ShallowPort: {report:#?}"
    );

    // Now treat src/billing/index.ts as an explicit OpenWorld package entry point: must be protected!
    let open_map = ComplexityMap {
        entry_points: vec!["src/billing/index.ts".to_string()],
        ..Default::default()
    };
    let open_ir = extract_repo(root, &spec, &open_map).unwrap();
    let open_report = engine::analyze(&open_ir, &spec, &open_map, &policy);
    assert!(
        !open_report.findings.iter().any(|f| {
            f.kind == FindingKind::ShallowPort && f.node_id == "src/billing/index.ts"
        }),
        "entry-point package root barrel must NOT be flagged as ShallowPort: {open_report:#?}"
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
fn hybrid_half_barrel_reexport_bypass_catches_passthrough_and_clears_when_direct() {
    let dir = TempDir::new().unwrap();
    let root = dir.path();
    fs::create_dir_all(root.join("src")).unwrap();

    fs::write(
        root.join("src/checkout.ts"),
        r#"
export function reserveCheckout(a: string, b: number, c: boolean): number {
    return a.length + b + (c ? 1 : 0);
}
export function releaseCheckout(a: string, b: number): number {
    return a.length + b;
}
"#,
    )
    .unwrap();
    fs::write(
        root.join("src/ordering.ts"),
        r#"
export function compareEvents(x: number, y: number, z: number): number {
    if (x > y) { return z; }
    return x - y;
}
"#,
    )
    .unwrap();
    // Hybrid "half-barrel": defines 1 local concrete function AND pass-through re-exports 2 siblings.
    fs::write(
        root.join("src/stateMachine.ts"),
        r#"
export { reserveCheckout, releaseCheckout } from "./checkout";
export { compareEvents } from "./ordering";
export function evaluateEvent(x: number): number {
    if (x > 0) { return x * 2; }
    return 0;
}
"#,
    )
    .unwrap();
    // Consumer A uses only checkout re-exports; Consumer B uses only ordering; Consumer C uses local evaluateEvent.
    fs::write(
        root.join("src/gateway.ts"),
        "import { reserveCheckout, releaseCheckout } from \"./stateMachine\";\nexport function runGateway() { return reserveCheckout(\"a\", 1, true) + releaseCheckout(\"b\", 2); }\n",
    )
    .unwrap();
    fs::write(
        root.join("src/webhook.ts"),
        "import { compareEvents } from \"./stateMachine\";\nexport function runWebhook() { return compareEvents(1, 2, 3); }\n",
    )
    .unwrap();
    fs::write(
        root.join("src/index.ts"),
        "import { runGateway } from \"./gateway\";\nimport { runWebhook } from \"./webhook\";\nimport { evaluateEvent } from \"./stateMachine\";\nexport function main() { return runGateway() + runWebhook() + evaluateEvent(5); }\n",
    )
    .unwrap();

    let spec = ResolvedSpec::default();
    let map = ComplexityMap::default();
    let policy = ComplexityPolicy::default();
    let ir = extract_repo(root, &spec, &map).unwrap();
    let report = engine::analyze(&ir, &spec, &map, &policy);
    assert!(
        report.findings.iter().any(|f| {
            f.kind == FindingKind::PassThroughReexport && f.node_id == "src/stateMachine.ts"
        }),
        "expected PassThroughReexport finding for hybrid half-barrel, got: {report:#?}"
    );

    // Fix: remove pass-through re-exports and import directly from defining modules.
    fs::write(
        root.join("src/stateMachine.ts"),
        "export function evaluateEvent(x: number): number {\n    if (x > 0) { return x * 2; }\n    return 0;\n}\n",
    )
    .unwrap();
    fs::write(
        root.join("src/gateway.ts"),
        "import { reserveCheckout, releaseCheckout } from \"./checkout\";\nexport function runGateway() { return reserveCheckout(\"a\", 1, true) + releaseCheckout(\"b\", 2); }\n",
    )
    .unwrap();
    fs::write(
        root.join("src/webhook.ts"),
        "import { compareEvents } from \"./ordering\";\nexport function runWebhook() { return compareEvents(1, 2, 3); }\n",
    )
    .unwrap();

    let fixed_ir = extract_repo(root, &spec, &map).unwrap();
    let fixed_report = engine::analyze(&fixed_ir, &spec, &map, &policy);
    assert!(
        !fixed_report
            .findings
            .iter()
            .any(|f| f.kind == FindingKind::PassThroughReexport),
        "PassThroughReexport must clear once direct imports are used: {fixed_report:#?}"
    );
    assert!(
        fixed_report.total_arch_cost < report.total_arch_cost,
        "direct imports should strictly lower Arch Cost ({} -> {})",
        report.total_arch_cost,
        fixed_report.total_arch_cost
    );
}

#[test]
fn over_fragmented_private_sibling_duplicating_shared_deps_is_flagged_and_clears_when_merged() {
    let dir = TempDir::new().unwrap();
    let root = dir.path();
    fs::create_dir_all(root.join("src/billing")).unwrap();
    fs::create_dir_all(root.join("src/ports")).unwrap();

    // Shared domain port with non-trivial surface imported by both caller and private fragment.
    fs::write(
        root.join("src/ports/billing.ts"),
        r#"
export interface BillingPort {
    a: string; b: string; c: string; d: string; e: string;
    f: number; g: number; h: number; i: number; j: number;
}
export function normalizeAmount(a: number, b: number, c: number, d: number): number {
    if (a > b) { return c + d; }
    return a + b;
}
"#,
    )
    .unwrap();

    // Private micro-fragment imported ONLY by sibling evaluator.ts while duplicating ports/billing.ts.
    fs::write(
        root.join("src/billing/price.ts"),
        r#"
import { BillingPort, normalizeAmount } from "../ports/billing";
export function computePrice(p: BillingPort, x: number): number {
    if (x > 0) { return normalizeAmount(x, p.f, p.g, p.h); }
    return 0;
}
"#,
    )
    .unwrap();
    fs::write(
        root.join("src/billing/evaluator.ts"),
        r#"
import { BillingPort, normalizeAmount } from "../ports/billing";
import { computePrice } from "./price";
export function evaluateBilling(p: BillingPort, x: number): number {
    const base = normalizeAmount(x, p.f, p.g, p.h);
    return base + computePrice(p, x);
}
"#,
    )
    .unwrap();
    fs::write(
        root.join("src/index.ts"),
        "import { evaluateBilling } from \"./billing/evaluator\";\nexport function main(p: any) { return evaluateBilling(p, 10); }\n",
    )
    .unwrap();

    let spec = ResolvedSpec::default();
    let map = ComplexityMap::default();
    let policy = ComplexityPolicy::default();
    let ir = extract_repo(root, &spec, &map).unwrap();
    let report = engine::analyze(&ir, &spec, &map, &policy);
    assert!(
        report.findings.iter().any(|f| {
            f.kind == FindingKind::OverFragmentedModule && f.node_id == "src/billing/price.ts"
        }),
        "expected OverFragmentedModule finding for private duplicate-dep fragment, got: {report:#?}"
    );

    // Fix: consolidate private price.ts into evaluator.ts.
    fs::remove_file(root.join("src/billing/price.ts")).unwrap();
    fs::write(
        root.join("src/billing/evaluator.ts"),
        r#"
import { BillingPort, normalizeAmount } from "../ports/billing";
function computePrice(p: BillingPort, x: number): number {
    if (x > 0) { return normalizeAmount(x, p.f, p.g, p.h); }
    return 0;
}
export function evaluateBilling(p: BillingPort, x: number): number {
    const base = normalizeAmount(x, p.f, p.g, p.h);
    return base + computePrice(p, x);
}
"#,
    )
    .unwrap();

    let fixed_ir = extract_repo(root, &spec, &map).unwrap();
    let fixed_report = engine::analyze(&fixed_ir, &spec, &map, &policy);
    assert!(
        !fixed_report
            .findings
            .iter()
            .any(|f| f.kind == FindingKind::OverFragmentedModule),
        "OverFragmentedModule must clear once merged: {fixed_report:#?}"
    );
    assert!(fixed_report.total_arch_cost < report.total_arch_cost);
}

#[test]
fn misplaced_module_with_zero_sibling_edges_is_flagged_and_clears_when_relocated() {
    let dir = TempDir::new().unwrap();
    let root = dir.path();
    fs::create_dir_all(root.join("src/billing")).unwrap();
    fs::create_dir_all(root.join("src/automation")).unwrap();

    fs::write(
        root.join("src/billing/repo.ts"),
        "export function saveInvoice(id: string): string { return id; }\n",
    )
    .unwrap();
    // Misplaced: lives in src/billing/, has 0 links inside src/billing/, 100% called by src/automation/.
    fs::write(
        root.join("src/billing/webhookSignature.ts"),
        "export function verifySignature(sig: string, body: string): boolean { return sig.length > 0 && body.length > 0; }\n",
    )
    .unwrap();
    fs::write(
        root.join("src/automation/webhookApi.ts"),
        "import { verifySignature } from \"../billing/webhookSignature\";\nexport function handleWebhook(s: string, b: string) { return verifySignature(s, b); }\n",
    )
    .unwrap();
    fs::write(
        root.join("src/index.ts"),
        "import { saveInvoice } from \"./billing/repo\";\nimport { handleWebhook } from \"./automation/webhookApi\";\nexport function main() { return saveInvoice(\"1\") + String(handleWebhook(\"s\", \"b\")); }\n",
    )
    .unwrap();

    let spec = ResolvedSpec::default();
    let map = ComplexityMap::default();
    let policy = ComplexityPolicy::default();
    let ir = extract_repo(root, &spec, &map).unwrap();
    let report = engine::analyze(&ir, &spec, &map, &policy);
    assert!(
        report.findings.iter().any(|f| {
            f.kind == FindingKind::MisplacedModule
                && f.node_id == "src/billing/webhookSignature.ts"
                && f.reason.contains("src/automation/")
        }),
        "expected MisplacedModule targeting src/automation/, got: {report:#?}"
    );

    // Fix: relocate into src/automation/.
    fs::rename(
        root.join("src/billing/webhookSignature.ts"),
        root.join("src/automation/webhookSignature.ts"),
    )
    .unwrap();
    fs::write(
        root.join("src/automation/webhookApi.ts"),
        "import { verifySignature } from \"./webhookSignature\";\nexport function handleWebhook(s: string, b: string) { return verifySignature(s, b); }\n",
    )
    .unwrap();

    let fixed_ir = extract_repo(root, &spec, &map).unwrap();
    let fixed_report = engine::analyze(&fixed_ir, &spec, &map, &policy);
    assert!(
        !fixed_report
            .findings
            .iter()
            .any(|f| f.kind == FindingKind::MisplacedModule),
        "MisplacedModule must clear after relocating: {fixed_report:#?}"
    );
}

#[test]
fn git_ref_diff_compares_branch_commit_against_working_tree() {
    use code_complexity_analyzer::extract::extract_repo_at_ref;
    use code_complexity_analyzer::extract::git::resolve_diff_pair;
    use std::process::Command;

    let dir = TempDir::new().unwrap();
    let root = dir.path();
    fs::create_dir_all(root.join("src")).unwrap();

    fs::write(
        root.join("src/index.ts"),
        "import { helper } from \"./helper\";\nexport function main() { return helper(1); }\n",
    )
    .unwrap();
    fs::write(
        root.join("src/helper.ts"),
        "export function helper(x: number): number { if (x > 0) { return x + 1; } return 0; }\n",
    )
    .unwrap();
    fs::write(
        root.join("src/dead.ts"),
        "export function neverCalled(x: number): number { if (x > 0) { return x * 2; } return 1; }\n",
    )
    .unwrap();

    let git = |args: &[&str]| {
        let status = Command::new("git")
            .arg("-C")
            .arg(root)
            .args(args)
            .status()
            .expect("git must be installed");
        assert!(status.success(), "git {args:?} failed");
    };
    git(&["init", "-b", "main"]);
    git(&["config", "user.email", "test@example.com"]);
    git(&["config", "user.name", "Test"]);
    git(&["add", "."]);
    git(&["commit", "-m", "initial"]);

    // Working tree deletes dead.ts (strict Pareto improvement over `main`!).
    fs::remove_file(root.join("src/dead.ts")).unwrap();

    let (base_snap, head_snap) = resolve_diff_pair("main", None, root).unwrap();
    let spec = ResolvedSpec::default();
    let map = ComplexityMap::default();
    let policy = ComplexityPolicy::default();
    let base_ir = extract_repo_at_ref(
        &base_snap.path,
        &base_snap.git_repo_root,
        base_snap.git_ref.as_deref(),
        &spec,
        &map,
    )
    .unwrap();
    let head_ir = extract_repo_at_ref(
        &head_snap.path,
        &head_snap.git_repo_root,
        head_snap.git_ref.as_deref(),
        &spec,
        &map,
    )
    .unwrap();
    let diff = engine::diff_irs(&base_ir, &head_ir, &spec, &spec, &map, &map, &policy);
    assert_eq!(diff.pareto_verdict, ParetoDiffVerdict::ParetoImprovement);
    assert!(diff.arch_cost_delta < 0);
    assert!(diff.resolved_finding_ids.contains(&"dead:src/dead.ts".to_string()));
    assert!(diff.head_passes_policy);
}

#[test]
fn polymorphic_dispatcher_protects_mutually_unrelated_sibling_providers() {
    let dir = TempDir::new().unwrap();
    let root = dir.path();
    fs::create_dir_all(root.join("src/ports")).unwrap();
    fs::create_dir_all(root.join("src/providers")).unwrap();

    fs::write(
        root.join("src/ports/storage.ts"),
        r#"
export interface StorageObject { bucket: string; key: string; size: number; etag: string; }
export interface StorageDriver { read(key: string): StorageObject; write(key: string, body: string): void; }
export function normalizeKey(a: string, b: string): string { return `${a}/${b}`; }
"#,
    )
    .unwrap();

    for (file, cls, tag) in [
        ("s3.ts", "S3Driver", "s3"),
        ("gcs.ts", "GcsDriver", "gcs"),
        ("local.ts", "LocalDriver", "local"),
    ] {
        fs::write(
            root.join(format!("src/providers/{file}")),
            format!(
                r#"
import {{ StorageDriver, StorageObject, normalizeKey }} from "../ports/storage";
export function parse{cls}Meta(raw: string, strict: boolean): number {{
    let n = 0;
    if (raw.length > 0) {{
        if (strict) {{ n += raw.length; }} else {{ n += 1; }}
    }}
    if (raw.includes("{tag}")) {{ n += 2; }}
    return n;
}}
export function run{cls}(key: string, strict: boolean): StorageObject {{
    const k = normalizeKey("{tag}", key);
    const size = parse{cls}Meta(k, strict);
    return {{ bucket: "{tag}", key: k, size, etag: k }};
}}
export function build{cls}(): StorageDriver {{
    return {{
        read: (key: string) => run{cls}(key, true),
        write: (key: string, body: string) => {{ if (body.length > 0) {{ run{cls}(key, false); }} }},
    }};
}}
"#
            ),
        )
        .unwrap();
    }

    fs::write(
        root.join("src/providers/resolver.ts"),
        r#"
import { StorageDriver, normalizeKey } from "../ports/storage";
import { buildS3Driver } from "./s3";
import { buildGcsDriver } from "./gcs";
import { buildLocalDriver } from "./local";
export function resolveDriver(kind: string): StorageDriver {
    const k = normalizeKey("driver", kind);
    if (k.endsWith("s3")) { return buildS3Driver(); }
    if (k.endsWith("gcs")) { return buildGcsDriver(); }
    return buildLocalDriver();
}
"#,
    )
    .unwrap();
    fs::write(
        root.join("src/index.ts"),
        "import { resolveDriver } from \"./providers/resolver\";\nexport function main(k: string) { return resolveDriver(k).read(\"a\"); }\n",
    )
    .unwrap();

    let spec = ResolvedSpec::default();
    let map = ComplexityMap::default();
    let policy = ComplexityPolicy::default();
    let ir = extract_repo(root, &spec, &map).unwrap();
    let report = engine::analyze(&ir, &spec, &map, &policy);
    assert!(
        !report
            .findings
            .iter()
            .any(|f| f.kind == FindingKind::OverFragmentedModule),
        "1-to-N polymorphic dispatcher must protect mutually unrelated sibling providers: {report:#?}"
    );
}

#[test]
fn misplaced_module_does_not_pull_feature_handler_into_composition_router() {
    let dir = TempDir::new().unwrap();
    let root = dir.path();
    fs::create_dir_all(root.join("src/router")).unwrap();
    fs::create_dir_all(root.join("src/auth")).unwrap();
    fs::create_dir_all(root.join("src/billing")).unwrap();
    fs::create_dir_all(root.join("src/web")).unwrap();

    fs::write(
        root.join("src/auth/authApi.ts"),
        "export function handleAuth(u: string) { return u.length > 0; }\n",
    )
    .unwrap();
    fs::write(
        root.join("src/billing/billingApi.ts"),
        "export function handleBilling(id: string) { return id.length; }\n",
    )
    .unwrap();
    fs::write(
        root.join("src/web/pages.ts"),
        "export function renderPage(name: string) { return `<h1>${name}</h1>`; }\n",
    )
    .unwrap();
    // Leaf handler in src/web/ called only by the top-level router in src/router/.
    fs::write(
        root.join("src/web/staticAssets.ts"),
        "export function serveAsset(path: string) { return path.endsWith(\".css\"); }\n",
    )
    .unwrap();
    // Top-level router one hop below src/index.ts wiring 3 external feature directories.
    fs::write(
        root.join("src/router/httpRouter.ts"),
        r#"
import { handleAuth } from "../auth/authApi";
import { handleBilling } from "../billing/billingApi";
import { renderPage } from "../web/pages";
import { serveAsset } from "../web/staticAssets";
export function route(path: string) {
    if (path.startsWith("/auth")) { return handleAuth(path); }
    if (path.startsWith("/billing")) { return handleBilling(path); }
    if (path.startsWith("/static")) { return serveAsset(path); }
    return renderPage(path);
}
"#,
    )
    .unwrap();
    fs::write(
        root.join("src/index.ts"),
        "import { route } from \"./router/httpRouter\";\nexport function main(p: string) { return route(p); }\n",
    )
    .unwrap();

    let spec = ResolvedSpec::default();
    let map = ComplexityMap::default();
    let policy = ComplexityPolicy::default();
    let ir = extract_repo(root, &spec, &map).unwrap();
    let report = engine::analyze(&ir, &spec, &map, &policy);
    assert!(
        !report
            .findings
            .iter()
            .any(|f| f.kind == FindingKind::MisplacedModule && f.node_id == "src/web/staticAssets.ts"),
        "composition-root router must not pull feature handlers out of their feature folder: {report:#?}"
    );
}

#[test]
fn unified_structural_cost_rewards_god_file_split_and_tracks_colocation() {
    let base = TempDir::new().unwrap();
    let head = TempDir::new().unwrap();
    fs::create_dir_all(base.path().join("src")).unwrap();
    fs::create_dir_all(head.path().join("src")).unwrap();

    // Base: 1 kitchen-sink God file bundling 3 unrelated responsibilities.
    let mut god = String::new();
    let mut split_files = Vec::new();
    for (prefix, tag) in [("auth", "Auth"), ("billing", "Billing"), ("search", "Search")] {
        let mut part = String::new();
        for i in 1..=4 {
            part.push_str(&format!(
                "function {prefix}Step{i}(a: boolean, b: boolean, c: boolean) {{\n  let n = 0;\n  if (a) {{ if (b) {{ if (c) {{ n += {i}; }} }} }}\n  return n;\n}}\n"
            ));
        }
        part.push_str(&format!(
            "export function run{tag}(a: boolean, b: boolean, c: boolean) {{\n  return {prefix}Step1(a,b,c) + {prefix}Step2(a,b,c) + {prefix}Step3(a,b,c) + {prefix}Step4(a,b,c);\n}}\n"
        ));
        god.push_str(&part);
        split_files.push((prefix, part));
    }
    fs::write(base.path().join("src/god.ts"), &god).unwrap();
    fs::write(
        base.path().join("src/index.ts"),
        "import { runAuth, runBilling, runSearch } from \"./god\";\nexport function main() { return runAuth(true,true,true) + runBilling(true,true,true) + runSearch(true,true,true); }\n",
    )
    .unwrap();

    // Head: cleanly split into 3 cohesive domain modules.
    for (prefix, part) in split_files {
        fs::write(head.path().join(format!("src/{prefix}.ts")), part).unwrap();
    }
    fs::write(
        head.path().join("src/index.ts"),
        "import { runAuth } from \"./auth\";\nimport { runBilling } from \"./billing\";\nimport { runSearch } from \"./search\";\nexport function main() { return runAuth(true,true,true) + runBilling(true,true,true) + runSearch(true,true,true); }\n",
    )
    .unwrap();

    let spec = ResolvedSpec::default();
    let map = ComplexityMap::default();
    let policy = ComplexityPolicy::default();
    let base_ir = extract_repo(base.path(), &spec, &map).unwrap();
    let head_ir = extract_repo(head.path(), &spec, &map).unwrap();
    let diff = engine::diff_irs(&base_ir, &head_ir, &spec, &spec, &map, &map, &policy);

    assert!(
        diff.head_colocation < diff.base_colocation,
        "splitting God file must reduce intra-module co-location ({} -> {})",
        diff.base_colocation,
        diff.head_colocation
    );
    assert!(
        diff.structural_cost_delta < 0,
        "unified structural cost must decrease when splitting a real God file (delta={})",
        diff.structural_cost_delta
    );
}

#[test]
fn surface_aware_schema_cohesion_catches_mixed_god_contract_and_clears_when_split() {
    let dir = TempDir::new().unwrap();
    let root = dir.path();
    fs::create_dir_all(root.join("src")).unwrap();

    // Pure schema/contract module (zero functions, cognitive = 0) mixing two wide, disjoint
    // interface clusters imported by disjoint consumer groups.
    let billing_types = r#"
export interface BillingBase { id: string; orgId: string; currency: string; amount: number; createdAt: string; updatedAt: string; status: string; version: number; }
export interface BillingInvoice { base: BillingBase; line1: string; line2: string; tax: number; discount: number; total: number; dueDate: string; paid: boolean; }
export interface BillingCheckout { base: BillingBase; invoice: BillingInvoice; sessionId: string; returnUrl: string; cancelUrl: string; attempt: number; active: boolean; mode: string; }
export interface BillingReceipt { base: BillingBase; invoice: BillingInvoice; receiptId: string; issuedAt: string; providerRef: string; verified: boolean; amountPaid: number; note: string; }
"#;
    let auth_types = r#"
export interface AuthUser { id: string; email: string; name: string; role: string; active: boolean; mfaEnabled: boolean; createdAt: string; locale: string; }
export interface AuthSession { user: AuthUser; token: string; refreshToken: string; expiresAt: string; ip: string; userAgent: string; revoked: boolean; scope: string; }
export interface AuthPolicy { user: AuthUser; session: AuthSession; orgId: string; canRead: boolean; canWrite: boolean; canAdmin: boolean; tier: string; region: string; }
export interface AuthAudit { user: AuthUser; session: AuthSession; eventId: string; action: string; resource: string; timestamp: string; ok: boolean; reason: string; }
"#;
    fs::write(
        root.join("src/contracts.ts"),
        format!("{billing_types}\n{auth_types}"),
    )
    .unwrap();

    let mut index_imports = String::new();
    let mut index_calls = Vec::new();
    for i in 1..=4 {
        fs::write(
            root.join(format!("src/billingConsumer{i}.ts")),
            "import type { BillingBase, BillingInvoice, BillingCheckout, BillingReceipt } from \"./contracts\";\nexport function useBilling(a: BillingBase, b: BillingInvoice, c: BillingCheckout, d: BillingReceipt) { return a.id + b.line1 + c.sessionId + d.receiptId; }\n",
        )
        .unwrap();
        fs::write(
            root.join(format!("src/authConsumer{i}.ts")),
            "import type { AuthUser, AuthSession, AuthPolicy, AuthAudit } from \"./contracts\";\nexport function useAuth(a: AuthUser, b: AuthSession, c: AuthPolicy, d: AuthAudit) { return a.id + b.token + c.orgId + d.eventId; }\n",
        )
        .unwrap();
        index_imports.push_str(&format!(
            "import {{ useBilling as ub{i} }} from \"./billingConsumer{i}\";\nimport {{ useAuth as ua{i} }} from \"./authConsumer{i}\";\n"
        ));
        index_calls.push(format!("ub{i} && ua{i}"));
    }
    fs::write(
        root.join("src/index.ts"),
        format!("{index_imports}export function main() {{ return Boolean({}); }}\n", index_calls.join(" && ")),
    )
    .unwrap();

    let spec = ResolvedSpec::default();
    let map = ComplexityMap::default();
    let policy = ComplexityPolicy::default();
    let ir = extract_repo(root, &spec, &map).unwrap();
    let report = engine::analyze(&ir, &spec, &map, &policy);
    assert!(
        report.findings.iter().any(|f| {
            f.kind == FindingKind::MixedResponsibilityModule && f.node_id == "src/contracts.ts"
        }),
        "expected MixedResponsibilityModule for wide God-Contract schema, got: {report:#?}"
    );

    // Fix: split into billingContracts.ts and authContracts.ts and update consumers.
    fs::remove_file(root.join("src/contracts.ts")).unwrap();
    fs::write(root.join("src/billingContracts.ts"), billing_types).unwrap();
    fs::write(root.join("src/authContracts.ts"), auth_types).unwrap();
    for i in 1..=4 {
        fs::write(
            root.join(format!("src/billingConsumer{i}.ts")),
            "import type { BillingBase, BillingInvoice, BillingCheckout, BillingReceipt } from \"./billingContracts\";\nexport function useBilling(a: BillingBase, b: BillingInvoice, c: BillingCheckout, d: BillingReceipt) { return a.id + b.line1 + c.sessionId + d.receiptId; }\n",
        )
        .unwrap();
        fs::write(
            root.join(format!("src/authConsumer{i}.ts")),
            "import type { AuthUser, AuthSession, AuthPolicy, AuthAudit } from \"./authContracts\";\nexport function useAuth(a: AuthUser, b: AuthSession, c: AuthPolicy, d: AuthAudit) { return a.id + b.token + c.orgId + d.eventId; }\n",
        )
        .unwrap();
    }

    let fixed_ir = extract_repo(root, &spec, &map).unwrap();
    let fixed_report = engine::analyze(&fixed_ir, &spec, &map, &policy);
    assert!(
        !fixed_report
            .findings
            .iter()
            .any(|f| f.kind == FindingKind::MixedResponsibilityModule),
        "God-Contract finding must clear once split by domain: {fixed_report:#?}"
    );
    assert!(fixed_report.total_structural_cost < report.total_structural_cost);
}








