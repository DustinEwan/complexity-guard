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
        test_paths: vec![],
    projects: vec![],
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
        test_paths: vec![],
    projects: vec![],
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
        test_paths: vec![],
    projects: vec![],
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
        test_paths: vec![],
    projects: vec![],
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
fn go_same_name_cross_file_method_call_is_not_swallowed_as_local() {
    let dir = TempDir::new().unwrap();
    let root = dir.path();
    fs::create_dir_all(root.join("cmd/app")).unwrap();
    fs::create_dir_all(root.join("pkg/pool")).unwrap();
    fs::write(root.join("go.mod"), "module example.com/app\n\ngo 1.22\n").unwrap();
    fs::write(
        root.join("cmd/app/main.go"),
        "package main\n\nimport \"example.com/app/pkg/pool\"\n\nfunc main() { _ = pool.Acquire(1) }\n",
    )
    .unwrap();
    // retention.go defines `manager.reserve` which calls `s.reserve` on `share` from sibling share.go!
    fs::write(
        root.join("pkg/pool/retention.go"),
        r#"package pool

type manager struct{}

func (m *manager) reserve(epoch int, s *share) bool {
	return s.reserve(epoch)
}

func Acquire(epoch int) bool {
	var m manager
	var s share
	return m.reserve(epoch, &s)
}
"#,
    )
    .unwrap();
    fs::write(
        root.join("pkg/pool/share.go"),
        r#"package pool

type share struct{ epoch int }

func (s *share) reserve(epoch int) bool {
	s.epoch = epoch
	return true
}

func (s *share) trulyUnused() bool {
	return false
}
"#,
    )
    .unwrap();

    let ir = extract_repo(root, &ResolvedSpec::default(), &ComplexityMap::default()).unwrap();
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
            .any(|f| f.node_id == "pkg/pool/share.go::share.reserve"),
        "cross-file method call sharing short name with caller method must NOT be flagged as DeadSymbol: {report:#?}"
    );
    assert!(
        report.findings.iter().any(|f| {
            f.kind == FindingKind::DeadSymbol
                && f.node_id == "pkg/pool/share.go::share.trulyUnused"
        }),
        "genuinely unused unexported method must still be flagged as DeadSymbol: {report:#?}"
    );
}

#[test]
fn python_relative_dot_and_package_submodule_imports_resolve() {
    let dir = TempDir::new().unwrap();
    let root = dir.path();
    fs::create_dir_all(root.join("ext/my_sdk/sub")).unwrap();

    fs::write(
        root.join("ext/my_sdk/__init__.py"),
        r#"
from . import editor as _editor, helpers
from .sub import leaf

SHARED_TAG = "ok"

def run(x):
    return _editor.render(x) + helpers.fmt(x) + leaf.compute(x)
"#,
    )
    .unwrap();
    fs::write(
        root.join("ext/my_sdk/editor.py"),
        "from . import SHARED_TAG\ndef render(x):\n    if x:\n        return SHARED_TAG\n    return ''\n",
    )
    .unwrap();
    fs::write(
        root.join("ext/my_sdk/helpers.py"),
        "def fmt(x):\n    if x:\n        return str(x)\n    return ''\n",
    )
    .unwrap();
    fs::write(
        root.join("ext/my_sdk/shared.py"),
        "def boost(x):\n    return x + 1\n",
    )
    .unwrap();
    fs::write(
        root.join("ext/my_sdk/sub/__init__.py"),
        "from . import leaf\n",
    )
    .unwrap();
    fs::write(
        root.join("ext/my_sdk/sub/leaf.py"),
        "from .. import shared\ndef compute(x):\n    return shared.boost(x)\n",
    )
    .unwrap();

    let map = ComplexityMap {
        entry_points: vec!["ext/my_sdk/__init__.py".to_string()],
        ..Default::default()
    };
    let ir = extract_repo(root, &ResolvedSpec::default(), &map).unwrap();
    let report = engine::analyze(
        &ir,
        &ResolvedSpec::default(),
        &map,
        &ComplexityPolicy::default(),
    );

    assert!(
        !report
            .findings
            .iter()
            .any(|f| f.kind == FindingKind::DeadModule),
        "all Python relative `from . import`, `from .sub import`, and `from .. import` modules must resolve: {:#?}",
        report.findings
    );
}

#[test]
fn python_private_class_dunders_and_cross_file_package_refs_are_live() {
    let dir = TempDir::new().unwrap();
    let root = dir.path();
    fs::create_dir_all(root.join("my_sdk")).unwrap();

    fs::write(
        root.join("my_sdk/__init__.py"),
        r#"
from ._graph import _GraphObject
from .registry import _Registry

class Extension:
    def _send_from_finalizer(self, msg):
        return msg

    def _truly_unused_private_method(self):
        return 0

def run():
    reg = _Registry()
    g = _GraphObject()
    if g:
        return reg.dispatch(repr(g))
    return None
"#,
    )
    .unwrap();
    fs::write(
        root.join("my_sdk/_graph.py"),
        r#"
class _GraphObject:
    def __bool__(self):
        return True

    def __repr__(self):
        return "GraphObject"

    def _invoke(self, op):
        return op

def _unused_private_helper():
    return 42
"#,
    )
    .unwrap();
    fs::write(
        root.join("my_sdk/registry.py"),
        r#"
from ._graph import _GraphObject

class _Registry:
    def dispatch(self, x):
        g = _GraphObject()
        return g._invoke(x)

def notify(ext):
    return ext._send_from_finalizer("done")
"#,
    )
    .unwrap();

    let map = ComplexityMap {
        entry_points: vec!["my_sdk/__init__.py".to_string()],
        ..Default::default()
    };
    let ir = extract_repo(root, &ResolvedSpec::default(), &map).unwrap();
    let report = engine::analyze(
        &ir,
        &ResolvedSpec::default(),
        &map,
        &ComplexityPolicy::default(),
    );

    let dead_syms: Vec<&str> = report
        .findings
        .iter()
        .filter(|f| f.kind == FindingKind::DeadSymbol)
        .map(|f| f.node_id.as_str())
        .collect();

    for must_be_live in [
        "my_sdk/_graph.py::_GraphObject.__bool__",
        "my_sdk/_graph.py::_GraphObject.__repr__",
        "my_sdk/_graph.py::_GraphObject._invoke",
        "my_sdk/registry.py::_Registry.dispatch",
        "my_sdk/__init__.py::Extension._send_from_finalizer",
    ] {
        assert!(
            !dead_syms.contains(&must_be_live),
            "expected {must_be_live} to be live, got dead_syms={dead_syms:?}"
        );
    }
    assert!(
        dead_syms.contains(&"my_sdk/_graph.py::_unused_private_helper"),
        "genuinely unused private helper must still be DeadSymbol: {dead_syms:?}"
    );
    assert!(
        dead_syms.contains(&"my_sdk/__init__.py::Extension._truly_unused_private_method"),
        "genuinely unused private method must still be DeadSymbol: {dead_syms:?}"
    );
}

#[test]
fn c_and_cpp_cmake_headers_linker_pairing_static_dead_symbols_and_tests() {
    let dir = TempDir::new().unwrap();
    let root = dir.path();
    for sub in ["include", "src", "tests"] {
        fs::create_dir_all(root.join(sub)).unwrap();
    }

    fs::write(
        root.join("CMakeLists.txt"),
        r#"cmake_minimum_required(VERSION 3.20)
project(demo LANGUAGES C CXX)
target_include_directories(demo PUBLIC $<BUILD_INTERFACE:${CMAKE_CURRENT_SOURCE_DIR}/include>)
"#,
    )
    .unwrap();

    // Pure C header + `static inline` header API helper + implementation
    fs::write(
        root.join("include/math_util.h"),
        r#"#ifndef MATH_UTIL_H
#define MATH_UTIL_H
static inline int clamp_nonneg(int v) { return v < 0 ? 0 : v; }
int compute_total(int a, int b);
#endif
"#,
    )
    .unwrap();
    fs::write(
        root.join("src/math_util.c"),
        r#"#include "math_util.h"

static int dead_c_helper(int x) {
    if (x > 0) {
        return x * 2;
    }
    return 0;
}

int compute_total(int a, int b) {
    int acc = a;
    do {
        acc += 1;
        b -= 1;
    } while (b > 0);
    return acc;
}
"#,
    )
    .unwrap();

    // C++ header + implementation with class method, range-for, switch, and anonymous namespace
    fs::write(
        root.join("include/billing.hpp"),
        r#"#pragma once
#include <vector>

struct Invoice {
    int cents;
    int tier;
};

class BillingService {
public:
    int charge(const std::vector<Invoice>& items);
};
"#,
    )
    .unwrap();
    fs::write(
        root.join("src/billing.cpp"),
        r#"#include <billing.hpp>
#include <math_util.h>

namespace {
int anon_dead_helper(int n) {
    return n > 0 ? n : -n;
}
}

int BillingService::charge(const std::vector<Invoice>& items) {
    int sum = 0;
    for (const auto& inv : items) {
        switch (inv.tier) {
            case 1:
                if (inv.cents > 0) {
                    sum = compute_total(sum, inv.cents);
                }
                break;
            case 2:
                sum += inv.cents * 2;
                break;
            default:
                break;
        }
    }
    return sum;
}
"#,
    )
    .unwrap();

    // Genuinely dead legacy C pair
    fs::write(
        root.join("include/legacy.h"),
        "int legacy_fn(int x);\n",
    )
    .unwrap();
    fs::write(
        root.join("src/legacy.c"),
        "#include \"legacy.h\"\nint legacy_fn(int x) { if (x > 0) { return x; } return 0; }\n",
    )
    .unwrap();

    // Closed-world app entrypoint defining `main`
    fs::write(
        root.join("src/main.cpp"),
        r#"#include <billing.hpp>
#include <math_util.h>

int main() {
    BillingService svc;
    return svc.charge({}) + compute_total(1, 2);
}
"#,
    )
    .unwrap();

    // Stratified GoogleTest suites: one live (exercises BillingService::charge), one orphaned
    fs::write(
        root.join("tests/billing_test.cpp"),
        r#"#include <billing.hpp>

TEST(BillingSuite, ChargesInvoice) {
    BillingService svc;
    (void)svc.charge({});
}
"#,
    )
    .unwrap();
    fs::write(
        root.join("tests/legacy_test.cpp"),
        r#"#include <legacy.h>

TEST(LegacySuite, OldFlow) {
    (void)legacy_fn(42);
}
"#,
    )
    .unwrap();

    let spec = ResolvedSpec::default();
    let map = ComplexityMap::default();
    let policy = ComplexityPolicy::default();
    let ir = extract_repo(root, &spec, &map).unwrap();
    let report = engine::analyze(&ir, &spec, &map, &policy);

    assert_eq!(ir.boundary_mode, BoundaryMode::ClosedWorld);
    assert_eq!(ir.roots, vec!["src/main.cpp"]);

    // Language classification: pure C `.h` & `.c` -> C; `.hpp` & `.cpp` -> Cpp
    let lang_of = |id: &str| ir.nodes.iter().find(|n| n.id == id).unwrap().language;
    assert_eq!(lang_of("include/math_util.h"), Language::C);
    assert_eq!(lang_of("src/math_util.c"), Language::C);
    assert_eq!(lang_of("include/billing.hpp"), Language::Cpp);
    assert_eq!(lang_of("src/billing.cpp"), Language::Cpp);

    // Dead modules: legacy.h & legacy.c caught; live math_util.c & billing.cpp NOT flagged dead!
    let dead_mods: Vec<&str> = report
        .findings
        .iter()
        .filter(|f| f.kind == FindingKind::DeadModule)
        .map(|f| f.node_id.as_str())
        .collect();
    assert!(dead_mods.contains(&"include/legacy.h"), "dead_mods={dead_mods:?}");
    assert!(dead_mods.contains(&"src/legacy.c"), "dead_mods={dead_mods:?}");
    assert!(!dead_mods.contains(&"src/math_util.c"), "math_util.c must be live via linker dep: {dead_mods:?}");
    assert!(!dead_mods.contains(&"src/billing.cpp"), "billing.cpp must be live via linker dep: {dead_mods:?}");

    // Zero false runtime cycles from `.c/.cpp` including their own headers
    assert!(
        !report.findings.iter().any(|f| f.kind == FindingKind::CyclicCoupling),
        "standard header/impl pairing must not trigger CyclicCoupling: {:#?}",
        report.findings
    );

    // Internal-linkage dead symbols caught (`static` in C, anonymous `namespace` in C++)
    let dead_syms: Vec<&str> = report
        .findings
        .iter()
        .filter(|f| f.kind == FindingKind::DeadSymbol)
        .map(|f| f.node_id.as_str())
        .collect();
    assert!(dead_syms.contains(&"src/math_util.c::dead_c_helper"), "dead_syms={dead_syms:?}");
    assert!(dead_syms.contains(&"src/billing.cpp::anon_dead_helper"), "dead_syms={dead_syms:?}");
    assert!(
        !dead_syms.contains(&"include/math_util.h::clamp_nonneg"),
        "static inline header helper must NOT be flagged DeadSymbol: {dead_syms:?}"
    );

    // Complexity metrics cover C++ `for_range_loop`, `switch`/`case`, `if`, and C `do_statement`
    let charge_sym = ir
        .nodes
        .iter()
        .find(|n| n.id == "src/billing.cpp")
        .unwrap()
        .symbols
        .iter()
        .find(|s| s.name == "BillingService::charge")
        .expect("BillingService::charge symbol");
    assert!(charge_sym.cyclomatic >= 5, "expected cyclomatic >= 5, got {}", charge_sym.cyclomatic);
    assert!(charge_sym.cognitive >= 6, "expected cognitive >= 6, got {}", charge_sym.cognitive);

    // Stratified tests: billing_test.cpp is live and traces to BillingService::charge; legacy_test.cpp is orphaned
    assert!(
        report.findings.iter().any(|f| {
            f.kind == FindingKind::OrphanedTest && f.node_id == "tests/legacy_test.cpp"
        }),
        "expected tests/legacy_test.cpp to be OrphanedTest: {:#?}",
        report.findings
    );
    let trace = engine::trace_target(&ir, &spec, &map, "src/billing.cpp::BillingService::charge");
    assert!(
        trace
            .test_callers
            .iter()
            .any(|c| c == "tests/billing_test.cpp::TEST(BillingSuite,ChargesInvoice)"),
        "expected GoogleTest caller in trace.test_callers, got: {:?}",
        trace.test_callers
    );
}

#[test]
fn cpp_open_world_library_protects_public_headers_and_impls_and_catches_dead_internal() {
    let dir = TempDir::new().unwrap();
    let root = dir.path();
    for sub in ["include/mylib", "src/detail"] {
        fs::create_dir_all(root.join(sub)).unwrap();
    }

    fs::write(
        root.join("CMakeLists.txt"),
        "cmake_minimum_required(VERSION 3.20)\nproject(mylib LANGUAGES CXX)\n",
    )
    .unwrap();
    // Ambiguous `.h` header containing C++ class/namespace -> should classify as Language::Cpp
    fs::write(
        root.join("include/mylib/api.h"),
        r#"#pragma once
namespace mylib {
class Client {
public:
    int ping(int x);
};
}
"#,
    )
    .unwrap();
    fs::write(
        root.join("src/api.cpp"),
        r#"#include <mylib/api.h>
namespace mylib {
int Client::ping(int x) {
    if (x > 0) {
        return x + 1;
    }
    return 0;
}
}
"#,
    )
    .unwrap();
    fs::write(
        root.join("src/detail/unused.cpp"),
        "int internal_dead(int x) { if (x > 0) { return x * 3; } return 0; }\n",
    )
    .unwrap();

    let spec = ResolvedSpec::default();
    let map = ComplexityMap::default();
    let ir = extract_repo(root, &spec, &map).unwrap();
    let report = engine::analyze(&ir, &spec, &map, &ComplexityPolicy::default());

    assert_eq!(ir.boundary_mode, BoundaryMode::OpenWorld);
    assert_eq!(
        ir.nodes.iter().find(|n| n.id == "include/mylib/api.h").unwrap().language,
        Language::Cpp
    );
    let dead_mods: Vec<&str> = report
        .findings
        .iter()
        .filter(|f| f.kind == FindingKind::DeadModule)
        .map(|f| f.node_id.as_str())
        .collect();
    assert_eq!(dead_mods, vec!["src/detail/unused.cpp"]);
}

#[test]
fn javascript_jsx_esm_commonjs_and_test_files_extract_cleanly() {
    let dir = TempDir::new().unwrap();
    let root = dir.path();
    fs::create_dir_all(root.join("src")).unwrap();

    fs::write(
        root.join("src/index.js"),
        r#"
import { Greeting } from "./Greeting.jsx";
import { doubleVal } from "./math.mjs";
const { formatTag } = require("./legacy.cjs");

export function runApp(name, n) {
    return formatTag(Greeting(name), doubleVal(n));
}
"#,
    )
    .unwrap();
    fs::write(
        root.join("src/Greeting.jsx"),
        r#"
export function Greeting(name) {
    return <span>Hello {name}</span>;
}
"#,
    )
    .unwrap();
    fs::write(
        root.join("src/math.mjs"),
        "export function doubleVal(x) { return x * 2; }\n",
    )
    .unwrap();
    fs::write(
        root.join("src/legacy.cjs"),
        "function formatTag(a, b) { return a + ':' + b; }\nmodule.exports = { formatTag };\n",
    )
    .unwrap();
    fs::write(
        root.join("src/dead_util.js"),
        "export function unusedHelper(x) { if (x > 0) { return x + 1; } return 0; }\n",
    )
    .unwrap();
    // Minified vendor bundle should be automatically skipped
    fs::write(
        root.join("src/vendor.min.js"),
        "function minifiedDead(){return 1;}\n",
    )
    .unwrap();
    // Plain JS test file should be stratified into test_nodes
    fs::write(
        root.join("src/math.test.js"),
        r#"
import { doubleVal } from "./math.mjs";
export function testDouble() {
    return doubleVal(3) === 6;
}
"#,
    )
    .unwrap();

    let spec = ResolvedSpec::default();
    let map = ComplexityMap::default();
    let ir = extract_repo(root, &spec, &map).unwrap();
    let report = engine::analyze(&ir, &spec, &map, &ComplexityPolicy::default());

    assert!(
        ir.roots.contains(&"src/index.js".to_string()),
        "src/index.js should be inferred as entrypoint: {:?}",
        ir.roots
    );
    assert!(
        ir.test_nodes.iter().any(|t| t.id == "src/math.test.js"),
        "src/math.test.js should be stratified into test_nodes: {:?}",
        ir.test_nodes
    );
    assert!(
        !ir.nodes.iter().any(|n| n.id == "src/vendor.min.js"),
        "minified .min.js bundle should be skipped"
    );

    let dead_mods: Vec<&str> = report
        .findings
        .iter()
        .filter(|f| f.kind == FindingKind::DeadModule)
        .map(|f| f.node_id.as_str())
        .collect();
    assert_eq!(
        dead_mods,
        vec!["src/dead_util.js"],
        "only src/dead_util.js should be flagged dead (ESM/JSX/MJS/CJS require all resolved): {report:#?}"
    );
}


