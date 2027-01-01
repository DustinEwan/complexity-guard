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
        test_paths: vec![],
        projects: vec![],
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
        test_paths: vec![],
    projects: vec![],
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
        test_paths: vec![],
    projects: vec![],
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
        test_paths: vec![],
        projects: vec![],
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
        test_paths: vec![],
    projects: vec![],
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
        test_paths: vec![],
    projects: vec![],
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
        test_paths: vec![],
    projects: vec![],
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
        test_paths: vec![],
    projects: vec![],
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
        test_paths: vec![],
    projects: vec![],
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
fn extra_entry_points_merge_alongside_explicit_entry_points() {
    let dir = TempDir::new().unwrap();
    let root = dir.path();
    fs::create_dir_all(root.join("src/plugins")).unwrap();

    fs::write(
        root.join("src/index.ts"),
        "export function main() { return 1; }\n",
    )
    .unwrap();
    fs::write(
        root.join("src/plugins/hook.ts"),
        "export function runHook() { return 2; }\n",
    )
    .unwrap();

    let spec = ResolvedSpec::default();
    let map = ComplexityMap {
        entry_points: vec!["src/index.ts".to_string()],
        extra_entry_points: vec!["src/plugins/*.ts".to_string()],
        mappings: vec![],
        delegated: vec![],
        test_paths: vec![],
    projects: vec![],
    };
    let ir = extract_repo(root, &spec, &map).unwrap();
    assert!(ir.roots.contains(&"src/index.ts".to_string()));
    assert!(ir.roots.contains(&"src/plugins/hook.ts".to_string()));

    // Glob queries in query_symbols (`src/plugins/**` and `src/plugins/*.ts`) must match symbols in those files.
    let glob_q = engine::query_symbols(&ir, &spec, &map, "src/plugins/**", None, 10, false);
    assert_eq!(glob_q.total_matches, 1);
    assert_eq!(glob_q.matches[0].id, "src/plugins/hook.ts::runHook");
}

#[test]
fn nested_projects_compose_open_world_sdks_and_closed_world_clis_cleanly() {
    use code_complexity_analyzer::config::ProjectScope;
    use code_complexity_analyzer::ir::BoundaryMode;

    let dir = TempDir::new().unwrap();
    let root = dir.path();
    for sub in [
        "cmd/app",
        "sdk/tui/internal/deadpkg",
        "sdk/upgrade/driver",
        "sdk-py/my_sdk",
    ] {
        fs::create_dir_all(root.join(sub)).unwrap();
    }

    // Root closed_world Go application
    fs::write(root.join("go.mod"), "module example.com/app\n\ngo 1.22\n").unwrap();
    fs::write(
        root.join("cmd/app/main.go"),
        "package main\n\nfunc main() {}\n",
    )
    .unwrap();

    // Nested open_world Go SDK (with exported files, dead internal/ file, and nested closed_world CLI!)
    fs::write(
        root.join("sdk/go.mod"),
        "module example.com/app/sdk\n\ngo 1.22\n",
    )
    .unwrap();
    fs::write(
        root.join("sdk/extension.go"),
        "package sdk\n\nfunc NewExtension(n string) string { if n != \"\" { return n }; return \"x\" }\n",
    )
    .unwrap();
    fs::write(
        root.join("sdk/truncate.go"),
        "package sdk\n\nfunc TruncateHead(s string) string { if len(s) > 4 { return s[:4] }; return s }\n",
    )
    .unwrap();
    fs::write(
        root.join("sdk/tui/internal/deadpkg/unused.go"),
        "package deadpkg\n\nfunc OrphanedInternal(x int) int { if x > 0 { return x + 1 }; return 0 }\n",
    )
    .unwrap();
    // Nested closed_world CLI inside the open_world Go SDK (innermost scope wins!)
    fs::write(
        root.join("sdk/upgrade/driver/main.go"),
        "package main\n\nfunc main() {}\n",
    )
    .unwrap();
    fs::write(
        root.join("sdk/upgrade/driver/unused_cmd.go"),
        "package main\n\nfunc DeadHelper(x int) int { if x > 0 { return x * 2 }; return 1 }\n",
    )
    .unwrap();

    // Nested open_world Python SDK (public module live, unused _private.py caught as DeadModule)
    fs::write(
        root.join("sdk-py/pyproject.toml"),
        "[project]\nname = \"my-sdk\"\nversion = \"0.1.0\"\n",
    )
    .unwrap();
    fs::write(
        root.join("sdk-py/my_sdk/__init__.py"),
        "def hello(x):\n    return x\n",
    )
    .unwrap();
    fs::write(
        root.join("sdk-py/my_sdk/_dead_private.py"),
        "def obsolete(x):\n    if x:\n        return x + 1\n    return 0\n",
    )
    .unwrap();

    let raw_spec = ComplexitySpec {
        boundary_mode: Some(BoundaryMode::ClosedWorld),
        requirements: vec![
            Requirement {
                id: "cli".to_string(),
                summary: "Main application CLI".to_string(),
                protects: vec![],
                volatility: None,
                flag: None,
                verify: None,
            },
            Requirement {
                id: "sdk".to_string(),
                summary: "Published extension SDKs".to_string(),
                protects: vec![],
                volatility: None,
                flag: None,
                verify: None,
            },
            Requirement {
                id: "sdk.upgrade".to_string(),
                summary: "SDK upgrade driver CLI".to_string(),
                protects: vec![],
                volatility: None,
                flag: None,
                verify: None,
            },
        ],
        ..Default::default()
    };
    let spec = resolve_spec(root, &raw_spec).unwrap();
    let map = ComplexityMap {
        entry_points: vec!["cmd/app/main.go".to_string()],
        projects: vec![
            ProjectScope {
                path: "sdk".to_string(),
                boundary_mode: Some(BoundaryMode::OpenWorld),
                satisfies: vec!["sdk".to_string()],
                projects: vec![ProjectScope {
                    path: "upgrade/driver".to_string(), // relative to parent `sdk`!
                    boundary_mode: Some(BoundaryMode::ClosedWorld),
                    entry_points: vec!["main.go".to_string()], // relative to `sdk/upgrade/driver`!
                    satisfies: vec!["sdk.upgrade".to_string()],
                    ..Default::default()
                }],
                ..Default::default()
            },
            ProjectScope {
                path: "sdk-py".to_string(),
                boundary_mode: Some(BoundaryMode::OpenWorld),
                satisfies: vec!["sdk".to_string()],
                ..Default::default()
            },
        ],
        mappings: vec![TraceMapping {
            target: "cmd/app/main.go".to_string(),
            satisfies: vec!["cli".to_string()],
        }],
        ..Default::default()
    };

    let ir = extract_repo(root, &spec, &map).unwrap();
    let report = engine::analyze(&ir, &spec, &map, &ComplexityPolicy::default());

    // 1. All public SDK files & nested CLI main.go are live roots, with ZERO unmapped_target errors!
    assert!(
        !report
            .findings
            .iter()
            .any(|f| matches!(f.kind, FindingKind::UnmappedTarget | FindingKind::UnmappedRequirement)),
        "nested projects with satisfies must eliminate unmapped_target/requirement noise: {:#?}",
        report.findings
    );
    for live in ["sdk/extension.go", "sdk/truncate.go", "sdk-py/my_sdk/__init__.py", "sdk/upgrade/driver/main.go"] {
        assert!(
            !report
                .findings
                .iter()
                .any(|f| f.kind == FindingKind::DeadModule && f.node_id == live),
            "expected {live} to be live: {:#?}",
            report.findings
        );
    }

    // 2. Dead internal/ Go package, dead _private.py, and dead file in nested closed_world CLI ARE caught!
    for dead in [
        "sdk/tui/internal/deadpkg/unused.go",
        "sdk-py/my_sdk/_dead_private.py",
        "sdk/upgrade/driver/unused_cmd.go",
    ] {
        assert!(
            report
                .findings
                .iter()
                .any(|f| f.kind == FindingKind::DeadModule && f.node_id == dead),
            "expected {dead} to remain DeadModule: {:#?}",
            report.findings
        );
    }

    // 3. Reverse trace and requirement query attribute nested project roots cleanly!
    let tr = engine::trace_target(&ir, &spec, &map, "sdk/truncate.go");
    assert!(
        tr.requirements.iter().any(|r| r.requirement_id == "sdk"),
        "expected sdk/truncate.go to trace to `sdk`: {tr:#?}"
    );
    let q = engine::query_requirements(&ir, &spec, &map, "sdk.upgrade", 10, false);
    assert_eq!(q.total_matches, 1);
    assert!(q.matches[0].direct_targets.contains(&"sdk/upgrade/driver/main.go".to_string()));

    // 4. extract_spec_context auto-discovers nested library manifests (`sdk-py`),
    //    and skips declaration-only TS packages with no open-world index.ts root.
    fs::create_dir_all(root.join("sdk-ts")).unwrap();
    fs::write(
        root.join("sdk-ts/package.json"),
        "{\"name\":\"sdk-ts\",\"main\":\"index.d.ts\"}\n",
    )
    .unwrap();
    fs::write(root.join("sdk-ts/index.d.ts"), "export declare const x: number;\n").unwrap();
    fs::write(root.join("sdk-ts/typecheck.ts"), "export const ok = 1;\n").unwrap();

    let raw_ir = extract_repo(root, &ResolvedSpec::default(), &ComplexityMap::default()).unwrap();
    let ctx = engine::extract_spec_context(&raw_ir);
    assert!(
        ctx.draft_map_yaml.contains("sdk-py"),
        "extract_spec_context should auto-discover nested open_world Python SDK:\n{}",
        ctx.draft_map_yaml
    );
    assert!(
        !ctx.draft_map_yaml.contains("path: sdk-ts"),
        "declaration-only TS package with no open-world root must not be suggested under projects:\n{}",
        ctx.draft_map_yaml
    );
}

#[test]
fn query_symbols_guarded_rejects_huge_fanout_without_force_and_allows_with_force() {
    use code_complexity_analyzer::engine::{QUERY_TRACE_GUARD_LIMIT, query_symbols_guarded};

    let dir = TempDir::new().unwrap();
    let root = dir.path();
    fs::create_dir_all(root.join("src")).unwrap();

    let mut body = String::new();
    let count = QUERY_TRACE_GUARD_LIMIT + 10;
    for i in 0..count {
        body.push_str(&format!("export function fn_{i}(x: number) {{ return x + {i}; }}\n"));
    }
    fs::write(root.join("src/index.ts"), body).unwrap();

    let spec = ResolvedSpec::default();
    let map = ComplexityMap::default();
    let ir = extract_repo(root, &spec, &map).unwrap();

    let bounded = query_symbols_guarded(&ir, &spec, &map, "**", None, 20, false, false).unwrap();
    assert_eq!(bounded.matches.len(), 20);
    assert_eq!(bounded.total_matches, count);

    let err = query_symbols_guarded(&ir, &spec, &map, "**", None, usize::MAX, false, false)
        .unwrap_err()
        .to_string();
    assert!(err.contains("--force"), "expected --force hint in error: {err}");
    assert!(err.contains("cx triage"), "expected cx triage hint in error: {err}");

    let forced =
        query_symbols_guarded(&ir, &spec, &map, "**", None, usize::MAX, false, true).unwrap();
    assert_eq!(forced.matches.len(), count);
}

#[test]
fn trace_reports_exact_test_callers_and_omits_file_mapping_for_dead_symbols() {
    let dir = TempDir::new().unwrap();
    let root = dir.path();
    fs::create_dir_all(root.join("cmd/app")).unwrap();
    fs::create_dir_all(root.join("pkg/agent")).unwrap();
    fs::write(root.join("go.mod"), "module example.com/app\n\ngo 1.22\n").unwrap();
    fs::write(
        root.join("cmd/app/main.go"),
        "package main\n\nimport \"example.com/app/pkg/agent\"\n\nfunc main() { agent.Run() }\n",
    )
    .unwrap();
    fs::write(
        root.join("pkg/agent/agent.go"),
        r#"package agent

type host struct{}

func Run() int {
	var h host
	return h.consumeStreamWithEarly()
}

func (h *host) consumeStream() int {
	return h.consumeStreamWithEarly()
}

func (h *host) consumeStreamWithEarly() int {
	return 1
}

func (h *host) totallyDead() int {
	return 2
}
"#,
    )
    .unwrap();
    fs::write(
        root.join("pkg/agent/agent_test.go"),
        r#"package agent

import "testing"

func TestConsumeStream(t *testing.T) {
	var h host
	if h.consumeStream() != 1 {
		t.Fatal("bad")
	}
}
"#,
    )
    .unwrap();

    let raw_spec = ComplexitySpec {
        requirements: vec![Requirement {
            id: "agent".to_string(),
            summary: "Agent execution loop".to_string(),
            protects: vec![],
            volatility: None,
            flag: None,
            verify: None,
        }],
        ..Default::default()
    };
    let spec = resolve_spec(root, &raw_spec).unwrap();
    let map = ComplexityMap {
        entry_points: vec!["cmd/app/main.go".to_string()],
        mappings: vec![TraceMapping {
            target: "pkg/agent/agent.go".to_string(),
            satisfies: vec!["agent".to_string()],
        }],
        ..Default::default()
    };
    let ir = extract_repo(root, &spec, &map).unwrap();

    // 1. Test-only dead helper: unreachable, NO misleading file-level direct mapping, exact test_callers!
    let tr_test_only = engine::trace_target(&ir, &spec, &map, "pkg/agent/agent.go::host.consumeStream");
    assert!(tr_test_only.exists);
    assert!(!tr_test_only.reachable_from_roots);
    assert!(
        tr_test_only.requirements.is_empty(),
        "dead symbol inside mapped file must not claim file-level direct mapping: {tr_test_only:#?}"
    );
    assert_eq!(
        tr_test_only.test_callers,
        vec!["pkg/agent/agent_test.go::TestConsumeStream".to_string()]
    );

    // 2. Truly dead helper: unreachable, empty requirements, empty test_callers
    let tr_dead = engine::trace_target(&ir, &spec, &map, "pkg/agent/agent.go::host.totallyDead");
    assert!(!tr_dead.reachable_from_roots);
    assert!(tr_dead.test_callers.is_empty());

    // 3. Live method: reachable, attributed to `agent`, and NOT falsely matched by `TestConsumeStream`
    let tr_live =
        engine::trace_target(&ir, &spec, &map, "pkg/agent/agent.go::host.consumeStreamWithEarly");
    assert!(tr_live.reachable_from_roots);
    assert!(tr_live.requirements.iter().any(|r| r.requirement_id == "agent"));
    assert!(tr_live.test_callers.is_empty());
}

