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
        test_paths: vec![],
    projects: vec![],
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
        test_paths: vec![],
    projects: vec![],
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
        test_paths: vec![],
    projects: vec![],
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

