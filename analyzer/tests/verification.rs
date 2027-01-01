use code_complexity_analyzer::config::{ComplexityMap, ComplexityPolicy, ResolvedSpec};
use code_complexity_analyzer::engine;
use code_complexity_analyzer::extract::extract_repo;
use code_complexity_analyzer::ir::FindingKind;
use std::fs;
use tempfile::TempDir;

#[test]
fn stratified_tests_never_rescue_dead_prod_and_flag_orphaned_and_dead_helpers() {
    let dir = TempDir::new().unwrap();
    let root = dir.path();
    fs::create_dir_all(root.join("src")).unwrap();
    fs::create_dir_all(root.join("tests")).unwrap();

    fs::write(
        root.join("src/index.ts"),
        "import { active } from './live';\nexport function main(x: number) { return active(x); }\n",
    )
    .unwrap();
    fs::write(
        root.join("src/live.ts"),
        "export function active(x: number) { if (x > 0) { return x + 1; } return 0; }\n",
    )
    .unwrap();
    fs::write(
        root.join("src/dead.ts"),
        "export function obsolete(x: number) { if (x > 0) { return x * 2; } return 1; }\n",
    )
    .unwrap();

    // Live test suite exercising live production code + live helper
    fs::write(
        root.join("tests/helpers.ts"),
        "export function makeInput() { return 42; }\n",
    )
    .unwrap();
    fs::write(
        root.join("tests/live.test.ts"),
        "import { active } from '../src/live';\nimport { makeInput } from './helpers';\nexport function testActive() { return active(makeInput()); }\n",
    )
    .unwrap();

    // Orphaned test suite exercising ONLY dead production code + helper used exclusively by it
    fs::write(
        root.join("tests/orphaned_helper.ts"),
        "export function deadFixture() { return 7; }\n",
    )
    .unwrap();
    fs::write(
        root.join("tests/orphaned.test.ts"),
        "import { obsolete } from '../src/dead';\nimport { deadFixture } from './orphaned_helper';\nexport function testObsolete() { return obsolete(deadFixture()); }\n",
    )
    .unwrap();

    // Completely unused test helper
    fs::write(
        root.join("tests/unused_helper.ts"),
        "export function neverCalled() { return 99; }\n",
    )
    .unwrap();

    let ir = extract_repo(root, &ResolvedSpec::default(), &ComplexityMap::default()).unwrap();
    assert_eq!(ir.nodes.len(), 3, "test files must never enter production nodes");
    assert_eq!(ir.test_nodes.len(), 5);

    let report = engine::analyze(
        &ir,
        &ResolvedSpec::default(),
        &ComplexityMap::default(),
        &ComplexityPolicy::default(),
    );

    // 1. Dead production module is NEVER rescued by tests/orphaned.test.ts
    assert!(
        report
            .findings
            .iter()
            .any(|f| f.kind == FindingKind::DeadModule && f.node_id == "src/dead.ts"),
        "expected src/dead.ts to remain DeadModule despite tests/orphaned.test.ts: {:?}",
        report.findings
    );
    // 2. Orphaned test root is flagged
    assert!(
        report
            .findings
            .iter()
            .any(|f| f.kind == FindingKind::OrphanedTest && f.node_id == "tests/orphaned.test.ts"),
        "expected tests/orphaned.test.ts to be flagged OrphanedTest: {:?}",
        report.findings
    );
    // 3. Both unused helper AND helper reachable only from orphaned test are flagged DeadTestModule
    assert!(
        report
            .findings
            .iter()
            .any(|f| f.kind == FindingKind::DeadTestModule && f.node_id == "tests/unused_helper.ts"),
        "expected tests/unused_helper.ts to be DeadTestModule: {:?}",
        report.findings
    );
    assert!(
        report.findings.iter().any(
            |f| f.kind == FindingKind::DeadTestModule && f.node_id == "tests/orphaned_helper.ts"
        ),
        "expected tests/orphaned_helper.ts (only used by orphaned test) to be DeadTestModule: {:?}",
        report.findings
    );
    // 4. Live test & live helper remain clean
    assert_eq!(report.test_node_count, 5);
    assert_eq!(report.live_test_count, 2);
}

#[test]
fn rust_colocated_cfg_test_is_protected_yet_never_rescues_dead_prod_helper() {
    let dir = TempDir::new().unwrap();
    let root = dir.path();
    fs::create_dir_all(root.join("src")).unwrap();
    fs::write(
        root.join("Cargo.toml"),
        "[package]\nname = \"coloc_demo\"\nversion = \"0.1.0\"\n",
    )
    .unwrap();
    fs::write(
        root.join("src/lib.rs"),
        r#"
pub fn compute(x: i32) -> i32 {
    if x > 0 { helper_live(x) } else { 0 }
}

fn helper_live(x: i32) -> i32 {
    x + 1
}

fn helper_dead_only_tested(x: i32) -> i32 {
    if x > 10 { x * 2 } else { x }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_compute_positive() {
        assert_eq!(compute(2), 3);
    }

    #[test]
    fn test_dead_helper_does_not_rescue() {
        assert_eq!(helper_dead_only_tested(12), 24);
    }

    #[test]
    fn test_deeply_nested_god_test() {
        let mut acc = 0;
        for i in 0..3 {
            if i > 0 {
                for j in 0..3 {
                    if j > 0 {
                        for k in 0..3 {
                            if k > 0 {
                                acc += i + j + k;
                            }
                        }
                    }
                }
            }
        }
        assert!(acc > 0);
    }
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

    // Co-located tests must NOT force src/lib.rs to split
    assert!(
        !report
            .findings
            .iter()
            .any(|f| f.kind == FindingKind::MixedResponsibilityModule),
        "co-located #[cfg(test)] must not trigger MixedResponsibilityModule: {:?}",
        report.findings
    );
    // Co-located test calling dead private prod helper must NOT rescue it
    assert!(
        report.findings.iter().any(|f| {
            f.kind == FindingKind::DeadSymbol && f.node_id == "src/lib.rs::helper_dead_only_tested"
        }),
        "dead private helper called only by #[cfg(test)] must still be DeadSymbol: {:?}",
        report.findings
    );
    // Co-located #[test] functions themselves must NOT be flagged as DeadSymbol
    assert!(
        !report
            .findings
            .iter()
            .any(|f| f.kind == FindingKind::DeadSymbol && f.node_id.contains("test_compute")),
        "#[test] functions must not be flagged DeadSymbol: {:?}",
        report.findings
    );
    // Deeply nested #[test] inside #[cfg(test)] IS still checked for readability
    assert!(
        report.findings.iter().any(|f| {
            f.kind == FindingKind::HighCognitive
                && f.node_id == "src/lib.rs::test_deeply_nested_god_test"
        }),
        "god test function inside #[cfg(test)] should trigger HighCognitive: {:?}",
        report.findings
    );
}

#[test]
fn cohesive_unit_test_suite_never_splits_while_kitchen_sink_test_file_flags() {
    let dir = TempDir::new().unwrap();
    let root = dir.path();
    fs::create_dir_all(root.join("src")).unwrap();
    fs::create_dir_all(root.join("tests")).unwrap();

    fs::write(
        root.join("src/types.ts"),
        "export interface Ctx { id: string; tag: string; }\n",
    )
    .unwrap();
    for (name, fns) in [
        ("auth", ["login", "logout", "verifyToken", "refreshToken"]),
        ("billing", ["charge", "refund", "invoice", "ledger"]),
        ("search", ["indexDoc", "queryDoc", "rankDoc", "pruneIdx"]),
        ("notify", ["sendMail", "sendSms", "sendPush", "muteUser"]),
    ] {
        let mut body = String::from("import type { Ctx } from './types';\n");
        for f in fns {
            body.push_str(&format!(
                "export function {f}(c: Ctx) {{ if (c.id) {{ return c.tag; }} return ''; }}\n"
            ));
        }
        fs::write(root.join(format!("src/{name}.ts")), body).unwrap();
    }
    fs::write(
        root.join("src/index.ts"),
        "import { login } from './auth';\nimport { charge } from './billing';\nimport { queryDoc } from './search';\nimport { sendMail } from './notify';\nexport function main(c: any) { return [login(c), charge(c), queryDoc(c), sendMail(c)]; }\n",
    )
    .unwrap();

    // 1. Cohesive unit test suite: 12 tests all verifying src/auth.ts (sharing Ctx)
    let mut auth_tests = String::from("import { login, logout, verifyToken, refreshToken } from '../src/auth';\nimport type { Ctx } from '../src/types';\n");
    for i in 0..12 {
        auth_tests.push_str(&format!(
            "export function testAuthCase{i}() {{ const c: Ctx = {{ id: '{i}', tag: 'a' }}; if (c.id) {{ login(c); logout(c); verifyToken(c); refreshToken(c); }} }}\n"
        ));
    }
    fs::write(root.join("tests/auth.test.ts"), auth_tests).unwrap();

    // 2. Monolithic kitchen-sink test suite mixing 4 disjoint production subjects
    let mut sink = String::from(
        "import { login, logout, verifyToken, refreshToken } from '../src/auth';\n\
         import { charge, refund, invoice, ledger } from '../src/billing';\n\
         import { indexDoc, queryDoc, rankDoc, pruneIdx } from '../src/search';\n\
         import { sendMail, sendSms, sendPush, muteUser } from '../src/notify';\n\
         import type { Ctx } from '../src/types';\n",
    );
    for (prefix, calls) in [
        ("Auth", "login(c); logout(c); verifyToken(c); refreshToken(c);"),
        ("Billing", "charge(c); refund(c); invoice(c); ledger(c);"),
        ("Search", "indexDoc(c); queryDoc(c); rankDoc(c); pruneIdx(c);"),
        ("Notify", "sendMail(c); sendSms(c); sendPush(c); muteUser(c);"),
    ] {
        for i in 0..6 {
            sink.push_str(&format!(
                "export function test{prefix}Flow{i}() {{ const c: Ctx = {{ id: '{i}', tag: '{prefix}' }}; if (c.id) {{ {calls} }} }}\n"
            ));
        }
    }
    fs::write(root.join("tests/kitchen_sink.test.ts"), sink).unwrap();

    let ir = extract_repo(root, &ResolvedSpec::default(), &ComplexityMap::default()).unwrap();
    let report = engine::analyze(
        &ir,
        &ResolvedSpec::default(),
        &ComplexityMap::default(),
        &ComplexityPolicy::default(),
    );

    // Cohesive auth.test.ts must NOT be flagged (coLocationSaved = 0)
    assert!(
        !report.findings.iter().any(|f| {
            f.kind == FindingKind::MixedResponsibilityModule && f.node_id == "tests/auth.test.ts"
        }),
        "cohesive 12-test auth.test.ts must not split: {:?}",
        report.findings
    );
    // Monolithic kitchen_sink.test.ts MUST be flagged!
    assert!(
        report.findings.iter().any(|f| {
            f.kind == FindingKind::MixedResponsibilityModule
                && f.node_id == "tests/kitchen_sink.test.ts"
        }),
        "expected kitchen_sink.test.ts mixing 4 disjoint subsystems to be flagged: {:?}",
        report.findings
    );
}

#[test]
fn flat_multi_domain_test_directory_flags_mixed_dir_while_small_test_dir_passes() {
    let dir = TempDir::new().unwrap();
    let root = dir.path();
    for sub in ["adapters/billing", "adapters/auth", "adapters/search", "tests"] {
        fs::create_dir_all(root.join(sub)).unwrap();
    }
    for (dom, fname) in [
        ("billing", "charge"),
        ("auth", "verify"),
        ("search", "query"),
    ] {
        fs::write(
            root.join(format!("adapters/{dom}/svc.ts")),
            format!("export function {fname}(x: number) {{ if (x > 0) {{ return x + 1; }} return 0; }}\n"),
        )
        .unwrap();
        for i in 0..8 {
            let mut test_src = format!(
                "import {{ {fname} }} from '../adapters/{dom}/svc';\n"
            );
            for j in 0..6 {
                test_src.push_str(&format!(
                    "export function test_{dom}_{i}_{j}(x: number) {{ if (x > {j}) {{ return {fname}(x); }} return 0; }}\n"
                ));
            }
            fs::write(root.join(format!("tests/{dom}-{i}.test.ts")), test_src).unwrap();
        }
    }
    fs::write(
        root.join("index.ts"),
        "import { charge } from './adapters/billing/svc';\nimport { verify } from './adapters/auth/svc';\nimport { query } from './adapters/search/svc';\nexport function main(x: number) { return charge(x) + verify(x) + query(x); }\n",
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
        report.findings.iter().any(|f| {
            f.kind == FindingKind::MixedResponsibilityDirectory && f.node_id == "tests"
        }),
        "expected flat 24-file multi-domain tests/ directory to trigger MixedResponsibilityDirectory: {:?}",
        report.findings
    );
    let expl = engine::explain_cohesion(&ir, &ResolvedSpec::default(), &ComplexityMap::default(), "tests")
        .expect("explain_cohesion should support test directories");
    assert!(expl.clusters.len() >= 3);
}

#[test]
fn go_testing_helper_packages_live_in_test_stratum_and_flag_unused_only() {
    let dir = TempDir::new().unwrap();
    let root = dir.path();
    for sub in ["cmd/app", "pkg/math", "internal/testenv", "internal/deadtestenv"] {
        fs::create_dir_all(root.join(sub)).unwrap();
    }
    fs::write(root.join("go.mod"), "module example.com/app\n\ngo 1.22\n").unwrap();
    fs::write(
        root.join("cmd/app/main.go"),
        "package main\n\nimport \"example.com/app/pkg/math\"\n\nfunc main() { _ = math.Add(1, 2) }\n",
    )
    .unwrap();
    fs::write(
        root.join("pkg/math/math.go"),
        "package math\n\nfunc Add(a, b int) int { return a + b }\n",
    )
    .unwrap();
    fs::write(
        root.join("pkg/math/math_test.go"),
        "package math\n\nimport (\n\t\"testing\"\n\t\"example.com/app/internal/testenv\"\n)\n\nfunc TestAdd(t *testing.T) {\n\ttestenv.RequireHost(t)\n\tif Add(1, 2) != 3 { t.Fatal(\"bad\") }\n}\n",
    )
    .unwrap();
    // Non-_test.go Go test-helper package importing "testing" + sibling without direct "testing" import
    fs::write(
        root.join("internal/testenv/testenv.go"),
        "package testenv\n\nimport \"testing\"\n\nfunc RequireHost(t *testing.T) { t.Helper(); _ = envName() }\n",
    )
    .unwrap();
    fs::write(
        root.join("internal/testenv/env.go"),
        "package testenv\n\nfunc envName() string { return \"local\" }\n",
    )
    .unwrap();
    // Unused Go test-helper package importing "testing" -> must be caught as DeadTestModule!
    fs::write(
        root.join("internal/deadtestenv/unused.go"),
        "package deadtestenv\n\nimport \"testing\"\n\nfunc Unused(t *testing.T) { t.Helper() }\n",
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
            .any(|f| f.kind == FindingKind::DeadModule && f.node_id.contains("testenv")),
        "Go testenv helper package must NOT be flagged as production DeadModule: {:?}",
        report.findings
    );
    assert!(
        report
            .findings
            .iter()
            .any(|f| f.kind == FindingKind::DeadTestModule && f.node_id == "internal/deadtestenv/unused.go"),
        "Unused Go testing helper package must be flagged as DeadTestModule: {:?}",
        report.findings
    );
}

#[test]
fn map_test_paths_classifies_custom_test_helper_dirs_into_test_stratum() {
    let dir = TempDir::new().unwrap();
    let root = dir.path();
    for sub in ["cmd/app", "pkg/core", "mcp/mcptest", "internal/stalehelper"] {
        fs::create_dir_all(root.join(sub)).unwrap();
    }
    fs::write(root.join("go.mod"), "module example.com/app\n\ngo 1.22\n").unwrap();
    fs::write(
        root.join("cmd/app/main.go"),
        "package main\n\nimport \"example.com/app/pkg/core\"\n\nfunc main() { _ = core.Run() }\n",
    )
    .unwrap();
    fs::write(
        root.join("pkg/core/core.go"),
        "package core\n\nfunc Run() int { return 1 }\n",
    )
    .unwrap();
    fs::write(
        root.join("pkg/core/core_test.go"),
        "package core\n\nimport (\n\t\"testing\"\n\t\"example.com/app/mcp/mcptest\"\n)\n\nfunc TestRun(t *testing.T) {\n\t_ = mcptest.InMemory()\n\tif Run() != 1 { t.Fatal(\"bad\") }\n}\n",
    )
    .unwrap();
    // Custom test-helper package that does NOT import "testing"
    fs::write(
        root.join("mcp/mcptest/inmemory.go"),
        "package mcptest\n\nfunc InMemory() string { return \"mem\" }\n",
    )
    .unwrap();
    // Unused custom test-helper package declared in test_paths -> DeadTestModule
    fs::write(
        root.join("internal/stalehelper/stale.go"),
        "package stalehelper\n\nfunc OldFixture() string { return \"old\" }\n",
    )
    .unwrap();

    let map = ComplexityMap {
        test_paths: vec![
            "mcp/mcptest/**".to_string(),
            "/internal/stalehelper/".to_string(),
        ],
        ..Default::default()
    };
    let ir = extract_repo(root, &ResolvedSpec::default(), &map).unwrap();
    let report = engine::analyze(&ir, &ResolvedSpec::default(), &map, &ComplexityPolicy::default());

    assert!(
        !report
            .findings
            .iter()
            .any(|f| f.kind == FindingKind::DeadModule && f.node_id == "mcp/mcptest/inmemory.go"),
        "mcp/mcptest declared in test_paths must not be flagged as production DeadModule: {:?}",
        report.findings
    );
    assert!(
        report
            .findings
            .iter()
            .any(|f| f.kind == FindingKind::DeadTestModule && f.node_id == "internal/stalehelper/stale.go"),
        "unused test_paths module must still be flagged as DeadTestModule: {:?}",
        report.findings
    );
}

#[test]
fn colocated_go_package_tests_are_not_flagged_as_mixed_test_directory() {
    let dir = TempDir::new().unwrap();
    let root = dir.path();
    for sub in ["cmd/app", "pkg/agent", "pkg/auth", "pkg/billing", "pkg/search"] {
        fs::create_dir_all(root.join(sub)).unwrap();
    }
    fs::write(root.join("go.mod"), "module example.com/app\n\ngo 1.22\n").unwrap();
    fs::write(
        root.join("cmd/app/main.go"),
        "package main\n\nimport \"example.com/app/pkg/agent\"\n\nfunc main() { _ = agent.Run() }\n",
    )
    .unwrap();
    for (pkg, func) in [("auth", "Auth"), ("billing", "Bill"), ("search", "Find")] {
        fs::write(
            root.join(format!("pkg/{pkg}/{pkg}.go")),
            format!("package {pkg}\n\nfunc {func}(x int) int {{ if x > 0 {{ return x + 1 }}; return 0 }}\n"),
        )
        .unwrap();
    }
    fs::write(
        root.join("pkg/agent/agent.go"),
        r#"package agent

import (
	"example.com/app/pkg/auth"
	"example.com/app/pkg/billing"
	"example.com/app/pkg/search"
)

func Run() int {
	return auth.Auth(1) + billing.Bill(2) + search.Find(3)
}
"#,
    )
    .unwrap();
    // Multiple *_test.go files co-located in the Go package directory testing disjoint domains.
    for (name, pkg, func) in [
        ("auth", "auth", "Auth"),
        ("billing", "billing", "Bill"),
        ("search", "search", "Find"),
    ] {
        for i in 1..=3 {
            fs::write(
                root.join(format!("pkg/agent/{name}_{i}_test.go")),
                format!(
                    "package agent\n\nimport (\n\t\"testing\"\n\t\"example.com/app/pkg/{pkg}\"\n)\n\nfunc Test{func}{i}(t *testing.T) {{\n\tfor k := 0; k < 4; k++ {{\n\t\tif k > 0 && {pkg}.{func}(k) == 0 {{\n\t\t\tt.Fatal(\"bad\")\n\t\t}}\n\t}}\n}}\n"
                ),
            )
            .unwrap();
        }
    }

    let ir = extract_repo(root, &ResolvedSpec::default(), &ComplexityMap::default()).unwrap();
    let report = engine::analyze(
        &ir,
        &ResolvedSpec::default(),
        &ComplexityMap::default(),
        &ComplexityPolicy::default(),
    );

    assert!(
        !report.findings.iter().any(|f| {
            f.kind == FindingKind::MixedResponsibilityDirectory && f.node_id == "pkg/agent"
        }),
        "co-located Go package *_test.go files must not be flagged as a mixed standalone test directory: {:?}",
        report.findings
    );
}

#[test]
fn rust_external_test_files_and_cfg_all_test_are_classified_as_tests() {
    let dir = TempDir::new().unwrap();
    let root = dir.path();
    fs::create_dir_all(root.join("src/kit")).unwrap();
    fs::write(
        root.join("Cargo.toml"),
        "[package]\nname = \"sdk_demo\"\nversion = \"0.1.0\"\n",
    )
    .unwrap();
    fs::write(
        root.join("src/lib.rs"),
        r#"
pub mod kit;

#[cfg(test)]
mod entry_tests;
#[cfg(all(test, unix))]
mod unix_tests;

pub fn add(a: i32, b: i32) -> i32 {
    if a > 0 { a + b } else { b }
}
"#,
    )
    .unwrap();
    fs::write(
        root.join("src/kit/mod.rs"),
        "#[cfg(test)]\nmod tests;\npub fn double(x: i32) -> i32 { x * 2 }\n",
    )
    .unwrap();
    fs::write(
        root.join("src/entry_tests.rs"),
        "use crate::add;\n#[test]\nfn adds() { assert_eq!(add(1, 2), 3); }\n",
    )
    .unwrap();
    fs::write(
        root.join("src/unix_tests.rs"),
        "use crate::add;\n#[test]\nfn adds_unix() { assert_eq!(add(2, 3), 5); }\n",
    )
    .unwrap();
    fs::write(
        root.join("src/kit/tests.rs"),
        "use crate::kit::double;\n#[test]\nfn doubles() { assert_eq!(double(3), 6); }\n",
    )
    .unwrap();

    let ir = extract_repo(root, &ResolvedSpec::default(), &ComplexityMap::default()).unwrap();
    assert_eq!(ir.nodes.len(), 2, "only lib.rs and kit/mod.rs are production nodes");
    assert_eq!(ir.test_nodes.len(), 3, "all 3 Rust external test files must be in test_nodes");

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
            .any(|f| f.kind == FindingKind::DeadModule),
        "external Rust *_tests.rs and tests.rs files must not be flagged as DeadModule: {:?}",
        report.findings
    );
    assert_eq!(report.live_test_count, 3);
}
