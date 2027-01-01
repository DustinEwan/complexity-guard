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
fn cyclic_leaky_schemas_do_not_blow_up_volatility_and_flag_scc() {
    let ir = ComplexityIr {
        schema_version: "1.0.0".to_string(),
        root: "/tmp/cycle".to_string(),
        boundary_mode: BoundaryMode::ClosedWorld,
        confidence: Confidence::ModuleGraph,
        roots: vec!["a.ts".to_string()],
        ops_cost: 0,
        ignored_files: 0,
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
        test_roots: vec![],
        test_nodes: vec![],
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
fn type_only_import_cycle_is_not_flagged_as_runtime_cyclic_coupling() {
    let ir = ComplexityIr {
        schema_version: "1.0.0".to_string(),
        root: "/tmp/type-cycle".to_string(),
        boundary_mode: BoundaryMode::ClosedWorld,
        confidence: Confidence::ModuleGraph,
        roots: vec!["date.ts".to_string()],
        ops_cost: 0,
        ignored_files: 0,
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
        test_roots: vec![],
        test_nodes: vec![],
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
fn line_numbers_and_github_sarif_markdown_ci_outputs_render_accurately() {
    use code_complexity_analyzer::cli::ci_format::{
        format_diff_markdown, format_github_annotations, format_sarif_report,
    };

    let base = TempDir::new().unwrap();
    let head = TempDir::new().unwrap();
    fs::create_dir_all(base.path().join("src")).unwrap();
    fs::create_dir_all(head.path().join("src")).unwrap();

    // Line 1: blank
    // Line 2: okFn
    // Line 3: blank
    // Line 4: deepSpaghetti (exceeds max_cognitive=4)
    let src_with_debt = "\nexport function okFn(x: number): number { return x + 1; }\n\nexport function deepSpaghetti(a: boolean, b: boolean, c: boolean, d: boolean): number {\n    if (a) {\n        if (b) {\n            if (c) {\n                if (d) {\n                    return 1;\n                }\n            }\n        }\n    }\n    return 0;\n}\n";
    fs::write(base.path().join("src/index.ts"), src_with_debt).unwrap();
    fs::write(
        head.path().join("src/index.ts"),
        "export function okFn(x: number): number { return x + 1; }\n",
    )
    .unwrap();

    let spec = ResolvedSpec::default();
    let map = ComplexityMap::default();
    let policy = ComplexityPolicy {
        max_cognitive: 4,
        ..Default::default()
    };

    let base_ir = extract_repo(base.path(), &spec, &map).unwrap();
    let head_ir = extract_repo(head.path(), &spec, &map).unwrap();

    // Verify 1-indexed line numbers on IrSymbol
    let node = base_ir.nodes.iter().find(|n| n.id == "src/index.ts").unwrap();
    let ok_sym = node.symbols.iter().find(|s| s.name == "okFn").unwrap();
    let deep_sym = node
        .symbols
        .iter()
        .find(|s| s.name == "deepSpaghetti")
        .unwrap();
    assert_eq!(ok_sym.line, 2, "okFn starts on line 2");
    assert_eq!(deep_sym.line, 4, "deepSpaghetti starts on line 4");

    // Verify 1-indexed line number propagated onto CertifiedFinding
    let report = engine::analyze(&base_ir, &spec, &map, &policy);
    let cog = report
        .findings
        .iter()
        .find(|f| f.kind == FindingKind::HighCognitive && f.node_id == "src/index.ts::deepSpaghetti")
        .expect("expected HighCognitive finding for deepSpaghetti");
    assert_eq!(cog.line, Some(4));

    // Verify GitHub Actions annotation output
    let gh = format_github_annotations(&report);
    assert!(
        gh.contains("::error file=src/index.ts,line=4,title=cx/high-cognitive::"),
        "expected inline GitHub error annotation with line=4, got:\n{gh}"
    );
    assert!(
        gh.contains("::notice title=ComplexityGuard::Policy Gate: FAIL"),
        "expected GitHub summary notice, got:\n{gh}"
    );

    // Verify SARIF 2.1.0 output
    let sarif = format_sarif_report(&report);
    assert_eq!(sarif["version"], "2.1.0");
    assert_eq!(sarif["runs"][0]["tool"]["driver"]["name"], "ComplexityGuard");
    let res = sarif["runs"][0]["results"]
        .as_array()
        .unwrap()
        .iter()
        .find(|r| r["ruleId"] == "cx/high-cognitive")
        .expect("expected cx/high-cognitive SARIF result");
    assert_eq!(
        res["locations"][0]["physicalLocation"]["artifactLocation"]["uri"],
        "src/index.ts"
    );
    assert_eq!(
        res["locations"][0]["physicalLocation"]["region"]["startLine"],
        4
    );

    // Verify `cx diff --markdown` output
    let diff = engine::diff_irs(&base_ir, &head_ir, &spec, &spec, &map, &map, &policy);
    let md = format_diff_markdown(&diff);
    assert!(
        md.contains("Pareto Improvement") && md.contains("Policy Gate: PASS"),
        "expected Pareto Improvement PASS header in markdown diff, got:\n{md}"
    );
    assert!(
        md.contains("| **Total Structural Cost** |"),
        "expected markdown metric table, got:\n{md}"
    );
}


