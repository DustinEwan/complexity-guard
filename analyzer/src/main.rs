use anyhow::Result;
use clap::{Parser, Subcommand};
use code_complexity_analyzer::cache;
use code_complexity_analyzer::config::{
    AcceptedWaiver, load_map, load_policy, load_spec, resolve_spec, save_policy, save_spec,
};
use code_complexity_analyzer::engine;
use code_complexity_analyzer::extract::git::resolve_diff_pair;
use code_complexity_analyzer::extract::{extract_repo, extract_repo_at_ref};
use code_complexity_analyzer::ir::AnalysisReport;
use code_complexity_analyzer::lean_verify;
use code_complexity_analyzer::mcp;
use code_complexity_analyzer::skills;
use std::path::{Path, PathBuf};
use std::process::ExitCode;

#[derive(Parser)]
#[command(
    name = "cx",
    version,
    about = "Intrinsic vs. extrinsic complexity analyzer & MCP server (backed by formal/CodeComplexity)"
)]
struct Cli {
    #[command(subcommand)]
    command: Commands,
}

#[derive(Subcommand)]
enum Commands {
    /// Analyze a repository and evaluate certified findings against .complexity/policy.yaml.
    Analyze {
        #[arg(default_value = ".")]
        path: PathBuf,
        #[arg(long)]
        json: bool,
        #[arg(long)]
        emit_ir: bool,
        #[arg(long)]
        check: bool,
        #[arg(long)]
        no_cache: bool,
    },
    /// Explain whether a module/port is a justified Hexagonal boundary or shallow wrapper.
    ExplainBoundary {
        node_id: String,
        #[arg(default_value = ".")]
        path: PathBuf,
        #[arg(long)]
        json: bool,
    },
    /// Show the full responsibility-cohesion cluster breakdown for a module, directory, or requirement.
    ExplainCohesion {
        target: String,
        #[arg(default_value = ".")]
        path: PathBuf,
        #[arg(long)]
        json: bool,
        #[arg(long)]
        no_cache: bool,
    },
    /// Trace which active requirement(s) in spec.yaml a module or symbol is in service of.
    Trace {
        target: String,
        #[arg(default_value = ".")]
        path: PathBuf,
        /// Max caller paths to show per requirement (ignored with --all).
        #[arg(long, default_value_t = 5)]
        top: usize,
        /// Show all caller paths without truncation.
        #[arg(long)]
        all: bool,
        /// Filter output to a specific requirement ID (or substring).
        #[arg(long)]
        req: Option<String>,
        #[arg(long)]
        json: bool,
        #[arg(long)]
        no_cache: bool,
    },
    /// Query code symbols (`--target`), requirements (`--req`), or their intersection.
    Query {
        /// Symbol pattern to query (exact-first, distance-ranked fuzzy fallback).
        #[arg(long, required_unless_present = "req")]
        target: Option<String>,
        /// Requirement ID/pattern to query or filter by (exact-first, distance-ranked fuzzy fallback).
        #[arg(long, required_unless_present = "target")]
        req: Option<String>,
        #[arg(default_value = ".")]
        path: PathBuf,
        /// Max matches to show (ignored with --all).
        #[arg(long, default_value_t = 20)]
        limit: usize,
        /// Max caller paths / targets / symbols to show per item (ignored with --all).
        #[arg(long, default_value_t = 5)]
        top: usize,
        /// Show all matches and all nested paths/items without truncation.
        #[arg(long)]
        all: bool,
        /// Include fuzzy matches even when exact matches exist.
        #[arg(long)]
        fuzzy: bool,
        #[arg(long)]
        json: bool,
        #[arg(long)]
        no_cache: bool,
    },
    /// Extract spec context and draft .complexity/{spec,map}.yaml from a repo without a spec.
    ExtractSpec {
        #[arg(default_value = ".")]
        path: PathBuf,
        #[arg(long)]
        write: bool,
        #[arg(long)]
        json: bool,
    },
    /// Compare complexity and Pareto deltas between two directories or Git refs
    /// (e.g. `cx diff master`, `cx diff master..HEAD`, or `cx diff /base /head`).
    Diff {
        /// Base directory path, Git ref (`master`, `HEAD~1`), or Git range (`master..HEAD`).
        base: String,
        /// Optional head directory path or Git ref (defaults to working tree).
        head: Option<String>,
        /// Repository path used when resolving Git refs (defaults to `.`).
        #[arg(long, default_value = ".")]
        repo: PathBuf,
        #[arg(long)]
        json: bool,
    },
    /// Manage .complexity/policy.yaml waivers, ratchets, and requirement retirements.
    Policy {
        #[command(subcommand)]
        action: PolicyAction,
    },
    /// Pipe ComplexityIR JSON into the native Lean 4 verifier binary (`cx-verify`).
    VerifyLean {
        #[arg(default_value = ".")]
        path: PathBuf,
        #[arg(long)]
        verifier_bin: Option<PathBuf>,
        #[arg(long)]
        json: bool,
    },
    /// Install or manage Git hooks running `cx analyze --check` on pre-commit.
    Hooks {
        #[command(subcommand)]
        action: HooksAction,
    },
    /// List, print, or install built-in ComplexityGuard agent guides (`cx skills [name]`).
    Skills {
        /// Optional guide name to print (e.g. `overview`, `specs`, `findings`, `brownfield`).
        name: Option<String>,
        /// Print all bundled guides.
        #[arg(long)]
        all: bool,
        /// Write the evergreen `SKILL.md` stub into `.agents/skills/cx/SKILL.md` (or `~/.agents/skills/cx/SKILL.md` with `--global`).
        #[arg(long)]
        install: bool,
        /// Install the evergreen `SKILL.md` stub globally into `~/.agents/skills/cx/SKILL.md`.
        #[arg(long)]
        global: bool,
        /// Target repository directory for local `--install` (defaults to `.`).
        #[arg(long, default_value = ".")]
        path: PathBuf,
    },
    /// Start the stdio JSON-RPC 2.0 MCP server for coding agents.
    Mcp,
}

#[derive(Subcommand)]
enum HooksAction {
    /// Write `.githooks/pre-commit` and point Git `core.hooksPath` to `.githooks`.
    Install {
        #[arg(default_value = ".")]
        path: PathBuf,
        /// Optional subdirectory inside the repo to analyze (defaults to repo root).
        #[arg(long)]
        subdir: Option<String>,
    },
}

#[derive(Subcommand)]
enum PolicyAction {
    /// Record an explicit waiver for a finding ID in .complexity/policy.yaml.
    Waive {
        finding_id: String,
        #[arg(long)]
        reason: String,
        #[arg(long)]
        adr: Option<String>,
        #[arg(default_value = ".")]
        path: PathBuf,
    },
    /// Freeze all current findings as baseline waivers with allowance = 0.
    Ratchet {
        #[arg(default_value = ".")]
        path: PathBuf,
    },
    /// Remove a requirement ID from .complexity/spec.yaml (flips bound code/flags from intrinsic to extrinsic).
    RetireRequirement {
        req_id: String,
        #[arg(default_value = ".")]
        path: PathBuf,
    },
}

fn main() -> Result<ExitCode> {
    let cli = Cli::parse();
    match cli.command {
        Commands::Analyze {
            path,
            json,
            emit_ir,
            check,
            no_cache,
        } => cmd_analyze(&path, json, emit_ir, check, !no_cache),
        Commands::ExplainBoundary {
            node_id,
            path,
            json,
        } => cmd_explain_boundary(&node_id, &path, json),
        Commands::ExplainCohesion {
            target,
            path,
            json,
            no_cache,
        } => cmd_explain_cohesion(&target, &path, json, !no_cache),
        Commands::Trace {
            target,
            path,
            top,
            all,
            req,
            json,
            no_cache,
        } => cmd_trace(
            &target,
            &path,
            if all { usize::MAX } else { top },
            req.as_deref(),
            json,
            !no_cache,
        ),
        Commands::Query {
            target,
            req,
            path,
            limit,
            top,
            all,
            fuzzy,
            json,
            no_cache,
        } => cmd_query(
            target.as_deref(),
            req.as_deref(),
            &path,
            if all { usize::MAX } else { limit },
            if all { usize::MAX } else { top },
            fuzzy,
            json,
            !no_cache,
        ),
        Commands::ExtractSpec { path, write, json } => cmd_extract_spec(&path, write, json),
        Commands::Diff {
            base,
            head,
            repo,
            json,
        } => cmd_diff(&base, head.as_deref(), &repo, json),
        Commands::Policy { action } => cmd_policy(action),
        Commands::VerifyLean {
            path,
            verifier_bin,
            json,
        } => cmd_verify_lean(&path, verifier_bin.as_deref(), json),
        Commands::Hooks { action } => cmd_hooks(action),
        Commands::Skills {
            name,
            all,
            install,
            global,
            path,
        } => cmd_skills(name.as_deref(), all, install, global, &path),
        Commands::Mcp => {
            mcp::serve_stdio()?;
            Ok(ExitCode::SUCCESS)
        }
    }
}

fn cmd_analyze(
    path: &Path,
    json: bool,
    emit_ir: bool,
    check: bool,
    use_cache: bool,
) -> Result<ExitCode> {
    let spec = resolve_spec(path, &load_spec(path)?)?;
    let map = load_map(path)?;
    let policy = load_policy(path)?;
    let cached = cache::run_cached_analysis(path, &spec, &map, &policy, use_cache)?;
    if emit_ir {
        println!("{}", serde_json::to_string_pretty(&cached.ir)?);
        return Ok(ExitCode::SUCCESS);
    }
    if json {
        println!("{}", serde_json::to_string_pretty(&cached.report)?);
    } else {
        print_analysis_report(&cached.report);
    }
    if check && !cached.report.passes_policy {
        return Ok(ExitCode::FAILURE);
    }
    Ok(ExitCode::SUCCESS)
}

fn print_analysis_report(report: &AnalysisReport) {
    println!("Root:        {}", report.root);
    println!(
        "Modules:     {} total ({} reachable from roots)",
        report.node_count, report.reachable_count
    );
    println!(
        "Structural:  {} (arch={}, co-location={} | axes: code={}, ops={}, cognitive={}, scalar={})",
        report.total_structural_cost,
        report.total_arch_cost,
        report.intra_colocation,
        report.axes.code,
        report.axes.ops,
        report.axes.cognitive,
        report.scalar_cost
    );
    println!(
        "Debt:        certified={} (accepted={}, actionable={}, allowance={}) | policy_checks={} (actionable={})",
        report.total_certified_savings,
        report.accepted_savings,
        report.actionable_savings,
        report.allowance,
        report.policy_violations,
        report.actionable_policy_violations
    );
    println!(
        "Policy Gate: {}",
        if report.passes_policy { "PASS" } else { "FAIL" }
    );
    if !report.protected_ports.is_empty() {
        println!("Protected Ports: {}", report.protected_ports.join(", "));
    }
    if !report.active_flags.is_empty() {
        println!("Active Intrinsic Flags: {}", report.active_flags.join(", "));
    }
    let certified: Vec<_> = report
        .findings
        .iter()
        .filter(|f| !f.kind.is_policy_check())
        .collect();
    let policy_checks: Vec<_> = report
        .findings
        .iter()
        .filter(|f| f.kind.is_policy_check())
        .collect();
    if !certified.is_empty() {
        println!("\nCertified Findings (ReductionChain):");
        for f in certified {
            let tag = if f.accepted { "[WAIVED]" } else { "[ACTIONABLE]" };
            println!("  {tag} {} (savings={}) — {}", f.id, f.savings, f.reason);
        }
    }
    if !policy_checks.is_empty() {
        println!("\nStructural Policy Checks (Readability Invariants):");
        for f in policy_checks {
            let tag = if f.accepted { "[WAIVED]" } else { "[ACTIONABLE]" };
            println!("  {tag} {} — {}", f.id, f.reason);
        }
    }
}

fn cmd_explain_boundary(node_id: &str, path: &Path, json: bool) -> Result<ExitCode> {
    let spec = resolve_spec(path, &load_spec(path)?)?;
    let map = load_map(path)?;
    let ir = extract_repo(path, &spec, &map)?;
    let Some(exp) = engine::explain_boundary(&ir, node_id) else {
        anyhow::bail!("node '{node_id}' not found in repository IR");
    };
    if json {
        println!("{}", serde_json::to_string_pretty(&exp)?);
    } else {
        println!("Node:      {} ({:?})", exp.node_id, exp.role);
        println!("Verdict:   {:?}", exp.verdict);
        println!(
            "Metrics:   N={} consumers, M={} adapters, ceremony={}, surface={}, vol={} (eff={}), leaky={}",
            exp.consumers_n,
            exp.adapters_m,
            exp.port_ceremony,
            exp.port_surface,
            exp.port_volatility,
            exp.propagated_volatility,
            exp.leaky
        );
        println!("Summary:   {}", exp.explanation);
    }
    Ok(ExitCode::SUCCESS)
}

fn cmd_trace(
    target: &str,
    path: &Path,
    top_paths: usize,
    req_filter: Option<&str>,
    json: bool,
    use_cache: bool,
) -> Result<ExitCode> {
    let spec = resolve_spec(path, &load_spec(path)?)?;
    let map = load_map(path)?;
    let policy = load_policy(path)?;
    let cached = cache::run_cached_analysis(path, &spec, &map, &policy, use_cache)?;
    let mut report = engine::trace_target(&cached.ir, &spec, &map, target);
    if let Some(rf) = req_filter {
        let rf_lower = rf.to_ascii_lowercase();
        report
            .requirements
            .retain(|r| r.requirement_id.to_ascii_lowercase().contains(&rf_lower));
    }
    if json {
        println!("{}", serde_json::to_string_pretty(&report)?);
        return Ok(ExitCode::SUCCESS);
    }
    if !report.exists {
        anyhow::bail!("target '{target}' not found in repository IR");
    }
    println!("Target:    {}", report.target);
    println!(
        "Reachable: {}",
        if report.reachable_from_roots {
            "yes"
        } else {
            "no (unreachable from roots)"
        }
    );
    print_requirement_attributions(&report.requirements, &report.unattributed_callers, top_paths);
    Ok(ExitCode::SUCCESS)
}

fn cmd_query(
    target: Option<&str>,
    req: Option<&str>,
    path: &Path,
    limit: usize,
    top_items: usize,
    include_fuzzy: bool,
    json: bool,
    use_cache: bool,
) -> Result<ExitCode> {
    let spec = resolve_spec(path, &load_spec(path)?)?;
    let map = load_map(path)?;
    let policy = load_policy(path)?;
    let cached = cache::run_cached_analysis(path, &spec, &map, &policy, use_cache)?;

    if let Some(target_pat) = target {
        let report =
            engine::query_symbols(&cached.ir, &spec, &map, target_pat, req, limit, include_fuzzy);
        if json {
            println!("{}", serde_json::to_string_pretty(&report)?);
            return Ok(ExitCode::SUCCESS);
        }
        println!("Query --target '{}'{} -> {} match(es)", report.query, req.map_or(String::new(), |r| format!(" --req '{r}'")), report.total_matches);
        for m in &report.matches {
            print_query_match(m, top_items);
        }
        if report.total_matches > report.matches.len() {
            println!(
                "\nShowing {} of {} matches. Use --limit N, --all, or --req <id> to see more.",
                report.matches.len(),
                report.total_matches
            );
        }
        return Ok(ExitCode::SUCCESS);
    }

    let req_pat = req.unwrap_or("");
    let report = engine::query_requirements(&cached.ir, &spec, &map, req_pat, limit, include_fuzzy);
    if json {
        println!("{}", serde_json::to_string_pretty(&report)?);
        return Ok(ExitCode::SUCCESS);
    }
    println!(
        "Query --req '{}' -> {} match(es)",
        report.query, report.total_matches
    );
    for m in &report.matches {
        print_requirement_query_match(m, top_items);
    }
    if report.total_matches > report.matches.len() {
        println!(
            "\nShowing {} of {} requirements. Use --limit N, --all, or refine --req to see more.",
            report.matches.len(),
            report.total_matches
        );
    }
    Ok(ExitCode::SUCCESS)
}

fn print_requirement_query_match(
    m: &code_complexity_analyzer::ir::RequirementQueryMatch,
    top_items: usize,
) {
    println!("\n{} — {}", m.requirement_id, m.summary);
    if let Some(layer) = &m.delegated_layer {
        println!("  delegated: {layer} (complexity lives outside this layer)");
        return;
    }
    if m.children.is_empty() {
        println!(
            "  complexity: self(cyclomatic={}, cognitive={}) | total(cyclomatic={}, cognitive={})",
            m.self_cyclomatic, m.self_cognitive, m.total_cyclomatic, m.total_cognitive
        );
    } else {
        println!(
            "  complexity: own(cyclomatic={}, cognitive={}) | subtree(cyclomatic={}, cognitive={}) | total(cyclomatic={}, cognitive={})",
            m.self_cyclomatic,
            m.self_cognitive,
            m.subtree_cyclomatic,
            m.subtree_cognitive,
            m.total_cyclomatic,
            m.total_cognitive
        );
        print_child_requirement_rollups(&m.children);
    }
    print_truncated_list("direct targets", &m.direct_targets, top_items, "--top N or --all");
    print_truncated_list(
        "transitive modules",
        &m.transitive_modules,
        top_items,
        "--top N or --all",
    );
    if !m.symbols.is_empty() {
        let shown = m.symbols.len().min(top_items);
        println!("  symbols ({}, sorted by cognitive):", m.symbols.len());
        for s in &m.symbols[..shown] {
            println!(
                "    • {} [{:?}, cyclomatic={}, cognitive={}]",
                s.id, s.kind, s.cyclomatic, s.cognitive
            );
        }
        if m.symbols.len() > shown {
            println!(
                "    Showing {} of {} symbols. Use --top N, --all, or --target <pat> to see more.",
                shown,
                m.symbols.len()
            );
        }
    }
}

fn print_child_requirement_rollups(
    children: &[code_complexity_analyzer::ir::ChildRequirementRollup],
) {
    println!("  sub-requirements ({}):", children.len());
    for c in children {
        if let Some(layer) = &c.delegated_layer {
            println!("    • {} [delegated: {layer}]", c.requirement_id);
        } else if c.self_cyclomatic == c.subtree_cyclomatic
            && c.self_cognitive == c.subtree_cognitive
        {
            println!(
                "    • {} [self: cyc={}, cog={} | total: cyc={}, cog={}, syms={}]",
                c.requirement_id,
                c.self_cyclomatic,
                c.self_cognitive,
                c.total_cyclomatic,
                c.total_cognitive,
                c.symbol_count
            );
        } else {
            println!(
                "    • {} [own: cyc={}, cog={} | subtree: cyc={}, cog={} | total: cyc={}, cog={}, syms={}]",
                c.requirement_id,
                c.self_cyclomatic,
                c.self_cognitive,
                c.subtree_cyclomatic,
                c.subtree_cognitive,
                c.total_cyclomatic,
                c.total_cognitive,
                c.symbol_count
            );
        }
    }
}

fn print_truncated_list(label: &str, items: &[String], top_items: usize, hint_flags: &str) {
    if items.is_empty() {
        println!("  {label}: none");
        return;
    }
    let shown = items.len().min(top_items);
    println!("  {label} ({}):", items.len());
    for item in &items[..shown] {
        println!("    • {item}");
    }
    if items.len() > shown {
        println!(
            "    Showing {} of {} {label}. Use {hint_flags} to see more.",
            shown,
            items.len()
        );
    }
}

fn print_query_match(m: &code_complexity_analyzer::ir::SymbolQueryMatch, top_paths: usize) {
    println!(
        "\n{} [{:?}, exported={}, reachable={}, cyclomatic={}, cognitive={}]",
        m.id, m.kind, m.exported, m.reachable_from_roots, m.cyclomatic, m.cognitive
    );
    if !m.callees.is_empty() {
        let shown = m.callees.len().min(top_paths);
        println!("  callees ({}): {}", m.callees.len(), m.callees[..shown].join(", "));
        if m.callees.len() > shown {
            println!(
                "    Showing {} of {} callees. Use --top N or --all to see more.",
                shown,
                m.callees.len()
            );
        }
    }
    print_requirement_attributions(&m.requirements, &m.unattributed_callers, top_paths);
}

fn print_requirement_attributions(
    requirements: &[code_complexity_analyzer::ir::RequirementAttribution],
    unattributed: &[String],
    top_paths: usize,
) {
    if requirements.is_empty() {
        println!("  requirements: none (NOT attributed to any active requirement)");
    } else {
        println!("  requirements ({}):", requirements.len());
        for attr in requirements {
            println!("    • {} — {}", attr.requirement_id, attr.summary);
            let shown = attr.via_paths.len().min(top_paths);
            for path in &attr.via_paths[..shown] {
                if path.is_empty() {
                    println!("        (direct mapping)");
                } else {
                    println!("        <- {}", path.join(" <- "));
                }
            }
            if attr.via_paths.len() > shown {
                println!(
                    "        Showing {} of {} caller paths. Use --top N, --all, or --req <id> to see more.",
                    shown,
                    attr.via_paths.len()
                );
            }
        }
    }
    if !unattributed.is_empty() {
        let shown = unattributed.len().min(top_paths);
        println!("  unattributed callers ({}):", unattributed.len());
        for c in &unattributed[..shown] {
            println!("    <- {c}");
        }
        if unattributed.len() > shown {
            println!(
                "    Showing {} of {} unattributed callers. Use --top N or --all to see more.",
                shown,
                unattributed.len()
            );
        }
    }
}

fn cmd_extract_spec(path: &Path, write: bool, json: bool) -> Result<ExitCode> {
    let spec = resolve_spec(path, &load_spec(path)?)?;
    let map = load_map(path)?;
    let ir = extract_repo(path, &spec, &map)?;
    let ctx = engine::extract_spec_context(&ir);
    if write {
        let dir = path.join(".complexity");
        std::fs::create_dir_all(&dir)?;
        std::fs::write(dir.join("spec.yaml"), &ctx.draft_spec_yaml)?;
        std::fs::write(dir.join("map.yaml"), &ctx.draft_map_yaml)?;
        eprintln!("Wrote draft spec.yaml and map.yaml to {}", dir.display());
    }
    if json {
        println!("{}", serde_json::to_string_pretty(&ctx)?);
    } else {
        println!("# --- .complexity/spec.yaml ---");
        print!("{}", ctx.draft_spec_yaml);
        println!("# --- .complexity/map.yaml ---");
        print!("{}", ctx.draft_map_yaml);
    }
    Ok(ExitCode::SUCCESS)
}

fn cmd_diff(base: &str, head: Option<&str>, repo: &Path, json: bool) -> Result<ExitCode> {
    let (base_snap, head_snap) = resolve_diff_pair(base, head, repo)?;
    let base_spec = resolve_spec(&base_snap.path, &load_spec(&base_snap.path)?)?;
    let head_spec = resolve_spec(&head_snap.path, &load_spec(&head_snap.path)?)?;
    let base_map = load_map(&base_snap.path)?;
    let head_map = load_map(&head_snap.path)?;
    let policy = load_policy(&head_snap.path)?;
    let base_ir = extract_repo_at_ref(
        &base_snap.path,
        &base_snap.git_repo_root,
        base_snap.git_ref.as_deref(),
        &base_spec,
        &base_map,
    )?;
    let head_ir = extract_repo_at_ref(
        &head_snap.path,
        &head_snap.git_repo_root,
        head_snap.git_ref.as_deref(),
        &head_spec,
        &head_map,
    )?;
    let diff = engine::diff_irs(
        &base_ir, &head_ir, &base_spec, &head_spec, &base_map, &head_map, &policy,
    );
    if json {
        println!("{}", serde_json::to_string_pretty(&diff)?);
    } else {
        println!(
            "Structural: {} -> {} (delta {:+})",
            diff.base_structural_cost, diff.head_structural_cost, diff.structural_cost_delta
        );
        println!(
            "  Arch Cost:   {} -> {} (delta {:+})",
            diff.base_arch_cost, diff.head_arch_cost, diff.arch_cost_delta
        );
        println!(
            "  Co-Location: {} -> {} (delta {:+})",
            diff.base_colocation,
            diff.head_colocation,
            diff.head_colocation as i64 - diff.base_colocation as i64
        );
        println!("Pareto:     {:?}", diff.pareto_verdict);
        println!(
            "Scalar:     {} -> {} (delta {:+})",
            diff.base_scalar_cost, diff.head_scalar_cost, diff.scalar_delta
        );
        println!("New unwaived findings: {}", diff.new_unwaived_finding_ids.len());
        println!("Resolved findings:     {}", diff.resolved_finding_ids.len());
        println!(
            "Policy Gate: {}",
            if diff.head_passes_policy { "PASS" } else { "FAIL" }
        );
    }
    Ok(ExitCode::SUCCESS)
}

fn cmd_policy(action: PolicyAction) -> Result<ExitCode> {
    match action {
        PolicyAction::Waive {
            finding_id,
            reason,
            adr,
            path,
        } => {
            let mut policy = load_policy(&path)?;
            policy.upsert_waiver(AcceptedWaiver {
                id: finding_id.clone(),
                reason,
                adr,
                owner: None,
                expires: None,
            });
            let saved = save_policy(&path, &policy)?;
            println!("Recorded waiver for '{finding_id}' in {}", saved.display());
        }
        PolicyAction::Ratchet { path } => {
            let spec = resolve_spec(&path, &load_spec(&path)?)?;
            let map = load_map(&path)?;
            let mut policy = load_policy(&path)?;
            let ir = extract_repo(&path, &spec, &map)?;
            let report = engine::analyze(&ir, &spec, &map, &policy);
            policy.allowance = 0;
            for f in &report.findings {
                if !f.accepted {
                    policy.upsert_waiver(AcceptedWaiver {
                        id: f.id.clone(),
                        reason: "Ratchet baseline freeze".to_string(),
                        adr: None,
                        owner: None,
                        expires: None,
                    });
                }
            }
            let saved = save_policy(&path, &policy)?;
            println!(
                "Froze {} baseline waiver(s) with allowance=0 in {}",
                policy.accepted.len(),
                saved.display()
            );
        }
        PolicyAction::RetireRequirement { req_id, path } => {
            let mut spec = load_spec(&path)?;
            let before = spec.requirements.len();
            spec.requirements.retain(|r| r.id != req_id);
            if spec.requirements.len() == before {
                anyhow::bail!("requirement '{req_id}' not found in .complexity/spec.yaml");
            }
            let saved = save_spec(&path, &spec)?;
            println!(
                "Retired requirement '{req_id}' from {} (mapped artifacts now flip to extrinsic)",
                saved.display()
            );
        }
    }
    Ok(ExitCode::SUCCESS)
}

fn cmd_hooks(action: HooksAction) -> Result<ExitCode> {
    match action {
        HooksAction::Install { path, subdir } => install_pre_commit_hook(&path, subdir.as_deref()),
    }
}

fn install_pre_commit_hook(repo_root: &Path, subdir: Option<&str>) -> Result<ExitCode> {
    let hooks_dir = repo_root.join(".githooks");
    std::fs::create_dir_all(&hooks_dir)?;
    let hook_path = hooks_dir.join("pre-commit");
    let target = subdir.unwrap_or(".");
    let script = format!(
        "#!/usr/bin/env bash\nset -euo pipefail\n\n\
         if command -v cx >/dev/null 2>&1; then\n\
           cx analyze \"{target}\" --check\n\
         elif [ -f \"analyzer/Cargo.toml\" ]; then\n\
           (cd analyzer && cargo run --quiet -- analyze . --check)\n\
         else\n\
           echo \"cx binary not found on PATH; skipping complexity pre-commit check\" >&2\n\
         fi\n"
    );
    std::fs::write(&hook_path, script)?;
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        std::fs::set_permissions(&hook_path, std::fs::Permissions::from_mode(0o755))?;
    }

    let status = std::process::Command::new("git")
        .arg("-C")
        .arg(repo_root)
        .args(["config", "core.hooksPath", ".githooks"])
        .status();
    if let Ok(s) = status {
        if s.success() {
            println!(
                "Installed pre-commit hook at {} and set git core.hooksPath=.githooks",
                hook_path.display()
            );
            return Ok(ExitCode::SUCCESS);
        }
    }
    println!(
        "Wrote pre-commit hook at {} (run `git config core.hooksPath .githooks` inside a git repo to activate)",
        hook_path.display()
    );
    Ok(ExitCode::SUCCESS)
}

fn cmd_verify_lean(path: &Path, verifier_bin: Option<&Path>, json: bool) -> Result<ExitCode> {
    let spec = resolve_spec(path, &load_spec(path)?)?;
    let map = load_map(path)?;
    let ir = extract_repo(path, &spec, &map)?;
    let bin = lean_verify::find_verifier_bin(verifier_bin)?;
    let report = lean_verify::verify_ir_with_lean(&ir, &bin)?;
    if json {
        println!("{}", serde_json::to_string_pretty(&report)?);
    } else {
        println!("Verifier:        {}", report.verifier);
        println!(
            "Modules:         {} total ({} reachable)",
            report.node_count, report.reachable_count
        );
        println!(
            "Verified Costs:  code={}, arch_cost={}, dead_weight={}",
            report.total_code_weight, report.arch_cost, report.verified_dead_weight
        );
        println!(
            "Dead Nodes:      {}",
            if report.verified_dead_nodes.is_empty() {
                "none".to_string()
            } else {
                report.verified_dead_nodes.join(", ")
            }
        );
        println!("Shallow Ports:   {}", report.verified_shallow_ports.len());
        println!("Protected Ports: {}", report.verified_protected_ports.len());
    }
    Ok(ExitCode::SUCCESS)
}

fn cmd_explain_cohesion(
    target: &str,
    path: &Path,
    json: bool,
    use_cache: bool,
) -> Result<ExitCode> {
    let spec = resolve_spec(path, &load_spec(path)?)?;
    let map = load_map(path)?;
    let policy = load_policy(path)?;
    let cached = cache::run_cached_analysis(path, &spec, &map, &policy, use_cache)?;
    let Some(exp) = engine::explain_cohesion(&cached.ir, &spec, &map, target) else {
        anyhow::bail!("target not found as module, directory, or requirement: {target}");
    };
    if json {
        println!("{}", serde_json::to_string_pretty(&exp)?);
        return Ok(ExitCode::SUCCESS);
    }
    println!("Target:   {} ({:?})", exp.target, exp.scope);
    println!(
        "Verdict:  {}",
        if exp.is_mixed { "MixedResponsibility" } else { "Cohesive" }
    );
    println!("Summary:  {}", exp.summary);
    for c in &exp.clusters {
        println!(
            "\nCluster {} ({} members, cognitive={}, exposure={}):",
            c.index,
            c.members.len(),
            c.total_cognitive,
            c.total_exposure
        );
        for m in &c.members {
            println!(
                "  • {} [cog={}, demand={}, exposure={}]",
                m.id, m.cognitive, m.demand, m.exposure
            );
        }
    }
    Ok(ExitCode::SUCCESS)
}

fn cmd_skills(
    name: Option<&str>,
    all: bool,
    install: bool,
    global: bool,
    path: &Path,
) -> Result<ExitCode> {
    if install {
        let written = skills::install_skill_stub(path, global)?;
        println!("Installed evergreen ComplexityGuard skill at {}", written.display());
        return Ok(ExitCode::SUCCESS);
    }
    if all {
        println!("{}", skills::format_all_guides());
        return Ok(ExitCode::SUCCESS);
    }
    match name {
        None => {
            println!("{}", skills::format_skill_list());
            Ok(ExitCode::SUCCESS)
        }
        Some(guide_name) => {
            let Some(guide) = skills::find_guide(guide_name) else {
                eprintln!("Unknown guide '{guide_name}'.\n\n{}", skills::format_skill_list());
                return Ok(ExitCode::FAILURE);
            };
            print!("{}", guide.content);
            Ok(ExitCode::SUCCESS)
        }
    }
}
