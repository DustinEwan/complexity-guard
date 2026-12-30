use anyhow::Result;
use clap::{Parser, Subcommand};
use code_complexity_analyzer::cache;
use code_complexity_analyzer::config::{
    AcceptedWaiver, load_map, load_policy, load_spec, resolve_spec, save_policy, save_spec,
};
use code_complexity_analyzer::engine;
use code_complexity_analyzer::extract::extract_repo;
use code_complexity_analyzer::ir::AnalysisReport;
use code_complexity_analyzer::lean_verify;
use code_complexity_analyzer::mcp;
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
    /// Trace which active requirement(s) in spec.yaml a module or symbol is in service of.
    Trace {
        target: String,
        #[arg(default_value = ".")]
        path: PathBuf,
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
    /// Compare complexity and Pareto deltas between two repository snapshots.
    Diff {
        base_path: PathBuf,
        head_path: PathBuf,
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
    /// Start the stdio JSON-RPC 2.0 MCP server for coding agents.
    Mcp,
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
        Commands::Trace {
            target,
            path,
            json,
            no_cache,
        } => cmd_trace(&target, &path, json, !no_cache),
        Commands::ExtractSpec { path, write, json } => cmd_extract_spec(&path, write, json),
        Commands::Diff {
            base_path,
            head_path,
            json,
        } => cmd_diff(&base_path, &head_path, json),
        Commands::Policy { action } => cmd_policy(action),
        Commands::VerifyLean {
            path,
            verifier_bin,
            json,
        } => cmd_verify_lean(&path, verifier_bin.as_deref(), json),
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
        "Arch Cost:   {} (axes: code={}, ops={}, cognitive={}, scalar={})",
        report.total_arch_cost,
        report.axes.code,
        report.axes.ops,
        report.axes.cognitive,
        report.scalar_cost
    );
    println!(
        "Debt:        certified={} (accepted={}, actionable={}, allowance={})",
        report.total_certified_savings,
        report.accepted_savings,
        report.actionable_savings,
        report.allowance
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
    if !report.findings.is_empty() {
        println!("\nCertified Findings (ReductionChain):");
        for f in &report.findings {
            let tag = if f.accepted { "[WAIVED]" } else { "[ACTIONABLE]" };
            println!("  {tag} {} (savings={}) — {}", f.id, f.savings, f.reason);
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

fn cmd_trace(target: &str, path: &Path, json: bool, use_cache: bool) -> Result<ExitCode> {
    let spec = resolve_spec(path, &load_spec(path)?)?;
    let map = load_map(path)?;
    let policy = load_policy(path)?;
    let cached = cache::run_cached_analysis(path, &spec, &map, &policy, use_cache)?;
    let report = engine::trace_target(&cached.ir, &spec, &map, target);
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
    if report.requirements.is_empty() {
        println!("In service of 0 requirement(s) — NOT attributed to any active requirement.");
    } else {
        println!("In service of {} requirement(s):", report.requirements.len());
        for attr in &report.requirements {
            println!("  • {} — {}", attr.requirement_id, attr.summary);
            println!("      via: {}", attr.via_chain.join(" <- "));
        }
    }
    Ok(ExitCode::SUCCESS)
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

fn cmd_diff(base_path: &Path, head_path: &Path, json: bool) -> Result<ExitCode> {
    let base_spec = resolve_spec(base_path, &load_spec(base_path)?)?;
    let head_spec = resolve_spec(head_path, &load_spec(head_path)?)?;
    let base_map = load_map(base_path)?;
    let head_map = load_map(head_path)?;
    let policy = load_policy(head_path)?;
    let base_ir = extract_repo(base_path, &base_spec, &base_map)?;
    let head_ir = extract_repo(head_path, &head_spec, &head_map)?;
    let diff = engine::diff_irs(
        &base_ir, &head_ir, &base_spec, &head_spec, &base_map, &head_map, &policy,
    );
    if json {
        println!("{}", serde_json::to_string_pretty(&diff)?);
    } else {
        println!(
            "Arch Cost: {} -> {} (delta {:+})",
            diff.base_arch_cost, diff.head_arch_cost, diff.arch_cost_delta
        );
        println!("Pareto:    {:?}", diff.pareto_verdict);
        println!(
            "Scalar:    {} -> {} (delta {:+})",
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
