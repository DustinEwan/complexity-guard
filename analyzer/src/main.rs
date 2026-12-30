use anyhow::Result;
use clap::{Parser, Subcommand};
use code_complexity_analyzer::config::{
    AcceptedWaiver, FeatureFlagSpec, FlagStatus, load_policy, load_spec, save_policy, save_spec,
};
use code_complexity_analyzer::engine;
use code_complexity_analyzer::extract::extract_repo;
use code_complexity_analyzer::mcp;
use std::path::PathBuf;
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
        /// Repository path (defaults to current directory).
        #[arg(default_value = ".")]
        path: PathBuf,
        /// Emit JSON report instead of human-readable summary.
        #[arg(long)]
        json: bool,
        /// Emit the raw ComplexityIR JSON instead of the analysis report.
        #[arg(long)]
        emit_ir: bool,
        /// Exit with non-zero code if policy gate fails (for CI).
        #[arg(long)]
        check: bool,
    },
    /// Explain whether a module/port is a justified Hexagonal boundary or shallow wrapper.
    ExplainBoundary {
        /// Relative module path (node ID in ComplexityIR).
        node_id: String,
        /// Repository path (defaults to current directory).
        #[arg(default_value = ".")]
        path: PathBuf,
        /// Emit JSON output.
        #[arg(long)]
        json: bool,
    },
    /// Extract spec context and draft .complexity/spec.yaml from a repo without a spec.
    ExtractSpec {
        /// Repository path (defaults to current directory).
        #[arg(default_value = ".")]
        path: PathBuf,
        /// Write the draft to .complexity/spec.yaml.
        #[arg(long)]
        write: bool,
        /// Emit JSON context.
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
    /// Manage .complexity/policy.yaml waivers, ratchets, and spec flag retirements.
    Policy {
        #[command(subcommand)]
        action: PolicyAction,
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
    /// Mark a feature flag as retired in .complexity/spec.yaml (flips it from intrinsic to extrinsic).
    RetireFlag {
        flag_name: String,
        #[arg(long)]
        value: bool,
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
        } => {
            let spec = load_spec(&path)?;
            let policy = load_policy(&path)?;
            let ir = extract_repo(&path, &spec)?;
            if emit_ir {
                println!("{}", serde_json::to_string_pretty(&ir)?);
                return Ok(ExitCode::SUCCESS);
            }
            let report = engine::analyze(&ir, &spec, &policy);
            if json {
                println!("{}", serde_json::to_string_pretty(&report)?);
            } else {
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
            if check && !report.passes_policy {
                return Ok(ExitCode::FAILURE);
            }
        }
        Commands::ExplainBoundary {
            node_id,
            path,
            json,
        } => {
            let spec = load_spec(&path)?;
            let ir = extract_repo(&path, &spec)?;
            let Some(exp) = engine::explain_boundary(&ir, &node_id) else {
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
        }
        Commands::ExtractSpec { path, write, json } => {
            let spec = load_spec(&path)?;
            let ir = extract_repo(&path, &spec)?;
            let ctx = engine::extract_spec_context(&ir);
            if write {
                let target = path.join(".complexity").join("spec.yaml");
                if let Some(p) = target.parent() {
                    std::fs::create_dir_all(p)?;
                }
                std::fs::write(&target, &ctx.draft_spec_yaml)?;
                eprintln!("Wrote draft spec to {}", target.display());
            }
            if json {
                println!("{}", serde_json::to_string_pretty(&ctx)?);
            } else {
                print!("{}", ctx.draft_spec_yaml);
            }
        }
        Commands::Diff {
            base_path,
            head_path,
            json,
        } => {
            let base_spec = load_spec(&base_path)?;
            let head_spec = load_spec(&head_path)?;
            let policy = load_policy(&head_path)?;
            let base_ir = extract_repo(&base_path, &base_spec)?;
            let head_ir = extract_repo(&head_path, &head_spec)?;
            let diff = engine::diff_irs(&base_ir, &head_ir, &base_spec, &head_spec, &policy);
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
        }
        Commands::Policy { action } => match action {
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
                let spec = load_spec(&path)?;
                let mut policy = load_policy(&path)?;
                let ir = extract_repo(&path, &spec)?;
                let report = engine::analyze(&ir, &spec, &policy);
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
            PolicyAction::RetireFlag {
                flag_name,
                value,
                path,
            } => {
                let mut spec = load_spec(&path)?;
                spec.feature_flags.insert(
                    flag_name.clone(),
                    FeatureFlagSpec {
                        status: FlagStatus::Retired,
                        active_value: Some(value),
                        owner: None,
                        expires: None,
                    },
                );
                let saved = save_spec(&path, &spec)?;
                println!(
                    "Marked feature flag '{flag_name}' as retired (value={value}) in {}",
                    saved.display()
                );
            }
        },
        Commands::Mcp => {
            mcp::serve_stdio()?;
        }
    }

    Ok(ExitCode::SUCCESS)
}
