use anyhow::Result;
use clap::{Parser, Subcommand};
use code_complexity_analyzer::cache;
use code_complexity_analyzer::cli as skills;
use code_complexity_analyzer::cli::ci_format::{
    format_diff_markdown, format_github_annotations, format_sarif_report,
};
use code_complexity_analyzer::cli::format::{
    print_analysis_report, print_query_match, print_requirement_attributions,
    print_requirement_query_match,
};
use code_complexity_analyzer::cli::triage_format::print_triage_report;
use code_complexity_analyzer::cli::update::{
    self, DEFAULT_RELEASE_REPO, UpdateOptions, UpdateOutcome,
};
use code_complexity_analyzer::config::{
    AcceptedWaiver, DeferredPriority, load_map, load_policy, load_spec, parse_iso_date,
    resolve_spec, save_policy, save_spec,
};
use code_complexity_analyzer::engine::cohesion::explain::explain_cohesion;
use code_complexity_analyzer::engine::{self, AnalyzeOptions, TriageOptions};
use code_complexity_analyzer::extract::git::resolve_diff_pair;
use code_complexity_analyzer::extract::{extract_repo, extract_repo_at_ref};
use code_complexity_analyzer::lean_verify;
use code_complexity_analyzer::mcp;
use code_complexity_analyzer::policy_ops::{self, DeferRequest};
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
        /// Output format (`text`, `json`, `github`, or `sarif`).
        #[arg(long, default_value = "text")]
        format: String,
        #[arg(long)]
        emit_ir: bool,
        #[arg(long)]
        check: bool,
        #[arg(long)]
        no_cache: bool,
        /// Temporarily treat a named deferred bundle as actionable to work through it.
        #[arg(long)]
        focus: Option<String>,
        /// Evaluate expiration dates as of ISO date `YYYY-MM-DD` (defaults to today UTC).
        #[arg(long)]
        as_of: Option<String>,
    },
    /// Group findings into histograms, config anomalies, readability severity buckets, and batching hotspots.
    Triage {
        #[arg(default_value = ".")]
        path: PathBuf,
        /// Focus triage on a specific deferred bundle.
        #[arg(long)]
        focus: Option<String>,
        /// Include both actionable and deferred findings (excludes permanent waivers).
        #[arg(long)]
        all: bool,
        /// Number of top hotspot directories and files to display.
        #[arg(long, default_value_t = 10)]
        top: usize,
        /// Evaluate expiration dates as of ISO date `YYYY-MM-DD` (defaults to today UTC).
        #[arg(long)]
        as_of: Option<String>,
        #[arg(long)]
        json: bool,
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
        /// Allow tracing more than 500 matched symbols (overrides the safety fan-out guard).
        #[arg(long)]
        force: bool,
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
        /// Evaluate policy expirations as of ISO date `YYYY-MM-DD` (defaults to today UTC).
        #[arg(long)]
        as_of: Option<String>,
        #[arg(long)]
        json: bool,
        /// Emit a GitHub Pull Request Markdown summary table.
        #[arg(long)]
        markdown: bool,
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
    /// Check for or install the latest prebuilt `cx` release from GitHub (verifies SHA-256 and refreshes installed skills).
    Update {
        /// Check whether a newer release is available without modifying the binary.
        #[arg(long)]
        check: bool,
        /// Install a specific release tag (e.g. `v0.1.8`) instead of the latest release.
        #[arg(long)]
        version: Option<String>,
        /// Reinstall even if the current version is already up to date.
        #[arg(long)]
        force: bool,
        /// Skip refreshing existing `.agents/skills/cx/SKILL.md` files after updating.
        #[arg(long)]
        no_skills: bool,
        /// Build and install from source via `cargo install --git` instead of downloading a prebuilt archive.
        #[arg(long)]
        source: bool,
        /// Override the GitHub repository (`owner/repo`) to fetch releases from.
        #[arg(long, default_value = DEFAULT_RELEASE_REPO)]
        repo: String,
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
    /// Record an explicit permanent waiver for a finding ID in .complexity/policy.yaml.
    Waive {
        finding_id: String,
        #[arg(long)]
        reason: String,
        #[arg(long)]
        adr: Option<String>,
        #[arg(default_value = ".")]
        path: PathBuf,
    },
    /// Group matching actionable findings into a named, prioritized, optionally expiring deferred bundle.
    Defer {
        /// Name of the cleanup bundle (e.g. `billing-contracts`).
        bundle_id: String,
        /// Why this bundle is deferred and what the cleanup plan is.
        #[arg(long)]
        reason: String,
        /// Priority tier (`p0`, `p1`, `p2`, or `p3`; default `p2`).
        #[arg(long, default_value = "p2")]
        priority: String,
        /// Optional hard-fail expiration date (`YYYY-MM-DD`).
        #[arg(long)]
        expires: Option<String>,
        /// Optional owner or team handle.
        #[arg(long)]
        owner: Option<String>,
        /// File/symbol/directory glob or path prefix to match (repeatable or comma-separated).
        #[arg(long = "match", value_delimiter = ',')]
        matches: Vec<String>,
        /// Finding kind or ID prefix to match (repeatable or comma-separated, e.g. `dead,dead-symbol`).
        #[arg(long = "kind", value_delimiter = ',')]
        kinds: Vec<String>,
        /// Requirement ID or prefix to match (e.g. `billing` or `billing.checkout`).
        #[arg(long)]
        req: Option<String>,
        /// Defer all currently actionable findings into this bundle (mutually exclusive with --match/--kind/--req).
        #[arg(long, conflicts_with_all = ["matches", "kinds", "req"])]
        all: bool,
        #[arg(default_value = ".")]
        path: PathBuf,
    },
    /// Remove resolved finding IDs from deferred bundles (and drop empty bundles) to tighten the ratchet.
    Prune {
        #[arg(default_value = ".")]
        path: PathBuf,
    },
    /// Freeze all current findings as baseline waivers (or into a named deferred bundle with --bundle/--expires).
    Ratchet {
        /// Optional deferred bundle name (creates a `deferred:` bundle instead of permanent `accepted:` waivers).
        #[arg(long)]
        bundle: Option<String>,
        /// Optional hard-fail expiration date (`YYYY-MM-DD`); implies a `deferred:` bundle.
        #[arg(long)]
        expires: Option<String>,
        /// Optional priority (`p0`..`p3`) when creating a deferred bundle.
        #[arg(long, default_value = "p2")]
        priority: String,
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
            format,
            emit_ir,
            check,
            no_cache,
            focus,
            as_of,
        } => {
            let eff_format = if json { "json" } else { format.as_str() };
            cmd_analyze(
                &path,
                eff_format,
                emit_ir,
                check,
                !no_cache,
                focus.as_deref(),
                as_of.as_deref(),
            )
        }
        Commands::Triage {
            path,
            focus,
            all,
            top,
            as_of,
            json,
            no_cache,
        } => cmd_triage(
            &path,
            focus.as_deref(),
            all,
            top,
            as_of.as_deref(),
            json,
            !no_cache,
        ),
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
            force,
            json,
            no_cache,
        } => cmd_query(
            target.as_deref(),
            req.as_deref(),
            &path,
            if all { usize::MAX } else { limit },
            if all { usize::MAX } else { top },
            fuzzy,
            force,
            json,
            !no_cache,
        ),
        Commands::ExtractSpec { path, write, json } => cmd_extract_spec(&path, write, json),
        Commands::Diff {
            base,
            head,
            repo,
            as_of,
            json,
            markdown,
        } => cmd_diff(&base, head.as_deref(), &repo, as_of.as_deref(), json, markdown),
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
        Commands::Update {
            check,
            version,
            force,
            no_skills,
            source,
            repo,
        } => cmd_update(check, version, force, no_skills, source, repo),
        Commands::Mcp => {
            mcp::serve_stdio()?;
            Ok(ExitCode::SUCCESS)
        }
    }
}

fn cmd_analyze(
    path: &Path,
    format: &str,
    emit_ir: bool,
    check: bool,
    use_cache: bool,
    focus: Option<&str>,
    as_of: Option<&str>,
) -> Result<ExitCode> {
    if !matches!(format, "text" | "json" | "github" | "sarif") {
        anyhow::bail!("invalid --format '{format}' (expected text, json, github, or sarif)");
    }
    if let Some(d) = as_of {
        if parse_iso_date(d).is_none() {
            anyhow::bail!("invalid --as-of date '{d}' (expected ISO YYYY-MM-DD)");
        }
    }
    if let Some(ancestor) = cache::find_ancestor_config_root(path) {
        eprintln!(
            "Note: '{}' has no .complexity/ config, but parent '{}' does. Run `cx analyze` from the repo root (use `--focus <bundle>` or `cx query --target` to scope work).",
            path.display(),
            ancestor.display()
        );
    }
    let spec = resolve_spec(path, &load_spec(path)?)?;
    let map = load_map(path)?;
    let policy = load_policy(path)?;
    let opts = AnalyzeOptions {
        as_of,
        focus_bundle: focus,
    };
    if emit_ir {
        let cached =
            cache::run_cached_analysis_with_options(path, &spec, &map, &policy, use_cache, opts)?;
        println!("{}", serde_json::to_string_pretty(&cached.ir)?);
        return Ok(ExitCode::SUCCESS);
    }
    let cached =
        cache::run_cached_report_with_options(path, &spec, &map, &policy, use_cache, opts)?;
    match format {
        "json" => println!("{}", serde_json::to_string_pretty(&cached.report)?),
        "github" => println!("{}", format_github_annotations(&cached.report)),
        "sarif" => println!(
            "{}",
            serde_json::to_string_pretty(&format_sarif_report(&cached.report))?
        ),
        _ => print_analysis_report(&cached.report),
    }
    if check && !cached.report.passes_policy {
        return Ok(ExitCode::FAILURE);
    }
    Ok(ExitCode::SUCCESS)
}

fn cmd_triage(
    path: &Path,
    focus: Option<&str>,
    include_all: bool,
    top: usize,
    as_of: Option<&str>,
    json: bool,
    use_cache: bool,
) -> Result<ExitCode> {
    if let Some(d) = as_of {
        if parse_iso_date(d).is_none() {
            anyhow::bail!("invalid --as-of date '{d}' (expected ISO YYYY-MM-DD)");
        }
    }
    if let Some(ancestor) = cache::find_ancestor_config_root(path) {
        eprintln!(
            "Note: '{}' has no .complexity/ config, but parent '{}' does. Run `cx triage` from the repo root.",
            path.display(),
            ancestor.display()
        );
    }
    let spec = resolve_spec(path, &load_spec(path)?)?;
    let map = load_map(path)?;
    let policy = load_policy(path)?;
    let opts = AnalyzeOptions {
        as_of,
        focus_bundle: focus,
    };
    let cached =
        cache::run_cached_report_with_options(path, &spec, &map, &policy, use_cache, opts)?;
    let triage = engine::build_triage_report(
        &cached.report,
        &policy,
        TriageOptions { include_all, top },
    );
    if json {
        println!("{}", serde_json::to_string_pretty(&triage)?);
    } else {
        print_triage_report(&triage, top);
    }
    Ok(ExitCode::SUCCESS)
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
    let ir = cache::load_or_extract_ir(path, &spec, &map, use_cache)?;
    let mut report = engine::trace_target(&ir, &spec, &map, target);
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
    print_requirement_attributions(
        &report.requirements,
        &report.unattributed_callers,
        &report.test_callers,
        report.reachable_from_roots,
        top_paths,
    );
    Ok(ExitCode::SUCCESS)
}

#[allow(clippy::too_many_arguments)]
fn cmd_query(
    target: Option<&str>,
    req: Option<&str>,
    path: &Path,
    limit: usize,
    top_items: usize,
    include_fuzzy: bool,
    force: bool,
    json: bool,
    use_cache: bool,
) -> Result<ExitCode> {
    let spec = resolve_spec(path, &load_spec(path)?)?;
    let map = load_map(path)?;
    let ir = cache::load_or_extract_ir(path, &spec, &map, use_cache)?;

    if let Some(target_pat) = target {
        let report = engine::query_symbols_guarded(
            &ir,
            &spec,
            &map,
            target_pat,
            req,
            limit,
            include_fuzzy,
            force,
        )?;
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
    let report = engine::query_requirements(&ir, &spec, &map, req_pat, limit, include_fuzzy);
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

fn cmd_diff(
    base: &str,
    head: Option<&str>,
    repo: &Path,
    as_of: Option<&str>,
    json: bool,
    markdown: bool,
) -> Result<ExitCode> {
    if let Some(d) = as_of {
        if parse_iso_date(d).is_none() {
            anyhow::bail!("invalid --as-of date '{d}' (expected ISO YYYY-MM-DD)");
        }
    }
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
    let diff = engine::diff_irs_with_options(
        &base_ir,
        &head_ir,
        &base_spec,
        &head_spec,
        &base_map,
        &head_map,
        &policy,
        AnalyzeOptions {
            as_of,
            focus_bundle: None,
        },
    );
    if json {
        println!("{}", serde_json::to_string_pretty(&diff)?);
    } else if markdown {
        print!("{}", format_diff_markdown(&diff));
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
        if !diff.expired_bundles.is_empty() {
            println!(
                "Note:       {} deferred bundle(s) lapsed as of {} ({}). Re-run with `--as-of YYYY-MM-DD` to evaluate as of an earlier date.",
                diff.expired_bundles.len(),
                diff.as_of,
                diff.expired_bundles.join(", ")
            );
        }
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
        PolicyAction::Defer {
            bundle_id,
            reason,
            priority,
            expires,
            owner,
            matches,
            kinds,
            req,
            all,
            path,
        } => {
            let out = policy_ops::defer_findings(
                &path,
                DeferRequest {
                    bundle_id,
                    reason,
                    priority: DeferredPriority::parse(&priority)?,
                    expires,
                    owner,
                    matches,
                    kinds,
                    req,
                    all,
                },
            )?;
            println!(
                "Deferred {} finding(s) into bundle '{}' [priority={}{}] in {}",
                out.matched_findings,
                out.bundle_id,
                out.priority,
                out.expires
                    .as_deref()
                    .map_or(String::new(), |e| format!(", expires={e}")),
                out.saved
            );
        }
        PolicyAction::Prune { path } => {
            let out = policy_ops::prune_policy(&path)?;
            println!(
                "Pruned {} resolved finding(s) and removed {} empty bundle(s) ({} bundle(s) remaining) in {}",
                out.pruned_findings, out.removed_bundles, out.remaining_bundles, out.saved
            );
        }
        PolicyAction::Ratchet {
            bundle,
            expires,
            priority,
            path,
        } => {
            if bundle.is_some() || expires.is_some() {
                let bundle_id = bundle.unwrap_or_else(|| "baseline".to_string());
                let out = policy_ops::defer_findings(
                    &path,
                    DeferRequest {
                        bundle_id,
                        reason: "Ratchet baseline deferment".to_string(),
                        priority: DeferredPriority::parse(&priority)?,
                        expires,
                        owner: None,
                        matches: Vec::new(),
                        kinds: Vec::new(),
                        req: None,
                        all: true,
                    },
                )?;
                println!(
                    "Froze {} finding(s) into deferred bundle '{}' [priority={}{}] with allowance=0 in {}",
                    out.matched_findings,
                    out.bundle_id,
                    out.priority,
                    out.expires
                        .as_deref()
                        .map_or(String::new(), |e| format!(", expires={e}")),
                    out.saved
                );
                return Ok(ExitCode::SUCCESS);
            }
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
         if ! command -v cx >/dev/null 2>&1; then\n\
           echo \"Error: cx binary not found on PATH; install ComplexityGuard or update PATH to run pre-commit check\" >&2\n\
           exit 1\n\
         fi\n\
         cx analyze \"{target}\" --check\n"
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
        if report.test_node_count > 0 {
            println!(
                "Tests:           {} total ({} live, {} orphaned, {} dead helpers)",
                report.test_node_count,
                report.live_test_count,
                report.verified_orphaned_tests.len(),
                report.verified_dead_test_modules.len()
            );
        }
        println!(
            "Verified Costs:  code={}, arch_cost={}, dead_weight={} ({} dir PartitionGraphs verified)",
            report.total_code_weight,
            report.arch_cost,
            report.verified_dead_weight,
            report.verified_directory_colocations.len()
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
    let ir = cache::load_or_extract_ir(path, &spec, &map, use_cache)?;
    let Some(exp) = explain_cohesion(&ir, &spec, &map, target) else {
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

fn cmd_update(
    check_only: bool,
    version: Option<String>,
    force: bool,
    no_skills: bool,
    from_source: bool,
    repo: String,
) -> Result<ExitCode> {
    let outcome = update::run_update(&UpdateOptions {
        check_only,
        version,
        force,
        no_skills,
        from_source,
        repo,
    })?;
    match outcome {
        UpdateOutcome::CheckOnly {
            current,
            latest,
            update_available,
        } => {
            if update_available {
                println!("Update available: {current} -> {latest} (run `cx update` to install)");
            } else {
                println!("cx {current} is up to date (latest: {latest}).");
            }
        }
        UpdateOutcome::AlreadyUpToDate { current, latest } => {
            println!("cx {current} is already up to date (latest: {latest}).");
        }
        UpdateOutcome::Updated {
            previous,
            installed,
            exe_path,
            refreshed_skills,
        } => {
            println!(
                "Updated cx: {previous} -> {installed} ({})",
                exe_path.display()
            );
            for s in refreshed_skills {
                println!("Refreshed skill: {}", s.display());
            }
        }
    }
    Ok(ExitCode::SUCCESS)
}
