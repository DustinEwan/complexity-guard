use crate::cache;
use crate::config::{
    AcceptedWaiver, DeferredPriority, load_map, load_policy, load_spec, parse_iso_date,
    resolve_spec, save_policy,
};
use crate::engine::cohesion::explain::explain_cohesion;
use crate::engine::{self, AnalyzeOptions, TriageOptions};
use crate::extract::git::resolve_diff_pair;
use crate::extract::{extract_repo, extract_repo_at_ref};
use crate::lean_verify;
use crate::policy_ops::{self, DeferRequest};
use anyhow::Result;
use serde::{Deserialize, Serialize};
use serde_json::{Value, json};
use std::io::{self, BufRead, Write};
use std::path::Path;

#[derive(Debug, Deserialize)]
struct JsonRpcRequest {
    #[allow(dead_code)]
    jsonrpc: Option<String>,
    id: Option<Value>,
    method: String,
    #[serde(default)]
    params: Value,
}

#[derive(Debug, Serialize)]
pub struct JsonRpcResponse {
    pub jsonrpc: &'static str,
    pub id: Value,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub result: Option<Value>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub error: Option<JsonRpcError>,
}

#[derive(Debug, Serialize)]
pub struct JsonRpcError {
    pub code: i64,
    pub message: String,
}

/// Run the stdio JSON-RPC 2.0 MCP server (`cx mcp`).
pub fn serve_stdio() -> Result<()> {
    let stdin = io::stdin();
    let stdout = io::stdout();
    let mut out = stdout.lock();

    for line in stdin.lock().lines() {
        let line = line?;
        let trimmed = line.trim();
        if trimmed.is_empty() {
            continue;
        }
        let req: JsonRpcRequest = match serde_json::from_str(trimmed) {
            Ok(r) => r,
            Err(e) => {
                let err = JsonRpcResponse {
                    jsonrpc: "2.0",
                    id: Value::Null,
                    result: None,
                    error: Some(JsonRpcError {
                        code: -32700,
                        message: format!("Parse error: {e}"),
                    }),
                };
                writeln!(out, "{}", serde_json::to_string(&err)?)?;
                out.flush()?;
                continue;
            }
        };

        // Notifications have no `id` and expect no response.
        let Some(id) = req.id.clone() else {
            continue;
        };

        let resp = handle_request(id, &req.method, &req.params);
        writeln!(out, "{}", serde_json::to_string(&resp)?)?;
        out.flush()?;
    }

    Ok(())
}

pub fn handle_request(id: Value, method: &str, params: &Value) -> JsonRpcResponse {
    match method {
        "initialize" => ok(
            id,
            json!({
                "protocolVersion": "2024-11-05",
                "capabilities": { "tools": {} },
                "serverInfo": {
                    "name": "complexity-guard",
                    "version": env!("CARGO_PKG_VERSION")
                }
            }),
        ),
        "tools/list" => ok(id, json!({ "tools": tool_definitions() })),
        "tools/call" => {
            let name = params
                .get("name")
                .and_then(Value::as_str)
                .unwrap_or_default();
            let args = params.get("arguments").cloned().unwrap_or_else(|| json!({}));
            match call_tool(name, &args) {
                Ok(payload) => ok(
                    id,
                    json!({
                        "content": [{
                            "type": "text",
                            "text": serde_json::to_string_pretty(&payload).unwrap_or_default()
                        }]
                    }),
                ),
                Err(e) => ok(
                    id,
                    json!({
                        "isError": true,
                        "content": [{ "type": "text", "text": e.to_string() }]
                    }),
                ),
            }
        }
        other => JsonRpcResponse {
            jsonrpc: "2.0",
            id,
            result: None,
            error: Some(JsonRpcError {
                code: -32601,
                message: format!("Method not found: {other}"),
            }),
        },
    }
}

fn ok(id: Value, result: Value) -> JsonRpcResponse {
    JsonRpcResponse {
        jsonrpc: "2.0",
        id,
        result: Some(result),
        error: None,
    }
}

fn tool_definitions() -> Value {
    json!([
        {
            "name": "analyze_repo",
            "description": "Analyze a repository against .complexity/{spec,map,policy}.yaml. Finds unused code, retired feature flags, pass-through wrappers, dependency cycles, mixed-responsibility files/folders/requirements, and readability cap violations, and reports whether the policy gate passes.",
            "inputSchema": {
                "type": "object",
                "properties": {
                    "path": { "type": "string", "description": "Repository path (defaults to '.')" },
                    "no_cache": { "type": "boolean", "description": "Bypass .complexity/cache.cx incremental cache" },
                    "focus": { "type": "string", "description": "Optional deferred bundle ID to temporarily surface as actionable" },
                    "as_of": { "type": "string", "description": "Optional ISO date (YYYY-MM-DD) for evaluating expirations" }
                }
            }
        },
        {
            "name": "triage_findings",
            "description": "Aggregate analysis findings into high-signal histograms by kind (prod vs. test), suspected config/boundary anomalies (clustered dead subtrees, orphaned test clusters, outlier files), readability severity buckets, top batching hotspot directories/files, and recommended domino burn-down order.",
            "inputSchema": {
                "type": "object",
                "properties": {
                    "path": { "type": "string", "description": "Repository path (defaults to '.')" },
                    "focus": { "type": "string", "description": "Optional deferred bundle ID to triage" },
                    "all": { "type": "boolean", "description": "Include both actionable and deferred findings (excludes permanent waivers)" },
                    "top": { "type": "integer", "description": "Max hotspot directories and files to return (defaults to 10)" },
                    "as_of": { "type": "string", "description": "Optional ISO date (YYYY-MM-DD) for evaluating expirations" },
                    "no_cache": { "type": "boolean", "description": "Bypass .complexity/cache.cx incremental cache" }
                }
            }
        },
        {
            "name": "explain_boundary",
            "description": "Inspect an abstraction/boundary module and explain whether it pays for itself (reducing coupling, hiding internals, or isolating high-churn dependencies) or is an unnecessary pass-through wrapper.",
            "inputSchema": {
                "type": "object",
                "required": ["node_id"],
                "properties": {
                    "path": { "type": "string", "description": "Repository path (defaults to '.')" },
                    "node_id": { "type": "string", "description": "Relative module path (node ID)" }
                }
            }
        },
        {
            "name": "explain_cohesion",
            "description": "Inspect the full responsibility-cohesion cluster breakdown for a module, directory, or requirement, listing every symbol or file in each cluster with its cognitive complexity and coupling demand.",
            "inputSchema": {
                "type": "object",
                "required": ["target"],
                "properties": {
                    "path": { "type": "string", "description": "Repository path (defaults to '.')" },
                    "target": { "type": "string", "description": "Relative module path, directory path, or requirement ID" },
                    "no_cache": { "type": "boolean", "description": "Bypass .complexity/cache.cx" }
                }
            }
        },
        {
            "name": "extract_spec_context",
            "description": "Scan a repository without a spec to discover entry points, feature flags, abstraction boundaries, and high-churn dependencies, and draft an initial .complexity/spec.yaml.",
            "inputSchema": {
                "type": "object",
                "properties": {
                    "path": { "type": "string", "description": "Repository path (defaults to '.')" }
                }
            }
        },
        {
            "name": "diff_paths",
            "description": "Compare two repository snapshots or Git refs (e.g., base_path='master' vs. working tree or 'master..HEAD') and report Structural Cost, Arch Cost, Co-Location delta, Pareto verdict, and new/resolved findings.",
            "inputSchema": {
                "type": "object",
                "required": ["base_path"],
                "properties": {
                    "base_path": { "type": "string", "description": "Base directory path, Git ref (e.g. 'master', 'HEAD~1'), or Git range ('master..HEAD')" },
                    "head_path": { "type": "string", "description": "Optional head directory path or Git ref (defaults to working tree at 'path')" },
                    "path": { "type": "string", "description": "Repository root used to resolve Git refs (defaults to '.')" },
                    "as_of": { "type": "string", "description": "Optional ISO date (YYYY-MM-DD) for evaluating policy expirations" }
                }
            }
        },
        {
            "name": "policy_waive",
            "description": "Record an explicit permanent waiver in .complexity/policy.yaml for an acknowledged architectural tradeoff with a reason and optional ADR link.",
            "inputSchema": {
                "type": "object",
                "required": ["finding_id", "reason"],
                "properties": {
                    "path": { "type": "string" },
                    "finding_id": { "type": "string" },
                    "reason": { "type": "string" },
                    "adr": { "type": "string" }
                }
            }
        },
        {
            "name": "policy_defer",
            "description": "Freeze matching actionable findings into a named, prioritized, optionally expiring deferred cleanup bundle in .complexity/policy.yaml.",
            "inputSchema": {
                "type": "object",
                "required": ["bundle_id", "reason"],
                "properties": {
                    "path": { "type": "string" },
                    "bundle_id": { "type": "string" },
                    "reason": { "type": "string" },
                    "priority": { "type": "string", "description": "p0, p1, p2 (default), or p3" },
                    "expires": { "type": "string", "description": "Optional hard-fail expiration date (YYYY-MM-DD)" },
                    "owner": { "type": "string" },
                    "matches": { "type": "array", "items": { "type": "string" }, "description": "File/directory/symbol globs or prefixes" },
                    "kinds": { "type": "array", "items": { "type": "string" }, "description": "Finding kinds or ID prefixes" },
                    "req": { "type": "string", "description": "Requirement ID or prefix" },
                    "all": { "type": "boolean", "description": "Defer all currently actionable findings" }
                }
            }
        },
        {
            "name": "policy_prune",
            "description": "Remove already-resolved finding IDs from deferred bundles (and drop empty bundles) in .complexity/policy.yaml so fixed complexity stays fixed.",
            "inputSchema": {
                "type": "object",
                "properties": {
                    "path": { "type": "string" }
                }
            }
        },
        {
            "name": "policy_ratchet",
            "description": "Freeze all current findings as baseline waivers with allowance = 0 in .complexity/policy.yaml so no new unwaived complexity can be introduced.",
            "inputSchema": {
                "type": "object",
                "properties": {
                    "path": { "type": "string" }
                }
            }
        },
        {
            "name": "verify_with_lean",
            "description": "Run the compiled Lean 4 verifier binary (cx-verify) against the repository's extracted dependency graph for formally checked dead-code and boundary results.",
            "inputSchema": {
                "type": "object",
                "properties": {
                    "path": { "type": "string", "description": "Repository path (defaults to '.')" },
                    "verifier_bin": { "type": "string", "description": "Optional path to cx-verify binary" }
                }
            }
        },
        {
            "name": "query_graph",
            "description": "Query the cached symbol/requirement graph. Provide 'target' (code -> requirements), 'req' (requirement -> code footprint), or both (intersection). Exact-first with Levenshtein distance-ranked fuzzy fallback.",
            "inputSchema": {
                "type": "object",
                "properties": {
                    "path": { "type": "string", "description": "Repository path (defaults to '.')" },
                    "target": { "type": "string", "description": "Symbol pattern (function, class, method, or file::symbol)" },
                    "req": { "type": "string", "description": "Requirement ID or pattern to query or intersect with" },
                    "limit": { "type": "integer", "description": "Max top-level matches to return (default 20)" },
                    "top": { "type": "integer", "description": "Max caller paths / targets / symbols per match (default 5)" },
                    "all": { "type": "boolean", "description": "Disable truncation and return all matches and paths" },
                    "fuzzy": { "type": "boolean", "description": "Include fuzzy matches even when exact matches exist" },
                    "force": { "type": "boolean", "description": "Allow tracing more than 500 matched symbols (overrides the safety fan-out guard)" },
                    "no_cache": { "type": "boolean", "description": "Bypass .complexity/cache.cx" }
                }
            }
        },
        {
            "name": "trace_target",
            "description": "Trace a specific module ('src/util.ts') or symbol ('src/totp.ts::verifyTotp') upward through callers to all active requirements in spec.yaml plus any unattributed callers.",
            "inputSchema": {
                "type": "object",
                "required": ["target"],
                "properties": {
                    "path": { "type": "string", "description": "Repository path (defaults to '.')" },
                    "target": { "type": "string", "description": "Relative module path or file::symbol" },
                    "req": { "type": "string", "description": "Optional requirement ID substring filter" },
                    "top": { "type": "integer", "description": "Max caller paths per requirement (default 5)" },
                    "all": { "type": "boolean", "description": "Return all caller paths without truncation" },
                    "no_cache": { "type": "boolean", "description": "Bypass .complexity/cache.cx" }
                }
            }
        }
    ])
}

fn call_tool(name: &str, args: &Value) -> Result<Value> {
    let path_str = args.get("path").and_then(Value::as_str).unwrap_or(".");
    let repo_root = Path::new(path_str);

    match name {
        "analyze_repo" => {
            let raw_spec = load_spec(repo_root)?;
            let spec = resolve_spec(repo_root, &raw_spec)?;
            let map = load_map(repo_root)?;
            let policy = load_policy(repo_root)?;
            let use_cache = !args.get("no_cache").and_then(Value::as_bool).unwrap_or(false);
            let focus = args.get("focus").and_then(Value::as_str);
            let as_of = args.get("as_of").and_then(Value::as_str);
            if let Some(d) = as_of {
                if parse_iso_date(d).is_none() {
                    anyhow::bail!("invalid as_of date '{d}' (expected ISO YYYY-MM-DD)");
                }
            }
            let cached = cache::run_cached_report_with_options(
                repo_root,
                &spec,
                &map,
                &policy,
                use_cache,
                AnalyzeOptions {
                    as_of,
                    focus_bundle: focus,
                },
            )?;
            Ok(serde_json::to_value(cached.report)?)
        }
        "triage_findings" => call_triage_findings(repo_root, args),
        "explain_boundary" => {
            let node_id = args
                .get("node_id")
                .and_then(Value::as_str)
                .ok_or_else(|| anyhow::anyhow!("missing required argument: node_id"))?;
            let raw_spec = load_spec(repo_root)?;
            let spec = resolve_spec(repo_root, &raw_spec)?;
            let map = load_map(repo_root)?;
            let ir = extract_repo(repo_root, &spec, &map)?;
            let exp = engine::explain_boundary(&ir, node_id)
                .ok_or_else(|| anyhow::anyhow!("node not found in IR: {node_id}"))?;
            Ok(serde_json::to_value(exp)?)
        }
        "explain_cohesion" => {
            let target = args
                .get("target")
                .and_then(Value::as_str)
                .ok_or_else(|| anyhow::anyhow!("missing required argument: target"))?;
            let spec = resolve_spec(repo_root, &load_spec(repo_root)?)?;
            let map = load_map(repo_root)?;
            let use_cache = !args.get("no_cache").and_then(Value::as_bool).unwrap_or(false);
            let ir = cache::load_or_extract_ir(repo_root, &spec, &map, use_cache)?;
            let exp = explain_cohesion(&ir, &spec, &map, target)
                .ok_or_else(|| anyhow::anyhow!("target not found as module, directory, or requirement: {target}"))?;
            Ok(serde_json::to_value(exp)?)
        }
        "extract_spec_context" => {
            let raw_spec = load_spec(repo_root)?;
            let spec = resolve_spec(repo_root, &raw_spec)?;
            let map = load_map(repo_root)?;
            let ir = extract_repo(repo_root, &spec, &map)?;
            let ctx = engine::extract_spec_context(&ir);
            Ok(serde_json::to_value(ctx)?)
        }
        "diff_paths" => {
            let base = args
                .get("base_path")
                .and_then(Value::as_str)
                .ok_or_else(|| anyhow::anyhow!("missing base_path"))?;
            let head = args.get("head_path").and_then(Value::as_str);
            let as_of = args.get("as_of").and_then(Value::as_str);
            if let Some(d) = as_of {
                if parse_iso_date(d).is_none() {
                    anyhow::bail!("invalid as_of date '{d}' (expected ISO YYYY-MM-DD)");
                }
            }
            let (base_snap, head_snap) = resolve_diff_pair(base, head, repo_root)?;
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
            Ok(serde_json::to_value(diff)?)
        }
        "policy_defer" => mcp_policy_defer(repo_root, args),
        "policy_prune" => Ok(serde_json::to_value(policy_ops::prune_policy(repo_root)?)?),
        "policy_waive" => {
            let finding_id = args
                .get("finding_id")
                .and_then(Value::as_str)
                .ok_or_else(|| anyhow::anyhow!("missing finding_id"))?;
            let reason = args
                .get("reason")
                .and_then(Value::as_str)
                .ok_or_else(|| anyhow::anyhow!("missing reason"))?;
            let adr = args.get("adr").and_then(Value::as_str).map(String::from);
            let mut policy = load_policy(repo_root)?;
            policy.upsert_waiver(AcceptedWaiver {
                id: finding_id.to_string(),
                reason: reason.to_string(),
                adr,
                owner: None,
                expires: None,
            });
            let saved = save_policy(repo_root, &policy)?;
            Ok(json!({ "saved": saved.display().to_string(), "waived": finding_id }))
        }
        "policy_ratchet" => {
            let spec = resolve_spec(repo_root, &load_spec(repo_root)?)?;
            let map = load_map(repo_root)?;
            let mut policy = load_policy(repo_root)?;
            let ir = extract_repo(repo_root, &spec, &map)?;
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
            let saved = save_policy(repo_root, &policy)?;
            Ok(json!({
                "saved": saved.display().to_string(),
                "allowance": 0,
                "frozen_waivers": policy.accepted.len()
            }))
        }
        "verify_with_lean" => {
            let spec = resolve_spec(repo_root, &load_spec(repo_root)?)?;
            let map = load_map(repo_root)?;
            let ir = extract_repo(repo_root, &spec, &map)?;
            let explicit = args.get("verifier_bin").and_then(Value::as_str).map(Path::new);
            let bin = lean_verify::find_verifier_bin(explicit)?;
            let report = lean_verify::verify_ir_with_lean(&ir, &bin)?;
            Ok(serde_json::to_value(report)?)
        }
        "query_graph" => mcp_query_graph(repo_root, args),
        "trace_target" => mcp_trace_target(repo_root, args),
        other => anyhow::bail!("unknown tool: {other}"),
    }
}

fn mcp_query_graph(repo_root: &Path, args: &Value) -> Result<Value> {
    let target = args.get("target").and_then(Value::as_str);
    let req = args.get("req").and_then(Value::as_str);
    if target.is_none() && req.is_none() {
        anyhow::bail!("query_graph requires at least one of 'target' or 'req'");
    }
    let all = args.get("all").and_then(Value::as_bool).unwrap_or(false);
    let limit = if all {
        usize::MAX
    } else {
        args.get("limit").and_then(Value::as_u64).unwrap_or(20) as usize
    };
    let top = if all {
        usize::MAX
    } else {
        args.get("top").and_then(Value::as_u64).unwrap_or(5) as usize
    };
    let fuzzy = args.get("fuzzy").and_then(Value::as_bool).unwrap_or(false);
    let force = args.get("force").and_then(Value::as_bool).unwrap_or(false);
    let use_cache = !args.get("no_cache").and_then(Value::as_bool).unwrap_or(false);

    let spec = resolve_spec(repo_root, &load_spec(repo_root)?)?;
    let map = load_map(repo_root)?;
    let ir = cache::load_or_extract_ir(repo_root, &spec, &map, use_cache)?;

    if let Some(target_pat) = target {
        let mut report = engine::query_symbols_guarded(
            &ir, &spec, &map, target_pat, req, limit, fuzzy, force,
        )?;
        for m in &mut report.matches {
            m.callees.truncate(top);
            m.unattributed_callers.truncate(top);
            m.test_callers.truncate(top);
            for r in &mut m.requirements {
                r.via_paths.truncate(top);
            }
        }
        return Ok(serde_json::to_value(report)?);
    }

    let mut report =
        engine::query_requirements(&ir, &spec, &map, req.unwrap_or(""), limit, fuzzy);
    for m in &mut report.matches {
        m.direct_targets.truncate(top);
        m.transitive_modules.truncate(top);
        m.symbols.truncate(top);
    }
    Ok(serde_json::to_value(report)?)
}

fn mcp_trace_target(repo_root: &Path, args: &Value) -> Result<Value> {
    let target = args
        .get("target")
        .and_then(Value::as_str)
        .ok_or_else(|| anyhow::anyhow!("missing required argument: target"))?;
    let req_filter = args.get("req").and_then(Value::as_str);
    let all = args.get("all").and_then(Value::as_bool).unwrap_or(false);
    let top = if all {
        usize::MAX
    } else {
        args.get("top").and_then(Value::as_u64).unwrap_or(5) as usize
    };
    let use_cache = !args.get("no_cache").and_then(Value::as_bool).unwrap_or(false);

    let spec = resolve_spec(repo_root, &load_spec(repo_root)?)?;
    let map = load_map(repo_root)?;
    let ir = cache::load_or_extract_ir(repo_root, &spec, &map, use_cache)?;

    let mut report = engine::trace_target(&ir, &spec, &map, target);
    if let Some(rf) = req_filter {
        let rf_lower = rf.to_ascii_lowercase();
        report
            .requirements
            .retain(|r| r.requirement_id.to_ascii_lowercase().contains(&rf_lower));
    }
    report.unattributed_callers.truncate(top);
    report.test_callers.truncate(top);
    for r in &mut report.requirements {
        r.via_paths.truncate(top);
    }
    Ok(serde_json::to_value(report)?)
}

fn mcp_policy_defer(repo_root: &Path, args: &Value) -> Result<Value> {
    let bundle_id = args
        .get("bundle_id")
        .and_then(Value::as_str)
        .ok_or_else(|| anyhow::anyhow!("missing bundle_id"))?
        .to_string();
    let reason = args
        .get("reason")
        .and_then(Value::as_str)
        .ok_or_else(|| anyhow::anyhow!("missing reason"))?
        .to_string();
    let priority_str = args
        .get("priority")
        .and_then(Value::as_str)
        .unwrap_or("p2");
    let expires = args.get("expires").and_then(Value::as_str).map(String::from);
    let owner = args.get("owner").and_then(Value::as_str).map(String::from);
    let matches = json_string_array(args, "matches");
    let kinds = json_string_array(args, "kinds");
    let req = args.get("req").and_then(Value::as_str).map(String::from);
    let all = args.get("all").and_then(Value::as_bool).unwrap_or(false);
    let out = policy_ops::defer_findings(
        repo_root,
        DeferRequest {
            bundle_id,
            reason,
            priority: DeferredPriority::parse(priority_str)?,
            expires,
            owner,
            matches,
            kinds,
            req,
            all,
        },
    )?;
    Ok(serde_json::to_value(out)?)
}

fn json_string_array(args: &Value, key: &str) -> Vec<String> {
    args.get(key)
        .and_then(Value::as_array)
        .map(|arr| {
            arr.iter()
                .filter_map(Value::as_str)
                .map(String::from)
                .collect()
        })
        .unwrap_or_default()
}

fn call_triage_findings(repo_root: &Path, args: &Value) -> Result<Value> {
    let spec = resolve_spec(repo_root, &load_spec(repo_root)?)?;
    let map = load_map(repo_root)?;
    let policy = load_policy(repo_root)?;
    let use_cache = !args.get("no_cache").and_then(Value::as_bool).unwrap_or(false);
    let focus = args.get("focus").and_then(Value::as_str);
    let as_of = args.get("as_of").and_then(Value::as_str);
    let include_all = args.get("all").and_then(Value::as_bool).unwrap_or(false);
    let top = args.get("top").and_then(Value::as_u64).unwrap_or(10) as usize;
    if let Some(d) = as_of {
        if parse_iso_date(d).is_none() {
            anyhow::bail!("invalid as_of date '{d}' (expected ISO YYYY-MM-DD)");
        }
    }
    let cached = cache::run_cached_report_with_options(
        repo_root,
        &spec,
        &map,
        &policy,
        use_cache,
        AnalyzeOptions {
            as_of,
            focus_bundle: focus,
        },
    )?;
    let triage = engine::build_triage_report(
        &cached.report,
        &policy,
        TriageOptions { include_all, top },
    );
    Ok(serde_json::to_value(triage)?)
}
