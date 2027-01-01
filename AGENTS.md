# ComplexityGuard (`cx`) — Agent Guide

ComplexityGuard maps a codebase's symbol and dependency graph to an explicit spec of active requirements, catching unnecessary complexity (dead code, retired feature flags, pass-through wrappers, dependency cycles, and mixed-responsibility files/folders/requirements) while protecting hard domain logic and useful abstraction boundaries.

For the full workflow, `.complexity/` schema details, and finding fix recipes, read [skills/cx/SKILL.md](skills/cx/SKILL.md).

## Repository Layout

```text
complexity-guard/
├── analyzer/        # Rust CLI (`cx`) + stdio MCP server (`cx mcp`) for TypeScript/JavaScript, Rust, Python, Go, and C/C++
├── formal/          # Lean 4 + Mathlib formal theory (`CodeComplexity/`) & exercises (`Examples/`)
├── packs/           # Built-in requirement packs (hipaa, multi-tenant, high-availability)
├── schema/          # Shared JSON schemas for ComplexityIR and .complexity/{spec,map,policy}.yaml
├── skills/cx/       # Agent Skill (`SKILL.md`) teaching coding agents how to use `cx`
├── docs/            # Interactive agent setup runbook (`agent-setup.md`)
└── AGENTS.md
```

## MCP Server (`cx mcp`)

Newline-delimited JSON-RPC 2.0 over stdio (`serverInfo.name = "complexity-guard"`):

| Tool | Purpose | Key Parameters |
|---|---|---|
| `analyze_repo` | Full analysis, certified debt, readability checks, and gate verdict | `path`, `no_cache`, `focus`, `as_of` |
| `triage_findings` | Group findings into histograms, config anomalies, readability severity buckets, and batching hotspots | `path`, `focus`, `all`, `top`, `as_of`, `no_cache` |
| `query_graph` | Query code symbols, requirements (`own`/`subtree`/`total` rollups), or intersection | `path`, `target`, `req`, `limit`, `top`, `all`, `fuzzy`, `no_cache` |
| `trace_target` | Trace a module or `file::symbol` upward to active requirements | `path`, `target`, `req`, `top`, `all`, `no_cache` |
| `explain_boundary` | Explain whether an abstraction module pulls its weight or is a pass-through wrapper | `path`, `node_id` |
| `explain_cohesion` | Show full responsibility-cohesion cluster breakdown for a module, directory, or requirement | `path`, `target`, `no_cache` |
| `extract_spec_context` | Scan a repo without a spec and draft an initial `.complexity/spec.yaml` | `path` |
| `diff_paths` | Compare base vs. head snapshots or Git refs for complexity improvements, regressions, or tradeoffs | `base_path`, `head_path`, `path`, `as_of` |
| `policy_waive` | Record an explicitly approved permanent waiver in `.complexity/policy.yaml` | `path`, `finding_id`, `reason`, `adr` |
| `policy_defer` | Freeze matching findings into a named, prioritized, expiring `deferred:` cleanup bundle | `path`, `bundle_id`, `reason`, `priority`, `expires`, `matches`, `kinds`, `req`, `all` |
| `policy_prune` | Remove resolved finding IDs from `deferred:` bundles (and drop empty bundles) | `path` |
| `policy_ratchet` | Freeze current baseline waivers with `allowance: 0` | `path` |
| `verify_with_lean` | Run the optional native Lean 4 verifier (`cx-verify`) on the extracted graph | `path`, `verifier_bin` |

## CLI Quick Reference

```bash
cx analyze [path] --check [--focus <bundle>] [--as-of YYYY-MM-DD] [--format text|json|github|sarif] [--json] [--no-cache]
cx triage [path] [--focus <bundle>] [--all] [--top N] [--as-of YYYY-MM-DD] [--json] [--no-cache]
cx query --req <pattern> [path] [--all] [--json]
cx query --target <pattern> [path] [--req <pattern>] [--fuzzy] [--json]
cx trace <file[::symbol]> [path] [--req <pattern>] [--all]
cx explain-boundary <node_id> [path]
cx explain-cohesion <target> [path] [--json]
cx extract-spec [path] [--write]
cx diff <base_ref|path> [head] [--repo <dir>] [--as-of YYYY-MM-DD] [--markdown] [--json]
cx policy waive <finding_id> --reason "..." [--adr "..."] [path]
cx policy defer <bundle_id> --match <glob> [--priority p1] [--expires YYYY-MM-DD] --reason "..." [path]
cx policy prune [path]
cx policy ratchet [--bundle <id>] [--expires YYYY-MM-DD] [path]
cx policy retire-requirement <req_id> [path]
cx verify-lean [path] [--verifier-bin <path>]
cx hooks install [path] [--subdir <dir>]
cx skills [name | --all | --install [--global]]
cx update [--check] [--version <vX.Y.Z>] [--force] [--no-skills]
cx mcp
```

## Contributing to This Repository

### Verification Commands

```bash
# 1. Formal Lean 4 proofs & native verifier (must compile with zero `sorry` and zero warnings)
cd formal && lake build

# 2. Rust analyzer test suite
cd analyzer && cargo test

# 3. Self-check dogfooding gate (also enforced by .githooks/pre-commit)
cd analyzer && cargo run -- analyze . --check --no-cache
```

### Non-Negotiable Invariants

- **Principles in Lean, not magic knobs in Rust:** General definitions and theorems live in `formal/CodeComplexity/`; concrete scenarios live in `formal/Examples/`. Avoid ad-hoc heuristic thresholds in `analyzer/` when a principled formal model should drive the detector.
- **Executable Lean conformance oracle (`cx-verify`):** Every cost functional or liveness model added to `formal/CodeComplexity/Models/` must be wired into `formal/Verifier.lean` (`cx-verify`) and differentially tested against Rust in `analyzer/tests/lean_conformance.rs` (asserting exact numeric equality) so Rust cannot silently drift from the Lean specification.
- **Single canonical cost primitives in Rust:** Share canonical formulas (such as `engine::graph::module_exposure`) across all detectors instead of re-deriving inline expressions per module.
- **Keep dogfooding strictly green:** `analyzer/.complexity/policy.yaml` runs at `allowance: 0` with `accepted: []`. Keep `Debt: certified=0 | policy_checks=0` and update `analyzer/.complexity/{spec,map}.yaml` whenever adding or restructuring modules.
- **Keep certified debt and readability checks separate:** `HighCognitive` / `HighCyclomatic` are `policy_checks` — never add them to `total_certified_savings`.
- **Never push to git remotes** unless explicitly requested by the user.
