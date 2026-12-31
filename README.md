# ComplexityGuard

**Detect and prevent unnecessary complexity in real codebases—catching dead code, retired feature flags, hollow wrappers, dependency cycles, and mixed-responsibility "kitchen sinks" without penalizing hard problems or sound architecture.**

Every system carries **intrinsic complexity** demanded by the problem it solves (features, scale, compliance, multi-tenancy, active experiments) and **extrinsic complexity** introduced by the implementation itself. ComplexityGuard ties your codebase's call graph to an explicit spec of active requirements so teams and coding agents can ratchet avoidable weight down to zero while keeping the complexity that genuinely belongs.

Supports **TypeScript, Rust, Python, and Go** via a fast CLI (`cx`) and stdio MCP server (`cx mcp`), backed by a formal specification in **Lean 4**.

## Connect your AI agent

### Let your agent do the setup for you

Paste this into Claude Code, Cursor, Antigravity, Codex, Windsurf, or any coding agent with shell access:

```text
Run `curl -fsSL https://raw.githubusercontent.com/DustinEwan/complexity-guard/main/docs/agent-setup.md`, read all of it, and set up ComplexityGuard for me.
```

The [agent setup runbook](docs/agent-setup.md) asks 4 quick questions up front, installs `cx` (prebuilt release binary or Cargo source build), configures your MCP client with a live probe, installs the Agent Skill, and runs an isolated smoke test in `/tmp/cx-setup-check`.

### Manual MCP configuration

Add `cx mcp` to any MCP-compatible client:

```json
{
  "mcpServers": {
    "complexity-guard": {
      "command": "cx",
      "args": ["mcp"]
    }
  }
}
```

- **Agent Skill:** [skills/cx/SKILL.md](skills/cx/SKILL.md) — teaches coding agents how to maintain `.complexity/` specs, query the codebase graph, fix findings, and avoid gaming checks.
- **Repo Agent Guide:** [AGENTS.md](AGENTS.md) — quick reference for MCP tools, CLI commands, and repo conventions.

## What It Catches (and What It Protects)

- **Catches:**
  - Dead or unattributed modules and symbols (code that serves no active requirement)
  - Retired feature flags left behind after an experiment or rollout ends
  - Unnecessary pass-through wrappers that add indirection without reducing coupling
  - Circular runtime dependencies between modules
  - Mixed-responsibility "kitchen sink" files, folders, and overly broad requirements (detected from dependency structure, not arbitrary line or file-count caps)
  - Unmapped requirements, orphaned mappings, and overly complex functions (`max_cognitive` / `max_cyclomatic`)
- **Protects:**
  - Hard domain logic that actually serves an active requirement
  - Useful abstraction boundaries (interfaces/adapters that reduce fan-in, hide internals, or insulate callers from high-churn dependencies)
  - Cross-layer requirements explicitly delegated to infrastructure outside this repo

## Scope Boundary: Complexity vs. Correctness

**Correctness** and **unnecessary complexity** are independent questions:

| | **Low Extrinsic Complexity** (justified & minimal) | **High Extrinsic Complexity** (unjustified or bloated) |
|---|---|---|
| **Correct** | Ideal: works and carries no dead weight | Over-engineered: works, but carries bloat |
| **Buggy** | **Clean bug:** right structure for the problem, wrong detail | Buggy ball of mud: wrong *and* bloated |

A minimal Kalman filter with a sign error has a **correctness bug**, not unnecessary complexity. Conversely, a bug-free CRUD app wrapped in six layers of pass-through abstractions is **correct** yet full of unnecessary complexity.

ComplexityGuard focuses strictly on two questions and leaves correctness to tests, types, and review:

1. **Does this code serve an active requirement?**
   Code written for an active requirement is justified by intent—even if it currently has a bug. Code serving no active requirement (gold-plating, speculative generality, retired feature flags, dead capabilities) is unnecessary—even if it is 100% bug-free. `.complexity/map.yaml` declares *why* a symbol exists, not proof that it is bug-free.
2. **Can structural weight be removed without changing behavior?**
   Dead code, 1:1 pass-through wrappers, dependency cycles, and unrelated concerns lumped into one file can be removed or separated regardless of whether the surrounding logic is bug-free.

## How It Works: The 3-File `.complexity/` Contract

- **`.complexity/spec.yaml`** — What the software must do (zero file paths). Supports composable requirement packs (`imports: [std/hipaa, std/multi-tenant]`) and dot-delimited requirement hierarchies (`auth`, `auth.totp`). Removing a requirement automatically retires it, flagging any code or feature flag that only existed for it.
- **`.complexity/map.yaml`** — Connects each requirement to either explicit code targets in `mappings` (`src/service.ts::searchBooks` or a module path—no wildcards) or another system layer in `delegated` (justifying zero local code). Unmapped requirements, orphaned mappings, and code unreachable from any mapped target all fail the check.
- **`.complexity/policy.yaml`** — Sets the debt allowance (`0` for a strict ratchet), per-function readability caps (`max_cognitive`, `max_cyclomatic`), and any explicitly approved waivers (`accepted`).

## CLI & MCP Usage (`analyzer/`)

```bash
cd analyzer
cargo test

# Analyze a repository (cached in .complexity/cache.cx; pass --no-cache for a cold run)
cargo run -- analyze /path/to/repo --check

# Explain whether an abstraction module is pulling its weight or is a shallow wrapper
cargo run -- explain-boundary src/bookPort.ts /path/to/repo

# Show the full cluster breakdown for a mixed-responsibility module, directory, or requirement
cargo run -- explain-cohesion adapters/ /path/to/repo

# Read bundled agent guides (overview, specs, findings, brownfield) or install the evergreen SKILL.md
cargo run -- skills
cargo run -- skills brownfield

# Query symbols (--target), requirements (--req), or their intersection
cargo run -- query --target verifyTotp /path/to/repo
cargo run -- query --req auth.identity-and-2fa /path/to/repo
cargo run -- query --target getFilter --req websites /path/to/repo

# Trace which active requirement(s) a file, function, class, or method serves
cargo run -- trace src/lib/two-factor/totp.ts::generateTotpSecret /path/to/repo

# Draft an initial .complexity/spec.yaml + map.yaml for an existing repo
cargo run -- extract-spec /path/to/repo --write

# Install the pre-commit Git hook (.githooks/pre-commit)
cargo run -- hooks install /path/to/repo

# Start the stdio MCP server for coding agents
cargo run -- mcp
```

## Repository Layout

```text
complexity-guard/
├── analyzer/        # Rust CLI (`cx`) + stdio MCP server (`cx mcp`) for TypeScript, Rust, Python, and Go
├── formal/          # Lean 4 + Mathlib formal theory (`CodeComplexity/`) & concrete exercises (`Examples/`)
├── packs/           # Reusable requirement packs (hipaa, multi-tenant, high-availability)
├── schema/          # Shared JSON schemas for ComplexityIR and .complexity/{spec,map,policy}.yaml
├── skills/cx/       # Agent Skill (`SKILL.md`) teaching coding agents how to use `cx`
├── docs/            # Interactive agent setup runbook (`agent-setup.md`)
├── AGENTS.md        # Concise agent quick reference
└── README.md
```

## Formal Foundation (`formal/`)

The analyzer's rules are derived from a machine-checked **Lean 4 + Mathlib** specification (zero `sorry`) rather than ad-hoc heuristics:

- **`CodeComplexity/`** — general theory: `Core` (intrinsic/extrinsic definitions, requirement retirement), `Boundary` (observation boundaries, 3-way decomposition), `Refinement` (SLAs and non-determinism), `Witness` (sound zero-false-positive reductions), `Delta` (diff accounting), `Decomposition` (hierarchical `own` + child rollups, cross-layer delegation, shared reuse), `MultiAxis` (Pareto tradeoffs across code/ops/cognitive axes), `Policy` (composable reduction chains, waivers, ratchets, separation of certified debt vs. readability checks), and reusable models in `Models/{CallGraph,StateMachine,Architecture,Cohesion}.lean`.
- **`Examples/`** — concrete exercises validating the general theorems (`Coupling`, `BoundaryBlindness`, `LibraryCatalog`, `RedundantStates`, `HexagonalPort`, `FeatureFlagLifecycle`, `ResponsibilityCohesion`).

```bash
cd formal && lake build          # builds all proofs and the optional native verifier cx-verify
```
