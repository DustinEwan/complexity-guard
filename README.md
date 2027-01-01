# ComplexityGuard (`cx`)

[![CI](https://github.com/DustinEwan/complexity-guard/actions/workflows/lean_action_ci.yml/badge.svg)](https://github.com/DustinEwan/complexity-guard/actions/workflows/lean_action_ci.yml)
[![Release](https://img.shields.io/github/v/release/DustinEwan/complexity-guard)](https://github.com/DustinEwan/complexity-guard/releases)
[![License: MIT OR Apache-2.0](https://img.shields.io/badge/license-MIT%20OR%20Apache--2.0-blue.svg)](#license)
[![Lean 4](https://img.shields.io/badge/Lean%204-zero%20sorry-brightgreen.svg)](#formal-foundation-formal)
[![Languages](https://img.shields.io/badge/languages-TS%2FJS%20%C2%B7%20Rust%20%C2%B7%20Python%20%C2%B7%20Go%20%C2%B7%20C%2FC%2B%2B-informational.svg)](#what-it-catches-and-what-it-protects)

**Detect and prevent unnecessary complexity in real codebases—catching dead code, retired feature flags, hollow wrappers, dependency cycles, and mixed-responsibility "kitchen sinks" without penalizing hard problems or sound architecture.**

Every system carries **intrinsic complexity** demanded by the problem it solves (features, scale, compliance, multi-tenancy, active experiments) and **extrinsic complexity** introduced by the implementation itself. ComplexityGuard ties your codebase's call graph to an explicit spec of active requirements so teams and coding agents can ratchet avoidable weight down to zero while keeping the complexity that genuinely belongs.

Supports **TypeScript/JavaScript (JSX, ESM, CommonJS), Rust, Python, Go, and C/C++ (HIP/CUDA)** via a fast CLI (`cx`) and stdio MCP server (`cx mcp`), backed by a machine-checked specification in **Lean 4**.

---

## Install & Connect Your AI Agent

### Let your coding agent set it up

Paste this into Claude Code, Cursor, Antigravity, Codex, Windsurf, or any coding agent with shell access:

```text
Run `curl -fsSL https://raw.githubusercontent.com/DustinEwan/complexity-guard/main/docs/agent-setup.md`, read all of it, and set up ComplexityGuard for me.
```

The [agent setup runbook](docs/agent-setup.md) asks 4 quick questions up front, installs `cx` (prebuilt release binary or Cargo source build), configures your MCP client with a live probe, installs the Agent Skill, and runs an isolated smoke test in `/tmp/cx-setup-check`.

### Install or update `cx` directly

Prebuilt binaries for Linux (`x86_64`, `aarch64`), macOS (`arm64`, `x86_64`), and Windows (`x86_64`) are published on [GitHub Releases](https://github.com/DustinEwan/complexity-guard/releases) with verified `SHA256SUMS.txt` checksums:

```bash
# Linux & macOS (downloads prebuilt release binary to ~/.local/bin/cx)
curl -fsSL https://raw.githubusercontent.com/DustinEwan/complexity-guard/main/install.sh | sh

# Install a specific tag or prerelease (e.g. v1.0.0-rc.1):
# curl -fsSL https://raw.githubusercontent.com/DustinEwan/complexity-guard/main/install.sh | CX_VERSION=v1.0.0-rc.1 sh
```

```powershell
# Windows (PowerShell — downloads prebuilt release binary to %LOCALAPPDATA%\cx\bin\cx.exe)
irm https://raw.githubusercontent.com/DustinEwan/complexity-guard/main/install.ps1 | iex
```

Once installed, keep your binary and bundled agent skills up to date with `cx update`:

```bash
cx update --check
cx update
```

<details>
<summary>Alternative: build from source with Cargo</summary>

```bash
cargo install --git https://github.com/DustinEwan/complexity-guard code-complexity-analyzer --bin cx
```

</details>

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

- **Agent Skill:** [skills/cx/SKILL.md](skills/cx/SKILL.md) (or run `cx skills` / `cx skills --install --global`) — teaches coding agents how to maintain `.complexity/` specs, query the codebase graph, fix findings, and avoid gaming checks.
- **Repo Agent Guide:** [AGENTS.md](AGENTS.md) — quick reference for MCP tools, CLI commands, and repo conventions.

---

## What It Catches (and What It Protects)

- **Catches:**
  - Dead or unattributed modules and symbols (code that serves no active requirement)
  - Retired feature flags left behind after an experiment or rollout ends
  - Unnecessary pass-through wrappers and re-export barrels that add indirection without reducing coupling
  - Circular runtime dependencies between modules
  - Mixed-responsibility "kitchen sink" files, folders, and overly broad requirements (detected from dependency structure, not arbitrary line or file-count caps)
  - Over-fragmented single-caller helpers and misplaced modules whose dependencies live elsewhere
  - Unmapped requirements, orphaned mappings, and overly complex functions (`max_cognitive` / `max_cyclomatic`, with optional separate test caps)
- **Protects:**
  - Hard domain logic that actually serves an active requirement
  - Useful abstraction boundaries (interfaces/adapters that reduce fan-in, hide internals, or insulate callers from high-churn dependencies)
  - Cross-layer requirements explicitly delegated to infrastructure outside this repo
  - Stratified test suites evaluated in their own layer without falsely rescuing dead production code

## Real-World Case Study

Most codebases don't become hard to navigate all at once—they drift. A folder that started with five files quietly grows to fifty; a module absorbs a second unrelated concern because it's convenient; a test suite ends up verifying half the app in a single file. Traditional linters either ignore these structural problems or enforce arbitrary caps ("no file over 300 lines") that punish legitimately hard code.

ComplexityGuard works as a **tradeoff optimizer** instead. It weighs the distraction of keeping unrelated concerns together against the wiring overhead of splitting them apart, showing *when* a change actually pays for itself—whether that means splitting a tangled file, organizing a flat folder by feature, or merging an over-split helper back into its only caller.

Historically, tying a codebase's structure to an explicit requirements spec and symbol map would have been too tedious for a development team to keep up to date by hand. **Coding agents change that equation:** keeping `.complexity/{spec,map,policy}.yaml` current is trivial for an agent, and in return both the team and the agent get an objective map of what every module exists for and when structure is drifting—as the results below demonstrate.

We ran ComplexityGuard (`allowance: 0`, zero waivers, zero `.complexityignore` exclusions) on an existing **~18k LOC production TypeScript web application** using a Hexagonal architecture (`core/`, `ports/`, `adapters/`, `entrypoints/`, plus 364 automated tests):

| Metric | Before | After | Change |
|---|---:|---:|---:|
| **Total Structural Cost** | `80,401` | **`44,000`** | **`-45.3%`** (`-36,401`) |
| **Intra-Module Co-Location** | `61,119` | **`25,075`** | **`-59.0%`** (`-36,044`) |
| **Inter-Module Arch Cost** | `19,282` | **`18,925`** | **`-1.9%`** (`-357`) |
| **Findings Resolved** | `49` | **`0`** | **`100%`** (`0` waivers) |

- **Flat kitchen sinks → domain-sliced architecture:** Reorganized flat `adapters/` (53 files), `core/`, `ports/`, and `tests/` (80 files) into 68 cohesive feature subdirectories while **lowering** inter-module Arch Cost below baseline.
- **Two-sided optimization:** Split 8 mixed-responsibility production modules (including wide port "God-Contracts") and 7 monolithic test suites, while **merging 3 over-fragmented private modules** back into their sole callers and decomposing 25 high-cognitive functions (`cog > 20`).
- **Zero regressions & Lean-verified:** All **364 unit tests** and `tsc --noEmit` passed cleanly, and the native Lean 4 verifier (`cx verify-lean`) independently confirmed all `116` production modules, `94` live test suites, and `28` directory `PartitionGraph`s (`dead_weight=0`, `shallow_ports=0`).

For example, `cx` flagged the flat `adapters/` folder from its dependency clusters alone—no arbitrary file-count cap—and guided it into a domain-sliced layout while actually *reducing* cross-file coupling:

```text
BEFORE (master): 53 flat files                 AFTER: 11 cohesive feature subdirectories
──────────────────────────────────────────     ──────────────────────────────────────────
adapters/                                      adapters/
├── auth.ts                                    ├── automation/      (execution/, persistence/)
├── automation-api.ts                          ├── billing/         (gateway/, persistence/)
├── automation-run-executor.ts                 ├── checks/          (5 files)
├── automation-webhook-api.ts                  ├── decisions/       (1 file)
├── billing-api.ts                             ├── http/            (6 files)
├── billing-write-lease.ts                     ├── identity/        (4 files)
├── check-history-api.ts                       ├── infrastructure/
├── ... (46 more flat files)                   ├── rules/           (2 files)
                                               ├── trackers/        (credentials/, sources/, persistence/)
                                               ├── web/             (2 files)
                                               └── workflows/       (evaluation/, stores/)
```

Read the full anonymized breakdown in [docs/case-study-brownfield-typescript.md](docs/case-study-brownfield-typescript.md) for the complete before/after exhibits—including splitting a 1,212-line port "God-Contract", untangling a 190-line state machine, merging an over-fragmented single-caller file, and breaking up a 1,185-line test monolith.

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

All three YAML files are strictly validated (`deny_unknown_fields` and `YYYY-MM-DD` expiry checks), so typos fail loudly on load:

- **`.complexity/spec.yaml`** — What the software must do (zero file paths). Supports composable requirement packs (`imports: [std/hipaa, std/multi-tenant]`) and dot-delimited requirement hierarchies (`auth`, `auth.totp`). Removing a requirement automatically retires it, flagging any code or feature flag that only existed for it.
- **`.complexity/map.yaml`** — Connects each requirement to either explicit code targets in `mappings` (`src/service.ts::searchBooks` or a module path—no wildcards) or another system layer in `delegated` (justifying zero local code). Also supports arbitrarily nested `projects:` scopes (e.g., an `open_world` published SDK nested inside a `closed_world` app, or vice versa) and `test_paths:` for custom test-helper packages.
- **`.complexity/policy.yaml`** — Sets the debt allowance (`0` for a strict ratchet), per-function readability caps (`max_cognitive`, `max_cyclomatic`, plus optional `max_test_cognitive` / `max_test_cyclomatic`), permanent waivers (`accepted`), and scheduled cleanup bundles (`deferred`).

## Managing Adoption & Deferment

Adopting a strict complexity gate on an existing repository can surface dozens of findings at once. ComplexityGuard provides **three distinct tools**, each with one job:

| Mechanism | When to use it | When **not** to use it |
|---|---|---|
| **`.complexityignore`** *(repo root, next to `.gitignore`)* | Non-authored files (`src/generated/**`, `migrations/**`, `vendor/**`). Always reported in output (`Ignored: N file(s)`). | Never use to hide hand-written code or legacy tech debt, and don't place it inside `.complexity/`. |
| **`accepted:`** (`cx policy waive`) | Permanent, intentional architectural tradeoffs backed by a `reason` (and optional `adr:`). Tracked honestly in `waived` debt. | Never use to park temporary cleanup you plan to pay down later. |
| **`deferred:`** (`cx policy defer`) | Breaking brownfield debt into named, prioritized (`p0`–`p3`), optionally expiring (`YYYY-MM-DD`) cleanup bundles. | Never use for permanent tradeoffs or generated code. |

**How `deferred:` bundles keep the ratchet honest:**

- **Frozen exact finding IDs (zero silent new debt):** `cx policy defer` accepts `--match` globs, `--kind`, or `--req` filters as selection shortcuts, then freezes the **exact matching finding IDs** into `.complexity/policy.yaml`. Any new complexity introduced later fails CI immediately—even inside a deferred file or folder.
- **Hard-fail on expiration:** Once `today > expires`, the bundle lapses and fails the policy gate until the findings are fixed or the expiry is explicitly extended in a reviewed PR. Use `--as-of YYYY-MM-DD` with `cx analyze` or `cx diff` for deterministic date checks.
- **Focused burn-down & ratchet tightening:** Work through one bundle at a time with `cx analyze --focus <bundle_id>` (which temporarily makes only that bundle actionable while keeping others deferred), then run `cx policy prune` to remove resolved finding IDs and drop empty bundles.

```bash
# Group legacy billing findings into a dated p1 cleanup bundle
cx policy defer legacy-billing --match "src/billing/**" --priority p1 --expires 2026-09-01 \
  --reason "Decompose billing adapters after Q3 checkout migration"

# Work through just that bundle while keeping other deferred bundles out of the way
cx analyze --focus legacy-billing --check

# Tighten the ratchet once findings are fixed
cx policy prune
```

### Planning the Burn-Down Order (`cx triage`)

Once a brownfield backlog is measured, **order matters**. If you clean up high-level entrypoints or test suites first and later split a shared utility module underneath them, every caller and test importing that module shifts its dependency profile—often forcing you to revisit files you already refactored.

`cx triage` inspects the actual import graph (regardless of architecture style) and outputs a **topological bottom-up burn-down plan**—cleaning leaf dependencies first, then their callers, and test suites last (proved spillover-minimal in [`formal/CodeComplexity/Scheduling.lean`](formal/CodeComplexity/Scheduling.lean)):

```text
Bottom-Up Burn-Down Order (clean lower layers first to avoid downstream spillover):
  1. [L0] src/shared  (in=3, total=9,  struct=6, read=3)
  2. [L1] src/auth    (in=1, total=5,  struct=2, read=3)
  3. [L1] src/billing (in=1, total=7,  struct=4, read=3)
  4. [L2] src/api     (in=0, total=6,  struct=2, read=4)
  5. [test] tests     (in=0, total=12, struct=7, read=5)  <- clear after production stabilizes
```

Each entry shows its dependency layer (`[L0]` = leaf modules with no internal dependencies, `[L1]`/`[L2]` = modules that depend on lower layers, `[test]` = test suites), how many packages depend on it (`in=`), and its breakdown of structural (`struct=`) vs. readability (`read=`) findings.

## CLI, CI & MCP Usage

```bash
# Analyze a repository (cached in .complexity/cache.cx; pass --no-cache for a cold run)
cx analyze --check

# CI-native outputs: GitHub PR annotations, SARIF 2.1.0, or Markdown PR diff summary
cx analyze --check --format github
cx analyze --format sarif > complexity.sarif
cx diff origin/main --markdown

# Triage findings into histograms, config anomalies, and bottom-up burn-down order
cx triage

# Explain whether an abstraction module is pulling its weight or is a shallow wrapper
cx explain-boundary src/bookPort.ts

# Show the full cluster breakdown for a mixed-responsibility module, directory, or requirement
cx explain-cohesion adapters/

# Query symbols (--target), requirements (--req), or their intersection
cx query --target verifyTotp
cx query --req auth.identity-and-2fa
cx query --target getFilter --req websites

# Trace which active requirement(s) and AST test callers a file, function, class, or method serves
cx trace src/lib/two-factor/totp.ts::generateTotpSecret

# Draft an initial .complexity/spec.yaml + map.yaml for an existing repo
cx extract-spec --write

# Install the pre-commit Git hook (.githooks/pre-commit) or bundled agent skills
cx hooks install
cx skills --install --global

# Start the stdio MCP server for coding agents
cx mcp
```

### GitHub Actions snippet

```yaml
- name: ComplexityGuard check
  run: |
    cx analyze --check --format github
    cx diff origin/${{ github.base_ref }} --markdown >> "$GITHUB_STEP_SUMMARY"
```

## Repository Layout

```text
complexity-guard/
├── analyzer/        # Rust CLI (`cx`) + stdio MCP server (`cx mcp`) for TS/JS, Rust, Python, Go, and C/C++
├── formal/          # Lean 4 + Mathlib formal theory (`CodeComplexity/`) & concrete exercises (`Examples/`)
├── packs/           # Reusable requirement packs (hipaa, multi-tenant, high-availability)
├── schema/          # Shared JSON schemas for ComplexityIR and .complexity/{spec,map,policy}.yaml
├── skills/cx/       # Agent Skill (`SKILL.md` + version-matched guides bundled inside `cx`)
├── docs/            # Interactive agent setup runbook (`agent-setup.md`) & brownfield case study
├── AGENTS.md        # Concise agent quick reference
├── CHANGELOG.md     # Release history
├── LICENSE-MIT      # MIT license
├── LICENSE-APACHE   # Apache 2.0 license
└── README.md
```

## Formal Foundation (`formal/`)

The analyzer's rules are derived from a machine-checked **Lean 4 + Mathlib** specification (zero `sorry`) rather than ad-hoc heuristics, and continuously cross-checked against the Rust engine via the compiled native Lean verifier (`cx-verify`) in CI:

- **`CodeComplexity/`** — general theory: `Core` (intrinsic/extrinsic definitions, requirement retirement), `Boundary` (observation boundaries, 3-way decomposition), `Refinement` (SLAs and non-determinism), `Witness` (sound zero-false-positive reductions), `Delta` (diff accounting), `Decomposition` (hierarchical `own` + child rollups, cross-layer delegation, shared reuse), `MultiAxis` (Pareto tradeoffs across code/ops/cognitive axes), `Policy` (composable reduction chains, waivers, scheduled deferment bundles, three-way debt conservation, separation of certified debt vs. readability checks), `Scheduling` (bottom-up topological burn-down optimality with zero spillover churn), and reusable models in `Models/{CallGraph,StateMachine,Architecture,Cohesion,Unified,Verification}.lean`.
- **`Examples/`** — concrete exercises validating the general theorems (`Coupling`, `BoundaryBlindness`, `LibraryCatalog`, `RedundantStates`, `HexagonalPort`, `FeatureFlagLifecycle`, `ResponsibilityCohesion`, `BottomUpOptimality`).

```bash
cd formal && lake build          # builds all proofs and the native Lean verifier cx-verify
```

## License

Dual-licensed under either of:

- [MIT License](LICENSE-MIT)
- [Apache License, Version 2.0](LICENSE-APACHE)

at your option.
