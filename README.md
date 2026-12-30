# CodeComplexity

**Detect and prevent unnecessary complexity in real codebases—eliminating dead code, orphaned flags, and hollow abstractions without penalizing hard problems or sound architecture.**

Every system carries **intrinsic complexity** demanded by the problem it solves (including scale, latency, compliance, multi-tenancy, and active experiments) and **extrinsic complexity** introduced by the implementation itself. CodeComplexity separates the two so teams and coding agents can ratchet avoidable weight down to zero while preserving complexity that genuinely belongs.

Formalized in **Lean 4 + Mathlib** and enforced by a **Rust** static analyzer (`cx` CLI + MCP server) built on **Tree-sitter** and **Git** history analysis.

## Conceptual Model & Scope Boundary

In the formal theory (`formal/`), $I(P) = \inf \{ C(i) \mid \text{Satisfies}(i, P) \}$ serves as an idealized North Star for comparing *problems*. Operationally, however, **Correctness** and **Intrinsic vs. Extrinsic Complexity** are **orthogonal axes**:

| | **Low Extrinsic Complexity** (justified & minimal) | **High Extrinsic Complexity** (unjustified or bloated) |
|---|---|---|
| **Correct** | Ideal: faithful and minimal | Over-engineered: works, but carries dead weight |
| **Buggy** | **Clean bug:** right structure for the problem, wrong detail | Buggy ball of mud: wrong *and* unnecessarily complex |

A minimal Kalman filter with a sign error has a **correctness bug**, not extrinsic complexity—its structure is still intrinsic to the problem. Conversely, a bug-free CRUD app wrapped in six layers of pass-through abstractions is **correct** yet full of extrinsic complexity.

Separating these axes defines a sharp boundary across three distinct questions—only the last two belong to this tool:

1. **Correctness — *Out of scope***
   *Does the code compute the right behavior without bugs or dropped requirements?*
   Owned by tests, type systems, code review, and dedicated verification tools. Both a logic bug in a real implementation and a trivial stub (`check_auth() -> true`) are correctness/completeness failures, not complexity classifications.
2. **Justification of Intent (Spec-relative, `E_excess`) — *In scope***
   *Does this code exist in service of an active requirement?*
   Code written to serve an active requirement is intrinsic by intent—even if it currently contains a bug. Code serving no active requirement (gold-plating, speculative generality, retired feature flags, dead capabilities) is extrinsic—even if it is 100% bug-free. `.complexity/map.yaml` declares a symbol's **reason to exist**, not a proof that it is bug-free.
3. **Economy of Structure (Behavior-relative, `E_int`) — *In scope***
   *Given what this code already does (bugs and all), is there structural weight we can remove without changing its observable behavior?*
   Dead code, shallow 1:1 pass-through wrappers, cyclic tangles, and excessive nesting are provably extrinsic (`InternalWitness`) regardless of whether the surrounding logic is bug-free.

## Repository Layout

```text
code_complexity/
├── formal/          # Lean 4 + Mathlib general specification (CodeComplexity/) & exercises (Examples/)
├── packs/           # Reusable composable requirement packs (hipaa, multi-tenant, high-availability)
├── schema/          # Shared JSON schemas: ComplexityIR, spec.yaml, map.yaml, policy.yaml
├── analyzer/        # Rust CLI (`cx`) + stdio MCP server (`cx mcp`) for TypeScript, Rust, and Python
└── README.md
```

## 1. Formal Specification (`formal/`)

- **`CodeComplexity`** — pure, unified general theory (zero ad-hoc edge cases):
  - `Core.lean`: `ComplexitySystem`, `intrinsic`, `extrinsic`, `IsOptimal`, exact additive decomposition, faithfulness lower bound, spec strengthening, requirement retirement (`optimal_becomes_extrinsic_on_retirement`), discrete attainment.
  - `Boundary.lean`: Observation boundaries, canonical spec extraction, 3-way decomposition (`I + E_excess + E_int`), boundary coarsening, domain-restricted observation & specialization (`restrictDomain`), syntactic spec trap, substrate overhead split.
  - `Refinement.lean`: Preorder boundaries (`O i ≤ O j`) for SLAs/non-determinism, `RefinementWitness`, multi-aspect boundary products (`O₁ × O₂`).
  - `Witness.lean`: `ExtrinsicWitness`, spec-free `InternalWitness`, universal lifting, zero-false-positive `SoundReduction`, `LocallyMinimal`, `IsNecessary`.
  - `Delta.lean`: Edit/diff accounting, behavior-preserving edit guard, spec-evolution bloat criterion, conjunction subadditivity.
  - `MultiAxis.lean`: Multi-axis (Pareto) complexity, universal soundness of Pareto witnesses, complexity-shifting theorem.
  - `Policy.lean`: Composable `ReductionChain` findings (zero double-counting), explicit waivers, allowance thresholds, debt conservation, zero-allowance CI ratchet.
  - `Models/{CallGraph,StateMachine,Architecture}.lean`: Reusable IRs and certified checkers (dead-code elimination, proof-carrying bisimulation quotient checker, Hexagonal port vs. shallow wrapper boundary model with transitive leakiness).
- **`Examples`** — concrete exercises validating the general spec (`Coupling`, `BoundaryBlindness`, `LibraryCatalog`, `RedundantStates`, `HexagonalPort`, `FeatureFlagLifecycle`).

```bash
cd formal && lake build          # builds CodeComplexity, Examples, and native verifier cx-verify
```

## 2. Inverted 3-File Repo Contract

- **`.complexity/spec.yaml`** — Implementation-agnostic problem $P$ (zero file paths). Composes reusable packs via `imports: [std/hipaa, std/multi-tenant]` and uniform `requirements`. Removing a requirement or pack automatically retires it, flipping bound code/flags from intrinsic to extrinsic.
- **`.complexity/map.yaml`** — Bidirectional traceability placing each requirement in either `mappings` (explicit symbols `src/service.ts::searchBooks`, modules, or infra files borne by *this* layer — no wildcards) or `delegated` (requirements borne by *another* layer of the system, justifying zero local code), plus optional `extra_entry_points` for custom framework discovery. Mapping justifies *existence* (`E_excess`), never *internal bloat* (`E_int`); unmapped requirements, orphaned/conflicting mappings, and modules/symbols unreachable from any mapped target all fail the gate.
- **`.complexity/policy.yaml`** — Governance (`allowance` threshold / `0` ratchet, dual anti-gaming caps `max_cognitive` + `max_cyclomatic`, positive `axis_weights`, and explicit `accepted` waivers).

## 3. Analyzer CLI, Native Lean Verifier & MCP Server (`analyzer/`)

Supports **TypeScript, Rust, and Python** via Tree-sitter + Git churn/co-change analysis, with function/class/method symbol extraction, cross-file reverse attribution (`cx trace`), cognitive + cyclomatic complexity, intra-file dead helpers, Hexagonal port protection, Tarjan runtime SCC cycles, compact binary incremental caching (`.complexity/cache.cx` using BLAKE3 + MessagePack + zlib), and direct verification via the compiled Lean 4 `cx-verify` binary.

```bash
cd analyzer
cargo test

# Analyze a repository (uses .complexity/cache.cx incremental cache; pass --no-cache for a cold run)
cargo run -- analyze /path/to/repo --check

# Pipe ComplexityIR directly into the native Lean 4 verifier (`formal/.lake/build/bin/cx-verify`)
cargo run -- verify-lean /path/to/repo

# Explain whether a module/port is a protected Hexagonal boundary, domain schema, or shallow wrapper
cargo run -- explain-boundary src/bookPort.ts /path/to/repo

# Query symbols (--target), requirements (--req), or their intersection (exact-first, distance-ranked fuzzy fallback)
cargo run -- query --target verifyTotp /path/to/repo
cargo run -- query --req auth.identity-and-2fa /path/to/repo
cargo run -- query --target getFilter --req websites /path/to/repo

# Query which active requirement(s) a module, function, class, or method is in service of
cargo run -- trace src/lib/two-factor/totp.ts::generateTotpSecret /path/to/repo

# Draft .complexity/spec.yaml + .complexity/map.yaml from a repo without a spec
cargo run -- extract-spec /path/to/repo --write

# Install the fast cached pre-commit Git hook (.githooks/pre-commit)
cargo run -- hooks install /path/to/repo

# Start stdio MCP server for coding agents
cargo run -- mcp
```
