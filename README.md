# CodeComplexity

A Lean 4 + Mathlib formalization of **intrinsic vs. extrinsic software complexity**, paired with a Tree-sitter + Git Rust analyzer (`cx` CLI + MCP server) built directly against the formal specification.

## Repository Layout

```text
code_complexity/
├── formal/          # Lean 4 + Mathlib general specification (CodeComplexity/) & exercises (Examples/)
├── packs/           # Reusable composable requirement packs (soc2, multi-tenant, high-availability)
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

- **`.complexity/spec.yaml`** — Implementation-agnostic problem $P$ (zero file paths). Composes reusable packs via `imports: [std/soc2, std/multi-tenant]` and uniform `requirements`. Removing a requirement or pack automatically retires it, flipping bound code/flags from intrinsic to extrinsic.
- **`.complexity/map.yaml`** — Traceability mapping symbols (`src/service.ts::searchBooks`), modules, or infra files upward to requirement IDs in `spec.yaml`. Mapping justifies *existence* (`E_excess`), never *internal bloat* (`E_int`).
- **`.complexity/policy.yaml`** — Governance (`allowance` threshold / `0` ratchet, dual anti-gaming caps `max_cognitive` + `max_cyclomatic`, positive `axis_weights`, and explicit `accepted` waivers).

## 3. Analyzer CLI, Native Lean Verifier & MCP Server (`analyzer/`)

Supports **TypeScript, Rust, and Python** via Tree-sitter + Git churn/co-change analysis, with symbol-level cognitive + cyclomatic complexity, intra-file dead helpers, Hexagonal port protection, Tarjan co-changing SCC cycles, orphaned requirement detection, and direct verification via the compiled Lean 4 `cx-verify` binary.

```bash
cd analyzer
cargo test

# Analyze a repository (zero-config spec-free mode, or with .complexity/{spec,map,policy}.yaml)
cargo run -- analyze /path/to/repo --check

# Pipe ComplexityIR directly into the native Lean 4 verifier (`formal/.lake/build/bin/cx-verify`)
cargo run -- verify-lean /path/to/repo

# Explain whether a module/port is a protected Hexagonal boundary, domain schema, or shallow wrapper
cargo run -- explain-boundary src/bookPort.ts /path/to/repo

# Draft .complexity/spec.yaml + .complexity/map.yaml from a repo without a spec
cargo run -- extract-spec /path/to/repo --write

# Start stdio MCP server for coding agents
cargo run -- mcp
```
