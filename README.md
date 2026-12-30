# CodeComplexity

A Lean 4 + Mathlib formalization of **intrinsic vs. extrinsic software complexity**, paired with a Tree-sitter + Git Rust analyzer (`cx` CLI + MCP server) built directly against the formal specification.

## Repository Layout

```text
code_complexity/
├── formal/          # Lean 4 + Mathlib general specification (CodeComplexity/) & exercises (Examples/)
├── schema/          # Shared JSON schemas: ComplexityIR, .complexity/spec.yaml, .complexity/policy.yaml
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
cd formal && lake build
```

## 2. Analyzer CLI & MCP Server (`analyzer/`)

Implements the formal IR and certified detectors across **TypeScript, Rust, and Python** via Tree-sitter + Git churn/co-change analysis, with optional repo-local `.complexity/spec.yaml` and `.complexity/policy.yaml`.

```bash
cd analyzer
cargo test

# Analyze a repository (zero-config spec-free mode, or with .complexity/{spec,policy}.yaml)
cargo run -- analyze /path/to/repo

# Explain whether a port/interface is a protected Hexagonal boundary or shallow wrapper
cargo run -- explain-boundary src/bookPort.ts /path/to/repo

# Draft .complexity/spec.yaml from a repo without a spec
cargo run -- extract-spec /path/to/repo --write

# Start stdio MCP server for coding agents
cargo run -- mcp
```
