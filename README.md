# CodeComplexity

A Lean 4 (Mathlib) formalization of **intrinsic vs. extrinsic software complexity**, structured with a strict separation between:

1. **`CodeComplexity`** — the pure, unified general specification and reusable certified checker frameworks (no ad-hoc edge-case clutter).
2. **`Examples`** — concrete software-engineering scenarios that exercise the general theorems end-to-end to validate correctness.

## Core Model

Given a `ComplexitySystem Impl Problem` with faithfulness relation `Satisfies : Impl → Problem → Prop` and finite non-negative complexity measure `cost : Impl → NNReal`:

- **Intrinsic complexity** of problem $P$ (including operational constraints such as scale, latency, compliance, multi-tenancy, and active A/B requirements):
  $$I(P) = \inf \{ C(i) \mid \text{Satisfies}(i, P) \} \in \mathbb{R}_{\ge 0}^\infty$$
- **Extrinsic complexity** of implementation $i$ relative to $P$:
  $$E(i, P) = C(i) - I(P)$$

### Unifying Spec-Driven and Spec-Free Analysis

Given an **observation boundary** $O : \text{Impl} \to \text{Behavior}$ (equality or behavioral refinement preorder $O(i) \le O(j)$), code $i$ induces a canonical behavioral spec. For any external specification $P$ respecting $O$ and satisfied by $i$:

$$C(i) = \underbrace{I(P)}_{\text{intrinsic}} \;+\; \underbrace{\bigl(I_O(i) - I(P)\bigr)}_{\text{spec-excess / gold-plating}} \;+\; \underbrace{\bigl(C(i) - I_O(i)\bigr)}_{\text{internal bloat}}$$

## Repository Layout

### 1. General Specification (`CodeComplexity/`)

| Module | Contents |
|---|---|
| `CodeComplexity/Core.lean` | `ComplexitySystem`, `intrinsic`, `extrinsic`, `IsOptimal`, exact additive decomposition, faithfulness lower bound, spec-strengthening monotonicity, **requirement retirement** (`optimal_becomes_extrinsic_on_retirement`), discrete optimal attainment. |
| `CodeComplexity/Boundary.lean` | Observation boundaries, canonical spec extraction, 3-way decomposition, boundary coarsening, **domain-restricted observation & specialization** (`restrictDomain`, `specialization_savings_le_internalExtrinsic`), syntactic spec trap, substrate/tooling overhead split. |
| `CodeComplexity/Refinement.lean` | Preorder observation boundaries (`O i ≤ O j`) for performance/SLA & non-determinism, `RefinementWitness`, multi-aspect boundary products (`O₁ × O₂`). |
| `CodeComplexity/Witness.lean` | `ExtrinsicWitness`, spec-free `InternalWitness`, universal lifting to unknown specs, `SoundReduction` (zero-false-positive detector rules & combinators), prevention via `LocallyMinimal` and `IsNecessary`. |
| `CodeComplexity/Delta.lean` | PR/agent edit accounting (same-spec refactoring, behavior-preserving edit guard, spec-evolution bloat criterion), problem conjunction & subadditivity. |
| `CodeComplexity/MultiAxis.lean` | Multi-axis (Pareto) complexity (`Code × Ops × Runtime × Cognitive`), universal soundness of Pareto witnesses across all positive policy weights, complexity-shifting theorem. |
| `CodeComplexity/Policy.lean` | Governance policies separating truth from enforcement: composable `ReductionChain` findings (zero double-counting), explicit waivers (`accepted`), allowance thresholds (`allowance`), debt conservation, zero-allowance CI ratchet theorem. |
| `CodeComplexity/Models/CallGraph.lean` | Weighted call/dependency graph IR, executable reachability & certified `deadCodeReduction`, export-vs-caller boundary coarsening. |
| `CodeComplexity/Models/StateMachine.lean` | Deterministic Moore machine IR with infinite trace semantics and executable proof-carrying bisimulation quotient checker (`checkQuotientCert`, `checkQuotientCert_sound`). |
| `CodeComplexity/Models/Architecture.lean` | Architectural boundary IR unifying ceremony, exposed interface surface (Parnas/Ousterhout), volatility blast radius, transitive leakiness (`propagatedVolatility`), Master Boundary Theorem, and certified `inlinePortReduction`. |

### 2. Concrete Exercises (`Examples/`)

| Module | What It Exercises |
|---|---|
| `Examples/Coupling.lean` | Strict superadditivity under cross-cutting coupling (`Delta.IsConjunction`). |
| `Examples/BoundaryBlindness.lean` | Systems SIMD / aerospace TMR protection via `Refinement.prodBoundary`. |
| `Examples/LibraryCatalog.lean` | On-Prem vs. SaaS Library Catalog (`Core.Refines`, `extrinsic_strict_anti`, `CallGraph.deadCodeReduction`). |
| `Examples/RedundantStates.lean` | Reachable redundant states verified by `StateMachine.checkQuotientCert` via `decide`. |
| `Examples/HexagonalPort.lean` | Justified deep Hexagonal port (protected) vs. cargo-cult shallow mirror (flagged) + encapsulating vs. leaky firewall (`Architecture`). |
| `Examples/FeatureFlagLifecycle.lean` | A/B feature flag flipping from intrinsic (`E = 0`) to extrinsic (`E = 5`) on spec retirement (`Core`), domain specialization unifying retired flags & speculative generics (`Boundary`), and CI ratchet vs. temporary waiver (`Policy`). |

## Build

```bash
lake build
```
