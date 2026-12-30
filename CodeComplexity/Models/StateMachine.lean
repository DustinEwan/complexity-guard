module

public import CodeComplexity.Witness
public import Mathlib.Data.Fintype.Basic

/-!
# Model 2: Stateful Services (Moore Machines) & Proof-Carrying Bisimulation Quotienting

While `CallGraph` detects *structural/reachability* bloat (dead modules, unused exports),
real-world code also suffers from *semantic/behavioral* extrinsic complexity: reachable
states, flags, or code paths that are observationally indistinguishable from the outside.

This module formalizes deterministic finite state machines (`Moore In Out`), where:
* `cost M` is the number of states (`M.states + 1 : NNReal`),
* the observation boundary `Moore.behavior` maps each machine to its full infinite
  input-output trace semantics `List In → Out`.

## Proof-Carrying / Certificate-Checking Architecture

An untrusted external analyzer or LLM agent can inspect a stateful component, extract a
machine `M`, propose a smaller machine `M'` with a state-merging map
`proj : Fin (M.states + 1) → Fin (M'.states + 1)`, and submit `(M', proj)` to the
**executable Lean checker** `checkQuotientCert`.

* `checkQuotientCert_sound`: Whenever `checkQuotientCert M M' proj = true`, the checker
  constructs a verified `InternalWitness` proving exact behavioral equivalence across
  **all** finite input traces `List In` and certifying that
  `M.states - M'.states ≤ internalExtrinsic behavior M ≤ extrinsic M P`
  for every I/O-respecting specification `P` (zero false positives).
-/

@[expose] public section

open scoped ENNReal

namespace CodeComplexity.Models

/-- A deterministic Moore machine with `states + 1` states (guaranteeing a non-empty
state space and an executable `Fin` representation). -/
structure Moore (In Out : Type*) where
  /-- Number of states minus one (so state count is `states + 1`). -/
  states : ℕ
  /-- Initial state. -/
  init : Fin (states + 1)
  /-- State transition function. -/
  step : Fin (states + 1) → In → Fin (states + 1)
  /-- Observable output at each state. -/
  out : Fin (states + 1) → Out

namespace Moore

variable {In Out : Type*}

/-- Number of states of `M`. -/
def stateCount (M : Moore In Out) : ℕ := M.states + 1

/-- Execute a finite input trace starting from state `q`. -/
def run (M : Moore In Out) (q : Fin (M.states + 1)) : List In → Fin (M.states + 1)
  | [] => q
  | x :: xs => M.run (M.step q x) xs

/-- Full infinite I/O trace semantics of `M` (our observation boundary). -/
def behavior (M : Moore In Out) : List In → Out :=
  fun xs => M.out (M.run M.init xs)

/-- A Moore homomorphism `proj` from `M` to `M'` certifies that `M'` is a behaviorally
equivalent quotient (bisimulation collapse) of `M`. -/
structure QuotientHom (M M' : Moore In Out) where
  proj : Fin (M.states + 1) → Fin (M'.states + 1)
  map_init : proj M.init = M'.init
  map_out : ∀ q, M'.out (proj q) = M.out q
  map_step : ∀ q x, M'.step (proj q) x = proj (M.step q x)

theorem QuotientHom.map_run {M M' : Moore In Out} (h : QuotientHom M M') :
    ∀ (q : Fin (M.states + 1)) (xs : List In),
      M'.run (h.proj q) xs = h.proj (M.run q xs)
  | _, [] => rfl
  | q, x :: xs => by
    simp only [run, h.map_step q x]
    exact h.map_run (M.step q x) xs

/-- **Behavioral Preservation Across All Input Traces:**
Any Moore quotient homomorphism preserves the full infinite trace semantics `List In → Out`. -/
theorem QuotientHom.behavior_eq {M M' : Moore In Out} (h : QuotientHom M M') :
    M'.behavior = M.behavior := by
  funext xs
  simp only [behavior, ← h.map_init, h.map_run, h.map_out]

end Moore

/-! ### Instantiating `ComplexitySystem` and Executable Certificate Checker -/

/-- A specification over Moore machines is an extensional predicate on trace behavior. -/
abbrev MooreSpec (In Out : Type*) := (List In → Out) → Prop

/-- State-complexity system for Moore machines: `cost M = M.stateCount`. -/
def mooreSystem (In Out : Type*) : ComplexitySystem (Moore In Out) (MooreSpec In Out) where
  Satisfies M P := P M.behavior
  cost M := (M.stateCount : NNReal)

theorem mooreSystem_respects_behavior (In Out : Type*) (P : MooreSpec In Out) :
    (mooreSystem In Out).RespectsBoundary Moore.behavior P := by
  intro M₁ M₂ hbeh hsat
  change P M₂.behavior
  rw [← hbeh]
  exact hsat

/-- Every strict quotient homomorphism yields a constructive `InternalWitness` with
certified savings `M.states - M'.states`. -/
def quotientToWitness {In Out : Type*} {M M' : Moore In Out}
    (h : Moore.QuotientHom M M') (hlt : M'.states < M.states) :
    (mooreSystem In Out).InternalWitness Moore.behavior M where
  simpler := M'
  sameBehavior := h.behavior_eq
  cost_lt := by
    change (M'.stateCount : NNReal) < (M.stateCount : NNReal)
    unfold Moore.stateCount
    exact_mod_cast Nat.add_lt_add_right hlt 1

/-- **Executable Proof-Carrying Quotient Checker:**
Given an original machine `M`, a proposed smaller machine `M'`, and a proposed state
projection `proj` (e.g., emitted by an LLM agent or external analyzer), decides in
finite time whether `(M', proj)` is a valid strict bisimulation reduction. -/
def checkQuotientCert {In Out : Type*} [Fintype In] [DecidableEq Out]
    (M M' : Moore In Out) (proj : Fin (M.states + 1) → Fin (M'.states + 1)) : Bool :=
  decide (M'.states < M.states) &&
  decide (proj M.init = M'.init) &&
  decide (∀ q : Fin (M.states + 1), M'.out (proj q) = M.out q) &&
  decide (∀ (q : Fin (M.states + 1)) (x : In), M'.step (proj q) x = proj (M.step q x))

/-- **Soundness of the Executable Certificate Checker:**
Whenever `checkQuotientCert M M' proj = true`, we obtain a formal `InternalWitness`
certifying that `M.states - M'.states` states are provably extrinsic—and hence a
guaranteed lower bound on `extrinsic M P` for *every* trace-respecting spec `P`. -/
theorem checkQuotientCert_sound {In Out : Type*} [Fintype In] [DecidableEq Out]
    {M M' : Moore In Out} {proj : Fin (M.states + 1) → Fin (M'.states + 1)}
    (hcheck : checkQuotientCert M M' proj = true) :
    Nonempty ((mooreSystem In Out).InternalWitness Moore.behavior M) ∧
    (((M.states - M'.states : ℕ) : NNReal) : ℝ≥0∞) ≤
      (mooreSystem In Out).internalExtrinsic Moore.behavior M := by
  simp only [checkQuotientCert, Bool.and_eq_true, decide_eq_true_eq] at hcheck
  rcases hcheck with ⟨⟨⟨hlt, hinit⟩, hout⟩, hstep⟩
  let hom : Moore.QuotientHom M M' := ⟨proj, hinit, hout, hstep⟩
  let w := quotientToWitness hom hlt
  refine ⟨⟨w⟩, ?_⟩
  have hsav : w.savings = ((M.states - M'.states : ℕ) : NNReal) := by
    change (M.stateCount : NNReal) - (M'.stateCount : NNReal) =
      ((M.states - M'.states : ℕ) : NNReal)
    have hle : (M'.stateCount : NNReal) ≤ (M.stateCount : NNReal) := by
      unfold Moore.stateCount
      exact_mod_cast (show M'.states + 1 ≤ M.states + 1 by omega)
    apply add_left_cancel (a := (M'.stateCount : NNReal))
    rw [add_tsub_cancel_of_le hle]
    have hnat : M.stateCount = M'.stateCount + (M.states - M'.states) := by
      unfold Moore.stateCount
      omega
    exact_mod_cast hnat
  rw [← hsav]
  exact w.savings_le_internalExtrinsic

/-- Corollary: a passing certificate guarantees the exact state savings against *any*
external specification `P` that `M` satisfies. -/
theorem checkQuotientCert_extrinsic_bound {In Out : Type*} [Fintype In] [DecidableEq Out]
    {M M' : Moore In Out} {proj : Fin (M.states + 1) → Fin (M'.states + 1)}
    (hcheck : checkQuotientCert M M' proj = true)
    {P : MooreSpec In Out} (hsat : (mooreSystem In Out).Satisfies M P) :
    (((M.states - M'.states : ℕ) : NNReal) : ℝ≥0∞) ≤ (mooreSystem In Out).extrinsic M P := by
  have h1 := (checkQuotientCert_sound hcheck).2
  have h2 := (mooreSystem In Out).internalExtrinsic_le_extrinsic
    (mooreSystem_respects_behavior In Out P) hsat
  exact le_trans h1 h2

end CodeComplexity.Models
