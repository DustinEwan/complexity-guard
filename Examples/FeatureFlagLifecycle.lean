module

public import CodeComplexity.Core
public import CodeComplexity.Boundary
public import CodeComplexity.Policy

/-!
# Example: Feature-Flag Lifecycle (Intrinsic → Extrinsic) & Speculative Generics

Exercises four general theorems from the core specification without adding any
feature-flag-specific machinery to the spec itself:

1. **Requirement Retirement (`Core.optimal_becomes_extrinsic_on_retirement`):**
   During an active A/B test (`specAB`), the feature-flagged program `abFlagProg` (cost `10`)
   is globally optimal (`I = 10, E = 0`, 100% intrinsic). The instant the experiment retires
   to `specPost` (`Refines specAB specPost`, `I = 5`), the *unchanged* code automatically
   flips to `E = 5` extrinsic complexity.
2. **Domain-Restricted Specialization (`Boundary.specialization_savings_le_internalExtrinsic`):**
   Narrowing the active environment from `{false, true}` to `{true}` automatically certifies
   the exact savings `5 ≤ internalExtrinsic` by specializing `flag := true`.
3. **Speculative Generic Monomorphization:**
   Demonstrates that a generic implementation parameterized over a type/strategy that is
   only ever instantiated with a single concrete choice is handled by the *exact same*
   `Boundary.specialization_savings_le_internalExtrinsic` theorem.
4. **Policy Governance (`Policy.ratchet_zero_allowance_iff`):**
   Once the flag retires, a zero-allowance CI ratchet blocks the unwaived finding until
   the team either cleans up the dead branch or records an explicit temporary waiver.
-/

@[expose] public section

open scoped ENNReal
open CodeComplexity.ComplexitySystem

namespace CodeComplexity.Examples

/-- Minimal parameterized program universe: either a single concrete implementation
returning a constant behavior `out` at cost `c`, or a runtime-dispatched switch over
a boolean parameter (feature flag or single-bit strategy/generic parameter). -/
inductive ParamProg
  | constant (out : ℕ) (c : ℕ)
  | switch (onTrue : ℕ) (costTrue : ℕ) (onFalse : ℕ) (costFalse : ℕ) (dispatchCost : ℕ)
  deriving DecidableEq

namespace ParamProg

def progCost : ParamProg → ℕ
  | .constant _ c => c
  | .switch _ ct _ cf cd => ct + cf + cd

def eval : ParamProg → Bool → ℕ
  | .constant out _, _ => out
  | .switch onT _ onF _ _, b => if b then onT else onF

/-- Specialize a switched program to a fixed boolean value `b`. -/
def specialize (b : Bool) : ParamProg → ParamProg
  | .constant out c => .constant out c
  | .switch onT ct onF cf _ => if b then .constant onT ct else .constant onF cf

end ParamProg

/-- Concrete behavior IDs for the A/B experiment (or concrete generic strategies). -/
def behaviorOld : ℕ := 1
def behaviorNew : ℕ := 2

/-- Specs over `ParamProg` specify required behavior on an active parameter domain and
minimum domain implementation cost for each required behavior. -/
abbrev ParamSpec := ParamProg → Prop

/-- Active A/B experiment spec: must serve `behaviorNew` when `flag = true` (cost ≥ 5),
`behaviorOld` when `flag = false` (cost ≥ 4), with dispatch overhead ≥ 1. -/
def specAB : ParamSpec := fun p =>
  p.eval true = behaviorNew ∧
  p.eval false = behaviorOld ∧
  p.progCost ≥ 10

/-- Post-experiment retired spec: the A/B test is complete (`flag` is permanently `true`),
so only `behaviorNew` (cost ≥ 5) is required. -/
def specPost : ParamSpec := fun p =>
  p.eval true = behaviorNew ∧
  p.progCost ≥ 5

def paramSystem : ComplexitySystem ParamProg ParamSpec where
  Satisfies p P := P p
  cost p := (p.progCost : NNReal)

/-- Retiring the A/B experiment relaxes the spec: `Refines specAB specPost`. -/
theorem ab_refines_post : paramSystem.Refines specAB specPost := by
  intro p ⟨hT, _, hc⟩
  exact ⟨hT, by omega⟩

/-- The feature-flagged implementation built for the A/B test (total cost `5 + 4 + 1 = 10`). -/
def abFlagProg : ParamProg := .switch behaviorNew 5 behaviorOld 4 1

/-- The cleaned-up specialized implementation after retiring the flag (cost `5`). -/
def cleanNewProg : ParamProg := abFlagProg.specialize true

theorem intrinsic_specAB : paramSystem.intrinsic specAB = 10 := by
  apply le_antisymm
  · have hsat : paramSystem.Satisfies abFlagProg specAB := ⟨rfl, rfl, by decide⟩
    have h : paramSystem.intrinsic specAB ≤ ((abFlagProg.progCost : NNReal) : ℝ≥0∞) :=
      paramSystem.intrinsic_le_cost hsat
    exact h
  · rw [paramSystem.le_intrinsic_iff]
    intro p hp
    change (10 : ℝ≥0∞) ≤ ((p.progCost : NNReal) : ℝ≥0∞)
    exact_mod_cast hp.2.2

theorem intrinsic_specPost : paramSystem.intrinsic specPost = 5 := by
  apply le_antisymm
  · have hsat : paramSystem.Satisfies cleanNewProg specPost := ⟨rfl, by decide⟩
    have h : paramSystem.intrinsic specPost ≤ ((cleanNewProg.progCost : NNReal) : ℝ≥0∞) :=
      paramSystem.intrinsic_le_cost hsat
    exact h
  · rw [paramSystem.le_intrinsic_iff]
    intro p hp
    change (5 : ℝ≥0∞) ≤ ((p.progCost : NNReal) : ℝ≥0∞)
    exact_mod_cast hp.2

/-- **Phase 1 (Active A/B Test):** `abFlagProg` is globally optimal (`E = 0`, 100% intrinsic). -/
theorem abFlagProg_isOptimal_during_AB :
    paramSystem.IsOptimal abFlagProg specAB := by
  have hsat : paramSystem.Satisfies abFlagProg specAB := ⟨rfl, rfl, by decide⟩
  refine ⟨hsat, ?_⟩
  rw [paramSystem.extrinsic_eq_zero_iff hsat, intrinsic_specAB]
  rfl

/-- **Phase 2 (Experiment Retired — Intrinsic → Extrinsic Flip):**
Applying the general `optimal_becomes_extrinsic_on_retirement` theorem from `Core.lean`:
without editing a single line of `abFlagProg`, retiring `specAB` to `specPost` causes
its extrinsic complexity to jump from `0` to `5`! -/
theorem abFlagProg_flips_to_extrinsic_on_retirement :
    paramSystem.Satisfies abFlagProg specPost ∧
    paramSystem.extrinsic abFlagProg specPost = 5 := by
  have hflip := paramSystem.optimal_becomes_extrinsic_on_retirement
    ab_refines_post abFlagProg_isOptimal_during_AB
  rw [intrinsic_specAB, intrinsic_specPost] at hflip
  refine ⟨hflip.1, ?_⟩
  rw [hflip.2]
  exact ENNReal.sub_eq_of_eq_add (by norm_num) (by norm_num)

/-- **Domain Specialization (Applies Identically to Retired Flags AND Speculative Generics):**
When the active domain shrinks to the singleton `{true}` (either a retired feature flag
or a generic parameter instantiated with only one concrete type), the general
`Boundary.specialization_savings_le_internalExtrinsic` theorem certifies `5` units of
internal extrinsic complexity directly from `abFlagProg.specialize true`. -/
def activeDomainPost : Set Bool := { b | b = true }

theorem specialization_certifies_retired_flag_or_generic :
    (5 : ℝ≥0∞) ≤
      paramSystem.internalExtrinsic (restrictDomain activeDomainPost ParamProg.eval) abFlagProg := by
  have h := paramSystem.specialization_savings_le_internalExtrinsic
    activeDomainPost ParamProg.eval (i := abFlagProg) (j := cleanNewProg)
    (by
      intro b hb
      rw [show b = true from hb]
      rfl)
  have hsub : paramSystem.costInf abFlagProg - paramSystem.costInf cleanNewProg = 5 := by
    change ((10 : NNReal) : ℝ≥0∞) - ((5 : NNReal) : ℝ≥0∞) = 5
    exact ENNReal.sub_eq_of_eq_add (by norm_num) (by norm_num)
  rwa [hsub] at h

/-- **Governance Policy Contrast (CI Ratchet vs. Explicit Temporary Waiver):**
Once the flag is retired (`activeDomainPost`), the certified specialization forms a
`ReductionChain` tagged with finding ID `"flag-ab-checkout"`:
* Under a zero-allowance CI ratchet with no waivers, the gate **fails** (blocking silent debt).
* Adding an explicit temporary waiver for `"flag-ab-checkout"` makes the gate **pass**,
  while `acceptedSavings_add_actionableSavings` preserves the exact `5` units on the debt ledger. -/
def retiredFlagChain :
    paramSystem.ReductionChain (restrictDomain activeDomainPost ParamProg.eval) String abFlagProg :=
  .cons "flag-ab-checkout"
    (by
      funext ⟨b, hb⟩
      dsimp only [restrictDomain]
      rw [show b = true from hb]
      rfl)
    (by
      change (5 : NNReal) < 10
      norm_num)
    (.nil cleanNewProg)

theorem retiredFlag_blocked_by_ratchet_and_unblocked_by_waiver :
    let strictRatchet : ComplexityPolicy String := ⟨∅, 0⟩
    let temporaryWaiver : ComplexityPolicy String := ⟨{"flag-ab-checkout"}, 0⟩
    ¬ strictRatchet.passes retiredFlagChain ∧
    temporaryWaiver.passes retiredFlagChain ∧
    temporaryWaiver.acceptedSavings retiredFlagChain = 5 := by
  intro strictRatchet temporaryWaiver
  refine ⟨?_, ?_, ?_⟩
  · rw [ComplexityPolicy.ratchet_zero_allowance_iff rfl]
    simp [strictRatchet, retiredFlagChain, ReductionChain.findingIds]
  · rw [ComplexityPolicy.ratchet_zero_allowance_iff rfl]
    simp [temporaryWaiver, retiredFlagChain, ReductionChain.findingIds]
  · simp only [temporaryWaiver, retiredFlagChain, ComplexityPolicy.acceptedSavings,
      Finset.mem_singleton, ↓reduceIte, add_zero]
    change (10 : NNReal) - 5 = 5
    apply add_left_cancel (a := (5 : NNReal))
    rw [add_tsub_cancel_of_le (by norm_num)]
    norm_num

end CodeComplexity.Examples
