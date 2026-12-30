module

public import CodeComplexity.Boundary

/-!
# Sound Witnesses, Certified Reductions, and Prevention via Local Minimality

Exact intrinsic complexity `I(P)` is generally uncomputable for expressive languages.
To *detect* and *prevent* extrinsic complexity in downstream tools (static analyzers,
CI gates, or agentic refactoring guards), we instead work with **constructive witnesses**
and **local minimality invariants**:

* `ExtrinsicWitness S i P`: A simpler faithful implementation `simpler` proving
  `E(i, P) ≥ cost i - cost simpler > 0`.
* `InternalWitness S O i`: A simpler behaviorally-equivalent implementation at
  observation boundary `O`, requiring **no external spec**. By `toExtrinsicWitness`,
  every `InternalWitness` is *universally sound* across all specs respecting `O`.
* `SoundReduction S O`: A partial rewrite/simplification rule certified to preserve
  boundary behavior while strictly reducing cost (guaranteed zero false positives).
* `LocallyMinimal` & `IsNecessary`: Prevention criteria ensuring that every cost-bearing
  element or structural choice is justified by the specification.
-/

@[expose] public section

open scoped ENNReal

namespace CodeComplexity

namespace ComplexitySystem

variable {Impl Problem : Type*} (S : ComplexitySystem Impl Problem)

/-! ### Constructive Extrinsic Witnesses -/

/-- A constructive witness certifying that implementation `i` contains provable
extrinsic complexity with respect to specification `P`. -/
structure ExtrinsicWitness (i : Impl) (P : Problem) where
  /-- A strictly simpler implementation that still satisfies `P`. -/
  simpler : Impl
  /-- Proof that the simpler implementation faithfully captures `P`. -/
  faithful : S.Satisfies simpler P
  /-- Proof that complexity strictly decreases. -/
  cost_lt : S.cost simpler < S.cost i

namespace ExtrinsicWitness

variable {S} {i : Impl} {P : Problem}

/-- The certified complexity savings demonstrated by the witness. -/
def savings (w : S.ExtrinsicWitness i P) : NNReal :=
  S.cost i - S.cost w.simpler

theorem savings_pos (w : S.ExtrinsicWitness i P) : 0 < w.savings :=
  tsub_pos_of_lt w.cost_lt

theorem cost_simpler_add_savings (w : S.ExtrinsicWitness i P) :
    S.cost w.simpler + w.savings = S.cost i :=
  add_tsub_cancel_of_le (le_of_lt w.cost_lt)

/-- **Detector Soundness (Lower Bound):** Any witness certifies a concrete lower bound
on global extrinsic complexity `E(i, P)` without needing to compute `I(P)`. -/
theorem savings_le_extrinsic (w : S.ExtrinsicWitness i P) :
    (w.savings : ℝ≥0∞) ≤ S.extrinsic i P := by
  have hI : S.intrinsic P ≤ S.costInf w.simpler := S.intrinsic_le_cost w.faithful
  calc (w.savings : ℝ≥0∞)
      = S.costInf i - S.costInf w.simpler := by
          simp [savings, costInf, ENNReal.coe_sub]
    _ ≤ S.costInf i - S.intrinsic P := tsub_le_tsub_left hI _

/-- Any witness guarantees strictly positive extrinsic complexity (zero false positives). -/
theorem extrinsic_pos (w : S.ExtrinsicWitness i P) :
    0 < S.extrinsic i P :=
  lt_of_lt_of_le (ENNReal.coe_pos.mpr w.savings_pos) w.savings_le_extrinsic

/-- Any implementation admitting a witness is provably non-optimal for `P`. -/
theorem not_isOptimal (w : S.ExtrinsicWitness i P) :
    ¬ S.IsOptimal i P :=
  fun hopt => ne_of_gt w.extrinsic_pos hopt.2

/-- Chaining two witnesses yields a single witness whose savings is the exact sum. -/
def trans (w₁ : S.ExtrinsicWitness i P) (w₂ : S.ExtrinsicWitness w₁.simpler P) :
    S.ExtrinsicWitness i P where
  simpler := w₂.simpler
  faithful := w₂.faithful
  cost_lt := lt_trans w₂.cost_lt w₁.cost_lt

theorem trans_savings (w₁ : S.ExtrinsicWitness i P) (w₂ : S.ExtrinsicWitness w₁.simpler P) :
    (w₁.trans w₂).savings = w₁.savings + w₂.savings := by
  have h1 : S.cost w₁.simpler ≤ S.cost i := le_of_lt w₁.cost_lt
  have h2 : S.cost w₂.simpler ≤ S.cost w₁.simpler := le_of_lt w₂.cost_lt
  have h12 : S.cost w₂.simpler ≤ S.cost i := le_trans h2 h1
  apply add_left_cancel (a := S.cost w₂.simpler)
  calc S.cost w₂.simpler + (w₁.trans w₂).savings
      = S.cost i := add_tsub_cancel_of_le h12
    _ = S.cost w₁.simpler + w₁.savings := (add_tsub_cancel_of_le h1).symm
    _ = (S.cost w₂.simpler + w₂.savings) + w₁.savings := by
          simp only [savings, add_tsub_cancel_of_le h2]
    _ = S.cost w₂.simpler + (w₁.savings + w₂.savings) := by
          rw [add_assoc, add_comm w₂.savings w₁.savings]

end ExtrinsicWitness

/-! ### Boundary-Only (Spec-Free) Witnesses -/

/-- A constructive witness certifying internal extrinsic complexity at observation
boundary `O` *without* requiring any external specification `P`. -/
structure InternalWitness {Behavior : Type*} (O : Impl → Behavior) (i : Impl) where
  /-- A strictly simpler implementation with identical observable behavior at `O`. -/
  simpler : Impl
  /-- Behavioral preservation at boundary `O`. -/
  sameBehavior : O simpler = O i
  /-- Strict complexity reduction. -/
  cost_lt : S.cost simpler < S.cost i

namespace InternalWitness

variable {S} {Behavior : Type*} {O : Impl → Behavior} {i : Impl}

/-- Certified complexity savings of the boundary-preserving simplification. -/
def savings (w : S.InternalWitness O i) : NNReal :=
  S.cost i - S.cost w.simpler

theorem savings_pos (w : S.InternalWitness O i) : 0 < w.savings :=
  tsub_pos_of_lt w.cost_lt

/-- **Boundary Soundness:** An internal witness certifies a lower bound on
`internalExtrinsic O i`. -/
theorem savings_le_internalExtrinsic (w : S.InternalWitness O i) :
    (w.savings : ℝ≥0∞) ≤ S.internalExtrinsic O i := by
  have hBI : S.boundaryIntrinsic O i ≤ S.costInf w.simpler :=
    sInf_le ⟨w.simpler, w.sameBehavior, rfl⟩
  calc (w.savings : ℝ≥0∞)
      = S.costInf i - S.costInf w.simpler := by
          simp [savings, costInf, ENNReal.coe_sub]
    _ ≤ S.costInf i - S.boundaryIntrinsic O i := tsub_le_tsub_left hBI _

theorem internalExtrinsic_pos (w : S.InternalWitness O i) :
    0 < S.internalExtrinsic O i :=
  lt_of_lt_of_le (ENNReal.coe_pos.mpr w.savings_pos) w.savings_le_internalExtrinsic

/-- **Universal Lifting Theorem:** A boundary-preserving internal witness lifts
automatically to an `ExtrinsicWitness` for *every* external specification `P` that
respects `O` and is satisfied by `i`—even if `P` was unknown when the witness was
constructed. -/
def toExtrinsicWitness (w : S.InternalWitness O i) {P : Problem}
    (hresp : S.RespectsBoundary O P) (hsat : S.Satisfies i P) :
    S.ExtrinsicWitness i P where
  simpler := w.simpler
  faithful := hresp i w.simpler w.sameBehavior.symm hsat
  cost_lt := w.cost_lt

theorem savings_le_extrinsic_of_respects (w : S.InternalWitness O i) {P : Problem}
    (hresp : S.RespectsBoundary O P) (hsat : S.Satisfies i P) :
    (w.savings : ℝ≥0∞) ≤ S.extrinsic i P :=
  (w.toExtrinsicWitness hresp hsat).savings_le_extrinsic

/-- Coarsening an observation boundary preserves internal witnesses with identical savings. -/
def coarsen {B₂ : Type*} {O₂ : Impl → B₂}
    (w : S.InternalWitness O i) (hfac : FactorsThrough O₂ O) :
    S.InternalWitness O₂ i where
  simpler := w.simpler
  sameBehavior := by
    rcases hfac with ⟨f, hf⟩
    rw [hf w.simpler, hf i, w.sameBehavior]
  cost_lt := w.cost_lt

/-- Chaining two internal witnesses accumulates certified savings additively. -/
def trans (w₁ : S.InternalWitness O i) (w₂ : S.InternalWitness O w₁.simpler) :
    S.InternalWitness O i where
  simpler := w₂.simpler
  sameBehavior := w₂.sameBehavior.trans w₁.sameBehavior
  cost_lt := lt_trans w₂.cost_lt w₁.cost_lt

theorem trans_savings (w₁ : S.InternalWitness O i) (w₂ : S.InternalWitness O w₁.simpler) :
    (w₁.trans w₂).savings = w₁.savings + w₂.savings := by
  have h1 : S.cost w₁.simpler ≤ S.cost i := le_of_lt w₁.cost_lt
  have h2 : S.cost w₂.simpler ≤ S.cost w₁.simpler := le_of_lt w₂.cost_lt
  have h12 : S.cost w₂.simpler ≤ S.cost i := le_trans h2 h1
  apply add_left_cancel (a := S.cost w₂.simpler)
  calc S.cost w₂.simpler + (w₁.trans w₂).savings
      = S.cost i := add_tsub_cancel_of_le h12
    _ = S.cost w₁.simpler + w₁.savings := (add_tsub_cancel_of_le h1).symm
    _ = (S.cost w₂.simpler + w₂.savings) + w₁.savings := by
          simp only [savings, add_tsub_cancel_of_le h2]
    _ = S.cost w₂.simpler + (w₁.savings + w₂.savings) := by
          rw [add_assoc, add_comm w₂.savings w₁.savings]

end InternalWitness

/-! ### Certified Reduction Rules (Executable Detectors) -/

/-- A certified simplification / detection rule relative to observation boundary `O`.
Whenever `apply i = some j`, the rule guarantees `O j = O i` and `cost j < cost i`. -/
structure SoundReduction {Behavior : Type*} (O : Impl → Behavior) where
  /-- Attempt to produce a strictly simpler, behaviorally equivalent implementation. -/
  apply : Impl → Option Impl
  /-- Soundness proof: every fired detection preserves boundary behavior and reduces cost. -/
  sound : ∀ i j, apply i = some j → O j = O i ∧ S.cost j < S.cost i

namespace SoundReduction

variable {S} {Behavior : Type*} {O : Impl → Behavior}

/-- Extract a constructive `InternalWitness` whenever a `SoundReduction` fires. -/
def toWitness (R : S.SoundReduction O) {i j : Impl} (h : R.apply i = some j) :
    S.InternalWitness O i where
  simpler := j
  sameBehavior := (R.sound i j h).1
  cost_lt := (R.sound i j h).2

/-- **Zero False Positives:** Whenever a `SoundReduction` fires on `i`, `i` provably
has positive extrinsic complexity (at least `cost i - cost j`) for *every* specification
`P` that respects `O` and is satisfied by `i`. -/
theorem zero_false_positives (R : S.SoundReduction O) {i j : Impl}
    (h : R.apply i = some j) {P : Problem}
    (hresp : S.RespectsBoundary O P) (hsat : S.Satisfies i P) :
    ((S.cost i - S.cost j : NNReal) : ℝ≥0∞) ≤ S.extrinsic i P ∧ 0 < S.extrinsic i P := by
  let w := R.toWitness h
  exact ⟨w.savings_le_extrinsic_of_respects hresp hsat,
    (w.toExtrinsicWitness hresp hsat).extrinsic_pos⟩

/-- Combine two sound reductions by trying `R₁` first and falling back to `R₂`. -/
def orElse (R₁ R₂ : S.SoundReduction O) : S.SoundReduction O where
  apply i := match R₁.apply i with
    | some j => some j
    | none => R₂.apply i
  sound i j h := by
    cases h₁ : R₁.apply i with
    | some k =>
      simp only [h₁] at h
      cases h
      exact R₁.sound i j h₁
    | none =>
      simp only [h₁] at h
      exact R₂.sound i j h

/-- Sequentially compose `R₁` followed by `R₂` (if `R₁` fires, attempt `R₂` on the result;
if `R₂` doesn't fire, still return `R₁`'s simplification). -/
def andThenOpt (R₁ R₂ : S.SoundReduction O) : S.SoundReduction O where
  apply i := match R₁.apply i with
    | none => none
    | some j => match R₂.apply j with
      | some k => some k
      | none => some j
  sound i res h := by
    cases h₁ : R₁.apply i with
    | none =>
      simp only [h₁] at h
      cases h
    | some j =>
      cases h₂ : R₂.apply j with
      | none =>
        simp only [h₁, h₂] at h
        cases h
        exact R₁.sound i res h₁
      | some k =>
        simp only [h₁, h₂] at h
        cases h
        have ⟨hb₁, hc₁⟩ := R₁.sound i j h₁
        have ⟨hb₂, hc₂⟩ := R₂.sound j res h₂
        exact ⟨hb₂.trans hb₁, lt_trans hc₂ hc₁⟩

end SoundReduction

/-! ### Prevention via Local Minimality and Element Necessity -/

/-- `LocallyMinimal Moves i P` asserts that `i` satisfies `P` and no candidate
simplification in `Moves i` can strictly reduce complexity while preserving `P`. -/
def LocallyMinimal (Moves : Impl → Set Impl) (i : Impl) (P : Problem) : Prop :=
  S.Satisfies i P ∧ ∀ j ∈ Moves i, S.Satisfies j P → S.cost i ≤ S.cost j

/-- Boundary-only local minimality: no move in `Moves i` preserves `O` while reducing cost. -/
def LocallyMinimalAtBoundary {Behavior : Type*} (O : Impl → Behavior)
    (Moves : Impl → Set Impl) (i : Impl) : Prop :=
  ∀ j ∈ Moves i, O j = O i → S.cost i ≤ S.cost j

/-- Global optimality implies local minimality for *every* family of moves. -/
theorem isOptimal_imp_locallyMinimal {Moves : Impl → Set Impl} {i : Impl} {P : Problem}
    (hopt : S.IsOptimal i P) : S.LocallyMinimal Moves i P := by
  have ⟨hsat, hmin⟩ := (S.isOptimal_iff_forall_le).mp hopt
  exact ⟨hsat, fun j _ hj => hmin j hj⟩

/-- Failing local minimality (when faithful) guarantees strictly positive extrinsic complexity. -/
theorem extrinsic_pos_of_not_locallyMinimal {Moves : Impl → Set Impl} {i : Impl} {P : Problem}
    (hsat : S.Satisfies i P) (hnot : ¬ S.LocallyMinimal Moves i P) :
    0 < S.extrinsic i P := by
  by_contra hzero
  have hle : S.extrinsic i P ≤ 0 := le_of_not_gt hzero
  have heq : S.extrinsic i P = 0 := le_antisymm hle zero_le
  exact hnot (S.isOptimal_imp_locallyMinimal ⟨hsat, heq⟩)

/-- Failing boundary local minimality guarantees strictly positive internal extrinsic complexity. -/
theorem internalExtrinsic_pos_of_not_locallyMinimalAtBoundary {Behavior : Type*}
    {O : Impl → Behavior} {Moves : Impl → Set Impl} {i : Impl}
    (hnot : ¬ S.LocallyMinimalAtBoundary O Moves i) :
    0 < S.internalExtrinsic O i := by
  simp only [LocallyMinimalAtBoundary, not_forall, not_le] at hnot
  rcases hnot with ⟨j, _, hbeh, hlt⟩
  let w : S.InternalWitness O i := ⟨j, hbeh, hlt⟩
  exact w.internalExtrinsic_pos

/-- With respect to a structural removal/simplification operator `remove : Elem → Impl → Impl`,
an element `e` is **locally necessary** for `P` if removing it (when doing so reduces cost)
breaks faithfulness to `P`. -/
def IsNecessary {Elem : Type*} (remove : Elem → Impl → Impl)
    (i : Impl) (P : Problem) (e : Elem) : Prop :=
  S.cost (remove e i) < S.cost i → ¬ S.Satisfies (remove e i) P

/-- Every cost-bearing element of an optimal implementation must be locally necessary. -/
theorem isOptimal_imp_isNecessary {Elem : Type*} (remove : Elem → Impl → Impl)
    {i : Impl} {P : Problem} (hopt : S.IsOptimal i P) (e : Elem) :
    S.IsNecessary remove i P e := by
  intro hlt hsat'
  have ⟨_, hmin⟩ := (S.isOptimal_iff_forall_le).mp hopt
  exact not_le_of_gt hlt (hmin (remove e i) hsat')

/-- Contrapositively, any cost-bearing element whose removal preserves `P` witnesses
positive extrinsic complexity at least `cost i - cost (remove e i)`. -/
theorem extrinsic_ge_of_removable {Elem : Type*} (remove : Elem → Impl → Impl)
    {i : Impl} {P : Problem} {e : Elem}
    (hsat' : S.Satisfies (remove e i) P) (hlt : S.cost (remove e i) < S.cost i) :
    ((S.cost i - S.cost (remove e i) : NNReal) : ℝ≥0∞) ≤ S.extrinsic i P ∧
    0 < S.extrinsic i P := by
  let w : S.ExtrinsicWitness i P := ⟨remove e i, hsat', hlt⟩
  exact ⟨w.savings_le_extrinsic, w.extrinsic_pos⟩

end ComplexitySystem

end CodeComplexity
