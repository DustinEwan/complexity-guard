module

public import CodeComplexity.Witness

/-!
# Behavioral Refinement Preorders and Multi-Aspect Boundary Adequacy

This module generalizes observation boundaries from exact equality (`O j = O i`) to
**behavioral refinement preorders** (`O i ≤ O j`) and formalizes **boundary adequacy**
across multi-aspect observables (functional I/O, latency/memory SLAs, concurrency,
security/constant-time, and fault-tolerance).

## Why Preorders Matter (Gap 1)

For systems tools and concurrent/non-deterministic services, simplifying implementation
`i` to `j` can *strictly improve* observable non-functional behavior (e.g., lower
latency, smaller memory footprint, or narrower non-determinism). Under exact equality
`O j = O i`, such improvements are rejected as non-equivalent. Under a `Preorder`
where `O i ≤ O j` means "`j` refines / is at least as good as `i`", every upward-closed
specification (`O i ≤ O j → Satisfies i P → Satisfies j P`) accepts `j`.

## Why Boundary Adequacy Matters (Gap 2)

If a spec-free detector uses an observation boundary `O` that omits an aspect required
by the true specification `P` (e.g., timing for SIMD/constant-time crypto, or fault
scenarios for triple-modular redundancy in a rocket controller), then `UpwardClosed O P`
fails—and a sound witness for `O` can break `P`.

Composing observation boundaries via products `O₁ × O₂` (`prodBoundary`) refines the
boundary, monotonically shrinking what spec-free detectors may alter and automatically
protecting intrinsic performance, security, and fault-tolerance complexity.
-/

@[expose] public section

open scoped ENNReal

namespace CodeComplexity

namespace ComplexitySystem

variable {Impl Problem : Type*} (S : ComplexitySystem Impl Problem)

/-! ### Preorder Observation Boundaries -/

/-- A specification `P` is **upward-closed** (monotone) with respect to a preorder
observation boundary `O : Impl → Behavior` if improving or preserving observable
behavior (`O i ≤ O j`) preserves faithfulness to `P`. -/
def UpwardClosed {Behavior : Type*} [Preorder Behavior]
    (O : Impl → Behavior) (P : Problem) : Prop :=
  ∀ i j, O i ≤ O j → S.Satisfies i P → S.Satisfies j P

/-- Costs of all implementations whose observable behavior refines (is at least as good
as) `i`'s behavior at boundary `O`. -/
def refiningCosts {Behavior : Type*} [Preorder Behavior]
    (O : Impl → Behavior) (i : Impl) : Set ℝ≥0∞ :=
  { c | ∃ j, O i ≤ O j ∧ c = S.costInf j }

/-- **Refinement-Intrinsic Complexity** `I_≤(i, O)`: the minimum complexity needed to
achieve observable behavior at least as good as `i` at boundary `O`. -/
noncomputable def refinementIntrinsic {Behavior : Type*} [Preorder Behavior]
    (O : Impl → Behavior) (i : Impl) : ℝ≥0∞ :=
  sInf (S.refiningCosts O i)

/-- **Refinement Internal Extrinsic Complexity**: excess complexity of `i` above the
simplest implementation that refines `O i`. -/
noncomputable def refinementInternalExtrinsic {Behavior : Type*} [Preorder Behavior]
    (O : Impl → Behavior) (i : Impl) : ℝ≥0∞ :=
  S.costInf i - S.refinementIntrinsic O i

/-- **Refinement Spec-Excess**: complexity attributable to observable behavior of `i`
that goes beyond what upward-closed spec `P` requires. -/
noncomputable def refinementSpecExcess {Behavior : Type*} [Preorder Behavior]
    (O : Impl → Behavior) (i : Impl) (P : Problem) : ℝ≥0∞ :=
  S.refinementIntrinsic O i - S.intrinsic P

theorem refinementIntrinsic_le_cost {Behavior : Type*} [Preorder Behavior]
    (O : Impl → Behavior) (i : Impl) :
    S.refinementIntrinsic O i ≤ S.costInf i :=
  sInf_le ⟨i, le_rfl, rfl⟩

theorem refinementIntrinsic_le_boundaryIntrinsic {Behavior : Type*} [Preorder Behavior]
    (O : Impl → Behavior) (i : Impl) :
    S.refinementIntrinsic O i ≤ S.boundaryIntrinsic O i := by
  apply sInf_le_sInf
  rintro c ⟨j, hj, rfl⟩
  exact ⟨j, le_of_eq hj.symm, rfl⟩

theorem internalExtrinsic_le_refinementInternalExtrinsic {Behavior : Type*} [Preorder Behavior]
    (O : Impl → Behavior) (i : Impl) :
    S.internalExtrinsic O i ≤ S.refinementInternalExtrinsic O i :=
  tsub_le_tsub_left (S.refinementIntrinsic_le_boundaryIntrinsic O i) _

theorem le_refinementIntrinsic_iff {Behavior : Type*} [Preorder Behavior]
    (O : Impl → Behavior) (i : Impl) (c : ℝ≥0∞) :
    c ≤ S.refinementIntrinsic O i ↔ ∀ j, O i ≤ O j → c ≤ S.costInf j := by
  simp only [refinementIntrinsic, le_sInf_iff, refiningCosts, Set.mem_ofPred_eq]
  constructor
  · intro h j hj
    exact h _ ⟨j, hj, rfl⟩
  · rintro h _ ⟨j, hj, rfl⟩
    exact h j hj

theorem intrinsic_le_refinementIntrinsic {Behavior : Type*} [Preorder Behavior]
    {O : Impl → Behavior} {P : Problem} {i : Impl}
    (hup : S.UpwardClosed O P) (hsat : S.Satisfies i P) :
    S.intrinsic P ≤ S.refinementIntrinsic O i := by
  rw [S.le_refinementIntrinsic_iff]
  intro j hj
  exact S.intrinsic_le_cost (hup i j hj hsat)

/-- **Three-Way Decomposition for Preorder Boundaries:**
`C(i) = I(P) + E_excess_≤(i, P, O) + E_int_≤(i, O)` for every upward-closed spec `P`. -/
theorem extrinsic_eq_refinementSpecExcess_add_refinementInternalExtrinsic
    {Behavior : Type*} [Preorder Behavior]
    {O : Impl → Behavior} {P : Problem} {i : Impl}
    (hup : S.UpwardClosed O P) (hsat : S.Satisfies i P) :
    S.extrinsic i P = S.refinementSpecExcess O i P + S.refinementInternalExtrinsic O i := by
  have h1 : S.intrinsic P ≤ S.refinementIntrinsic O i :=
    S.intrinsic_le_refinementIntrinsic hup hsat
  have h2 : S.refinementIntrinsic O i ≤ S.costInf i :=
    S.refinementIntrinsic_le_cost O i
  have hI_ne : S.intrinsic P ≠ ⊤ := S.intrinsic_ne_top_of_satisfiable ⟨i, hsat⟩
  have hsum :
      S.intrinsic P + (S.refinementSpecExcess O i P + S.refinementInternalExtrinsic O i) =
      S.intrinsic P + S.extrinsic i P := by
    calc S.intrinsic P + (S.refinementSpecExcess O i P + S.refinementInternalExtrinsic O i)
        = (S.intrinsic P + S.refinementSpecExcess O i P) + S.refinementInternalExtrinsic O i :=
            (add_assoc _ _ _).symm
      _ = S.refinementIntrinsic O i + S.refinementInternalExtrinsic O i := by
            rw [refinementSpecExcess, add_tsub_cancel_of_le h1]
      _ = S.costInf i := add_tsub_cancel_of_le h2
      _ = S.intrinsic P + S.extrinsic i P := (S.intrinsic_add_extrinsic hsat).symm
  exact (ENNReal.add_right_inj hI_ne).mp hsum.symm

theorem cost_eq_intrinsic_add_refinementSpecExcess_add_refinementInternalExtrinsic
    {Behavior : Type*} [Preorder Behavior]
    {O : Impl → Behavior} {P : Problem} {i : Impl}
    (hup : S.UpwardClosed O P) (hsat : S.Satisfies i P) :
    S.costInf i =
      S.intrinsic P + S.refinementSpecExcess O i P + S.refinementInternalExtrinsic O i := by
  rw [add_assoc, ← S.extrinsic_eq_refinementSpecExcess_add_refinementInternalExtrinsic hup hsat,
    S.intrinsic_add_extrinsic hsat]

/-! ### Refinement Witnesses (Accepting Faster / Smaller / More Deterministic Simplifications) -/

/-- A constructive witness certifying extrinsic complexity via a strictly simpler
implementation whose observable behavior **refines** (`O i ≤ O simpler`) `i`'s behavior
(e.g., identical I/O with strictly lower latency or memory usage). -/
structure RefinementWitness {Behavior : Type*} [Preorder Behavior]
    (O : Impl → Behavior) (i : Impl) where
  simpler : Impl
  refinesBehavior : O i ≤ O simpler
  cost_lt : S.cost simpler < S.cost i

namespace RefinementWitness

variable {S} {Behavior : Type*} [Preorder Behavior] {O : Impl → Behavior} {i : Impl}

def savings (w : S.RefinementWitness O i) : NNReal :=
  S.cost i - S.cost w.simpler

theorem savings_pos (w : S.RefinementWitness O i) : 0 < w.savings :=
  tsub_pos_of_lt w.cost_lt

theorem savings_le_refinementInternalExtrinsic (w : S.RefinementWitness O i) :
    (w.savings : ℝ≥0∞) ≤ S.refinementInternalExtrinsic O i := by
  have hRI : S.refinementIntrinsic O i ≤ S.costInf w.simpler :=
    sInf_le ⟨w.simpler, w.refinesBehavior, rfl⟩
  calc (w.savings : ℝ≥0∞)
      = S.costInf i - S.costInf w.simpler := by
          simp [savings, costInf, ENNReal.coe_sub]
    _ ≤ S.costInf i - S.refinementIntrinsic O i := tsub_le_tsub_left hRI _

/-- Every equality-based `InternalWitness` is a special case of `RefinementWitness`. -/
def ofInternalWitness (w : S.InternalWitness O i) : S.RefinementWitness O i where
  simpler := w.simpler
  refinesBehavior := le_of_eq w.sameBehavior.symm
  cost_lt := w.cost_lt

/-- **Universal Lifting for Preorders:** A `RefinementWitness` lifts automatically to an
`ExtrinsicWitness` for *every* upward-closed specification `P` satisfied by `i`. -/
def toExtrinsicWitness (w : S.RefinementWitness O i) {P : Problem}
    (hup : S.UpwardClosed O P) (hsat : S.Satisfies i P) :
    S.ExtrinsicWitness i P where
  simpler := w.simpler
  faithful := hup i w.simpler w.refinesBehavior hsat
  cost_lt := w.cost_lt

theorem savings_le_extrinsic (w : S.RefinementWitness O i) {P : Problem}
    (hup : S.UpwardClosed O P) (hsat : S.Satisfies i P) :
    (w.savings : ℝ≥0∞) ≤ S.extrinsic i P :=
  (w.toExtrinsicWitness hup hsat).savings_le_extrinsic

/-- Transitive chaining of refinement witnesses accumulates savings additively. -/
def trans (w₁ : S.RefinementWitness O i) (w₂ : S.RefinementWitness O w₁.simpler) :
    S.RefinementWitness O i where
  simpler := w₂.simpler
  refinesBehavior := le_trans w₁.refinesBehavior w₂.refinesBehavior
  cost_lt := lt_trans w₂.cost_lt w₁.cost_lt

end RefinementWitness

/-! ### Multi-Aspect Boundary Composition (`O₁ × O₂`) & Protection of Non-Functional Invariants -/

/-- Product observation boundary combining two observable aspects (e.g., functional I/O
and latency/memory SLA, or normal I/O and fault-injection behavior). -/
def prodBoundary {B₁ B₂ : Type*} (O₁ : Impl → B₁) (O₂ : Impl → B₂) :
    Impl → B₁ × B₂ :=
  fun i => (O₁ i, O₂ i)

/-- If `P` is upward-closed under `O₁`, it remains upward-closed when we enrich the
observation boundary to `O₁ × O₂`. -/
theorem upwardClosed_prod_left {B₁ B₂ : Type*} [Preorder B₁] [Preorder B₂]
    {O₁ : Impl → B₁} {O₂ : Impl → B₂} {P : Problem}
    (hup₁ : S.UpwardClosed O₁ P) :
    S.UpwardClosed (prodBoundary O₁ O₂) P :=
  fun i j hij hsat => hup₁ i j hij.1 hsat

theorem upwardClosed_prod_right {B₁ B₂ : Type*} [Preorder B₁] [Preorder B₂]
    {O₁ : Impl → B₁} {O₂ : Impl → B₂} {P : Problem}
    (hup₂ : S.UpwardClosed O₂ P) :
    S.UpwardClosed (prodBoundary O₁ O₂) P :=
  fun i j hij hsat => hup₂ i j hij.2 hsat

/-- **Multi-Aspect Composition Theorem:** If `P₁` respects aspect `O₁` (e.g., functional
correctness) and `P₂` respects aspect `O₂` (e.g., latency SLA or fault-tolerance), then
any conjunction `P₁₂` of `P₁` and `P₂` respects the product boundary `O₁ × O₂`. -/
theorem upwardClosed_conjunction_prod {B₁ B₂ : Type*} [Preorder B₁] [Preorder B₂]
    {O₁ : Impl → B₁} {O₂ : Impl → B₂} {P₁ P₂ P₁₂ : Problem}
    (hconj : ∀ i, S.Satisfies i P₁₂ ↔ S.Satisfies i P₁ ∧ S.Satisfies i P₂)
    (hup₁ : S.UpwardClosed O₁ P₁) (hup₂ : S.UpwardClosed O₂ P₂) :
    S.UpwardClosed (prodBoundary O₁ O₂) P₁₂ := by
  intro i j hij hsat
  have ⟨h1, h2⟩ := (hconj i).mp hsat
  exact (hconj j).mpr ⟨hup₁ i j hij.1 h1, hup₂ i j hij.2 h2⟩

/-- Enriching an observation boundary with an additional observable aspect `O₂` can only
increase refinement-intrinsic complexity (protecting non-functional complexity from
being falsely classified as internal bloat). -/
theorem refinementIntrinsic_le_prod_left {B₁ B₂ : Type*} [Preorder B₁] [Preorder B₂]
    (O₁ : Impl → B₁) (O₂ : Impl → B₂) (i : Impl) :
    S.refinementIntrinsic O₁ i ≤ S.refinementIntrinsic (prodBoundary O₁ O₂) i := by
  apply sInf_le_sInf
  rintro c ⟨j, hj, rfl⟩
  exact ⟨j, hj.1, rfl⟩

/-- Correspondingly, enriching the boundary `O₁` to `O₁ × O₂` monotonically shrinks
`refinementInternalExtrinsic` (narrowing what spec-free detectors are allowed to flag). -/
theorem refinementInternalExtrinsic_prod_le_left {B₁ B₂ : Type*} [Preorder B₁] [Preorder B₂]
    (O₁ : Impl → B₁) (O₂ : Impl → B₂) (i : Impl) :
    S.refinementInternalExtrinsic (prodBoundary O₁ O₂) i ≤
      S.refinementInternalExtrinsic O₁ i :=
  tsub_le_tsub_left (S.refinementIntrinsic_le_prod_left O₁ O₂ i) _

end ComplexitySystem

end CodeComplexity
