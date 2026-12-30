module

public import CodeComplexity.Witness

/-!
# Complexity Deltas (Diff / Evolution Accounting) and Problem Composition

This module formalizes two dynamics critical to real-world software evolution and
agentic code editing:

1. **Diff / Edit Accounting (`i₁ → i₂` under `P₁ → P₂`):**
   * **Pure refactoring (`P₁ = P₂`):** Every unit of complexity decrease is pure
     extrinsic elimination; every unit of complexity increase is pure extrinsic bloat.
   * **Behavior-preserving edits (`O i₂ = O i₁`):** Even without knowing the external
     specification, any net cost increase from an edit that leaves boundary behavior
     unchanged goes 100% into internal (and total) extrinsic complexity.
   * **Spec evolution (`Refines P₂ P₁`):** Distinguishes complexity growth justified
     by the intrinsic delta `I(P₂) - I(P₁)` from gratuitous extrinsic bloat.

2. **Problem Composition & Coupling:**
   * Monotonic lower bound: `max I(P₁) I(P₂) ≤ I(P₁ ∧ P₂)`.
   * Subadditivity under independent composition: `I(P₁ ∧ P₂) ≤ I(P₁) + I(P₂)`.
   * Existence of strict superadditivity (coupling): a concrete verified model where
     interacting requirements force `I(P₁ ∧ P₂) > I(P₁) + I(P₂)`.
-/

@[expose] public section

open scoped ENNReal

namespace CodeComplexity

namespace ComplexitySystem

variable {Impl Problem : Type*} (S : ComplexitySystem Impl Problem)

/-! ### Same-Spec Refactoring Accounting -/

/-- Under a fixed specification `P`, decreasing total cost strictly reduces extrinsic
complexity (and increasing total cost strictly increases it). -/
theorem extrinsic_lt_extrinsic_of_cost_lt {i₁ i₂ : Impl} {P : Problem}
    (h₁ : S.Satisfies i₁ P) (h₂ : S.Satisfies i₂ P) (hlt : S.cost i₁ < S.cost i₂) :
    S.extrinsic i₁ P < S.extrinsic i₂ P := by
  have heq₁ : S.intrinsic P + S.extrinsic i₁ P = S.costInf i₁ := S.intrinsic_add_extrinsic h₁
  have heq₂ : S.intrinsic P + S.extrinsic i₂ P = S.costInf i₂ := S.intrinsic_add_extrinsic h₂
  have hI_ne : S.intrinsic P ≠ ⊤ := S.intrinsic_ne_top_of_satisfiable ⟨i₁, h₁⟩
  by_contra hnot
  have hle : S.extrinsic i₂ P ≤ S.extrinsic i₁ P := le_of_not_gt hnot
  have hsum : S.costInf i₂ ≤ S.costInf i₁ := by
    rw [← heq₂, ← heq₁]
    exact add_le_add le_rfl hle
  exact not_le_of_gt (ENNReal.coe_lt_coe.mpr hlt) hsum

theorem extrinsic_le_extrinsic_of_cost_le {i₁ i₂ : Impl} {P : Problem}
    (hle : S.cost i₁ ≤ S.cost i₂) :
    S.extrinsic i₁ P ≤ S.extrinsic i₂ P :=
  tsub_le_tsub_right (ENNReal.coe_le_coe.mpr hle) (S.intrinsic P)

/-- Under a fixed specification `P`, the exact cost delta of an edit equals the exact
extrinsic complexity delta. -/
theorem cost_sub_eq_extrinsic_sub {i₁ i₂ : Impl} {P : Problem}
    (h₁ : S.Satisfies i₁ P) (h₂ : S.Satisfies i₂ P) (hle : S.cost i₁ ≤ S.cost i₂) :
    S.costInf i₂ - S.costInf i₁ = S.extrinsic i₂ P - S.extrinsic i₁ P := by
  have heq₁ : S.intrinsic P + S.extrinsic i₁ P = S.costInf i₁ := S.intrinsic_add_extrinsic h₁
  have heq₂ : S.intrinsic P + S.extrinsic i₂ P = S.costInf i₂ := S.intrinsic_add_extrinsic h₂
  have hEx_le : S.extrinsic i₁ P ≤ S.extrinsic i₂ P := S.extrinsic_le_extrinsic_of_cost_le hle
  have h1_ne : S.costInf i₁ ≠ ⊤ := ENNReal.coe_ne_top
  have hEx₁_ne : S.extrinsic i₁ P ≠ ⊤ := S.extrinsic_ne_top i₁ P
  have hI_ne : S.intrinsic P ≠ ⊤ := S.intrinsic_ne_top_of_satisfiable ⟨i₁, h₁⟩
  apply (ENNReal.add_right_inj (a := S.costInf i₁) h1_ne).mp
  calc S.costInf i₁ + (S.costInf i₂ - S.costInf i₁)
      = S.costInf i₂ := add_tsub_cancel_of_le (ENNReal.coe_le_coe.mpr hle)
    _ = S.intrinsic P + S.extrinsic i₂ P := heq₂.symm
    _ = S.intrinsic P + (S.extrinsic i₁ P + (S.extrinsic i₂ P - S.extrinsic i₁ P)) := by
          rw [add_tsub_cancel_of_le hEx_le]
    _ = (S.intrinsic P + S.extrinsic i₁ P) + (S.extrinsic i₂ P - S.extrinsic i₁ P) :=
          (add_assoc _ _ _).symm
    _ = S.costInf i₁ + (S.extrinsic i₂ P - S.extrinsic i₁ P) := by
          rw [heq₁]

/-! ### Behavior-Preserving Edit Guard (Spec-Free PR / Agent Guard) -/

/-- **Behavior-Preserving Edit Theorem:** If an edit `i₁ → i₂` leaves observable
behavior at boundary `O` unchanged (`O i₂ = O i₁`), then any cost increase `C(i₁) < C(i₂)`
goes 100% into internal extrinsic complexity. -/
theorem internalExtrinsic_lt_of_cost_lt_same_boundary {Behavior : Type*}
    {O : Impl → Behavior} {i₁ i₂ : Impl}
    (hbeh : O i₂ = O i₁) (hlt : S.cost i₁ < S.cost i₂) :
    S.internalExtrinsic O i₁ < S.internalExtrinsic O i₂ := by
  have hBI : S.boundaryIntrinsic O i₂ = S.boundaryIntrinsic O i₁ :=
    S.boundaryIntrinsic_congr O hbeh
  have heq₁ : S.boundaryIntrinsic O i₁ + S.internalExtrinsic O i₁ = S.costInf i₁ :=
    S.boundaryIntrinsic_add_internalExtrinsic O i₁
  have heq₂ : S.boundaryIntrinsic O i₁ + S.internalExtrinsic O i₂ = S.costInf i₂ := by
    rw [← hBI]
    exact S.boundaryIntrinsic_add_internalExtrinsic O i₂
  by_contra hnot
  have hle : S.internalExtrinsic O i₂ ≤ S.internalExtrinsic O i₁ := le_of_not_gt hnot
  have hsum : S.costInf i₂ ≤ S.costInf i₁ := by
    rw [← heq₂, ← heq₁]
    exact add_le_add le_rfl hle
  exact not_le_of_gt (ENNReal.coe_lt_coe.mpr hlt) hsum

/-- Exact accounting for behavior-preserving edits: when `O i₂ = O i₁` and
`cost i₁ ≤ cost i₂`, the entire cost increase equals the increase in internal bloat. -/
theorem cost_sub_eq_internalExtrinsic_sub {Behavior : Type*}
    {O : Impl → Behavior} {i₁ i₂ : Impl}
    (hbeh : O i₂ = O i₁) (hle : S.cost i₁ ≤ S.cost i₂) :
    S.costInf i₂ - S.costInf i₁ =
      S.internalExtrinsic O i₂ - S.internalExtrinsic O i₁ := by
  have hBI : S.boundaryIntrinsic O i₂ = S.boundaryIntrinsic O i₁ :=
    S.boundaryIntrinsic_congr O hbeh
  have heq₁ : S.boundaryIntrinsic O i₁ + S.internalExtrinsic O i₁ = S.costInf i₁ :=
    S.boundaryIntrinsic_add_internalExtrinsic O i₁
  have heq₂ : S.boundaryIntrinsic O i₁ + S.internalExtrinsic O i₂ = S.costInf i₂ := by
    rw [← hBI]
    exact S.boundaryIntrinsic_add_internalExtrinsic O i₂
  have hInt_le : S.internalExtrinsic O i₁ ≤ S.internalExtrinsic O i₂ := by
    simp only [internalExtrinsic, hBI]
    exact tsub_le_tsub_right (ENNReal.coe_le_coe.mpr hle) _
  apply (ENNReal.add_right_inj (a := S.costInf i₁) ENNReal.coe_ne_top).mp
  calc S.costInf i₁ + (S.costInf i₂ - S.costInf i₁)
      = S.costInf i₂ := add_tsub_cancel_of_le (ENNReal.coe_le_coe.mpr hle)
    _ = S.boundaryIntrinsic O i₁ + S.internalExtrinsic O i₂ := heq₂.symm
    _ = S.boundaryIntrinsic O i₁ +
          (S.internalExtrinsic O i₁ + (S.internalExtrinsic O i₂ - S.internalExtrinsic O i₁)) := by
          rw [add_tsub_cancel_of_le hInt_le]
    _ = (S.boundaryIntrinsic O i₁ + S.internalExtrinsic O i₁) +
          (S.internalExtrinsic O i₂ - S.internalExtrinsic O i₁) := (add_assoc _ _ _).symm
    _ = S.costInf i₁ + (S.internalExtrinsic O i₂ - S.internalExtrinsic O i₁) := by
          rw [heq₁]

/-- **Universal Agent Edit Guard:** If an edit `i₁ → i₂` preserves behavior at `O` and
strictly increases cost (`C(i₁) < C(i₂)`), then for *every* unknown spec `P` respecting
`O` and satisfied by `i₁`, the edit preserves faithfulness to `P` while strictly
increasing extrinsic complexity `E(i₁, P) < E(i₂, P)`. -/
theorem extrinsic_lt_of_cost_lt_same_boundary {Behavior : Type*}
    {O : Impl → Behavior} {P : Problem} {i₁ i₂ : Impl}
    (hresp : S.RespectsBoundary O P) (h₁ : S.Satisfies i₁ P)
    (hbeh : O i₂ = O i₁) (hlt : S.cost i₁ < S.cost i₂) :
    S.Satisfies i₂ P ∧ S.extrinsic i₁ P < S.extrinsic i₂ P := by
  have h₂ : S.Satisfies i₂ P := hresp i₁ i₂ hbeh.symm h₁
  exact ⟨h₂, S.extrinsic_lt_extrinsic_of_cost_lt h₁ h₂ hlt⟩

/-! ### Spec-Evolution Accounting (`P₁ → P₂` with `Refines P₂ P₁`) -/

/-- Exact accounting identity when a specification strengthens (`Refines P₂ P₁`) and
code evolves to `i₂` (faithful to `P₂`). -/
theorem spec_evolution_identity {i₂ : Impl} {P₁ P₂ : Problem}
    (href : S.Refines P₂ P₁) (h₂ : S.Satisfies i₂ P₂) :
    S.intrinsic P₁ + (S.intrinsic P₂ - S.intrinsic P₁) + S.extrinsic i₂ P₂ = S.costInf i₂ := by
  rw [add_tsub_cancel_of_le (S.intrinsic_mono href), S.intrinsic_add_extrinsic h₂]

/-- **Extrinsic Bloat Criterion Under Spec Growth:**
If the new implementation's cost exceeds the old cost plus the intrinsic complexity jump
`I(P₂) - I(P₁)`, then extrinsic complexity strictly increased. -/
theorem extrinsic_increased_of_excess_growth {i₁ i₂ : Impl} {P₁ P₂ : Problem}
    (href : S.Refines P₂ P₁) (h₁ : S.Satisfies i₁ P₁) (h₂ : S.Satisfies i₂ P₂)
    (hgrow : S.costInf i₁ + (S.intrinsic P₂ - S.intrinsic P₁) < S.costInf i₂) :
    S.extrinsic i₁ P₁ < S.extrinsic i₂ P₂ := by
  have hI_le : S.intrinsic P₁ ≤ S.intrinsic P₂ := S.intrinsic_mono href
  have h1 : S.intrinsic P₁ + S.extrinsic i₁ P₁ = S.costInf i₁ := S.intrinsic_add_extrinsic h₁
  have h2 : S.intrinsic P₂ + S.extrinsic i₂ P₂ = S.costInf i₂ := S.intrinsic_add_extrinsic h₂
  have hLHS : S.costInf i₁ + (S.intrinsic P₂ - S.intrinsic P₁) =
      S.intrinsic P₂ + S.extrinsic i₁ P₁ := by
    calc S.costInf i₁ + (S.intrinsic P₂ - S.intrinsic P₁)
        = (S.intrinsic P₁ + S.extrinsic i₁ P₁) + (S.intrinsic P₂ - S.intrinsic P₁) := by rw [h1]
      _ = (S.intrinsic P₁ + (S.intrinsic P₂ - S.intrinsic P₁)) + S.extrinsic i₁ P₁ := by
            rw [add_right_comm]
      _ = S.intrinsic P₂ + S.extrinsic i₁ P₁ := by
            rw [add_tsub_cancel_of_le hI_le]
  rw [hLHS, ← h2] at hgrow
  by_contra hnot
  have hle : S.extrinsic i₂ P₂ ≤ S.extrinsic i₁ P₁ := le_of_not_gt hnot
  exact not_le_of_gt hgrow (add_le_add le_rfl hle)

/-- **Extrinsic Improvement Criterion Under Spec Growth:**
Even if total cost increases during feature development, if total cost stays strictly
below `C(i₁) + (I(P₂) - I(P₁))`, then extrinsic complexity strictly *decreased*. -/
theorem extrinsic_decreased_of_sub_intrinsic_growth {i₁ i₂ : Impl} {P₁ P₂ : Problem}
    (href : S.Refines P₂ P₁) (h₁ : S.Satisfies i₁ P₁) (h₂ : S.Satisfies i₂ P₂)
    (hshrink : S.costInf i₂ < S.costInf i₁ + (S.intrinsic P₂ - S.intrinsic P₁)) :
    S.extrinsic i₂ P₂ < S.extrinsic i₁ P₁ := by
  have hI_le : S.intrinsic P₁ ≤ S.intrinsic P₂ := S.intrinsic_mono href
  have h1 : S.intrinsic P₁ + S.extrinsic i₁ P₁ = S.costInf i₁ := S.intrinsic_add_extrinsic h₁
  have h2 : S.intrinsic P₂ + S.extrinsic i₂ P₂ = S.costInf i₂ := S.intrinsic_add_extrinsic h₂
  have hRHS : S.costInf i₁ + (S.intrinsic P₂ - S.intrinsic P₁) =
      S.intrinsic P₂ + S.extrinsic i₁ P₁ := by
    calc S.costInf i₁ + (S.intrinsic P₂ - S.intrinsic P₁)
        = (S.intrinsic P₁ + S.extrinsic i₁ P₁) + (S.intrinsic P₂ - S.intrinsic P₁) := by rw [h1]
      _ = (S.intrinsic P₁ + (S.intrinsic P₂ - S.intrinsic P₁)) + S.extrinsic i₁ P₁ := by
            rw [add_right_comm]
      _ = S.intrinsic P₂ + S.extrinsic i₁ P₁ := by
            rw [add_tsub_cancel_of_le hI_le]
  rw [hRHS, ← h2] at hshrink
  by_contra hnot
  have hle : S.extrinsic i₁ P₁ ≤ S.extrinsic i₂ P₂ := le_of_not_gt hnot
  exact not_le_of_gt hshrink (add_le_add le_rfl hle)

/-! ### Problem Composition: Monotonicity, Subadditivity, and Coupling -/

/-- A problem `P₁₂` is the conjunction of `P₁` and `P₂` if satisfying `P₁₂` is
equivalent to satisfying both `P₁` and `P₂`. -/
def IsConjunction (P₁ P₂ P₁₂ : Problem) : Prop :=
  ∀ i, S.Satisfies i P₁₂ ↔ S.Satisfies i P₁ ∧ S.Satisfies i P₂

/-- Conjoining two problems has intrinsic complexity at least the maximum of the two. -/
theorem max_intrinsic_le_of_isConjunction {P₁ P₂ P₁₂ : Problem}
    (hconj : S.IsConjunction P₁ P₂ P₁₂) :
    max (S.intrinsic P₁) (S.intrinsic P₂) ≤ S.intrinsic P₁₂ := by
  apply max_le
  · exact S.intrinsic_mono fun i hi => ((hconj i).mp hi).1
  · exact S.intrinsic_mono fun i hi => ((hconj i).mp hi).2

/-- **Subadditivity Under Independent Composition:**
If implementations can be composed with cost at most the sum of their individual costs
while preserving satisfaction of both `P₁` and `P₂`, then intrinsic complexity is
subadditive: `I(P₁ ∧ P₂) ≤ I(P₁) + I(P₂)`. -/
theorem intrinsic_le_add_of_compose {P₁ P₂ P₁₂ : Problem}
    (hconj : S.IsConjunction P₁ P₂ P₁₂)
    (compose : Impl → Impl → Impl)
    (hcost : ∀ i₁ i₂, S.cost (compose i₁ i₂) ≤ S.cost i₁ + S.cost i₂)
    (hsat : ∀ i₁ i₂, S.Satisfies i₁ P₁ → S.Satisfies i₂ P₂ →
      S.Satisfies (compose i₁ i₂) P₁ ∧ S.Satisfies (compose i₁ i₂) P₂) :
    S.intrinsic P₁₂ ≤ S.intrinsic P₁ + S.intrinsic P₂ := by
  by_cases h1 : S.Satisfiable P₁
  · by_cases h2 : S.Satisfiable P₂
    · -- Both satisfiable: show every upper bound of the sum is achieved via sInf
      have hI₁_ne : S.intrinsic P₁ ≠ ⊤ := S.intrinsic_ne_top_of_satisfiable h1
      have hI₂_ne : S.intrinsic P₂ ≠ ⊤ := S.intrinsic_ne_top_of_satisfiable h2
      -- For every i₁ ⊨ P₁, I(P₁₂) - cost i₁ ≤ I(P₂), so I(P₁₂) ≤ cost i₁ + I(P₂),
      -- and then I(P₁₂) - I(P₂) ≤ I(P₁), hence I(P₁₂) ≤ I(P₁) + I(P₂).
      have hstep1 : ∀ i₁, S.Satisfies i₁ P₁ →
          S.intrinsic P₁₂ - S.costInf i₁ ≤ S.intrinsic P₂ := by
        intro i₁ hi₁
        rw [S.le_intrinsic_iff]
        intro i₂ hi₂
        rw [tsub_le_iff_left]
        have hsat₁₂ : S.Satisfies (compose i₁ i₂) P₁₂ :=
          (hconj (compose i₁ i₂)).mpr (hsat i₁ i₂ hi₁ hi₂)
        calc S.intrinsic P₁₂
            ≤ S.costInf (compose i₁ i₂) := S.intrinsic_le_cost hsat₁₂
          _ ≤ ((S.cost i₁ + S.cost i₂ : NNReal) : ℝ≥0∞) :=
                ENNReal.coe_le_coe.mpr (hcost i₁ i₂)
          _ = S.costInf i₁ + S.costInf i₂ := by simp [costInf]
      have hstep2 : S.intrinsic P₁₂ - S.intrinsic P₂ ≤ S.intrinsic P₁ := by
        rw [S.le_intrinsic_iff]
        intro i₁ hi₁
        rw [tsub_le_iff_right]
        have hle := hstep1 i₁ hi₁
        rw [tsub_le_iff_left] at hle
        exact hle
      rwa [tsub_le_iff_right] at hstep2
    · rw [S.intrinsic_eq_top_of_not_satisfiable h2, add_top]
      exact le_top
  · rw [S.intrinsic_eq_top_of_not_satisfiable h1, top_add]
    exact le_top

end ComplexitySystem

end CodeComplexity
