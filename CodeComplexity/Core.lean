module

public import Mathlib.Basic.ENNReal.Basic
public import Mathlib.Basic.ENNReal.Operations
public import Mathlib.Order.ConditionallyCompleteLattice.Basic

/-!
# Core Theory of Intrinsic and Extrinsic Code Complexity

This module defines the semantic foundation for distinguishing **intrinsic complexity**
(complexity demanded by a problem specification, including its operational constraints)
from **extrinsic complexity** (excess complexity introduced by an implementation).

## Main Definitions

* `ComplexitySystem Impl Problem`: A universe of implementations, a type of problem
  specifications, a faithfulness relation `Satisfies : Impl → Problem → Prop`, and a
  finite non-negative implementation complexity measure `cost : Impl → NNReal`.
* `ComplexitySystem.intrinsic`: The intrinsic complexity of a problem `P`, defined as
  the infimum of `cost i` over all faithful implementations `i` of `P` in `ℝ≥0∞`.
  Unsatisfiable problems have intrinsic complexity `⊤`.
* `ComplexitySystem.extrinsic`: The extrinsic complexity of an implementation `i`
  relative to a problem `P`, defined as `cost i - intrinsic P`.
* `ComplexitySystem.IsOptimal`: An implementation that satisfies `P` with zero
  extrinsic complexity.

## Key Theorems

* `intrinsic_add_extrinsic`: Exact additive decomposition `I(P) + E(i, P) = C(i)` for
  every faithful implementation `i` of `P`.
* `not_satisfies_of_cost_lt_intrinsic`: Faithfulness lower bound—any implementation
  strictly simpler than `I(P)` cannot satisfy `P`.
* `intrinsic_mono`: Strengthening a specification never decreases intrinsic complexity.
* `extrinsic_anti`: Strengthening a specification never increases extrinsic complexity
  for implementations that already satisfy the stronger specification.
* `exists_optimal_of_nat_cost`: For discrete (`ℕ`-valued) complexity measures, every
  satisfiable problem admits an optimal faithful implementation with `E = 0`.
-/

@[expose] public section

open scoped ENNReal

namespace CodeComplexity

/-- A formal complexity model pairing implementations with problem specifications.

Every concrete implementation has a finite non-negative complexity `cost i : ℝ≥0`.
Coercing costs into `ℝ≥0∞` allows `sInf` to be total, assigning intrinsic complexity `⊤`
precisely to unsatisfiable problems while keeping `intrinsic` and `extrinsic` finite
for every faithful implementation. -/
structure ComplexitySystem (Impl : Type*) (Problem : Type*) where
  /-- `Satisfies i P` asserts that implementation `i` faithfully captures all
  functional and non-functional requirements of problem `P`. -/
  Satisfies : Impl → Problem → Prop
  /-- Total complexity of an implementation. -/
  cost : Impl → NNReal

namespace ComplexitySystem

variable {Impl Problem : Type*} (S : ComplexitySystem Impl Problem)

/-- Implementation cost lifted to `ℝ≥0∞`. -/
@[reducible]
def costInf (i : Impl) : ℝ≥0∞ := (S.cost i : ℝ≥0∞)

/-- A problem is satisfiable if at least one implementation faithfully captures it. -/
def Satisfiable (P : Problem) : Prop := ∃ i, S.Satisfies i P

/-- `Refines P' P` means `P'` strengthens `P`: every implementation satisfying `P'`
also satisfies `P` (e.g., "Library Catalog as a Service" refines "On-Prem Library Catalog"). -/
def Refines (P' P : Problem) : Prop := ∀ i, S.Satisfies i P' → S.Satisfies i P

/-- Two problems are extensionally equivalent if the same implementations satisfy them. -/
def SpecEquiv (P₁ P₂ : Problem) : Prop := ∀ i, S.Satisfies i P₁ ↔ S.Satisfies i P₂

/-- The set of complexities achieved by faithful implementations of `P`. -/
def feasibleCosts (P : Problem) : Set ℝ≥0∞ :=
  { c | ∃ i, S.Satisfies i P ∧ c = S.costInf i }

/-- Intrinsic complexity of a problem `P`: the infimum complexity over all faithful
implementations of `P`. Equal to `⊤` iff `P` is unsatisfiable. -/
noncomputable def intrinsic (P : Problem) : ℝ≥0∞ :=
  sInf (S.feasibleCosts P)

/-- Extrinsic complexity of an implementation `i` with respect to problem `P`:
the excess of `cost i` above `intrinsic P`. -/
noncomputable def extrinsic (i : Impl) (P : Problem) : ℝ≥0∞ :=
  S.costInf i - S.intrinsic P

/-- An implementation is optimal for `P` if it faithfully satisfies `P` and introduces
zero extrinsic complexity. -/
def IsOptimal (i : Impl) (P : Problem) : Prop :=
  S.Satisfies i P ∧ S.extrinsic i P = 0

/-! ### Basic Order and Finiteness Properties -/

theorem refines_refl (P : Problem) : S.Refines P P := fun _ h => h

theorem refines_trans {P₁ P₂ P₃ : Problem}
    (h₁₂ : S.Refines P₁ P₂) (h₂₃ : S.Refines P₂ P₃) : S.Refines P₁ P₃ :=
  fun i hi => h₂₃ i (h₁₂ i hi)

theorem intrinsic_le_cost {i : Impl} {P : Problem} (h : S.Satisfies i P) :
    S.intrinsic P ≤ S.costInf i :=
  sInf_le ⟨i, h, rfl⟩

theorem le_intrinsic_iff {P : Problem} {c : ℝ≥0∞} :
    c ≤ S.intrinsic P ↔ ∀ i, S.Satisfies i P → c ≤ S.costInf i := by
  simp only [intrinsic, le_sInf_iff, feasibleCosts, Set.mem_ofPred_eq]
  constructor
  · intro h i hi
    exact h _ ⟨i, hi, rfl⟩
  · rintro h _ ⟨i, hi, rfl⟩
    exact h i hi

/-- **Faithfulness Lower Bound:** Any implementation strictly simpler than `I(P)`
cannot faithfully satisfy `P`. Apparent simplicity below `I(P)` means requirements
were dropped rather than extrinsic complexity eliminated. -/
theorem not_satisfies_of_cost_lt_intrinsic {i : Impl} {P : Problem}
    (h : S.costInf i < S.intrinsic P) : ¬ S.Satisfies i P :=
  fun hsat => not_le_of_gt h (S.intrinsic_le_cost hsat)

theorem intrinsic_lt_top_of_satisfiable {P : Problem} (h : S.Satisfiable P) :
    S.intrinsic P < ⊤ := by
  rcases h with ⟨i, hi⟩
  exact lt_of_le_of_lt (S.intrinsic_le_cost hi) ENNReal.coe_lt_top

theorem intrinsic_ne_top_of_satisfiable {P : Problem} (h : S.Satisfiable P) :
    S.intrinsic P ≠ ⊤ :=
  ne_of_lt (S.intrinsic_lt_top_of_satisfiable h)

theorem intrinsic_eq_top_of_not_satisfiable {P : Problem} (h : ¬ S.Satisfiable P) :
    S.intrinsic P = ⊤ := by
  have hempty : S.feasibleCosts P = ∅ := by
    ext c
    simp only [feasibleCosts, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists,
      not_and]
    intro i hi _
    exact h ⟨i, hi⟩
  simp [intrinsic, hempty]

theorem intrinsic_eq_top_iff {P : Problem} :
    S.intrinsic P = ⊤ ↔ ¬ S.Satisfiable P := by
  constructor
  · intro h hsat
    exact S.intrinsic_ne_top_of_satisfiable hsat h
  · exact S.intrinsic_eq_top_of_not_satisfiable

theorem intrinsic_lt_top_iff {P : Problem} :
    S.intrinsic P < ⊤ ↔ S.Satisfiable P := by
  rw [lt_top_iff_ne_top, ne_eq, S.intrinsic_eq_top_iff, not_not]

theorem extrinsic_le_cost (i : Impl) (P : Problem) :
    S.extrinsic i P ≤ S.costInf i :=
  tsub_le_self

theorem extrinsic_lt_top (i : Impl) (P : Problem) :
    S.extrinsic i P < ⊤ :=
  lt_of_le_of_lt (S.extrinsic_le_cost i P) ENNReal.coe_lt_top

theorem extrinsic_ne_top (i : Impl) (P : Problem) :
    S.extrinsic i P ≠ ⊤ :=
  ne_of_lt (S.extrinsic_lt_top i P)

/-! ### Exact Decomposition and Optimality -/

/-- **Exact Additive Decomposition:** For every faithful implementation `i` of `P`,
total complexity is the exact sum of intrinsic and extrinsic complexity. -/
theorem intrinsic_add_extrinsic {i : Impl} {P : Problem} (h : S.Satisfies i P) :
    S.intrinsic P + S.extrinsic i P = S.costInf i :=
  add_tsub_cancel_of_le (S.intrinsic_le_cost h)

/-- An implementation has zero extrinsic complexity for `P` (given faithfulness) iff
its complexity equals the intrinsic complexity of `P`. -/
theorem extrinsic_eq_zero_iff {i : Impl} {P : Problem} (h : S.Satisfies i P) :
    S.extrinsic i P = 0 ↔ S.costInf i = S.intrinsic P := by
  unfold extrinsic
  rw [tsub_eq_zero_iff_le]
  exact ⟨fun hle => le_antisymm hle (S.intrinsic_le_cost h), fun heq => le_of_eq heq⟩

theorem extrinsic_pos_iff {i : Impl} {P : Problem} (h : S.Satisfies i P) :
    0 < S.extrinsic i P ↔ S.intrinsic P < S.costInf i := by
  rw [pos_iff_ne_zero, ne_eq, S.extrinsic_eq_zero_iff h]
  constructor
  · intro hne
    exact lt_of_le_of_ne (S.intrinsic_le_cost h) (Ne.symm hne)
  · intro hlt
    exact ne_of_gt hlt

/-- Optimality coincides with being a minimum-cost faithful implementation. -/
theorem isOptimal_iff_forall_le {i : Impl} {P : Problem} :
    S.IsOptimal i P ↔ S.Satisfies i P ∧ ∀ j, S.Satisfies j P → S.cost i ≤ S.cost j := by
  constructor
  · rintro ⟨hi, hex⟩
    refine ⟨hi, fun j hj => ?_⟩
    have heq : S.costInf i = S.intrinsic P := (S.extrinsic_eq_zero_iff hi).mp hex
    have hle : S.costInf i ≤ S.costInf j := by
      rw [heq]
      exact S.intrinsic_le_cost hj
    exact ENNReal.coe_le_coe.mp hle
  · rintro ⟨hi, hmin⟩
    refine ⟨hi, (S.extrinsic_eq_zero_iff hi).mpr ?_⟩
    apply le_antisymm _ (S.intrinsic_le_cost hi)
    rw [S.le_intrinsic_iff]
    intro j hj
    exact ENNReal.coe_le_coe.mpr (hmin j hj)

/-! ### Monotonicity Under Specification Strengthening -/

/-- **Spec-Strengthening Monotonicity:** Adding requirements (strengthening `P` to `P'`)
can only increase or preserve intrinsic complexity. -/
theorem intrinsic_mono {P' P : Problem} (h : S.Refines P' P) :
    S.intrinsic P ≤ S.intrinsic P' := by
  rw [S.le_intrinsic_iff]
  intro i hi
  exact S.intrinsic_le_cost (h i hi)

theorem intrinsic_eq_of_specEquiv {P₁ P₂ : Problem} (h : S.SpecEquiv P₁ P₂) :
    S.intrinsic P₁ = S.intrinsic P₂ :=
  le_antisymm
    (S.intrinsic_mono fun i hi => (h i).mpr hi)
    (S.intrinsic_mono fun i hi => (h i).mp hi)

/-- **Over-Engineering Alignment Theorem:** If an implementation `i` already satisfies
a stronger specification `P'` refining `P`, strengthening the problem from `P` to `P'`
decreases (or preserves) `i`'s extrinsic complexity without changing `i`. -/
theorem extrinsic_anti {i : Impl} {P' P : Problem} (href : S.Refines P' P) :
    S.extrinsic i P' ≤ S.extrinsic i P :=
  tsub_le_tsub_left (S.intrinsic_mono href) (S.costInf i)

/-- Strict version of Over-Engineering Alignment: if strengthening `P` to `P'` strictly
raises intrinsic complexity, then any implementation already satisfying `P'` sees a
strict drop in extrinsic complexity. -/
theorem extrinsic_strict_anti {i : Impl} {P' P : Problem}
    (href : S.Refines P' P) (hi : S.Satisfies i P') (hlt : S.intrinsic P < S.intrinsic P') :
    S.extrinsic i P' < S.extrinsic i P := by
  have h1 : S.intrinsic P + S.extrinsic i P = S.costInf i :=
    S.intrinsic_add_extrinsic (href i hi)
  have h2 : S.intrinsic P' + S.extrinsic i P' = S.costInf i :=
    S.intrinsic_add_extrinsic hi
  by_contra hnot
  have hle : S.extrinsic i P ≤ S.extrinsic i P' := le_of_not_gt hnot
  have hsum_lt : S.intrinsic P + S.extrinsic i P < S.intrinsic P' + S.extrinsic i P' := by
    calc S.intrinsic P + S.extrinsic i P
        ≤ S.intrinsic P + S.extrinsic i P' := add_le_add le_rfl hle
      _ < S.intrinsic P' + S.extrinsic i P' :=
          ENNReal.add_lt_add_right (S.extrinsic_ne_top i P') hlt
  rw [h1, h2] at hsum_lt
  exact lt_irrefl _ hsum_lt

/-! ### Requirement Retirement (Intrinsic → Extrinsic Transition) -/

/-- **Requirement Retirement Theorem:** Dual of spec strengthening. When a specification
relaxes or retires requirements (`Refines P_old P_new`), any implementation `i` that
satisfied `P_old` still satisfies `P_new`, while its extrinsic complexity increases (and
strictly increases whenever `I(P_new) < I(P_old)`). -/
theorem extrinsic_strict_increase_on_retirement {i : Impl} {P_old P_new : Problem}
    (hret : S.Refines P_old P_new) (hi : S.Satisfies i P_old)
    (hdrop : S.intrinsic P_new < S.intrinsic P_old) :
    S.Satisfies i P_new ∧ S.extrinsic i P_old < S.extrinsic i P_new :=
  ⟨hret i hi, S.extrinsic_strict_anti hret hi hdrop⟩

/-- **Intrinsic-to-Extrinsic Flip:** If an implementation `i` was globally optimal
(`E = 0`, 100% intrinsic) for `P_old` and requirements retire to `P_new` (`Refines P_old P_new`),
then without modifying a single line of `i`, its new extrinsic complexity equals the exact
intrinsic drop `I(P_old) - I(P_new)` (and is strictly positive whenever `I(P_new) < I(P_old)`). -/
theorem optimal_becomes_extrinsic_on_retirement {i : Impl} {P_old P_new : Problem}
    (hret : S.Refines P_old P_new) (hopt : S.IsOptimal i P_old) :
    S.Satisfies i P_new ∧ S.extrinsic i P_new = S.intrinsic P_old - S.intrinsic P_new := by
  have heq : S.costInf i = S.intrinsic P_old := (S.extrinsic_eq_zero_iff hopt.1).mp hopt.2
  refine ⟨hret i hopt.1, ?_⟩
  simp [extrinsic, heq]

theorem optimal_extrinsic_pos_on_strict_retirement {i : Impl} {P_old P_new : Problem}
    (hret : S.Refines P_old P_new) (hopt : S.IsOptimal i P_old)
    (hdrop : S.intrinsic P_new < S.intrinsic P_old) :
    0 < S.extrinsic i P_new := by
  rw [(S.optimal_becomes_extrinsic_on_retirement hret hopt).2]
  exact tsub_pos_of_lt hdrop

/-! ### Faithfulness Deficit (Under-Capturing Intrinsic Complexity) -/

/-- When an implementation `i` has complexity below `I(P)`, it fails `P` and leaves a
positive uncaptured complexity deficit `I(P) - C(i)` relative to every weaker problem
`P'` that `i` does satisfy. -/
theorem deficit_pos_of_cost_lt_intrinsic {i : Impl} {P P' : Problem}
    (hfail : S.costInf i < S.intrinsic P) (hsat' : S.Satisfies i P') :
    0 < S.intrinsic P - S.intrinsic P' := by
  have hle : S.intrinsic P' ≤ S.costInf i := S.intrinsic_le_cost hsat'
  have hlt : S.intrinsic P' < S.intrinsic P := lt_of_le_of_lt hle hfail
  exact tsub_pos_of_lt hlt

/-! ### Attainment for Discrete (`ℕ`-Valued) Complexity Measures -/

/-- Whenever complexity values are natural numbers (e.g., AST node counts, state counts,
dependency counts, discrete weighted metrics), every satisfiable problem attains its
intrinsic complexity: there exists an optimal faithful implementation with `E = 0`. -/
theorem exists_optimal_of_nat_cost
    (hnat : ∀ i, ∃ n : ℕ, S.cost i = (n : NNReal))
    {P : Problem} (hsat : S.Satisfiable P) :
    ∃ i, S.IsOptimal i P := by
  classical
  let natSet : Set ℕ := { n | ∃ i, S.Satisfies i P ∧ S.cost i = (n : NNReal) }
  have hne : natSet.Nonempty := by
    rcases hsat with ⟨i, hi⟩
    rcases hnat i with ⟨n, hn⟩
    exact ⟨n, i, hi, hn⟩
  let n₀ := Nat.find hne
  have hn₀ : n₀ ∈ natSet := Nat.find_spec hne
  rcases hn₀ with ⟨i₀, hi₀, hcost₀⟩
  refine ⟨i₀, (S.isOptimal_iff_forall_le).mpr ⟨hi₀, fun j hj => ?_⟩⟩
  rcases hnat j with ⟨m, hm⟩
  have hle : n₀ ≤ m := Nat.find_min' hne ⟨j, hj, hm⟩
  rw [hcost₀, hm]
  exact_mod_cast hle

end ComplexitySystem

end CodeComplexity
