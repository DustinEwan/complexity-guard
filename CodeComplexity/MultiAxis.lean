module

public import CodeComplexity.Witness
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Multi-Axis (Pareto) Complexity and Complexity Shifting

Real software systems rarely have a single scalar complexity axis. For example, a SaaS
or systems architecture carries distinct complexity across:
* **Code / syntactic complexity**
* **Operational / deployment topology complexity** (YAML, K8s, Terraform, queues)
* **Runtime / resource complexity**
* **Cognitive / API complexity**

A single scalar `cost` allows **complexity shifting** (deleting 30 lines of clear code by
hiding complexity in opaque deployment config or runtime flags) to masquerade as
complexity reduction.

## Main Definitions & Theorems

* `MultiAxisSystem Impl Problem Axis`: Assigns a complexity vector `cost : Impl → Axis → NNReal`.
* `ParetoDominates j i`: `j` is no worse than `i` on *every* axis and strictly simpler
  on *at least one* axis.
* `scalarize w`: Collapses a multi-axis system into a standard `ComplexitySystem` using
  a team's policy weights `w : Axis → NNReal`.
* `paretoDominates_imp_strict_lt_all_pos_weights`: **Universal Soundness of Pareto
  Witnesses**—if `j` Pareto-dominates `i`, then `j` is a strictly simpler witness under
  *every* strictly positive weighting `w` (objective, weight-independent bloat).
* `tradeoff_not_pareto_and_weight_dependent`: **Complexity-Shifting Theorem**—if `j`
  improves axis `a₁` only by regressing axis `a₂`, then neither dominates the other,
  and strictly positive weight policies exist preferring *either* side. Moving along the
  Pareto frontier is therefore a **policy tradeoff**, never objective extrinsic elimination.
-/

@[expose] public section

open scoped ENNReal

namespace CodeComplexity

/-- A multi-axis complexity model assigning a vector of finite non-negative complexity
measurements across a finite set of axes (e.g., Code, Ops, Runtime, Cognitive). -/
structure MultiAxisSystem (Impl Problem Axis : Type*) [Fintype Axis] where
  Satisfies : Impl → Problem → Prop
  cost : Impl → Axis → NNReal

namespace MultiAxisSystem

variable {Impl Problem Axis : Type*} [Fintype Axis] (M : MultiAxisSystem Impl Problem Axis)

/-- Componentwise comparison: `j` is no more complex than `i` on every axis. -/
def CostLe (j i : Impl) : Prop :=
  ∀ a : Axis, M.cost j a ≤ M.cost i a

/-- **Pareto Dominance:** `j` strictly Pareto-dominates `i` iff `j` is no worse than `i`
on every axis and strictly simpler on at least one axis. -/
def ParetoDominates (j i : Impl) : Prop :=
  M.CostLe j i ∧ ∃ a : Axis, M.cost j a < M.cost i a

/-- An implementation `i` is **Pareto-optimal** for `P` if it satisfies `P` and no
faithful implementation strictly Pareto-dominates it. -/
def IsParetoOptimal (i : Impl) (P : Problem) : Prop :=
  M.Satisfies i P ∧ ¬ ∃ j, M.Satisfies j P ∧ M.ParetoDominates j i

/-- A constructive **Pareto Witness** proving `i` has objective, weight-independent
extrinsic complexity for `P`. -/
structure ParetoWitness (i : Impl) (P : Problem) where
  simpler : Impl
  faithful : M.Satisfies simpler P
  dominates : M.ParetoDominates simpler i

/-- A strictly positive axis-weighting policy (`∀ a, 0 < w a`). -/
def PosWeights (w : Axis → NNReal) : Prop :=
  ∀ a : Axis, 0 < w a

/-- Scalarize a `MultiAxisSystem` into a standard `ComplexitySystem` using policy
weights `w : Axis → NNReal`. -/
def scalarize (w : Axis → NNReal) : ComplexitySystem Impl Problem where
  Satisfies := M.Satisfies
  cost i := Finset.univ.sum fun a => w a * M.cost i a

theorem paretoDominates_irrefl (i : Impl) : ¬ M.ParetoDominates i i := by
  rintro ⟨_, a, ha⟩
  exact lt_irrefl _ ha

theorem paretoDominates_trans {k j i : Impl}
    (hkj : M.ParetoDominates k j) (hji : M.ParetoDominates j i) :
    M.ParetoDominates k i := by
  refine ⟨fun a => le_trans (hkj.1 a) (hji.1 a), ?_⟩
  rcases hkj.2 with ⟨a, ha⟩
  exact ⟨a, lt_of_lt_of_le ha (hji.1 a)⟩

/-- **Universal Soundness of Pareto Dominance:**
If `j` Pareto-dominates `i`, then under **every** strictly positive weighting policy `w`,
`j` has strictly lower scalarized cost than `i`. -/
theorem paretoDominates_imp_scalarize_lt {j i : Impl}
    (hdom : M.ParetoDominates j i) {w : Axis → NNReal} (hw : PosWeights w) :
    (M.scalarize w).cost j < (M.scalarize w).cost i := by
  rcases hdom with ⟨hle, a₀, ha₀⟩
  change (Finset.univ.sum fun a => w a * M.cost j a) <
         (Finset.univ.sum fun a => w a * M.cost i a)
  apply Finset.sum_lt_sum
  · intro a _
    exact mul_le_mul_of_nonneg_left (hle a) (zero_le)
  · refine ⟨a₀, Finset.mem_univ a₀, ?_⟩
    exact mul_lt_mul_of_pos_left ha₀ (hw a₀)

/-- Every `ParetoWitness` induces a certified `ExtrinsicWitness` under *every* strictly
positive policy weighting `w` (proving `0 < extrinsic i P` independently of weights). -/
def ParetoWitness.toScalarWitness {i : Impl} {P : Problem}
    (pw : M.ParetoWitness i P) {w : Axis → NNReal} (hw : PosWeights w) :
    (M.scalarize w).ExtrinsicWitness i P where
  simpler := pw.simpler
  faithful := pw.faithful
  cost_lt := M.paretoDominates_imp_scalarize_lt pw.dominates hw

/-- Any optimal implementation under *some* strictly positive weight policy is necessarily
Pareto-optimal (cannot be Pareto-dominated by any faithful implementation). -/
theorem isOptimal_scalarize_imp_isParetoOptimal {i : Impl} {P : Problem}
    {w : Axis → NNReal} (hw : PosWeights w)
    (hopt : (M.scalarize w).IsOptimal i P) :
    M.IsParetoOptimal i P := by
  have ⟨hsat, hmin⟩ := ((M.scalarize w).isOptimal_iff_forall_le).mp hopt
  refine ⟨hsat, ?_⟩
  rintro ⟨j, hj, hdom⟩
  have hlt := M.paretoDominates_imp_scalarize_lt hdom hw
  exact not_le_of_gt hlt (hmin j hj)

/-! ### Complexity Shifting (Tradeoffs Along the Pareto Frontier) -/

/-- **Complexity-Shifting Theorem:**
If `j` improves axis `a₁` (`cost j a₁ < cost i a₁`) only by regressing axis `a₂`
(`cost i a₂ < cost j a₂`), then:
1. Neither `j` nor `i` Pareto-dominates the other.
2. There exists a strictly positive weighting `w₁` under which `j` is strictly cheaper
   AND a strictly positive weighting `w₂` under which `i` is strictly cheaper!

Thus complexity shifting (e.g., shrinking code by inflating YAML/ops complexity) is
provably *not* objective extrinsic elimination—it is a policy-dependent tradeoff. -/
theorem complexity_shifting_is_policy_dependent [DecidableEq Axis]
    {i j : Impl} {a₁ a₂ : Axis}
    (h_imp : M.cost j a₁ < M.cost i a₁)
    (h_reg : M.cost i a₂ < M.cost j a₂) :
    ¬ M.ParetoDominates j i ∧
    ¬ M.ParetoDominates i j ∧
    (∃ w : Axis → NNReal, PosWeights w ∧ (M.scalarize w).cost j < (M.scalarize w).cost i) ∧
    (∃ w : Axis → NNReal, PosWeights w ∧ (M.scalarize w).cost i < (M.scalarize w).cost j) := by
  -- Helper: given any axis `a` where `cost x a < cost y a`, construct a strictly positive
  -- weight vector assigning large weight `K` to `a` and weight `1` to all other axes.
  have hex : ∀ x y : Impl, ∀ a : Axis, M.cost x a < M.cost y a →
      ∃ w : Axis → NNReal, PosWeights w ∧ (M.scalarize w).cost x < (M.scalarize w).cost y := by
    intro x y a hlt
    let S_other : NNReal := (Finset.univ.erase a).sum fun b => M.cost x b
    let gap : NNReal := M.cost y a - M.cost x a
    have hgap_pos : 0 < gap := tsub_pos_of_lt hlt
    -- Choose K > S_other / gap + 1 so K * gap > S_other
    let K : NNReal := S_other / gap + 1
    have hK_pos : 0 < K := add_pos_of_nonneg_of_pos zero_le one_pos
    let w : Axis → NNReal := fun b => if b = a then K else 1
    refine ⟨w, ?_, ?_⟩
    · intro b
      dsimp only [w]
      split_ifs
      · exact hK_pos
      · exact one_pos
    · change (Finset.univ.sum fun b => w b * M.cost x b) <
             (Finset.univ.sum fun b => w b * M.cost y b)
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a),
          ← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
      have hwa : w a = K := by simp [w]
      have hw_other_x :
          (Finset.univ.erase a).sum (fun b => w b * M.cost x b) = S_other := by
        apply Finset.sum_congr rfl
        intro b hb
        have hne : b ≠ a := (Finset.mem_erase.mp hb).1
        simp [w, hne]
      rw [hwa, hw_other_x]
      have hS_lt : S_other < K * gap := by
        dsimp only [K]
        rw [add_mul, one_mul, div_mul_cancel₀ _ (ne_of_gt hgap_pos)]
        exact lt_add_of_pos_right S_other hgap_pos
      have hgap_eq : M.cost x a + gap = M.cost y a := add_tsub_cancel_of_le (le_of_lt hlt)
      calc K * M.cost x a + S_other
          < K * M.cost x a + K * gap := add_lt_add_of_le_of_lt le_rfl hS_lt
        _ = K * (M.cost x a + gap) := (mul_add K _ _).symm
        _ = K * M.cost y a := by rw [hgap_eq]
        _ ≤ K * M.cost y a + (Finset.univ.erase a).sum (fun b => w b * M.cost y b) :=
              le_add_of_nonneg_right zero_le
  refine ⟨?_, ?_, hex j i a₁ h_imp, hex i j a₂ h_reg⟩
  · rintro ⟨hle, _⟩
    exact not_le_of_gt h_reg (hle a₂)
  · rintro ⟨hle, _⟩
    exact not_le_of_gt h_imp (hle a₁)

end MultiAxisSystem

end CodeComplexity
