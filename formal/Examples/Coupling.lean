module

public import CodeComplexity.Delta

/-!
# Example: Cross-Cutting Coupling & Strict Superadditivity

Exercises `CodeComplexity.ComplexitySystem.IsConjunction` from `CodeComplexity.Delta`
by exhibiting two requirements each solvable individually at cost `1`, whose conjunction
requires an interacting architecture of cost `3` (`I(P₁ ∧ P₂) = 3 > 1 + 1`).
-/

@[expose] public section

open scoped ENNReal

namespace CodeComplexity.Examples

inductive CoupledImpl
  | onlyA
  | onlyB
  | coupledAB
  deriving DecidableEq

inductive CoupledProblem
  | reqA
  | reqB
  | reqBoth
  deriving DecidableEq

def coupledSystem : ComplexitySystem CoupledImpl CoupledProblem where
  Satisfies
    | .onlyA, .reqA => True
    | .onlyB, .reqB => True
    | .coupledAB, _ => True
    | _, _ => False
  cost
    | .onlyA => 1
    | .onlyB => 1
    | .coupledAB => 3

theorem coupledSystem_isConjunction :
    coupledSystem.IsConjunction .reqA .reqB .reqBoth := by
  intro i
  cases i <;> simp [coupledSystem]

theorem coupledSystem_intrinsic_reqA : coupledSystem.intrinsic .reqA = 1 := by
  apply le_antisymm
  · exact coupledSystem.intrinsic_le_cost (i := .onlyA) (by simp [coupledSystem])
  · rw [coupledSystem.le_intrinsic_iff]
    intro i hi
    cases i <;> simp [coupledSystem] at hi ⊢

theorem coupledSystem_intrinsic_reqB : coupledSystem.intrinsic .reqB = 1 := by
  apply le_antisymm
  · exact coupledSystem.intrinsic_le_cost (i := .onlyB) (by simp [coupledSystem])
  · rw [coupledSystem.le_intrinsic_iff]
    intro i hi
    cases i <;> simp [coupledSystem] at hi ⊢

theorem coupledSystem_intrinsic_reqBoth : coupledSystem.intrinsic .reqBoth = 3 := by
  apply le_antisymm
  · exact coupledSystem.intrinsic_le_cost (i := .coupledAB) (by simp [coupledSystem])
  · rw [coupledSystem.le_intrinsic_iff]
    intro i hi
    cases i <;> simp [coupledSystem] at hi ⊢

/-- Strict superadditivity witness: coupling makes `I(P₁ ∧ P₂) > I(P₁) + I(P₂)`. -/
theorem exists_strict_superadditive_conjunction :
    coupledSystem.intrinsic .reqA + coupledSystem.intrinsic .reqB <
      coupledSystem.intrinsic .reqBoth := by
  rw [coupledSystem_intrinsic_reqA, coupledSystem_intrinsic_reqB,
    coupledSystem_intrinsic_reqBoth]
  norm_num

end CodeComplexity.Examples
