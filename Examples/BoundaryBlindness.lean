module

public import CodeComplexity.Refinement

/-!
# Example: Boundary Blindness (Protecting Systems SIMD & Aerospace TMR Redundancy)

Exercises `UpwardClosed`, `RefinementWitness`, and `prodBoundary` from
`CodeComplexity.Refinement`:
* A functional-only boundary `obsFunc` is blind to latency/fault-tolerance requirements,
  allowing a witness that breaks a globally optimal implementation (`fastRedundant`).
* Enriching the boundary to `prodBoundary obsFunc obsSLA` makes the true spec upward-closed
  and drives `refinementInternalExtrinsic` of `fastRedundant` to `0`.
-/

@[expose] public section

open scoped ENNReal
open CodeComplexity.ComplexitySystem

namespace CodeComplexity.Examples

inductive PerfImpl
  | singleSlow
  | fastRedundant
  deriving DecidableEq

/-- Functional-only observation boundary (blind to latency / fault-tolerance). -/
def obsFunc : PerfImpl → Unit := fun _ => ()

/-- Non-functional SLA/reliability observable (`false ≤ true` in `Bool`). -/
def obsSLA : PerfImpl → Bool
  | .singleSlow => false
  | .fastRedundant => true

def perfSystem : ComplexitySystem PerfImpl Unit where
  Satisfies i _ := obsSLA i = true
  cost
    | .singleSlow => 2
    | .fastRedundant => 5

/-- Under the incomplete boundary `obsFunc`, a valid `RefinementWitness` falsely flags
`fastRedundant` as replaceable by `singleSlow`. -/
def blindWitness : perfSystem.RefinementWitness obsFunc .fastRedundant where
  simpler := .singleSlow
  refinesBehavior := le_rfl
  cost_lt := by
    change (2 : NNReal) < 5
    norm_num

/-- Omitting non-functional observables breaks soundness: `fastRedundant` is optimal,
yet `blindWitness.simpler` violates the spec. -/
theorem boundary_blindness_breaks_spec :
    perfSystem.IsOptimal .fastRedundant () ∧
    ¬ perfSystem.Satisfies blindWitness.simpler () ∧
    ¬ perfSystem.UpwardClosed obsFunc () := by
  refine ⟨?_, ?_, ?_⟩
  · rw [perfSystem.isOptimal_iff_forall_le]
    refine ⟨by simp [perfSystem, obsSLA], fun j hj => ?_⟩
    cases j <;> simp [perfSystem, obsSLA] at hj ⊢
  · simp [perfSystem, blindWitness, obsSLA]
  · intro hup
    have hbad := hup .fastRedundant .singleSlow le_rfl (by simp [perfSystem, obsSLA])
    simp [perfSystem, obsSLA] at hbad

/-- Enriching the boundary to `obsFunc × obsSLA` restores `UpwardClosed` and protects
`fastRedundant` completely (`refinementInternalExtrinsic = 0`). -/
theorem enriched_boundary_protects_fastRedundant :
    perfSystem.UpwardClosed (prodBoundary obsFunc obsSLA) () ∧
    perfSystem.refinementInternalExtrinsic (prodBoundary obsFunc obsSLA) .fastRedundant = 0 := by
  constructor
  · intro i j hij hsat
    have hbool : obsSLA i ≤ obsSLA j := hij.2
    cases i <;> cases j <;> simp [perfSystem, obsSLA] at hsat hbool ⊢
    exact absurd hbool (by decide)
  · unfold refinementInternalExtrinsic
    rw [tsub_eq_zero_iff_le, perfSystem.le_refinementIntrinsic_iff]
    intro j hj
    have hbool : obsSLA .fastRedundant ≤ obsSLA j := hj.2
    cases j <;> simp [perfSystem, obsSLA] at hbool ⊢
    exact absurd hbool (by decide)

end CodeComplexity.Examples
