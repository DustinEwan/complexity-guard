module

public import CodeComplexity.Models.StateMachine

/-!
# Example: Redundant Reachable States (Bisimulation Quotient Certificate)

Exercises `checkQuotientCert` and `checkQuotientCert_sound` from
`CodeComplexity.Models.StateMachine` on a 4-state service where all 4 states are
reachable (invisible to dead-code elimination), yet collapsing `{0, 2}` and `{1, 3}`
preserves exact behavior on all infinite input traces and certifies `2` extrinsic states.
-/

@[expose] public section

open scoped ENNReal
open CodeComplexity.Models

namespace CodeComplexity.Examples

def bloatedToggle : Moore Bool Bool where
  states := 3 -- 4 states: 0, 1, 2, 3
  init := ⟨0, by decide⟩
  step q x :=
    if x then ⟨(q.val + 1) % 4, Nat.mod_lt _ (by decide)⟩ else q
  out q := q.val % 2 == 0

def minimalToggle : Moore Bool Bool where
  states := 1 -- 2 states: 0, 1
  init := ⟨0, by decide⟩
  step q x :=
    if x then ⟨(q.val + 1) % 2, Nat.mod_lt _ (by decide)⟩ else q
  out q := q.val % 2 == 0

def toggleProj : Fin 4 → Fin 2 :=
  fun q => ⟨q.val % 2, Nat.mod_lt _ (by decide)⟩

theorem bloatedToggle_cert_valid :
    checkQuotientCert bloatedToggle minimalToggle toggleProj = true := by
  decide

theorem bloatedToggle_has_extrinsic_states :
    (2 : ℝ≥0∞) ≤ (mooreSystem Bool Bool).internalExtrinsic Moore.behavior bloatedToggle := by
  have h := (checkQuotientCert_sound bloatedToggle_cert_valid).2
  simpa [bloatedToggle, minimalToggle] using h

end CodeComplexity.Examples
