module

public import CodeComplexity.Models.Architecture

/-!
# Example: Hexagonal Port Protection, Cargo-Cult Mirror Detection, and Leaky Firewalls

Exercises `CodeComplexity.Models.Architecture`:
1. `justifiedHexagonalGraph`: Deep, stable `BookRepository` port hiding a wide, volatile
   Postgres driver—`inlinePortReduction` provably refuses to flag it.
2. `cargoCultMirrorGraph`: Shallow 1:1 mirror interface over a stable helper—the *same*
   detector flags it and certifies `14` units of extrinsic complexity.
3. `encapsulating_stops_volatility` vs `leaky_propagates_volatility`: Contrasts an
   encapsulating boundary against a leaky wrapper using `propagatedVolatility`.
-/

@[expose] public section

open scoped ENNReal
open CodeComplexity.Models

namespace CodeComplexity.Examples

def justifiedHexagonalGraph : ArchGraph where
  nodes := {1, 2, 3, 10, 99}
  deps
    | 1 => {99}
    | 2 => {99}
    | 3 => {99}
    | 99 => {10}
    | _ => ∅
  role
    | 99 => .port
    | _ => .concrete
  implCost
    | 99 => 4   -- Port ceremony
    | _ => 5    -- Concrete module body
  surface
    | 99 => 2   -- Narrow domain interface
    | 10 => 20  -- Wide messy Postgres driver surface
    | _ => 1
  volatility
    | 99 => 0   -- Stable domain contract
    | 10 => 5   -- Volatile driver/schema
    | _ => 0
  roots := {1, 2, 3}

def cargoCultMirrorGraph : ArchGraph where
  nodes := {1, 2, 10, 99}
  deps
    | 1 => {99}
    | 2 => {99}
    | 99 => {10}
    | _ => ∅
  role
    | 99 => .port
    | _ => .concrete
  implCost
    | 99 => 4   -- Mirror interface boilerplate
    | _ => 5
  surface
    | 99 => 10  -- Shallow 1:1 mirror (no information hiding!)
    | 10 => 10
    | _ => 1
  volatility
    | _ => 0    -- Stable dependency (no volatility to isolate!)
  roots := {1, 2}

theorem justifiedHexagonal_cost : justifiedHexagonalGraph.archCost = 55 := by decide
theorem justifiedHexagonal_inlined_cost :
    (justifiedHexagonalGraph.inlinePort 99).archCost = 95 := by decide

theorem justifiedHexagonal_is_protected :
    (inlinePortReduction 99).apply justifiedHexagonalGraph = none :=
  inlinePortReduction_protects_justified (by
    rw [justifiedHexagonal_cost, justifiedHexagonal_inlined_cost]
    omega)

theorem cargoCultMirror_cost : cargoCultMirrorGraph.archCost = 49 := by decide
theorem cargoCultMirror_inlined_cost :
    (cargoCultMirrorGraph.inlinePort 99).archCost = 35 := by decide

theorem cargoCultMirror_is_flagged :
    (inlinePortReduction 99).apply cargoCultMirrorGraph =
      some (cargoCultMirrorGraph.inlinePort 99) := by
  have hcond : shouldInlinePort cargoCultMirrorGraph 99 = true := by decide
  change (if shouldInlinePort cargoCultMirrorGraph 99 then
    some (cargoCultMirrorGraph.inlinePort 99) else none) =
    some (cargoCultMirrorGraph.inlinePort 99)
  simp [hcond]

theorem cargoCultMirror_extrinsic_certified {P : ArchSpec}
    (hsat : archSystem.Satisfies cargoCultMirrorGraph P) :
    (14 : ℝ≥0∞) ≤ archSystem.extrinsic cargoCultMirrorGraph P := by
  have hzero := ((inlinePortReduction 99).zero_false_positives
    cargoCultMirror_is_flagged (archSystem_respects_capabilities P) hsat).1
  have hcost : archSystem.cost cargoCultMirrorGraph -
      archSystem.cost (cargoCultMirrorGraph.inlinePort 99) = (14 : NNReal) := by
    change (cargoCultMirrorGraph.archCost : NNReal) -
      ((cargoCultMirrorGraph.inlinePort 99).archCost : NNReal) = 14
    rw [cargoCultMirror_cost, cargoCultMirror_inlined_cost]
    push_cast
    apply add_left_cancel (a := (35 : NNReal))
    rw [add_tsub_cancel_of_le (by norm_num)]
    norm_num
  rw [hcost] at hzero
  simpa using hzero

/-- Encapsulating port (`leaky 99 = false`) blocks Postgres volatility (`5`), keeping
port `99`'s propagated volatility at `0`; a leaky wrapper (`leaky 99 = true`) propagates
at least `5` upward to all consumers. -/
theorem encapsulating_vs_leaky_port :
    propagatedVolatility justifiedHexagonalGraph (fun _ => false) 99 = 0 ∧
    5 ≤ propagatedVolatility justifiedHexagonalGraph (fun u => u == 99) 99 := by
  constructor
  · exact propagatedVolatility_encapsulated justifiedHexagonalGraph (fun _ => false) rfl
  · have h := propagatedVolatility_leaky_ge justifiedHexagonalGraph (fun u => u == 99)
      (u := 99) (v := 10) (by decide) (by decide)
    simpa [justifiedHexagonalGraph] using h

end CodeComplexity.Examples
