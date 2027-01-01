module

public import CodeComplexity.Scheduling

/-!
# Example: Why Smallest-First Fails While Bottom-Up Is Zero-Rework Optimal

Concrete 3-module counterexample directly modeling the brownfield spillover traces observed
in real monorepo adoption:

* `leaf` (`L0`, e.g., `login.go` or `internal/jsstring`): shared foundation with 2 findings
  (`deps = ∅`).
* `service` (`L1`, e.g., `coding/extension` or `tui`): caller with 1 finding (`deps = {leaf}`).
* `testSuite` (`L2` / `test`, e.g., `test/extension-conformance`): test suite with 1 finding
  (`deps = {leaf, service}`).

## Theorems Proved

1. `bottom_up_stabilizes_in_three_passes`:
   The bottom-up schedule `[leaf, service, testSuite]` (induced by `layer : L0 < L1 < L2`)
   stabilizes all 3 nodes in **3 passes (`rework = 0`)**.
2. `smallest_first_destabilizes_caller_and_test`:
   Cleaning smallest domains first (`[testSuite, service, leaf]`) initially stabilizes
   `testSuite` and `service` against monolithic `leaf`, but splitting `leaf` last
   **invalidates both** (`¬ stable ... service ∧ ¬ stable ... testSuite`).
3. `smallest_first_repair_strictly_worse_than_bottom_up`:
   Completing stabilization after a smallest-first start requires revisiting `service` and
   `testSuite` (`rework = 2 > 0`), proving size-first scheduling is strictly suboptimal.
-/

@[expose] public section

namespace Examples.BottomUpOptimality

open CodeComplexity.Scheduling

/-- Three-layer codebase: `leaf` (L0) ← `service` (L1) ← `testSuite` (L2 / test). -/
inductive ModId
  | leaf
  | service
  | testSuite
  deriving DecidableEq, Repr

/-- Local partition state of a module: either unsplit, cleaned against a monolithic
dependency, or cleaned against the final split dependency boundary. -/
inductive PartitionState
  | unsplit
  | alignedWithMonolithic
  | alignedWithSplit
  deriving DecidableEq, Repr

/-- Dependency graph: `service → leaf` and `testSuite → {leaf, service}`. -/
def exampleGraph : DepGraph ModId where
  nodes := {ModId.leaf, ModId.service, ModId.testSuite}
  deps
    | .leaf => ∅
    | .service => {.leaf}
    | .testSuite => {.leaf, .service}

/-- Exact bottom-up DAG layer (`L0`, `L1`, `L2`). -/
def exampleLayer : ModId → ℕ
  | .leaf => 0
  | .service => 1
  | .testSuite => 2

/-- Finding counts where `leaf` is larger than both `service` and `testSuite`, tempting
a smallest-first scheduler to invert the dependency DAG. -/
def initialFindingCount : ModId → ℕ
  | .leaf => 2
  | .service => 1
  | .testSuite => 1

/-- Target state needed for node `u` to be locally stable given current dependency states `σ`:
* `leaf` is stable once split (`alignedWithSplit`).
* `service` is stable when its partition matches `leaf`'s current boundary.
* `testSuite` is stable when its partition matches both `leaf` and `service`. -/
def targetState (σ : ModId → PartitionState) : ModId → PartitionState
  | .leaf => .alignedWithSplit
  | .service =>
    if σ .leaf == .alignedWithSplit then .alignedWithSplit else .alignedWithMonolithic
  | .testSuite =>
    if σ .leaf == .alignedWithSplit || σ .service == .alignedWithSplit then
      .alignedWithSplit
    else
      .alignedWithMonolithic

/-- Concrete `StabilizationModel` satisfying exact dependency locality. -/
def exampleModel : StabilizationModel exampleGraph PartitionState where
  stable σ u := σ u = targetState σ u
  stabilize σ v u := if u = v then targetState σ v else σ u
  stabilize_makes_stable σ v := by
    cases v <;> simp [targetState]
  stabilize_other σ v u hne := by
    simp [hne]
  stable_local σ₁ σ₂ u hself hdeps := by
    cases u with
    | leaf =>
      simp [targetState, hself]
    | service =>
      have hleaf : σ₁ .leaf = σ₂ .leaf := hdeps .leaf (by simp [exampleGraph])
      simp [targetState, hself, hleaf]
    | testSuite =>
      have hleaf : σ₁ .leaf = σ₂ .leaf := hdeps .leaf (by simp [exampleGraph])
      have hsvc : σ₁ .service = σ₂ .service := hdeps .service (by simp [exampleGraph])
      simp [targetState, hself, hleaf, hsvc]

def initialConfig : ModId → PartitionState := fun _ => .unsplit

def bottomUpOrder : List ModId := [.leaf, .service, .testSuite]
def smallestFirstOrder : List ModId := [.testSuite, .service, .leaf]
def smallestFirstRepaired : List ModId := [.testSuite, .service, .leaf, .service, .testSuite]

theorem layer_strictly_monotone :
    ∀ u v, v ∈ exampleGraph.deps u → exampleLayer v < exampleLayer u := by
  intro u v hv
  cases u <;> cases v <;> simp [exampleGraph, exampleLayer] at hv ⊢

theorem bottomUpOrder_is_valid : exampleGraph.IsBottomUpSchedule bottomUpOrder := by
  refine ⟨by decide, ?_, ?_⟩
  · intro v
    cases v <;> simp [bottomUpOrder, exampleGraph]
  · apply sorted_by_layer_respects_bottom_up exampleGraph exampleLayer layer_strictly_monotone
    decide

/-- **Bottom-Up Achieves Global Stability with Zero Rework (3 passes):** -/
theorem bottom_up_stabilizes_in_three_passes :
    exampleGraph.rework bottomUpOrder = 0 ∧
    bottomUpOrder.length = 3 ∧
    ∀ u ∈ exampleGraph.nodes,
      exampleModel.stable (exampleModel.runSchedule initialConfig bottomUpOrder) u := by
  have h := exampleModel.bottom_up_schedule_zero_rework initialConfig bottomUpOrder_is_valid
  exact ⟨h.1, rfl, h.2⟩

/-- **Smallest-First Destabilizes Already-Cleaned Callers & Tests:**
Cleaning `testSuite` and `service` (1 finding each) before `leaf` (2 findings) leaves both
`service` and `testSuite` **unstable** once `leaf` splits! -/
theorem smallest_first_destabilizes_caller_and_test :
    let final := exampleModel.runSchedule initialConfig smallestFirstOrder
    exampleModel.stable final .leaf ∧
    ¬ exampleModel.stable final .service ∧
    ¬ exampleModel.stable final .testSuite := by
  simp [exampleModel, StabilizationModel.runSchedule, smallestFirstOrder, initialConfig, targetState]

/-- **Smallest-First Repair Incurs Strictly Positive Rework (`2 > 0`):** -/
theorem smallest_first_repair_strictly_worse_than_bottom_up :
    (∀ u ∈ exampleGraph.nodes,
      exampleModel.stable (exampleModel.runSchedule initialConfig smallestFirstRepaired) u) ∧
    exampleGraph.rework bottomUpOrder < exampleGraph.rework smallestFirstRepaired := by
  constructor
  · intro u _
    cases u <;>
      simp [exampleModel, StabilizationModel.runSchedule, smallestFirstRepaired, initialConfig,
        targetState]
  · decide

end Examples.BottomUpOptimality
