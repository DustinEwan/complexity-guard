module

public import CodeComplexity.Models.CallGraph
public import CodeComplexity.Models.Cohesion
public import Mathlib.Data.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Model 6: Stratified Verification Graphs, Co-Located Tests, and Test Suite Cohesion

How should a complexity analyzer treat **tests** (`tests/`, `*.test.ts`, `*_test.go`,
`test_*.py`, and co-located Rust `#[cfg(test)] mod tests`) without breaking dead-code
soundness, punishing co-located unit tests, or shredding cohesive test files into
one-test-per-file?

This module derives the complete formal answer from our existing `CodeGraph` and
`PartitionGraph` primitives—with zero ad-hoc heuristics:

## Part 1: Stratified Production + Verification (`StratifiedSystem`)
* **Dead-Production Non-Rescue (`stratified_prod_reach_invariant`):**
  Production reachability is evaluated strictly on the production stratum (`prod.nodes`,
  `prod.roots`). Under stratification (no production → test edges), test edges into
  production code *never* rescue dead production modules.
* **Why Naive Root-Union Breaks Soundness (`naive_union_roots_false_rescue`):**
  Treating test files as ordinary production roots causes dead production modules tested
  only by unit tests to look falsely reachable.
* **Certified Dead & Orphaned Test Pruning (`pruneTestsReduction`):**
  Unreachable test helpers AND orphaned test roots (whose entire exercised production
  footprint is dead, along with helpers reachable only from them) are provably extrinsic
  complexity via `SoundReduction` with zero false positives.

## Part 2: Co-Location vs. Forced Separation (`TestColocationScenario`)
* **Co-Located Unit Tests Strictly Dominate Forced Extraction
  (`separatedCost_eq_colocated_add_overhead`, `colocated_unit_tests_dominate_separation`):**
  For a cohesive module `M` and unit tests `T_M` verifying `M`, forcing `T_M` into a
  separate file eliminates zero cross-contamination while adding `boundaryCeremony`,
  `testCutCost`, and `consumers * widenedSurface` (if private internals must be exposed).

## Part 3: Subject-Induced Test Cohesion (`TestSuiteGraph`)
* Unlike production call chains, sibling unit tests `t₁, t₂` rarely call each other; they
  are related through the **production subjects** they verify (`effectiveSubject`).
* **Cohesive Test Files & Co-Located Unit Tests Never Split
  (`cohesive_unit_test_suite_never_splits`):**
  When all items in a file share a single subject `s₀` (whether 50 unit tests of `foo` or
  `foo` plus its co-located `#[cfg(test)]` suite), `coLocationSaved = 0` for *every*
  partition—so splitting can never reduce cost.
* **Hub-Filtered Kitchen-Sink Test Splitting
  (`disjoint_specific_subjects_unrelated_despite_hub`, `kitchen_sink_test_suite_splits_iff`):**
  When a monolithic test file (`tests/end_to_end.rs`) tests disjoint specific subsystems
  (`mcp`, `lean_verify`, `cache`, `policy_ops`, …) even while sharing universal harness or
  orchestrator hubs (`extract_repo`, `engine::analyze`, `TempDir`), `effectiveSubject`
  separates their specific subjects and `PartitionGraph` certifies a strict cost reduction
  when `ceremonyCost + hubCut < interGroupCrossContamination`.
-/

@[expose] public section

open scoped ENNReal

namespace CodeComplexity.Models

/-! ### Part 1: Stratified Production and Verification Graph -/

/-- A two-stratum codebase separating production modules (`prod`) from verification/test
modules (`tests`), connected solely by one-way verification edges `verifies : ℕ → Finset ℕ`
from test nodes to production nodes. -/
structure StratifiedSystem where
  /-- Production dependency graph (`prod.nodes`, `prod.deps`, `prod.roots`). -/
  prod : CodeGraph
  /-- Test/verification dependency graph (`tests.nodes`, `tests.deps`, `tests.roots`). -/
  tests : CodeGraph
  /-- Verification edges: `p ∈ verifies t` means test node `t` exercises production node `p`. -/
  verifies : ℕ → Finset ℕ
  /-- Production and test strata are node-disjoint. -/
  hdisj : Disjoint prod.nodes tests.nodes

namespace StratifiedSystem

/-- Combined code graph retaining ONLY production roots inside `prod.nodes`, with
production edges strictly stratified (no production → test dependency leaks). -/
def combinedProdRooted (S : StratifiedSystem) : CodeGraph where
  nodes := S.prod.nodes ∪ S.tests.nodes
  deps := fun u =>
    if u ∈ S.prod.nodes then S.prod.deps u ∩ S.prod.nodes
    else S.tests.deps u ∪ S.verifies u
  weight := fun u =>
    if u ∈ S.prod.nodes then S.prod.weight u else S.tests.weight u
  roots := S.prod.roots ∩ S.prod.nodes

/-- Naive unstratified graph that unions production roots AND test roots together. -/
def naiveUnionRoots (S : StratifiedSystem) : CodeGraph where
  nodes := S.prod.nodes ∪ S.tests.nodes
  deps := fun u =>
    if u ∈ S.prod.nodes then S.prod.deps u ∩ S.prod.nodes
    else S.tests.deps u ∪ S.verifies u
  weight := fun u =>
    if u ∈ S.prod.nodes then S.prod.weight u else S.tests.weight u
  roots := S.prod.roots ∪ S.tests.roots

private theorem combinedProdRooted_stepReach (S : StratifiedSystem) {T : Finset ℕ}
    (hT : T ⊆ S.prod.nodes) :
    S.combinedProdRooted.stepReach T = S.prod.stepReach T := by
  ext x
  simp only [CodeGraph.stepReach, combinedProdRooted, Finset.mem_union, Finset.mem_biUnion,
    Finset.mem_inter]
  constructor
  · rintro (hx | ⟨u, hu, hdep, _⟩)
    · exact Or.inl hx
    · have huP : u ∈ S.prod.nodes := hT hu
      simp only [huP, ↓reduceIte, Finset.mem_inter] at hdep
      exact Or.inr ⟨u, hu, hdep.1, hdep.2⟩
  · rintro (hx | ⟨u, hu, hdep, hxP⟩)
    · exact Or.inl hx
    · have huP : u ∈ S.prod.nodes := hT hu
      refine Or.inr ⟨u, hu, ?_, Or.inl hxP⟩
      simp [huP, hdep, hxP]

private theorem combinedProdRooted_reachSteps (S : StratifiedSystem) :
    ∀ k, S.combinedProdRooted.reachSteps k = S.prod.reachSteps k
  | 0 => by
    ext x
    simp only [CodeGraph.reachSteps, combinedProdRooted, Finset.mem_inter, Finset.mem_union]
    tauto
  | k + 1 => by
    rw [CodeGraph.reachSteps, CodeGraph.reachSteps, S.combinedProdRooted_reachSteps k]
    exact S.combinedProdRooted_stepReach (S.prod.reachSteps_subset_nodes k)

/-- **Dead-Production Non-Rescue Theorem:**
Under stratification (no production → test edges), production reachability in the combined
graph equals `S.prod.reachable` identically—test nodes and `verifies` edges *never* rescue
dead production modules! -/
theorem stratified_prod_reach_invariant (S : StratifiedSystem) :
    S.combinedProdRooted.reachable = S.prod.reachable := by
  unfold CodeGraph.reachable
  rw [S.combinedProdRooted_reachSteps]
  have hle : S.prod.nodes.card ≤ (S.prod.nodes ∪ S.tests.nodes).card :=
    Finset.card_le_card Finset.subset_union_left
  have hsub : (S.prod.nodes ∪ S.tests.nodes).card =
      S.prod.nodes.card + ((S.prod.nodes ∪ S.tests.nodes).card - S.prod.nodes.card) := by
    omega
  change S.prod.reachSteps (S.prod.nodes ∪ S.tests.nodes).card = S.prod.reachSteps S.prod.nodes.card
  rw [hsub]
  exact S.prod.reachSteps_fixed_of_eq S.prod.reachSteps_fixed_at_card _

/-- **Why Naive Unstratified Root-Union Breaks Dead-Code Soundness:**
If test roots are unioned into production roots (`naiveUnionRoots`), any dead production
module `d` (`d ∈ S.prod.nodes`, `d ∉ S.prod.reachable`) verified by a test root `t`
becomes falsely reachable in `naiveUnionRoots`! -/
theorem naive_union_roots_false_rescue (S : StratifiedSystem) {t d : ℕ}
    (ht_root : t ∈ S.tests.roots)
    (ht_node : t ∈ S.tests.nodes)
    (hd_node : d ∈ S.prod.nodes)
    (hd_ver : d ∈ S.verifies t) :
    d ∈ S.naiveUnionRoots.reachable := by
  have ht_not_prod : t ∉ S.prod.nodes :=
    Finset.disjoint_right.mp S.hdisj ht_node
  have ht_reach : t ∈ S.naiveUnionRoots.reachable := by
    apply S.naiveUnionRoots.roots_inter_subset_reachable
    simp only [naiveUnionRoots, Finset.mem_inter, Finset.mem_union]
    exact ⟨Or.inr ht_root, Or.inr ht_node⟩
  apply S.naiveUnionRoots.dep_mem_reachable ht_reach
  · simp only [naiveUnionRoots, ht_not_prod, ↓reduceIte, Finset.mem_union]
    exact Or.inr hd_ver
  · simp only [naiveUnionRoots, Finset.mem_union]
    exact Or.inl hd_node

/-! #### Certified Dead Test Helper and Orphaned Test Pruning -/

/-- Test-stratum subgraph rooted at a single test root `r`. -/
def testGraphFrom (S : StratifiedSystem) (r : ℕ) : CodeGraph where
  nodes := S.tests.nodes
  deps := S.tests.deps
  weight := S.tests.weight
  roots := {r}

/-- All production nodes exercised by test root `r` or any test helper reachable from `r`. -/
def exercisedProd (S : StratifiedSystem) (r : ℕ) : Finset ℕ :=
  (S.testGraphFrom r).reachable.biUnion (fun u => S.verifies u ∩ S.prod.nodes)

/-- A test root `r` is **orphaned** iff it exercises at least one production node, yet
*every* production node it exercises is dead (`∉ S.prod.reachable`). -/
def isOrphanedTestRoot (S : StratifiedSystem) (r : ℕ) : Bool :=
  decide ((S.exercisedProd r).Nonempty ∧ Disjoint (S.exercisedProd r) S.prod.reachable)

/-- Active (non-orphaned) test roots in `S.tests`. -/
def liveTestRoots (S : StratifiedSystem) : Finset ℕ :=
  (S.tests.roots ∩ S.tests.nodes).filter (fun r => !S.isOrphanedTestRoot r)

/-- Test graph restricted to non-orphaned test roots (used to compute live test nodes,
automatically pruning unreachable test helpers AND helpers reachable only from orphaned tests). -/
def activeTestGraph (S : StratifiedSystem) : CodeGraph where
  nodes := S.tests.nodes
  deps := S.tests.deps
  weight := S.tests.weight
  roots := S.liveTestRoots

/-- All live test nodes: reachable from a non-orphaned test root. -/
def liveTestNodes (S : StratifiedSystem) : Finset ℕ :=
  S.activeTestGraph.reachable

theorem liveTestNodes_subset (S : StratifiedSystem) :
    S.liveTestNodes ⊆ S.tests.nodes :=
  S.activeTestGraph.reachable_subset_nodes

/-- Total complexity across production and test strata. -/
def totalCost (S : StratifiedSystem) : ℕ :=
  S.prod.totalWeight + S.tests.totalWeight

/-- Prune dead test helpers, orphaned test roots, and helpers used exclusively by orphaned
tests, while leaving the production stratum completely untouched. -/
def pruneTests (S : StratifiedSystem) : StratifiedSystem where
  prod := S.prod
  tests := {
    nodes := S.liveTestNodes
    deps := S.tests.deps
    weight := S.tests.weight
    roots := S.liveTestRoots
  }
  verifies := S.verifies
  hdisj := Disjoint.mono_right S.liveTestNodes_subset S.hdisj

/-- Observable behavior of a `StratifiedSystem`:
1. Production reachable subgraph (`prod.reachable` + edges/weights on reachable prod nodes), and
2. The live verification contract (`liveTestRoots` and the live test nodes supporting them). -/
structure StratifiedObs where
  prodReach : Finset ℕ
  liveRoots : Finset ℕ
  liveTests : Finset ℕ

/-- Extract the observable production + live verification boundary of `S`. -/
def observeStratified (S : StratifiedSystem) : StratifiedObs where
  prodReach := S.prod.reachable
  liveRoots := S.liveTestRoots
  liveTests := S.liveTestNodes

private theorem testGraphFrom_subset_liveTestNodes (S : StratifiedSystem) {r : ℕ}
    (hr : r ∈ S.liveTestRoots) :
    ∀ k, (S.testGraphFrom r).reachSteps k ⊆ S.activeTestGraph.reachSteps k
  | 0 => by
    intro x hx
    simp only [CodeGraph.reachSteps, testGraphFrom, activeTestGraph, Finset.mem_inter,
      Finset.mem_singleton] at hx ⊢
    rcases hx with ⟨rfl, hxnode⟩
    exact ⟨hr, hxnode⟩
  | k + 1 => by
    intro x hx
    have ih := S.testGraphFrom_subset_liveTestNodes hr k
    simp only [CodeGraph.reachSteps, CodeGraph.stepReach, testGraphFrom, activeTestGraph,
      Finset.mem_union, Finset.mem_biUnion, Finset.mem_inter] at hx ⊢
    rcases hx with hx | ⟨u, hu, hdep, hxnode⟩
    · exact Or.inl (ih hx)
    · exact Or.inr ⟨u, ih hu, hdep, hxnode⟩

private theorem testGraphFrom_reachable_subset_liveTestNodes (S : StratifiedSystem) {r : ℕ}
    (hr : r ∈ S.liveTestRoots) :
    (S.testGraphFrom r).reachable ⊆ S.liveTestNodes := by
  exact S.testGraphFrom_subset_liveTestNodes hr S.tests.nodes.card

private theorem pruneTests_testGraphFrom_reachSteps (S : StratifiedSystem) {r : ℕ}
    (hr : r ∈ S.liveTestRoots) :
    ∀ k, (S.pruneTests.testGraphFrom r).reachSteps k = (S.testGraphFrom r).reachSteps k
  | 0 => by
    have hsub := S.testGraphFrom_reachable_subset_liveTestNodes hr
    have hr_node : r ∈ S.tests.nodes := (Finset.mem_inter.mp (Finset.mem_filter.mp hr).1).2
    have hr_live : r ∈ S.liveTestNodes := by
      apply S.activeTestGraph.roots_inter_subset_reachable
      exact Finset.mem_inter.mpr ⟨hr, hr_node⟩
    ext x
    simp only [CodeGraph.reachSteps, pruneTests, testGraphFrom, Finset.mem_inter,
      Finset.mem_singleton]
    constructor
    · rintro ⟨rfl, _⟩; exact ⟨rfl, hr_node⟩
    · rintro ⟨rfl, _⟩; exact ⟨rfl, hr_live⟩
  | k + 1 => by
    have ih := S.pruneTests_testGraphFrom_reachSteps hr k
    rw [CodeGraph.reachSteps, CodeGraph.reachSteps, ih]
    ext x
    simp only [CodeGraph.stepReach, pruneTests, testGraphFrom, Finset.mem_union,
      Finset.mem_biUnion, Finset.mem_inter]
    constructor
    · rintro (hx | ⟨u, hu, hdep, hx_live⟩)
      · exact Or.inl hx
      · exact Or.inr ⟨u, hu, hdep, S.liveTestNodes_subset hx_live⟩
    · rintro (hx | ⟨u, hu, hdep, hx_node⟩)
      · exact Or.inl hx
      · have hu_reach : u ∈ (S.testGraphFrom r).reachable := by
          have hstep : (S.testGraphFrom r).reachSteps k ⊆ (S.testGraphFrom r).reachable := by
            by_cases hk : k ≤ (S.testGraphFrom r).nodes.card
            · exact (S.testGraphFrom r).reachSteps_le_mono hk
            · have hge : (S.testGraphFrom r).nodes.card ≤ k := le_of_not_ge hk
              have hfix := (S.testGraphFrom r).reachSteps_fixed_of_eq
                (S.testGraphFrom r).reachSteps_fixed_at_card (k - (S.testGraphFrom r).nodes.card)
              rw [Nat.add_sub_of_le hge] at hfix
              intro y hy
              rw [hfix] at hy
              exact hy
          exact hstep hu
        have hu_live : u ∈ S.liveTestNodes :=
          S.testGraphFrom_reachable_subset_liveTestNodes hr hu_reach
        have hx_live : x ∈ S.liveTestNodes :=
          S.activeTestGraph.dep_mem_reachable hu_live hdep hx_node
        exact Or.inr ⟨u, hu, hdep, hx_live⟩

private theorem pruneTests_exercisedProd_eq (S : StratifiedSystem) {r : ℕ}
    (hr : r ∈ S.liveTestRoots) :
    S.pruneTests.exercisedProd r = S.exercisedProd r := by
  unfold exercisedProd
  have hreach_eq : (S.pruneTests.testGraphFrom r).reachable = (S.testGraphFrom r).reachable := by
    unfold CodeGraph.reachable
    rw [S.pruneTests_testGraphFrom_reachSteps hr]
    change (S.testGraphFrom r).reachSteps S.liveTestNodes.card =
      (S.testGraphFrom r).reachSteps S.tests.nodes.card
    have hle : S.liveTestNodes.card ≤ S.tests.nodes.card :=
      Finset.card_le_card S.liveTestNodes_subset
    apply Finset.Subset.antisymm
    · exact (S.testGraphFrom r).reachSteps_le_mono hle
    · -- Every node reachable from `r` in `S.testGraphFrom r` lies inside `S.liveTestNodes`,
      -- so `S.pruneTests.testGraphFrom r` fixes by `S.liveTestNodes.card` steps!
      have hfix := (S.pruneTests.testGraphFrom r).reachSteps_fixed_at_card
      have hstep : (S.testGraphFrom r).reachSteps (S.liveTestNodes.card + 1) =
          (S.testGraphFrom r).reachSteps S.liveTestNodes.card := by
        rw [← S.pruneTests_testGraphFrom_reachSteps hr (S.liveTestNodes.card + 1),
          ← S.pruneTests_testGraphFrom_reachSteps hr S.liveTestNodes.card]
        exact hfix
      have hstab := (S.testGraphFrom r).reachSteps_fixed_of_eq hstep
        (S.tests.nodes.card - S.liveTestNodes.card)
      have hadd : S.liveTestNodes.card + (S.tests.nodes.card - S.liveTestNodes.card) =
          S.tests.nodes.card := by omega
      rw [hadd] at hstab
      rw [hstab]
  rw [hreach_eq]
  rfl

theorem pruneTests_liveTestRoots_eq (S : StratifiedSystem) :
    S.pruneTests.liveTestRoots = S.liveTestRoots := by
  apply Finset.ext
  intro r
  constructor
  · intro hr
    have h1 := (Finset.mem_filter.mp hr).1
    exact (Finset.mem_inter.mp h1).1
  · intro hr
    have hr_node : r ∈ S.tests.nodes := (Finset.mem_inter.mp (Finset.mem_filter.mp hr).1).2
    have hr_live_node : r ∈ S.liveTestNodes :=
      S.activeTestGraph.roots_inter_subset_reachable (Finset.mem_inter.mpr ⟨hr, hr_node⟩)
    have hnot_orph : !S.isOrphanedTestRoot r = true := (Finset.mem_filter.mp hr).2
    have horph_eq : S.pruneTests.isOrphanedTestRoot r = S.isOrphanedTestRoot r := by
      unfold isOrphanedTestRoot
      rw [S.pruneTests_exercisedProd_eq hr]
      rfl
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_inter.mpr ⟨hr, hr_live_node⟩, by rw [horph_eq]; exact hnot_orph⟩

theorem pruneTests_preserves_obs (S : StratifiedSystem) :
    S.pruneTests.observeStratified = S.observeStratified := by
  have hroots : S.pruneTests.liveTestRoots = S.liveTestRoots := S.pruneTests_liveTestRoots_eq
  have hlive : S.pruneTests.liveTestNodes = S.liveTestNodes := by
    unfold liveTestNodes activeTestGraph
    rw [hroots]
    change S.activeTestGraph.pruneDead.reachable = S.activeTestGraph.reachable
    exact S.activeTestGraph.pruneDead_reachable
  unfold observeStratified
  exact congrArg₂ (StratifiedObs.mk S.prod.reachable) hroots hlive

/-- **Strict Cost Drop on Dead Helpers or Orphaned Tests:**
Whenever any test node `u ∈ S.tests.nodes \ S.liveTestNodes` has positive weight
(an unreachable test helper, an orphaned test root, or a helper used only by orphaned tests),
`S.pruneTests` strictly reduces `totalCost`. -/
theorem pruneTests_totalCost_lt_of_dead_test (S : StratifiedSystem) {u : ℕ}
    (hu_node : u ∈ S.tests.nodes)
    (hu_not_live : u ∉ S.liveTestNodes)
    (hu_pos : 0 < S.tests.weight u) :
    S.pruneTests.totalCost < S.totalCost := by
  unfold totalCost pruneTests CodeGraph.totalWeight
  dsimp only
  have hsub : S.liveTestNodes ⊆ S.tests.nodes.erase u := by
    intro x hx
    exact Finset.mem_erase.mpr ⟨fun heq => hu_not_live (heq ▸ hx), S.liveTestNodes_subset hx⟩
  have hle : S.liveTestNodes.sum S.tests.weight ≤ (S.tests.nodes.erase u).sum S.tests.weight :=
    Finset.sum_le_sum_of_subset hsub
  have hsplit : S.tests.nodes.sum S.tests.weight =
      S.tests.weight u + (S.tests.nodes.erase u).sum S.tests.weight :=
    (Finset.add_sum_erase S.tests.nodes S.tests.weight hu_node).symm
  omega

/-- ComplexitySystem over `StratifiedSystem` with observation `observeStratified`. -/
def stratifiedSystem : ComplexitySystem StratifiedSystem (StratifiedObs → Prop) where
  Satisfies S P := P S.observeStratified
  cost S := (S.totalCost : NNReal)

/-- **Certified Dead & Orphaned Test Pruning Reduction (`pruneTestsReduction`):**
Fires iff pruning unreachable test helpers and orphaned tests strictly lowers `totalCost`.
By `SoundReduction.zero_false_positives`, every firing certifies positive extrinsic
complexity with zero false positives. -/
def pruneTestsReduction : stratifiedSystem.SoundReduction observeStratified where
  apply S :=
    let S' := S.pruneTests
    if S'.totalCost < S.totalCost then some S' else none
  sound S S' h := by
    dsimp only at h
    split_ifs at h with hlt
    cases h
    refine ⟨S.pruneTests_preserves_obs, ?_⟩
    change ((S.pruneTests.totalCost : ℕ) : NNReal) < ((S.totalCost : ℕ) : NNReal)
    exact_mod_cast hlt

end StratifiedSystem

/-! ### Part 2: Co-Located Unit Tests vs. Forced Separation -/

/-- Comparison of co-locating cohesive unit tests `T_M` inside their host module `M`
(e.g., Rust `#[cfg(test)] mod tests`, or same-package tests) versus forcing `T_M` out
into a separate external test file. -/
structure TestColocationScenario where
  /-- Production consumers depending on module `M`. -/
  consumers : ℕ
  /-- Production public surface of `M`. -/
  prodSurface : ℕ
  /-- Extra internal symbols forced to become `pub` / `pub(crate)` when `T_M` is split out. -/
  widenedSurface : ℕ
  /-- Base internal implementation + test code cost (identical in both layouts). -/
  baseCodeCost : ℕ
  /-- Extra module boundary ceremony introduced by separating `T_M` into its own file. -/
  boundaryCeremony : ℕ
  /-- Cross-module coupling cut cost of `T_M → M` when separated. -/
  testCutCost : ℕ

namespace TestColocationScenario

/-- Total cost when `T_M` is co-located with `M` (test-gated so production consumers see
only `prodSurface`, zero boundary ceremony, zero cross-module test cut, zero surface widening). -/
def colocatedCost (sc : TestColocationScenario) : ℕ :=
  sc.baseCodeCost + sc.consumers * sc.prodSurface

/-- Total cost when `T_M` is forced out into a separate module: consumers pay for any
widened internal visibility (`prodSurface + widenedSurface`), plus `boundaryCeremony` and
`testCutCost`. -/
def separatedCost (sc : TestColocationScenario) : ℕ :=
  sc.baseCodeCost +
    sc.consumers * (sc.prodSurface + sc.widenedSurface) +
    sc.boundaryCeremony +
    sc.testCutCost

/-- Exact overhead imposed by forcing cohesive unit tests out of their host module. -/
theorem separatedCost_eq_colocated_add_overhead (sc : TestColocationScenario) :
    sc.separatedCost =
      sc.colocatedCost + sc.consumers * sc.widenedSurface + sc.boundaryCeremony + sc.testCutCost := by
  unfold separatedCost colocatedCost
  rw [Nat.mul_add]
  omega

/-- **Co-Location Optimality Theorem:**
Forcing cohesive unit tests out of their host module *never* reduces complexity
(`colocatedCost ≤ separatedCost`), and strictly *worsens* complexity whenever any
boundary ceremony, cross-module test cut, or visibility widening is introduced. -/
theorem colocated_unit_tests_dominate_separation (sc : TestColocationScenario) :
    sc.colocatedCost ≤ sc.separatedCost := by
  rw [sc.separatedCost_eq_colocated_add_overhead]
  omega

theorem forced_separation_strictly_worse (sc : TestColocationScenario)
    (hoverhead : 0 < sc.consumers * sc.widenedSurface + sc.boundaryCeremony + sc.testCutCost) :
    sc.colocatedCost < sc.separatedCost := by
  rw [sc.separatedCost_eq_colocated_add_overhead]
  omega

end TestColocationScenario

/-! ### Part 3: Subject-Induced Test Cohesion (`TestSuiteGraph`) -/

/-- A test container (a test file, a module with co-located `#[cfg(test)]` tests, or a test
directory) whose items are related either by direct test-helper calls (`helperEdge`) OR by
sharing a specific production verification subject (`effectiveSubject`). -/
structure TestSuiteGraph where
  /-- Test functions / modules (or prod + co-located test items) in the container. -/
  items : Finset ℕ
  /-- Production subjects (modules / symbols / requirements) exercised by each item. -/
  subject : ℕ → Finset ℕ
  /-- Universal harness or top-level facade hubs (e.g., `extract_repo`, `analyze`, `TempDir`). -/
  hubs : Finset ℕ
  /-- Direct internal call coupling weight between items (e.g., test → test helper). -/
  helperEdge : ℕ → ℕ → ℕ
  /-- Maintenance / access demand on each item. -/
  demand : ℕ → ℕ
  /-- Cognitive / surface exposure of each item. -/
  exposure : ℕ → ℕ
  /-- Structural boundary ceremony per additional file/module created by splitting. -/
  boundaryCeremony : ℕ

namespace TestSuiteGraph

/-- Strict DAG dominance: `m` is strictly dominated inside `S` if another node `m' ∈ S`
transitively depends on `m` without `m` depending back on `m'` (cycle-safe). -/
def isStrictlyDominated (reaches : ℕ → ℕ → Bool) (S : Finset ℕ) (m : ℕ) : Bool :=
  decide (∃ m' ∈ S, m' ≠ m ∧ reaches m' m = true ∧ reaches m m' = false)

/-- **Maximal (Undominated) Verification Subjects:**
When a test exercises `foo(arg: Config)` where `foo →* Config`, `Config` is strictly
dominated by `foo` in the production dependency DAG and is stripped—preventing unrelated
tests `test_foo(Config)` and `test_bar(Config)` from being falsely glued by shared
argument/schema types. -/
def maximalSubjects (reaches : ℕ → ℕ → Bool) (S : Finset ℕ) : Finset ℕ :=
  S.filter (fun m => !isStrictlyDominated reaches S m)

theorem maximalSubjects_singleton (reaches : ℕ → ℕ → Bool) (s₀ : ℕ) :
    maximalSubjects reaches {s₀} = {s₀} := by
  apply Finset.ext
  intro x
  constructor
  · intro hx
    exact (Finset.mem_filter.mp hx).1
  · intro hx
    have hxeq : x = s₀ := Finset.mem_singleton.mp hx
    subst hxeq
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_singleton_self x, ?_⟩
    unfold isStrictlyDominated
    simp

/-- **Argument-Dependency Stripping Theorem:**
If `subj` depends on `arg` (`reaches subj arg = true`) and `arg` does not depend back on
`subj` (`reaches arg subj = false`), then `maximalSubjects` on `{subj, arg}` equals
`{subj}`—so `test_foo(Config)` and `test_bar(Config)` have disjoint subjects `{foo}` and
`{bar}`! -/
theorem maximalSubjects_strips_arg_dep (reaches : ℕ → ℕ → Bool) {subj arg : ℕ}
    (hne : subj ≠ arg)
    (hdep : reaches subj arg = true)
    (hacyc : reaches arg subj = false) :
    maximalSubjects reaches {subj, arg} = {subj} := by
  apply Finset.ext
  intro x
  constructor
  · intro hx
    have hmem := (Finset.mem_filter.mp hx).1
    have hnotdom := (Finset.mem_filter.mp hx).2
    rcases Finset.mem_insert.mp hmem with rfl | harg
    · exact Finset.mem_singleton_self x
    · have hxeq : x = arg := Finset.mem_singleton.mp harg
      subst hxeq
      exfalso
      have hdom : isStrictlyDominated reaches {subj, x} x = true := by
        unfold isStrictlyDominated
        apply decide_eq_true
        exact ⟨subj, Finset.mem_insert_self subj {x}, hne, hdep, hacyc⟩
      rw [hdom] at hnotdom
      exact Bool.false_ne_true hnotdom
  · intro hx
    have hxeq : x = subj := Finset.mem_singleton.mp hx
    subst hxeq
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_insert_self x {arg}, ?_⟩
    have hnodom : isStrictlyDominated reaches {x, arg} x = false := by
      unfold isStrictlyDominated
      apply decide_eq_false
      rintro ⟨m', hm', hmne, hmdep, _⟩
      rcases Finset.mem_insert.mp hm' with rfl | harg
      · exact hmne rfl
      · have hmeq : m' = arg := Finset.mem_singleton.mp harg
        subst hmeq
        rw [hacyc] at hmdep
        exact Bool.false_ne_true hmdep
    rw [hnodom]
    rfl

/-- **Hub-Filtered Effective Verification Subject:**
Removes universal harness/facade hubs (`hubs`) whenever an item has at least one specific
non-hub subject; falls back to `subject t` when `t` tests ONLY the hub itself (or when a
single-subject unit test file has `subject t = {foo}`). -/
def effectiveSubject (TS : TestSuiteGraph) (t : ℕ) : Finset ℕ :=
  let specific := TS.subject t \ TS.hubs
  if specific.Nonempty then specific else TS.subject t

/-- Two test items are related iff one directly calls the other OR they share at least one
effective verification subject. -/
def itemsRelated (TS : TestSuiteGraph) (u v : ℕ) : Bool :=
  decide (0 < TS.helperEdge u v ∨ 0 < TS.helperEdge v u ∨
    (TS.effectiveSubject u ∩ TS.effectiveSubject v).Nonempty)

/-- Embed `TestSuiteGraph` directly into the unified `PartitionGraph` cohesion model
(`Cohesion.lean`) so all container-partitioning theorems apply verbatim! -/
def toPartitionGraph (TS : TestSuiteGraph) : PartitionGraph where
  nodes := TS.items
  demand := TS.demand
  exposure := TS.exposure
  unrelated := fun u v => !(TS.itemsRelated u v)
  edgeWeight := TS.helperEdge
  boundaryCeremony := TS.boundaryCeremony

/-- **Cohesive Unit Test Suite & Co-Located Test Protection Theorem:**
Suppose every item in a file (e.g., 50 unit tests inside `foo_test.go`, OR production
symbols of `foo.rs` plus its co-located `#[cfg(test)]` tests) shares the single subject
`{s₀}` (regardless of whether `s₀ ∈ TS.hubs` or `s₀ ∉ TS.hubs`).
Then `trivialPart` (keeping everything in one cohesive file) is **unconditionally optimal**:
NO partition can strictly reduce `partitionCost`! -/
theorem cohesive_unit_test_suite_never_splits (TS : TestSuiteGraph) (s₀ : ℕ)
    (hsingle : ∀ t ∈ TS.items, TS.subject t = {s₀})
    (part : ℕ → ℕ) :
    TS.toPartitionGraph.partitionCost PartitionGraph.trivialPart ≤
      TS.toPartitionGraph.partitionCost part := by
  apply TS.toPartitionGraph.trivial_optimal_of_all_related
  intro u hu v hv
  have hv_in : v ∈ TS.items := Finset.mem_of_mem_erase hv
  have heff : ∀ t ∈ TS.items, TS.effectiveSubject t = {s₀} := by
    intro t ht
    unfold effectiveSubject
    rw [hsingle t ht]
    by_cases hs : s₀ ∈ TS.hubs
    · have hempty : ({s₀} : Finset ℕ) \ TS.hubs = ∅ := by
        ext x
        simp only [Finset.mem_sdiff, Finset.mem_singleton, Finset.notMem_empty, iff_false, not_and]
        rintro rfl
        exact not_not.mpr hs
      simp [hempty]
    · have hsame : ({s₀} : Finset ℕ) \ TS.hubs = {s₀} := by
        ext x
        simp only [Finset.mem_sdiff, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl, _⟩; rfl
        · rintro rfl; exact ⟨rfl, hs⟩
      simp [hsame]
  have hinter : (TS.effectiveSubject u ∩ TS.effectiveSubject v).Nonempty := by
    rw [heff u hu, heff v hv_in]
    exact ⟨s₀, by simp⟩
  dsimp only [toPartitionGraph]
  have hrel : TS.itemsRelated u v = true := by
    unfold itemsRelated
    simp [hinter]
  simp [hrel]

/-- **Hub-Filtered Disjoint Subsystem Separation Theorem:**
If two tests `u` and `v` have nonempty **disjoint** specific subjects outside `TS.hubs`
(e.g., `u` tests `mcp` and `v` tests `cache`, even if BOTH also invoke `extract_repo` and
`engine::analyze` in `TS.hubs`) and neither calls the other directly, then `u` and `v` are
marked **unrelated** in `TS.toPartitionGraph`! -/
theorem disjoint_specific_subjects_unrelated_despite_hub (TS : TestSuiteGraph) {u v : ℕ}
    (hu_spec : (TS.subject u \ TS.hubs).Nonempty)
    (hv_spec : (TS.subject v \ TS.hubs).Nonempty)
    (hdisj : Disjoint (TS.subject u \ TS.hubs) (TS.subject v \ TS.hubs))
    (hno_uv : TS.helperEdge u v = 0)
    (hno_vu : TS.helperEdge v u = 0) :
    TS.toPartitionGraph.unrelated u v = true := by
  have heff_u : TS.effectiveSubject u = TS.subject u \ TS.hubs := by
    unfold effectiveSubject
    simp [hu_spec]
  have heff_v : TS.effectiveSubject v = TS.subject v \ TS.hubs := by
    unfold effectiveSubject
    simp [hv_spec]
  have hnot_inter : ¬ (TS.effectiveSubject u ∩ TS.effectiveSubject v).Nonempty := by
    rw [heff_u, heff_v, Finset.not_nonempty_iff_eq_empty]
    exact Finset.disjoint_iff_inter_eq_empty.mp hdisj
  dsimp only [toPartitionGraph]
  have hrel : TS.itemsRelated u v = false := by
    unfold itemsRelated
    simp [hno_uv, hno_vu, hnot_inter]
  simp [hrel]

/-- **Kitchen-Sink Test Suite Split Theorem:**
Splitting a monolithic test suite `TS` along disjoint specific subjects (retaining any
shared test-helper hub `H` in its own shared module) strictly lowers `partitionCost` iff
boundary ceremony plus helper-hub cut edges is strictly smaller than the eliminated
cross-subsystem co-location! -/
theorem kitchen_sink_test_suite_splits_iff (TS : TestSuiteGraph) (part : ℕ → ℕ) :
    TS.toPartitionGraph.partitionCost part <
      TS.toPartitionGraph.partitionCost PartitionGraph.trivialPart ↔
    TS.toPartitionGraph.ceremonyCost part + TS.toPartitionGraph.cutCost part <
      TS.toPartitionGraph.coLocationSaved part :=
  TS.toPartitionGraph.partitionCost_lt_trivial_iff part

end TestSuiteGraph

end CodeComplexity.Models
