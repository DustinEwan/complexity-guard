module

public import CodeComplexity.Policy
public import CodeComplexity.Models.Verification
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.List.Nodup
public import Mathlib.Data.List.Pairwise

/-!
# Optimal Complexity-Reduction Scheduling (`Scheduling.lean`)

While globally optimal multi-module architectural partitioning is NP-hard in general
(generalizing Minimum Multiway Cut / Correlation Clustering), **the optimal reduction
schedule**—the order in which local refactorings should be applied to reach a stable,
zero-certified-debt state with **minimum rework**—admits exact, machine-checked proofs:

1. **Finite-Cost Termination (`exists_stable_endpoint`):**
   Every strictly cost-decreasing refactoring process on an `ℕ`-valued structural cost
   terminates in at most `cost s₀` steps at a locally optimal (zero-certified-debt) fixed point.

2. **Dependency-Scoped Locality & Upstream Invariance (`upstream_invariance`):**
   In `PartitionGraph` (`Cohesion.lean`) and `TestSuiteGraph` (`Verification.lean`), a
   module `u`'s cohesion stability depends solely on `u` and its outgoing dependencies
   `G.deps u`. Consequently, refactoring/splitting a caller `v` (`v ∉ G.deps u`) **never**
   destabilizes any callee `u`.

3. **Zero-Rework Optimality of Bottom-Up Order (`bottom_up_schedule_zero_rework`,
   `bottom_up_pass_count_optimal`):**
   Executing a reverse-topological schedule (`RespectsBottomUp G order`: callees strictly
   before callers) stabilizes every node in **exactly one pass** (`order.length = G.nodes.card`,
   `rework = 0`), achieving the exact mathematical lower bound among all covering schedules.

4. **DAG Layer-Sorting Correctness (`sorted_by_layer_respects_bottom_up`):**
   Any layer function satisfying `v ∈ G.deps u → layer v < layer u` (as computed by
   `cx triage` via SCC-condensed bottom-up layering and verified by `cx-verify`) induces a
   provably valid `RespectsBottomUp` schedule when sorted by ascending layer.

5. **Stratified Production-Before-Tests Corollary (`stratified_prod_before_tests_zero_rework`):**
   Because `StratifiedSystem` has strictly one-way edges (`tests → prod`, zero `prod → tests`
   edges), concatenating any bottom-up production schedule before any bottom-up test schedule
   is a valid bottom-up schedule of the full system—guaranteeing zero test re-partitioning.

6. **Dead-First Dominance (`dead_prune_before_stabilize_dominates`):**
   Pruning unreachable dead modules `G.nodes \ live` before stabilization strictly reduces
   required passes whenever dead code exists (`live.card < G.nodes.card`) while preserving
   exact stability on every live node.
-/

@[expose] public section

namespace CodeComplexity.Scheduling

/-! ### Part 1: Finite-Cost Monotone Termination -/

/-- Any strictly `ℕ`-cost-decreasing local refactoring operator terminates in at most `cost s`
steps at a locally optimal (zero-certified-debt) fixed point `step s_final = none`. -/
theorem exists_stable_endpoint {State : Type*} (cost : State → ℕ)
    (step : State → Option State)
    (hdec : ∀ s s', step s = some s' → cost s' < cost s) :
    ∀ s, ∃ s_final, step s_final = none ∧ cost s_final ≤ cost s := by
  intro s
  induction h : cost s using Nat.strong_induction_on generalizing s with
  | ind n ih =>
    cases hs : step s with
    | none =>
      exact ⟨s, hs, h ▸ le_rfl⟩
    | some s' =>
      have hlt : cost s' < n := h ▸ hdec s s' hs
      obtain ⟨s_final, hfinal, hle⟩ := ih (cost s') hlt s' rfl
      exact ⟨s_final, hfinal, le_trans hle (le_of_lt hlt)⟩

/-! ### Part 2: Dependency-Scoped Stabilization & Zero-Rework Bottom-Up Optimality -/

/-- A finite directed dependency graph over modules/directories `V`, where `w ∈ deps u`
means `u` depends on `w` (an outgoing dependency edge `u → w`). -/
structure DepGraph (V : Type*) [DecidableEq V] where
  nodes : Finset V
  deps : V → Finset V

namespace DepGraph

variable {V : Type*} [DecidableEq V]

/-- Restrict a dependency graph to a subset of vertices `S ⊆ G.nodes`. -/
def restrict (G : DepGraph V) (S : Finset V) : DepGraph V where
  nodes := G.nodes ∩ S
  deps := fun u => G.deps u ∩ S

/-- A schedule `order` respects bottom-up topological order iff no later node `v` is an
outgoing dependency of any earlier node `u` (equivalently, every dependency `w ∈ G.deps u`
present in `order` is processed strictly before `u`). -/
def RespectsBottomUp (G : DepGraph V) (order : List V) : Prop :=
  order.Pairwise fun u v => v ∉ G.deps u

/-- A complete bottom-up schedule visits every node in `G.nodes` exactly once while
respecting bottom-up dependency order. -/
structure IsBottomUpSchedule (G : DepGraph V) (order : List V) : Prop where
  nodup : order.Nodup
  mem_iff : ∀ v, v ∈ order ↔ v ∈ G.nodes
  bottom_up : G.RespectsBottomUp order

/-- Excess stabilization passes (rework) beyond the theoretical minimum `G.nodes.card`. -/
def rework (G : DepGraph V) (schedule : List V) : ℕ :=
  schedule.length - G.nodes.card

theorem IsBottomUpSchedule.length_eq_card {G : DepGraph V} {order : List V}
    (h : G.IsBottomUpSchedule order) : order.length = G.nodes.card := by
  have hset : order.toFinset = G.nodes := by
    ext v
    simp [h.mem_iff]
  rw [← hset, List.toFinset_card_of_nodup h.nodup]

theorem IsBottomUpSchedule.rework_eq_zero {G : DepGraph V} {order : List V}
    (h : G.IsBottomUpSchedule order) : G.rework order = 0 := by
  simp [rework, h.length_eq_card]

/-- **Lower Bound on Any Covering Schedule:** Any schedule visiting every node in `G.nodes`
at least once requires at least `G.nodes.card` passes. -/
theorem covering_schedule_card_le_length {G : DepGraph V} {schedule : List V}
    (hcover : ∀ v ∈ G.nodes, v ∈ schedule) : G.nodes.card ≤ schedule.length := by
  have hsub : G.nodes ⊆ schedule.toFinset := by
    intro v hv
    exact List.mem_toFinset.mpr (hcover v hv)
  exact le_trans (Finset.card_le_card hsub) (List.toFinset_card_le schedule)

/-- **Pass-Count Optimality:** Every complete bottom-up schedule achieves the exact minimum
pass count among all covering schedules. -/
theorem bottom_up_pass_count_optimal {G : DepGraph V} {order schedule : List V}
    (hbu : G.IsBottomUpSchedule order) (hcover : ∀ v ∈ G.nodes, v ∈ schedule) :
    order.length ≤ schedule.length := by
  rw [hbu.length_eq_card]
  exact covering_schedule_card_le_length hcover

end DepGraph

/-- Abstract model of dependency-scoped local stabilization (instantiated by `PartitionGraph`
module splitting, `TestSuiteGraph` test cohesion, and `ArchGraph` refactoring).

The key structural property is **locality** (`stable_local`): whether node `u` is stable
depends strictly on `u`'s own state and the states of its outgoing dependencies `G.deps u`. -/
structure StabilizationModel {V : Type*} [DecidableEq V] (G : DepGraph V) (State : Type*) where
  /-- Predicate stating that node `u` has zero local structural debt in configuration `σ`. -/
  stable : (V → State) → V → Prop
  /-- Local refactoring operator that stabilizes node `v` without modifying other nodes. -/
  stabilize : (V → State) → V → (V → State)
  /-- Stabilizing `v` makes `v` locally stable. -/
  stabilize_makes_stable : ∀ σ v, stable (stabilize σ v) v
  /-- Stabilizing `v` leaves every other node's representation untouched. -/
  stabilize_other : ∀ σ v u, u ≠ v → stabilize σ v u = σ u
  /-- Locality: `u`'s stability depends solely on `σ u` and `{σ w | w ∈ G.deps u}`. -/
  stable_local : ∀ σ₁ σ₂ u,
    σ₁ u = σ₂ u →
    (∀ w ∈ G.deps u, σ₁ w = σ₂ w) →
    (stable σ₁ u ↔ stable σ₂ u)

namespace StabilizationModel

variable {V State : Type*} [DecidableEq V] {G : DepGraph V} (M : StabilizationModel G State)

/-- Execute a finite sequence of local node stabilizations left-to-right. -/
def runSchedule (M : StabilizationModel G State) (σ : V → State) : List V → (V → State)
  | [] => σ
  | v :: rest => M.runSchedule (M.stabilize σ v) rest

/-- **Upstream Invariance Lemma:** Refactoring a node `v` that is neither `u` nor a
dependency of `u` leaves `u`'s stability identically unchanged. -/
theorem upstream_invariance (σ : V → State) {u v : V}
    (hne : u ≠ v) (hndep : v ∉ G.deps u) :
    M.stable (M.stabilize σ v) u ↔ M.stable σ u := by
  apply M.stable_local
  · exact M.stabilize_other σ v u hne
  · intro w hw
    have hwne : w ≠ v := fun heq => hndep (heq ▸ hw)
    exact M.stabilize_other σ v w hwne

/-- Running a sequence of stabilizations `rest` leaves `u`'s stability intact whenever no node
in `rest` equals `u` or belongs to `G.deps u`. -/
theorem runSchedule_preserves_stable (M : StabilizationModel G State) :
    ∀ (rest : List V) (σ : V → State) (u : V),
      (∀ v ∈ rest, v ≠ u) →
      (∀ v ∈ rest, v ∉ G.deps u) →
      M.stable σ u →
      M.stable (M.runSchedule σ rest) u
  | [], _, _, _, _, hstab => hstab
  | v :: rest, σ, u, hne, hndep, hstab => by
    simp only [runSchedule]
    apply M.runSchedule_preserves_stable rest (M.stabilize σ v) u
    · intro x hx
      exact hne x (List.mem_cons_of_mem v hx)
    · intro x hx
      exact hndep x (List.mem_cons_of_mem v hx)
    · have huv : u ≠ v := (hne v List.mem_cons_self).symm
      have hvnd : v ∉ G.deps u := hndep v List.mem_cons_self
      exact (M.upstream_invariance σ huv hvnd).mpr hstab

/-- Every node in a duplicate-free bottom-up list is stable at the end of `runSchedule`
with zero backtracking. -/
theorem runSchedule_bottom_up_all_stable (M : StabilizationModel G State) :
    ∀ (order : List V) (σ : V → State),
      order.Nodup →
      G.RespectsBottomUp order →
      ∀ u ∈ order, M.stable (M.runSchedule σ order) u
  | [], _, _, _, _, hu => nomatch hu
  | v :: rest, σ, hnodup, hbu, u, hu => by
    rw [List.nodup_cons] at hnodup
    rw [DepGraph.RespectsBottomUp, List.pairwise_cons] at hbu
    simp only [runSchedule]
    rcases List.mem_cons.mp hu with rfl | hmem
    · apply M.runSchedule_preserves_stable rest (M.stabilize σ u) u
      · intro x hx heq
        exact hnodup.1 (heq ▸ hx)
      · exact hbu.1
      · exact M.stabilize_makes_stable σ u
    · exact M.runSchedule_bottom_up_all_stable rest (M.stabilize σ v) hnodup.2 hbu.2 u hmem

/-- **Master Zero-Rework Bottom-Up Optimality Theorem:**
Executing any complete bottom-up schedule `order` stabilizes every node in `G.nodes` in a
single pass (`rework = 0`) with zero downstream invalidations. -/
theorem bottom_up_schedule_zero_rework {order : List V} (σ : V → State)
    (hbu : G.IsBottomUpSchedule order) :
    G.rework order = 0 ∧ ∀ u ∈ G.nodes, M.stable (M.runSchedule σ order) u := by
  refine ⟨hbu.rework_eq_zero, ?_⟩
  intro u hu
  exact M.runSchedule_bottom_up_all_stable order σ hbu.nodup hbu.bottom_up u
    ((hbu.mem_iff u).mpr hu)

end StabilizationModel

/-! ### Part 3: DAG Layer Sorting & Stratified Prod-Before-Tests Corollaries -/

/-- **Layer-Sorted Order Is Bottom-Up (`cx triage` Correctness Theorem):**
Whenever a layer function assigns strictly smaller layers to dependencies
(`v ∈ G.deps u → layer v < layer u`), any schedule sorted in non-decreasing layer order
(`L0 → L1 → … → Lk`) satisfies `RespectsBottomUp`. -/
theorem sorted_by_layer_respects_bottom_up {V : Type*} [DecidableEq V]
    (G : DepGraph V) (layer : V → ℕ)
    (hmono : ∀ u v, v ∈ G.deps u → layer v < layer u)
    {order : List V} (hsorted : order.Pairwise fun u v => layer u ≤ layer v) :
    G.RespectsBottomUp order := by
  refine hsorted.imp ?_
  intro u v hle hdep
  have hlt : layer v < layer u := hmono u v hdep
  omega

/-- **Stratified Production-Before-Tests Theorem:**
In any stratified graph with disjoint production (`prod`) and verification (`tests`) strata
where production nodes never depend on tests (`∀ p ∈ prod, ∀ t ∈ tests, t ∉ G.deps p`),
concatenating a bottom-up production schedule before a bottom-up test schedule yields a
complete bottom-up schedule of `prod ∪ tests` (guaranteeing zero test re-partitioning). -/
theorem stratified_prod_before_tests_is_bottom_up {V : Type*} [DecidableEq V]
    (G : DepGraph V) (prod tests : Finset V)
    (hnodes : G.nodes = prod ∪ tests)
    (hdisj : Disjoint prod tests)
    (hstrat : ∀ p ∈ prod, ∀ t ∈ tests, t ∉ G.deps p)
    {prodOrder testOrder : List V}
    (hprod : (G.restrict prod).IsBottomUpSchedule prodOrder)
    (htest : (G.restrict tests).IsBottomUpSchedule testOrder) :
    G.IsBottomUpSchedule (prodOrder ++ testOrder) := by
  have hprod_mem : ∀ v, v ∈ prodOrder ↔ v ∈ prod := by
    intro v
    rw [hprod.mem_iff]
    simp [DepGraph.restrict, hnodes]
  have htest_mem : ∀ v, v ∈ testOrder ↔ v ∈ tests := by
    intro v
    rw [htest.mem_iff]
    simp [DepGraph.restrict, hnodes]
  refine ⟨?_, ?_, ?_⟩
  · rw [List.nodup_append]
    refine ⟨hprod.nodup, htest.nodup, ?_⟩
    intro a ha b hb heq
    subst heq
    exact Finset.disjoint_left.mp hdisj ((hprod_mem a).mp ha) ((htest_mem a).mp hb)
  · intro v
    rw [List.mem_append, hprod_mem, htest_mem, hnodes, Finset.mem_union]
  · rw [DepGraph.RespectsBottomUp, List.pairwise_append]
    refine ⟨?_, ?_, ?_⟩
    · refine hprod.bottom_up.imp_of_mem ?_
      intro u v _ hv hndep hdep
      exact hndep (Finset.mem_inter.mpr ⟨hdep, (hprod_mem v).mp hv⟩)
    · refine htest.bottom_up.imp_of_mem ?_
      intro u v _ hv hndep hdep
      exact hndep (Finset.mem_inter.mpr ⟨hdep, (htest_mem v).mp hv⟩)
    · intro p hp t ht
      exact hstrat p ((hprod_mem p).mp hp) t ((htest_mem t).mp ht)

/-- Direct corollary: in a stratified system, running production bottom-up before tests
achieves zero rework and global stability across both strata. -/
theorem stratified_prod_before_tests_zero_rework {V State : Type*} [DecidableEq V]
    (G : DepGraph V) (M : StabilizationModel G State) (σ : V → State)
    (prod tests : Finset V)
    (hnodes : G.nodes = prod ∪ tests)
    (hdisj : Disjoint prod tests)
    (hstrat : ∀ p ∈ prod, ∀ t ∈ tests, t ∉ G.deps p)
    {prodOrder testOrder : List V}
    (hprod : (G.restrict prod).IsBottomUpSchedule prodOrder)
    (htest : (G.restrict tests).IsBottomUpSchedule testOrder) :
    G.rework (prodOrder ++ testOrder) = 0 ∧
      ∀ u ∈ G.nodes, M.stable (M.runSchedule σ (prodOrder ++ testOrder)) u := by
  exact M.bottom_up_schedule_zero_rework σ
    (stratified_prod_before_tests_is_bottom_up G prod tests hnodes hdisj hstrat hprod htest)

/-! ### Part 4: Phase 1 Dead-First Dominance -/

/-- **Dead-First Dominance Theorem:**
Given a dependency-closed live subgraph `live ⊆ G.nodes` (such as `CodeGraph.reachable`),
any bottom-up schedule `liveOrder` computed solely on the pruned graph `G.restrict live`:
1. Satisfies `G.RespectsBottomUp liveOrder` in the original graph `G` and stabilizes every
   live node (`∀ u ∈ live, M.stable (M.runSchedule σ liveOrder) u`) without ever touching
   dead nodes, and
2. Strictly reduces stabilization passes compared to any full schedule of `G` whenever dead
   nodes exist (`liveOrder.length < order.length`). -/
theorem dead_prune_before_stabilize_dominates {V State : Type*} [DecidableEq V]
    (G : DepGraph V) (M : StabilizationModel G State) (σ : V → State)
    (live : Finset V) (hlive_sub : live ⊆ G.nodes)
    (hclosed : ∀ u ∈ live, G.deps u ⊆ live)
    {liveOrder : List V} (hlive_bu : (G.restrict live).IsBottomUpSchedule liveOrder) :
    liveOrder.length = live.card ∧
    liveOrder.length ≤ G.nodes.card ∧
    (∀ d ∈ G.nodes, d ∉ live → liveOrder.length < G.nodes.card) ∧
    (∀ u ∈ live, M.stable (M.runSchedule σ liveOrder) u) := by
  have hmem_live : ∀ v, v ∈ liveOrder ↔ v ∈ live := by
    intro v
    rw [hlive_bu.mem_iff]
    simp [DepGraph.restrict, Finset.inter_eq_right.mpr hlive_sub]
  have hlen : liveOrder.length = live.card := by
    rw [hlive_bu.length_eq_card]
    simp [DepGraph.restrict, Finset.inter_eq_right.mpr hlive_sub]
  have hle : liveOrder.length ≤ G.nodes.card := by
    rw [hlen]
    exact Finset.card_le_card hlive_sub
  have hstrict : ∀ d ∈ G.nodes, d ∉ live → liveOrder.length < G.nodes.card := by
    intro d hd hnd
    rw [hlen]
    exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
      ⟨hlive_sub, fun heq => hnd (heq ▸ hd)⟩)
  have hbu_G : G.RespectsBottomUp liveOrder := by
    rw [DepGraph.RespectsBottomUp]
    refine hlive_bu.bottom_up.imp_of_mem ?_
    intro u v hu _ hndep hdep
    have hu_live : u ∈ live := (hmem_live u).mp hu
    have hv_live : v ∈ live := hclosed u hu_live hdep
    exact hndep (Finset.mem_inter.mpr ⟨hdep, hv_live⟩)
  have hstable : ∀ u ∈ live, M.stable (M.runSchedule σ liveOrder) u := by
    intro u hu
    exact M.runSchedule_bottom_up_all_stable liveOrder σ hlive_bu.nodup hbu_G u
      ((hmem_live u).mpr hu)
  exact ⟨hlen, hle, hstrict, hstable⟩

end CodeComplexity.Scheduling
