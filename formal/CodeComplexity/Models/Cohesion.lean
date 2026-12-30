module

public import CodeComplexity.Models.Architecture
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Model 4: Responsibility Cohesion and Kitchen-Sink Container Splitting

Why is a "kitchen-sink" module, flat catch-all folder, or coarse God Requirement
**extrinsic complexity** rather than an arbitrary size-cap violation?

In `ArchGraph`, every consumer depending on a container `m` pays its exposed interface
surface plus volatility blast radius (`surface m + volatility m`). When a single
container merges `k ≥ 2` **independent responsibility clusters** `C = {r₁, …, r_k}`,
every consumer of cluster `r` is forced to depend on the entire merged container—paying
the surface and change blast radius of all `k - 1` *unrelated* clusters!

Splitting the container along responsibility boundaries eliminates this cross-contamination
term completely, leaving only per-cluster exposure plus any split ceremony `c_split`.

## Master Responsibility Cohesion Theorem (`split_lt_merged_iff`)

For a container bundling a finite set of disjoint responsibility clusters `C : Finset ι`,
where cluster `r ∈ C` has `N_r` consumers, exposed surface `W_r`, and volatility `Δ_r`:

$$\text{splitCost} < \text{mergedCost} \iff
  c_{\text{split}} < \sum_{r \in C} N_r \cdot \sum_{j \in C \setminus \{r\}} (W_j + \Delta_j)$$

## Key Corollaries

* **Protection of Cohesive Monoliths (`cohesive_single_cluster_never_splits`):**
  When `C.card ≤ 1` (a single cohesive responsibility—no matter how large `W` or `Δ` is,
  such as a tightly-coupled Kalman filter), the cross-contamination sum is **identically 0**,
  so `mergedCost ≤ splitCost` unconditionally. Arbitrary line/file count caps are therefore
  mathematically unjustified; cohesion is the invariant!
* **Multi-Cluster Extrinsic Coupling (`crossContamination_ge_pair`):**
  As soon as `C` hosts `≥ 2` active disjoint clusters (`N_r > 0` and `W_r + Δ_r > 0`),
  cross-contamination is strictly positive across **all three scales**: modules,
  directories, and coarse requirement boundaries.
* **Parallel Polymorphic Scaling (`parallel_uniform_crossContamination`):**
  Bundling `k` uniform parallel clusters (e.g., `k` language extractors mingled in one
  file) incurs `k * (k - 1) * N * (W + Δ)` quadratic cross-contamination debt!
* **Graph-Level Split Transformation (`ArchGraph.splitNode`):**
  Defines an executable `ArchGraph` transformation splitting a kitchen-sink node `m`
  into two cohesive sub-nodes `m₁, m₂` with partitioned consumers, and proves
  `reaches_projectSplit` (every path in the split graph faithfully refines paths in `G`).
-/

@[expose] public section

open scoped ENNReal

namespace CodeComplexity.Models

/-! ### Part 1: Scale-Invariant Responsibility Cohesion Model -/

/-- A container (module, directory, or requirement boundary) bundling a finite family `C`
of disjoint responsibility clusters. -/
structure ContainerScenario (ι : Type*) [DecidableEq ι] where
  /-- Disjoint responsibility clusters hosted inside the container. -/
  clusters : Finset ι
  /-- Number of consumers/dependents interested specifically in cluster `r`. -/
  consumers : ι → ℕ
  /-- Cognitive surface area exposed by cluster `r`. -/
  surface : ι → ℕ
  /-- Change volatility / blast radius of cluster `r`. -/
  volatility : ι → ℕ
  /-- Base internal implementation cost of all clusters + consumers (unchanged by split). -/
  baseImplCost : ℕ
  /-- Structural ceremony cost of splitting into separate containers (e.g., module headers). -/
  splitCeremony : ℕ

namespace ContainerScenario

variable {ι : Type*} [DecidableEq ι] (sc : ContainerScenario ι)

/-- Exposure cost of a single responsibility cluster `r`: `W_r + Δ_r`. -/
def clusterEdgeCost (r : ι) : ℕ :=
  sc.surface r + sc.volatility r

/-- Combined exposure cost of the entire merged kitchen-sink container:
`∑ j ∈ C, (W_j + Δ_j)`. -/
def totalEdgeCost : ℕ :=
  sc.clusters.sum sc.clusterEdgeCost

/-- Total cost when all clusters are bundled into a single merged kitchen-sink container:
every consumer of cluster `r` pays the full combined exposure of all clusters in `C`. -/
def mergedCost : ℕ :=
  sc.baseImplCost + sc.clusters.sum fun r => sc.consumers r * sc.totalEdgeCost

/-- Total cost when each cluster is isolated in its own cohesive container:
each consumer of cluster `r` pays only `clusterEdgeCost r`, plus `splitCeremony`. -/
def splitCost : ℕ :=
  sc.baseImplCost + sc.splitCeremony +
    sc.clusters.sum fun r => sc.consumers r * sc.clusterEdgeCost r

/-- **Cross-Contamination Exposure:** The exact excess coupling imposed on consumers of
each cluster `r` by all *unrelated* clusters `j ∈ C \ {r}` sharing the same container. -/
def crossContamination : ℕ :=
  sc.clusters.sum fun r =>
    sc.consumers r * (sc.clusters.erase r).sum sc.clusterEdgeCost

/-- Exact algebraic decomposition of merged cost into own-cluster exposure plus
cross-contamination from unrelated clusters. -/
theorem mergedCost_eq_own_add_crossContamination :
    sc.mergedCost =
      sc.baseImplCost +
      (sc.clusters.sum fun r => sc.consumers r * sc.clusterEdgeCost r) +
      sc.crossContamination := by
  unfold mergedCost crossContamination totalEdgeCost
  rw [add_assoc]
  congr 1
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro r hr
  rw [← Nat.mul_add, Finset.add_sum_erase _ _ hr]

/-- **Master Responsibility Cohesion Theorem:**
Splitting a container along disjoint responsibility boundaries strictly reduces total
complexity iff the eliminated cross-contamination exceeds the split ceremony:
`splitCost < mergedCost ↔ splitCeremony < crossContamination`. -/
theorem split_lt_merged_iff :
    sc.splitCost < sc.mergedCost ↔ sc.splitCeremony < sc.crossContamination := by
  rw [sc.mergedCost_eq_own_add_crossContamination]
  unfold splitCost
  omega

/-- **Cohesive Monolith Protection Theorem (Why Arbitrary Size Caps Are Wrong):**
When a container hosts at most one responsibility cluster (`clusters.card ≤ 1`),
cross-contamination is identically `0` regardless of how large `surface` or `volatility`
is—so splitting *never* strictly reduces complexity (`mergedCost ≤ splitCost`). -/
theorem crossContamination_eq_zero_of_card_le_one (hcard : sc.clusters.card ≤ 1) :
    sc.crossContamination = 0 := by
  unfold crossContamination
  apply Finset.sum_eq_zero
  intro r hr
  have herase : sc.clusters.erase r = ∅ := by
    ext x
    simp only [Finset.mem_erase, Finset.notMem_empty, iff_false, not_and]
    intro hne hx
    exact hne (Finset.card_le_one.mp hcard x hx r hr)
  simp [herase]

theorem cohesive_single_cluster_never_splits (hcard : sc.clusters.card ≤ 1) :
    sc.mergedCost ≤ sc.splitCost := by
  rw [sc.mergedCost_eq_own_add_crossContamination,
    sc.crossContamination_eq_zero_of_card_le_one hcard]
  unfold splitCost
  omega

/-- **Disjoint Multi-Cluster Extrinsic Cost Lower Bound:**
Whenever a container hosts two distinct clusters `r₁ ≠ r₂`, its cross-contamination is at
least `N_{r₁} * (W_{r₂} + Δ_{r₂}) + N_{r₂} * (W_{r₁} + Δ_{r₁})`. -/
theorem crossContamination_ge_pair {r₁ r₂ : ι}
    (h₁ : r₁ ∈ sc.clusters) (h₂ : r₂ ∈ sc.clusters) (hne : r₁ ≠ r₂) :
    sc.consumers r₁ * sc.clusterEdgeCost r₂ + sc.consumers r₂ * sc.clusterEdgeCost r₁ ≤
      sc.crossContamination := by
  unfold crossContamination
  have h₂_in_erase₁ : r₂ ∈ sc.clusters.erase r₁ := Finset.mem_erase.mpr ⟨hne.symm, h₂⟩
  have h₁_in_erase₂ : r₁ ∈ sc.clusters.erase r₂ := Finset.mem_erase.mpr ⟨hne, h₁⟩
  have hterm₁ : sc.consumers r₁ * sc.clusterEdgeCost r₂ ≤
      sc.consumers r₁ * (sc.clusters.erase r₁).sum sc.clusterEdgeCost := by
    apply Nat.mul_le_mul_left
    rw [← Finset.add_sum_erase _ _ h₂_in_erase₁]
    exact Nat.le_add_right _ _
  have hterm₂ : sc.consumers r₂ * sc.clusterEdgeCost r₁ ≤
      sc.consumers r₂ * (sc.clusters.erase r₂).sum sc.clusterEdgeCost := by
    apply Nat.mul_le_mul_left
    rw [← Finset.add_sum_erase _ _ h₁_in_erase₂]
    exact Nat.le_add_right _ _
  have houter :
      sc.consumers r₂ * (sc.clusters.erase r₂).sum sc.clusterEdgeCost ≤
      (sc.clusters.erase r₁).sum (fun r =>
        sc.consumers r * (sc.clusters.erase r).sum sc.clusterEdgeCost) := by
    rw [← Finset.add_sum_erase _ _ h₂_in_erase₁]
    exact Nat.le_add_right _ _
  rw [← Finset.add_sum_erase _ _ h₁]
  omega

/-- **Quadratic Scaling of Parallel Horizontal Kitchen Sinks:**
Bundling `k = clusters.card` uniform parallel clusters (each with `N` consumers and
exposure `E = W + Δ`, e.g., `k` language extractors in one file) incurs
`k * (k - 1) * N * E` total cross-contamination complexity! -/
theorem parallel_uniform_crossContamination {N E : ℕ}
    (hN : ∀ r ∈ sc.clusters, sc.consumers r = N)
    (hE : ∀ r ∈ sc.clusters, sc.clusterEdgeCost r = E) :
    sc.crossContamination = sc.clusters.card * (sc.clusters.card - 1) * (N * E) := by
  unfold crossContamination
  have hinner : ∀ r ∈ sc.clusters,
      sc.consumers r * (sc.clusters.erase r).sum sc.clusterEdgeCost =
      (sc.clusters.card - 1) * (N * E) := by
    intro r hr
    have hsum : (sc.clusters.erase r).sum sc.clusterEdgeCost = (sc.clusters.card - 1) * E := by
      have hcongr : (sc.clusters.erase r).sum sc.clusterEdgeCost =
          (sc.clusters.erase r).sum (fun _ => E) := by
        apply Finset.sum_congr rfl
        intro j hj
        exact hE j (Finset.mem_of_mem_erase hj)
      rw [hcongr, Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem hr]
    rw [hN r hr, hsum]
    ring
  rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul]
  ring

end ContainerScenario

/-! ### Part 2: Graph-Level Monolith Split Transformation on `ArchGraph` -/

namespace ArchGraph

/-- Parameters specifying a clean bipartition of a kitchen-sink node `m` in `G` into
two fresh cohesive nodes `m₁, m₂` (`m₁ ≠ m₂`, neither present in `G`):
* `wantsLeft u`: consumer `u` depends on sub-responsibility `m₁` (otherwise `m₂`).
* `depsLeft`, `depsRight`: partition of `m`'s outgoing dependencies.
* `impl₁, impl₂`, `surf₁, surf₂`, `vol₁, vol₂`: internal cost, surface, and volatility of
  each split sub-node. -/
structure SplitSpec (G : ArchGraph) (m : ℕ) where
  m₁ : ℕ
  m₂ : ℕ
  hm_mem : m ∈ G.nodes
  hm_not_root : m ∉ G.roots
  hm_no_self : m ∉ G.deps m
  hm₁_fresh : m₁ ∉ G.nodes
  hm₂_fresh : m₂ ∉ G.nodes
  hm₁_not_dep : ∀ u, m₁ ∉ G.deps u
  hm₂_not_dep : ∀ u, m₂ ∉ G.deps u
  hm₁₂_ne : m₁ ≠ m₂
  wantsLeft : ℕ → Bool
  depsLeft : Finset ℕ
  depsRight : Finset ℕ
  hdeps_union : depsLeft ∪ depsRight = G.deps m
  impl₁ : ℕ
  impl₂ : ℕ
  surf₁ : ℕ
  surf₂ : ℕ
  vol₁ : ℕ
  vol₂ : ℕ

/-- Split kitchen-sink node `m` in `G` into two cohesive nodes `m₁` and `m₂`, rewiring
each consumer `u` of `m` to depend ONLY on the sub-responsibility (`m₁` or `m₂`) it
actually uses. -/
def splitNode (G : ArchGraph) {m : ℕ} (sp : SplitSpec G m) : ArchGraph where
  nodes := insert sp.m₁ (insert sp.m₂ (G.nodes.erase m))
  deps := fun u =>
    if u = sp.m₁ then sp.depsLeft
    else if u = sp.m₂ then sp.depsRight
    else if m ∈ G.deps u then
      insert (if sp.wantsLeft u then sp.m₁ else sp.m₂) ((G.deps u).erase m)
    else G.deps u
  role := fun u =>
    if u = sp.m₁ ∨ u = sp.m₂ then G.role m else G.role u
  implCost := fun u =>
    if u = sp.m₁ then sp.impl₁
    else if u = sp.m₂ then sp.impl₂
    else G.implCost u
  surface := fun u =>
    if u = sp.m₁ then sp.surf₁
    else if u = sp.m₂ then sp.surf₂
    else G.surface u
  volatility := fun u =>
    if u = sp.m₁ then sp.vol₁
    else if u = sp.m₂ then sp.vol₂
    else G.volatility u
  roots := G.roots

/-- Node-identity projection collapsing split sub-nodes `m₁, m₂` back to `m`. -/
def projectSplit {G : ArchGraph} {m : ℕ} (sp : SplitSpec G m) (u : ℕ) : ℕ :=
  if u = sp.m₁ ∨ u = sp.m₂ then m else u

/-- Every active edge in `G.splitNode sp` projects to an active edge in `G`
(no spurious cross-dependencies are introduced by splitting). -/
theorem edge_projectSplit {G : ArchGraph} {m : ℕ} (sp : SplitSpec G m) {u v : ℕ}
    (h : (G.splitNode sp).Edge u v) :
    G.Edge (projectSplit sp u) (projectSplit sp v) := by
  rcases h with ⟨hu, hv, huv⟩
  have hmemG : ∀ x, x ∈ (G.splitNode sp).nodes → projectSplit sp x ∈ G.nodes := by
    intro x hx
    dsimp only [splitNode, projectSplit] at hx ⊢
    simp only [Finset.mem_insert, Finset.mem_erase] at hx
    rcases hx with rfl | rfl | ⟨_, hxG⟩
    · simp [sp.hm_mem]
    · simp [sp.hm_mem]
    · split_ifs
      · exact sp.hm_mem
      · exact hxG
  refine ⟨hmemG u hu, hmemG v hv, ?_⟩
  dsimp only [splitNode] at huv
  by_cases hu1 : u = sp.m₁
  · subst hu1
    simp only [↓reduceIte] at huv
    have hv_dep : v ∈ G.deps m := by
      rw [← sp.hdeps_union]
      exact Finset.mem_union_left _ huv
    have hv1 : v ≠ sp.m₁ := fun h => sp.hm₁_not_dep m (h ▸ hv_dep)
    have hv2 : v ≠ sp.m₂ := fun h => sp.hm₂_not_dep m (h ▸ hv_dep)
    simp [projectSplit, hv1, hv2, hv_dep]
  · by_cases hu2 : u = sp.m₂
    · subst hu2
      simp only [hu1, ↓reduceIte] at huv
      have hv_dep : v ∈ G.deps m := by
        rw [← sp.hdeps_union]
        exact Finset.mem_union_right _ huv
      have hv1 : v ≠ sp.m₁ := fun h => sp.hm₁_not_dep m (h ▸ hv_dep)
      have hv2 : v ≠ sp.m₂ := fun h => sp.hm₂_not_dep m (h ▸ hv_dep)
      simp [projectSplit, hv1, hv2, hv_dep]
    · simp only [hu1, hu2, ↓reduceIte] at huv
      by_cases hum : m ∈ G.deps u
      · simp only [hum, ↓reduceIte, Finset.mem_insert, Finset.mem_erase] at huv
        rcases huv with hv_split | ⟨_, hv_dep⟩
        · have hv_proj : projectSplit sp v = m := by
            subst hv_split
            unfold projectSplit
            cases sp.wantsLeft u <;> simp
          rw [hv_proj]
          simp [projectSplit, hu1, hu2, hum]
        · have hv1 : v ≠ sp.m₁ := fun h => sp.hm₁_not_dep u (h ▸ hv_dep)
          have hv2 : v ≠ sp.m₂ := fun h => sp.hm₂_not_dep u (h ▸ hv_dep)
          simp [projectSplit, hu1, hu2, hv1, hv2, hv_dep]
      · simp only [hum, ↓reduceIte] at huv
        have hv1 : v ≠ sp.m₁ := fun h => sp.hm₁_not_dep u (h ▸ huv)
        have hv2 : v ≠ sp.m₂ := fun h => sp.hm₂_not_dep u (h ▸ huv)
        simp [projectSplit, hu1, hu2, hv1, hv2, huv]

/-- **Split Reachability Soundness:** Any dependency path in `G.splitNode sp` lifts to
a dependency path in the original graph `G` under `projectSplit sp`. -/
theorem reaches_projectSplit {G : ArchGraph} {m : ℕ} (sp : SplitSpec G m) {u v : ℕ}
    (h : (G.splitNode sp).Reaches u v) :
    G.Reaches (projectSplit sp u) (projectSplit sp v) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | @tail b c _ hbc ih =>
    exact Relation.ReflTransGen.tail ih (edge_projectSplit sp hbc)

end ArchGraph

/-! ### Part 3: General Graph-Partitioning Cohesion (Unifying Cut, Ceremony, and Co-Location) -/

/-- A general finite weighted dependency graph modeling any container boundary
(symbols in a module, files in a directory, or modules under a requirement):
* `demand u`: independent access/maintenance demand on node `u`.
* `exposure u`: cognitive surface + volatility imposed by `u` on co-located nodes.
* `edgeWeight u v`: coupling cost incurred if internal dependency `(u, v)` is forced across
  a cluster boundary (`0` when no edge exists).
* `boundaryCeremony`: structural overhead per additional cluster boundary created. -/
structure PartitionGraph where
  nodes : Finset ℕ
  demand : ℕ → ℕ
  exposure : ℕ → ℕ
  unrelated : ℕ → ℕ → Bool
  edgeWeight : ℕ → ℕ → ℕ
  boundaryCeremony : ℕ

namespace PartitionGraph

/-- Trivial unsplit 1-cluster partition placing every node in cluster `0`. -/
def trivialPart : ℕ → ℕ := fun _ => 0

/-- Bipartition isolating a single node `s` into cluster `1` and all other nodes in `0`. -/
def splitOffPart (s : ℕ) : ℕ → ℕ := fun u => if u = s then 1 else 0

/-- Pairwise co-location cross-contamination between `u` and `v`:
`demand u * exposure v` when `u` and `v` are dependency-unrelated (`unrelated u v = true`),
and `0` when one transitively serves the other. -/
def pairCoLocation (G : PartitionGraph) (u v : ℕ) : ℕ :=
  if G.unrelated u v then G.demand u * G.exposure v else 0

/-- Co-location cross-contamination paid by pairs of distinct **unrelated** nodes placed in
the **same** cluster under `part`. -/
def coLocationCost (G : PartitionGraph) (part : ℕ → ℕ) : ℕ :=
  G.nodes.sum fun u =>
    (G.nodes.erase u).sum fun v =>
      if part v = part u then G.pairCoLocation u v else 0

/-- Co-location cross-contamination **eliminated** by separating distinct **unrelated** nodes
into different clusters under `part`. -/
def coLocationSaved (G : PartitionGraph) (part : ℕ → ℕ) : ℕ :=
  G.nodes.sum fun u =>
    (G.nodes.erase u).sum fun v =>
      if part v ≠ part u then G.pairCoLocation u v else 0

/-- Cross-boundary coupling cost incurred by internal edges forced across distinct clusters. -/
def cutCost (G : PartitionGraph) (part : ℕ → ℕ) : ℕ :=
  G.nodes.sum fun u =>
    (G.nodes.erase u).sum fun v =>
      if part v ≠ part u then G.edgeWeight u v else 0

/-- Number of non-empty clusters induced by `part` on `G.nodes`. -/
def numClusters (G : PartitionGraph) (part : ℕ → ℕ) : ℕ :=
  (G.nodes.image part).card

/-- Boundary ceremony cost for maintaining `numClusters part` separate containers
(`(k - 1)` additional boundaries beyond the unsplit container). -/
def ceremonyCost (G : PartitionGraph) (part : ℕ → ℕ) : ℕ :=
  G.boundaryCeremony * (G.numClusters part - 1)

/-- Total architectural partitioning cost of `(G, part)`:
remaining co-location + cross-boundary cut edges + boundary ceremony. -/
def partitionCost (G : PartitionGraph) (part : ℕ → ℕ) : ℕ :=
  G.coLocationCost part + G.cutCost part + G.ceremonyCost part

theorem cutCost_trivial (G : PartitionGraph) : G.cutCost trivialPart = 0 := by
  unfold cutCost trivialPart
  simp

theorem ceremonyCost_trivial (G : PartitionGraph) : G.ceremonyCost trivialPart = 0 := by
  unfold ceremonyCost numClusters trivialPart
  by_cases h : G.nodes = ∅
  · simp [h]
  · have hne : G.nodes.Nonempty := Finset.ne_empty_iff_nonempty.mp h
    have himg : G.nodes.image (fun _ => (0 : ℕ)) = {0} := by
      ext x
      simp only [Finset.mem_image, Finset.mem_singleton]
      constructor
      · rintro ⟨_, _, rfl⟩; rfl
      · rintro rfl; rcases hne with ⟨u, hu⟩; exact ⟨u, hu, rfl⟩
    simp [himg]

theorem partitionCost_trivial (G : PartitionGraph) :
    G.partitionCost trivialPart = G.coLocationCost trivialPart := by
  unfold partitionCost
  rw [G.cutCost_trivial, G.ceremonyCost_trivial]
  omega

/-- **Exact Co-Location Conservation:** For every partition `part`, remaining co-location
plus eliminated co-location equals the total unsplit co-location of `trivialPart`. -/
theorem coLocation_add_saved (G : PartitionGraph) (part : ℕ → ℕ) :
    G.coLocationCost part + G.coLocationSaved part = G.coLocationCost trivialPart := by
  unfold coLocationCost coLocationSaved trivialPart
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro u _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro v _
  by_cases h : part v = part u
  · simp [h]
  · simp [h]

/-- **Master Graph Cohesion Theorem (Zero Arbitrary Knobs):**
A partition `part` strictly improves upon the unsplit monolith `trivialPart` iff the
eliminated co-location cross-contamination strictly exceeds boundary ceremony plus the
cross-boundary cut edges:
`partitionCost G part < partitionCost G trivialPart ↔
  ceremonyCost G part + cutCost G part < coLocationSaved G part`. -/
theorem partitionCost_lt_trivial_iff (G : PartitionGraph) (part : ℕ → ℕ) :
    G.partitionCost part < G.partitionCost trivialPart ↔
      G.ceremonyCost part + G.cutCost part < G.coLocationSaved part := by
  rw [G.partitionCost_trivial]
  have hcons := G.coLocation_add_saved part
  unfold partitionCost
  omega

/-- **Dense / Tightly-Coupled Monolith Optimality (Kalman Filter Theorem):**
Whenever internal edge coupling dominates pairwise co-location (`demand u * exposure v ≤ edgeWeight u v`
for every distinct active pair `u ≠ v`), **no** partition can beat the unsplit monolith
`trivialPart`: `G.partitionCost trivialPart ≤ G.partitionCost part` unconditionally. -/
theorem trivial_optimal_of_coupling_ge_coLocation (G : PartitionGraph)
    (hcoup : ∀ u ∈ G.nodes, ∀ v ∈ G.nodes.erase u,
      G.pairCoLocation u v ≤ G.edgeWeight u v)
    (part : ℕ → ℕ) :
    G.partitionCost trivialPart ≤ G.partitionCost part := by
  have hle : G.coLocationSaved part ≤ G.cutCost part := by
    unfold coLocationSaved cutCost
    apply Finset.sum_le_sum
    intro u hu
    apply Finset.sum_le_sum
    intro v hv
    split_ifs
    · exact hcoup u hu v hv
    · exact le_rfl
  rw [G.partitionCost_trivial]
  have hcons := G.coLocation_add_saved part
  unfold partitionCost
  omega

/-- **Vertical Call-Chain & SCC Zero-Cross-Contamination Theorem:**
Whenever every pair of distinct nodes in `G` is dependency-related (`unrelated u v = false`,
e.g. a top-down vertical call chain `f₁ → f₂ → … → fₙ` or a strongly connected component),
`coLocationSaved = 0` for **every** partition—so splitting can *never* reduce cost,
even with zero edge weights or zero boundary ceremony! -/
theorem trivial_optimal_of_all_related (G : PartitionGraph)
    (hrel : ∀ u ∈ G.nodes, ∀ v ∈ G.nodes.erase u, G.unrelated u v = false)
    (part : ℕ → ℕ) :
    G.partitionCost trivialPart ≤ G.partitionCost part := by
  apply G.trivial_optimal_of_coupling_ge_coLocation
  intro u hu v hv
  simp [pairCoLocation, hrel u hu v hv]

theorem coLocationSaved_splitOff (G : PartitionGraph) {s : ℕ} (hs : s ∈ G.nodes) :
    G.coLocationSaved (splitOffPart s) =
      (G.nodes.erase s).sum fun u => G.pairCoLocation s u + G.pairCoLocation u s := by
  unfold coLocationSaved splitOffPart
  rw [← Finset.add_sum_erase _ _ hs]
  have hfirst :
      (G.nodes.erase s).sum (fun v =>
        if (if v = s then (1 : ℕ) else 0) ≠ (if s = s then 1 else 0) then
          G.pairCoLocation s v
        else 0) =
      (G.nodes.erase s).sum (fun u => G.pairCoLocation s u) := by
    apply Finset.sum_congr rfl
    intro v hv
    have hne : v ≠ s := (Finset.mem_erase.mp hv).1
    simp [hne]
  have hrest :
      (G.nodes.erase s).sum (fun u =>
        (G.nodes.erase u).sum fun v =>
          if (if v = s then (1 : ℕ) else 0) ≠ (if u = s then 1 else 0) then
            G.pairCoLocation u v
          else 0) =
      (G.nodes.erase s).sum (fun u => G.pairCoLocation u s) := by
    apply Finset.sum_congr rfl
    intro u hu
    have hus : u ≠ s := (Finset.mem_erase.mp hu).1
    have hs_in : s ∈ G.nodes.erase u := Finset.mem_erase.mpr ⟨hus.symm, hs⟩
    rw [← Finset.add_sum_erase _ _ hs_in]
    have hzero : ((G.nodes.erase u).erase s).sum (fun v =>
        if (if v = s then (1 : ℕ) else 0) ≠ (if u = s then 1 else 0) then
          G.pairCoLocation u v
        else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro v hv
      have hvs : v ≠ s := (Finset.mem_erase.mp hv).1
      simp [hvs, hus]
    simp [hus]
  rw [hfirst, hrest, ← Finset.sum_add_distrib]

theorem cutCost_splitOff (G : PartitionGraph) {s : ℕ} (hs : s ∈ G.nodes) :
    G.cutCost (splitOffPart s) =
      (G.nodes.erase s).sum fun u => G.edgeWeight s u + G.edgeWeight u s := by
  unfold cutCost splitOffPart
  rw [← Finset.add_sum_erase _ _ hs]
  have hfirst :
      (G.nodes.erase s).sum (fun v =>
        if (if v = s then (1 : ℕ) else 0) ≠ (if s = s then 1 else 0) then
          G.edgeWeight s v
        else 0) =
      (G.nodes.erase s).sum (fun u => G.edgeWeight s u) := by
    apply Finset.sum_congr rfl
    intro v hv
    have hne : v ≠ s := (Finset.mem_erase.mp hv).1
    simp [hne]
  have hrest :
      (G.nodes.erase s).sum (fun u =>
        (G.nodes.erase u).sum fun v =>
          if (if v = s then (1 : ℕ) else 0) ≠ (if u = s then 1 else 0) then
            G.edgeWeight u v
          else 0) =
      (G.nodes.erase s).sum (fun u => G.edgeWeight u s) := by
    apply Finset.sum_congr rfl
    intro u hu
    have hus : u ≠ s := (Finset.mem_erase.mp hu).1
    have hs_in : s ∈ G.nodes.erase u := Finset.mem_erase.mpr ⟨hus.symm, hs⟩
    rw [← Finset.add_sum_erase _ _ hs_in]
    have hzero : ((G.nodes.erase u).erase s).sum (fun v =>
        if (if v = s then (1 : ℕ) else 0) ≠ (if u = s then 1 else 0) then
          G.edgeWeight u v
        else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro v hv
      have hvs : v ≠ s := (Finset.mem_erase.mp hv).1
      simp [hvs, hus]
    simp [hus]
  rw [hfirst, hrest, ← Finset.sum_add_distrib]

theorem small_node_never_splits_off (G : PartitionGraph) {s : ℕ}
    (hs : s ∈ G.nodes) (hother : (G.nodes.erase s).Nonempty)
    (hsmall :
      (G.nodes.erase s).sum (fun u => G.pairCoLocation s u + G.pairCoLocation u s) ≤
      G.boundaryCeremony +
        (G.nodes.erase s).sum (fun u => G.edgeWeight s u + G.edgeWeight u s)) :
    G.partitionCost trivialPart ≤ G.partitionCost (splitOffPart s) := by
  have hcer : G.ceremonyCost (splitOffPart s) = G.boundaryCeremony := by
    unfold ceremonyCost numClusters splitOffPart
    rcases hother with ⟨t, ht⟩
    have hts : t ≠ s := (Finset.mem_erase.mp ht).1
    have ht_in : t ∈ G.nodes := Finset.mem_of_mem_erase ht
    have himg : G.nodes.image (fun u => if u = s then (1 : ℕ) else 0) = {0, 1} := by
      ext x
      simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨u, _, rfl⟩
        by_cases hus : u = s <;> simp [hus]
      · rintro (rfl | rfl)
        · exact ⟨t, ht_in, by simp [hts]⟩
        · exact ⟨s, hs, by simp⟩
    rw [himg]
    norm_num
  by_contra hlt
  push Not at hlt
  rw [G.partitionCost_lt_trivial_iff, hcer, G.cutCost_splitOff hs, G.coLocationSaved_splitOff hs] at hlt
  omega

/-- **Hub-and-Spoke Vertical-Slice Optimality Theorem (Deriving Hub Separation Without Heuristics):**
Suppose `part` isolates a hub set `H ⊆ G.nodes` (e.g., dispatcher + shared utility leaves)
into cluster `0` and assigns non-hub branches `B = G.nodes \ H` to non-zero clusters with
zero direct inter-branch edges (`∀ u ∈ B, ∀ v ∈ B, part u ≠ part v → edgeWeight u v = 0`).
Then:
1. `cutCost` counts **only** edges touching `H` (zero inter-branch cut).
2. Whenever `ceremonyCost + hubCut < interBranchCrossContamination`, the vertical slice
   `part` strictly beats the unsplit monolith `trivialPart`! -/
theorem hub_and_spoke_split_lt_trivial (G : PartitionGraph) (H : Finset ℕ) (part : ℕ → ℕ)
    (hH_sub : H ⊆ G.nodes)
    (hH_zero : ∀ h ∈ H, part h = 0)
    (hno_cross : ∀ u ∈ G.nodes \ H, ∀ v ∈ G.nodes \ H,
      part u ≠ part v → G.edgeWeight u v = 0)
    (hwins :
      G.ceremonyCost part +
        (H.sum fun h => (G.nodes \ H).sum fun b => G.edgeWeight h b + G.edgeWeight b h) <
      (G.nodes \ H).sum fun u =>
        ((G.nodes \ H).erase u).sum fun v =>
          if part v ≠ part u then G.pairCoLocation u v else 0) :
    G.partitionCost part < G.partitionCost trivialPart := by
  rw [G.partitionCost_lt_trivial_iff]
  set B := G.nodes \ H
  have hunion : H ∪ B = G.nodes := Finset.union_sdiff_of_subset hH_sub
  have hdisj : Disjoint H B := disjoint_sdiff_self_right
  -- 1. Upper-bound `cutCost` by edges touching `H` (since `H` internal edges have `part = 0`
  --    and `B` cross-cluster edges have `edgeWeight = 0`).
  have hcut_le : G.cutCost part ≤
      H.sum fun h => B.sum fun b => G.edgeWeight h b + G.edgeWeight b h := by
    have hsplit_cut : G.cutCost part =
        H.sum (fun u => (G.nodes.erase u).sum fun v =>
          if part v ≠ part u then G.edgeWeight u v else 0) +
        B.sum (fun u => (G.nodes.erase u).sum fun v =>
          if part v ≠ part u then G.edgeWeight u v else 0) := by
      let f : ℕ → ℕ := fun u =>
        (G.nodes.erase u).sum fun v => if part v ≠ part u then G.edgeWeight u v else 0
      change G.nodes.sum f = H.sum f + B.sum f
      rw [← Finset.sum_union hdisj, hunion]
    rw [hsplit_cut]
    have hH_part :
        H.sum (fun u => (G.nodes.erase u).sum fun v =>
          if part v ≠ part u then G.edgeWeight u v else 0) ≤
        H.sum (fun h => B.sum fun b => G.edgeWeight h b) := by
      apply Finset.sum_le_sum
      intro h hh
      have hsub_erase : B ⊆ G.nodes.erase h := by
        intro b hb
        have hb_not_H : b ∉ H := (Finset.mem_sdiff.mp hb).2
        exact Finset.mem_erase.mpr ⟨fun heq => hb_not_H (heq ▸ hh), (Finset.mem_sdiff.mp hb).1⟩
      have hsplit : (G.nodes.erase h).sum (fun v =>
          if part v ≠ part h then G.edgeWeight h v else 0) =
          B.sum (fun b => if part b ≠ part h then G.edgeWeight h b else 0) := by
        symm
        apply Finset.sum_subset hsub_erase
        intro v hv hvB
        have hvG : v ∈ G.nodes := Finset.mem_of_mem_erase hv
        have hvH : v ∈ H := by
          by_contra hnot
          exact hvB (Finset.mem_sdiff.mpr ⟨hvG, hnot⟩)
        simp [hH_zero v hvH, hH_zero h hh]
      rw [hsplit]
      apply Finset.sum_le_sum
      intro b _
      split_ifs <;> omega
    have hB_part :
        B.sum (fun u => (G.nodes.erase u).sum fun v =>
          if part v ≠ part u then G.edgeWeight u v else 0) ≤
        H.sum (fun h => B.sum fun b => G.edgeWeight b h) := by
      rw [Finset.sum_comm]
      apply Finset.sum_le_sum
      intro b hb
      have hsub_erase : H ⊆ G.nodes.erase b := by
        intro h hh
        have hb_not_H : b ∉ H := (Finset.mem_sdiff.mp hb).2
        exact Finset.mem_erase.mpr ⟨fun heq => hb_not_H (heq ▸ hh), hH_sub hh⟩
      have hsplit : (G.nodes.erase b).sum (fun v =>
          if part v ≠ part b then G.edgeWeight b v else 0) =
          H.sum (fun h => if part h ≠ part b then G.edgeWeight b h else 0) := by
        symm
        apply Finset.sum_subset hsub_erase
        intro v hv hvH
        have hvG : v ∈ G.nodes := Finset.mem_of_mem_erase hv
        have hvB : v ∈ B := Finset.mem_sdiff.mpr ⟨hvG, hvH⟩
        split_ifs with hne
        · exact hno_cross b hb v hvB (Ne.symm hne)
        · rfl
      rw [hsplit]
      apply Finset.sum_le_sum
      intro h _
      split_ifs <;> omega
    have hsum_add :
        (H.sum fun h => B.sum fun b => G.edgeWeight h b + G.edgeWeight b h) =
        (H.sum fun h => B.sum fun b => G.edgeWeight h b) +
        (H.sum fun h => B.sum fun b => G.edgeWeight b h) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro h _
      exact Finset.sum_add_distrib
    omega
  -- 2. Lower-bound `coLocationSaved` by inter-branch cross-contamination within `B`.
  have hsaved_ge :
      (B.sum fun u => (B.erase u).sum fun v =>
        if part v ≠ part u then G.pairCoLocation u v else 0) ≤
      G.coLocationSaved part := by
    have hsplit_saved : G.coLocationSaved part =
        H.sum (fun u => (G.nodes.erase u).sum fun v =>
          if part v ≠ part u then G.pairCoLocation u v else 0) +
        B.sum (fun u => (G.nodes.erase u).sum fun v =>
          if part v ≠ part u then G.pairCoLocation u v else 0) := by
      let f : ℕ → ℕ := fun u =>
        (G.nodes.erase u).sum fun v => if part v ≠ part u then G.pairCoLocation u v else 0
      change G.nodes.sum f = H.sum f + B.sum f
      rw [← Finset.sum_union hdisj, hunion]
    rw [hsplit_saved]
    have hB_le :
        (B.sum fun u => (B.erase u).sum fun v =>
          if part v ≠ part u then G.pairCoLocation u v else 0) ≤
        B.sum fun u => (G.nodes.erase u).sum fun v =>
          if part v ≠ part u then G.pairCoLocation u v else 0 := by
      apply Finset.sum_le_sum
      intro u _
      apply Finset.sum_le_sum_of_subset
      intro v hv
      have ⟨hne, hvB⟩ := Finset.mem_erase.mp hv
      exact Finset.mem_erase.mpr ⟨hne, (Finset.mem_sdiff.mp hvB).1⟩
    omega
  omega

/-- **Two-Sided Over-Fragmentation (Merge) Criterion:**
Merging a fragmented partition `part` back into the single container `trivialPart` strictly
reduces total partitioning cost iff the cut + ceremony overhead strictly exceeds the
eliminated co-location (`coLocationSaved G part < ceremonyCost G part + cutCost G part`).
Thus `partitionCost` penalizes **both** under-split kitchen sinks and over-fragmented
micro-files using the exact same objective. -/
theorem trivial_lt_partitionCost_iff (G : PartitionGraph) (part : ℕ → ℕ) :
    G.partitionCost trivialPart < G.partitionCost part ↔
      G.coLocationSaved part < G.ceremonyCost part + G.cutCost part := by
  rw [G.partitionCost_trivial]
  have hcons := G.coLocation_add_saved part
  unfold partitionCost
  omega

end PartitionGraph

/-! ### Part 4: Certified Two-Sided Cohesion `ComplexitySystem` and `SoundReduction` -/

/-- A concrete partitioned implementation: an underlying dependency graph `graph` together
with its current container partition `part` (e.g., module/directory/requirement grouping). -/
structure PartitionedGraph where
  graph : PartitionGraph
  part : ℕ → ℕ

/-- Observation boundary exposing the underlying dependency/behavior graph `pg.graph`
while abstracting away how nodes are grouped into containers (`pg.part`). -/
def observePartitionGraph (pg : PartitionedGraph) : PartitionGraph :=
  pg.graph

/-- Extensional specification depending only on the underlying behavior graph (invariant
under splitting kitchen sinks or merging over-fragmented micro-files). -/
abbrev PartitionSpec := PartitionGraph → Prop

/-- Complexity system for container partitioning using `PartitionGraph.partitionCost`. -/
def partitionSystem : ComplexitySystem PartitionedGraph PartitionSpec where
  Satisfies pg P := P pg.graph
  cost pg := (pg.graph.partitionCost pg.part : NNReal)

theorem partitionSystem_respects_graph (P : PartitionSpec) :
    partitionSystem.RespectsBoundary observePartitionGraph P := by
  intro pg₁ pg₂ hobs hsat
  change P (observePartitionGraph pg₂)
  rw [← hobs]
  exact hsat

/-- **Certified Two-Sided Repartitioning Detector (`repartitionReduction`):**
Given any candidate partition proposer `propose : PartitionGraph → (ℕ → ℕ)` (whether a
**split** breaking up a kitchen sink or a **merge** consolidating over-fragmented
micro-files), fires iff `propose pg.graph` strictly lowers `partitionCost`.
* **Zero False Positives:** Every firing lifts via `SoundReduction.zero_false_positives` to
  certify a strict lower bound on `extrinsic pg P` across *every* behavior-respecting spec `P`. -/
def repartitionReduction (propose : PartitionGraph → (ℕ → ℕ)) :
    partitionSystem.SoundReduction observePartitionGraph where
  apply pg :=
    let cand := propose pg.graph
    if pg.graph.partitionCost cand < pg.graph.partitionCost pg.part then
      some (PartitionedGraph.mk pg.graph cand)
    else
      none
  sound pg pg' h := by
    dsimp only at h
    split_ifs at h with hlt
    cases h
    refine ⟨rfl, ?_⟩
    change ((pg.graph.partitionCost (propose pg.graph) : ℕ) : NNReal) <
      ((pg.graph.partitionCost pg.part : ℕ) : NNReal)
    exact_mod_cast hlt

/-- **Protection of Optimal Partitions:** Whenever no improvement is achieved by `propose`
(e.g. a dense Kalman filter under `trivialPart`, or an already-clean vertical slice),
`repartitionReduction propose` is mathematically guaranteed not to fire. -/
theorem repartitionReduction_protects_optimal (propose : PartitionGraph → (ℕ → ℕ))
    {pg : PartitionedGraph}
    (hopt : pg.graph.partitionCost pg.part ≤ pg.graph.partitionCost (propose pg.graph)) :
    (repartitionReduction propose).apply pg = none := by
  change (if pg.graph.partitionCost (propose pg.graph) < pg.graph.partitionCost pg.part then
    some (PartitionedGraph.mk pg.graph (propose pg.graph)) else none) = none
  have hnot : ¬ pg.graph.partitionCost (propose pg.graph) < pg.graph.partitionCost pg.part :=
    Nat.not_lt.mpr hopt
  simp [hnot]

end CodeComplexity.Models
