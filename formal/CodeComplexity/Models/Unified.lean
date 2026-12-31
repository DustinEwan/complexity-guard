module

public import CodeComplexity.Models.Architecture
public import CodeComplexity.Models.Cohesion

/-!
# Model 5: Unified Structural Cost (Inter-Module Coupling + Intra-Module Co-Location)

`ArchGraph.archCost` (`Architecture.lean`) measures **inter-module** architectural cost:
internal implementation/ceremony cost plus every cross-module dependency edge
(`surface v + volatility v`). Taken in isolation, `archCost` is minimized by collapsing an
entire codebase into a single giant God File (zero cross-module edges ⇒ `interModuleCoupling = 0`).

Conversely, `PartitionGraph.coLocationCost` (`Cohesion.lean`) measures **intra-module**
cross-contamination from cramming dependency-unrelated responsibilities into the same
container. Taken in isolation, `coLocationCost` is minimized by shredding every symbol into
its own micro-file.

This module unifies both models into a single structural cost functional:

$$\text{totalStructuralCost}(U) =
  \underbrace{\sum_{u} \text{implCost}(u)}_{\text{code}} +
  \underbrace{\sum_{u \to v} (\text{surface}(v) + \text{volatility}(v))}_{\text{inter-module coupling}} +
  \underbrace{\sum_{u} \text{intraCoLocation}(u)}_{\text{intra-module co-location}}$$

## Key Theorems

* **Exact Multi-Axis Decomposition (`totalStructuralCost_eq_code_add_cognitive`):**
  `totalStructuralCost = codeCost + (interModuleCoupling + intraModuleCoLocation)`.
* **Why `archCost` Alone Misclassifies God-File Splits (`single_file_monolith_interModuleCoupling_eq_zero`,
  `unified_split_improves_iff`):**
  A 1-file monolith has `interModuleCoupling = 0`, so splitting a genuine God File almost
  always increases `archCost` (`Δarch > 0`) while eliminating a much larger amount of
  intra-module `coLocation` (`ΔcoLoc > Δarch`). Under `totalStructuralCost`, splitting a
  God File strictly **reduces** total complexity iff `Δarch < ΔcoLoc`.
* **Why Micro-File Shredding Still Regresses (`unified_shred_worsens_of_no_coloc_drop`):**
  Splitting a cohesive module (zero or insufficient `coLocation` reduction) strictly
  **increases** `totalStructuralCost`.
* **Interior Modularity Optimum (`modular_beats_monolith_iff`):**
  A modular architecture strictly dominates a 1-file monolith of equal code cost iff
  `interModuleCoupling_mod + intraCoLocation_mod < intraCoLocation_mono`.
* **Certified Unified Refactoring Reduction (`unifiedRefactorReduction`):**
  Any behavior-preserving transformation lowering `totalStructuralCost` is a `SoundReduction`
  with zero false positives.
-/

@[expose] public section

open scoped ENNReal

namespace CodeComplexity.Models

/-- An architectural dependency graph equipped with each active module's intra-module
unrelated co-location cost (`PartitionGraph.coLocationCost` evaluated at `trivialPart`). -/
structure UnifiedArchGraph where
  /-- Inter-module architectural dependency graph. -/
  arch : ArchGraph
  /-- Intra-module unrelated co-location cost for each active module `u`. -/
  intraCoLocation : ℕ → ℕ

namespace UnifiedArchGraph

/-- Internal implementation / ceremony cost across all active modules (`code` axis). -/
def codeCost (U : UnifiedArchGraph) : ℕ :=
  U.arch.nodes.sum U.arch.implCost

/-- Total inter-module dependency coupling across all active edges. -/
def interModuleCoupling (U : UnifiedArchGraph) : ℕ :=
  U.arch.nodes.sum fun u => (U.arch.deps u ∩ U.arch.nodes).sum U.arch.edgeCost

/-- Total intra-module unrelated co-location across all active modules. -/
def intraModuleCoLocation (U : UnifiedArchGraph) : ℕ :=
  U.arch.nodes.sum U.intraCoLocation

/-- Unified cognitive structural load combining inter-module coupling and intra-module
cross-contamination (`cognitive` axis). -/
def cognitiveCost (U : UnifiedArchGraph) : ℕ :=
  U.interModuleCoupling + U.intraModuleCoLocation

/-- Unified total structural complexity: `archCost + intraModuleCoLocation`. -/
def totalStructuralCost (U : UnifiedArchGraph) : ℕ :=
  U.arch.archCost + U.intraModuleCoLocation

theorem archCost_eq_code_add_inter (U : UnifiedArchGraph) :
    U.arch.archCost = U.codeCost + U.interModuleCoupling := by
  unfold ArchGraph.archCost codeCost interModuleCoupling
  exact Finset.sum_add_distrib

/-- **Exact Multi-Axis Decomposition:**
`totalStructuralCost = codeCost + cognitiveCost = codeCost + interModuleCoupling + intraModuleCoLocation`. -/
theorem totalStructuralCost_eq_code_add_cognitive (U : UnifiedArchGraph) :
    U.totalStructuralCost = U.codeCost + U.cognitiveCost := by
  unfold totalStructuralCost cognitiveCost
  rw [U.archCost_eq_code_add_inter, add_assoc]

/-- **Why `ArchGraph.archCost` Alone Prefers a 1-File Monolith:**
Any self-loop-free single-module monolith (`nodes = {m}`, `m ∉ deps m`) has identically
zero inter-module coupling (`interModuleCoupling = 0`), so `archCost = codeCost`. -/
theorem single_file_monolith_interModuleCoupling_eq_zero (U : UnifiedArchGraph) {m : ℕ}
    (hnodes : U.arch.nodes = {m}) (hno_self : m ∉ U.arch.deps m) :
    U.interModuleCoupling = 0 := by
  unfold interModuleCoupling
  rw [hnodes]
  have hinter : U.arch.deps m ∩ ({m} : Finset ℕ) = ∅ := by
    ext x
    simp only [Finset.mem_inter, Finset.mem_singleton, Finset.notMem_empty, iff_false, not_and]
    rintro hx rfl
    exact hno_self hx
  simp [hinter]

theorem single_file_monolith_archCost_eq_codeCost (U : UnifiedArchGraph) {m : ℕ}
    (hnodes : U.arch.nodes = {m}) (hno_self : m ∉ U.arch.deps m) :
    U.arch.archCost = U.codeCost := by
  rw [U.archCost_eq_code_add_inter, U.single_file_monolith_interModuleCoupling_eq_zero hnodes hno_self]
  omega

/-- **God-File Split Net-Improvement Criterion:**
When a refactor increases inter-module `archCost` (`U₁.arch.archCost ≤ U₂.arch.archCost`)
while decreasing intra-module co-location (`U₂.intraModuleCoLocation ≤ U₁.intraModuleCoLocation`),
it strictly lowers unified `totalStructuralCost` iff the eliminated co-location strictly
exceeds the added `archCost`:
`totalStructuralCost U₂ < totalStructuralCost U₁ ↔ ΔarchCost < ΔintraCoLocation`. -/
theorem unified_split_improves_iff (U₁ U₂ : UnifiedArchGraph)
    (harch : U₁.arch.archCost ≤ U₂.arch.archCost)
    (hcoloc : U₂.intraModuleCoLocation ≤ U₁.intraModuleCoLocation) :
    U₂.totalStructuralCost < U₁.totalStructuralCost ↔
      U₂.arch.archCost - U₁.arch.archCost <
      U₁.intraModuleCoLocation - U₂.intraModuleCoLocation := by
  unfold totalStructuralCost
  omega

/-- **Micro-File Shredding Regression Theorem:**
When a split increases `archCost` without reducing intra-module co-location
(`U₁.intraModuleCoLocation ≤ U₂.intraModuleCoLocation`), it strictly **increases**
`totalStructuralCost`—penalizing needless micro-file fragmentation. -/
theorem unified_shred_worsens_of_no_coloc_drop (U₁ U₂ : UnifiedArchGraph)
    (harch : U₁.arch.archCost < U₂.arch.archCost)
    (hcoloc : U₁.intraModuleCoLocation ≤ U₂.intraModuleCoLocation) :
    U₁.totalStructuralCost < U₂.totalStructuralCost := by
  unfold totalStructuralCost
  omega

/-- **Interior Modularity Optimum (Modular Architecture Beats 1-File Monolith):**
Against a self-loop-free 1-file monolith `U_mono` of equal `codeCost`, a modular
architecture `U_mod` strictly lowers `totalStructuralCost` iff its combined inter-module
coupling and remaining intra-module co-location is strictly smaller than the monolith's
intra-module cross-contamination. -/
theorem modular_beats_monolith_iff (U_mono U_mod : UnifiedArchGraph) {m : ℕ}
    (hnodes : U_mono.arch.nodes = {m})
    (hno_self : m ∉ U_mono.arch.deps m)
    (hcode : U_mod.codeCost = U_mono.codeCost) :
    U_mod.totalStructuralCost < U_mono.totalStructuralCost ↔
      U_mod.interModuleCoupling + U_mod.intraModuleCoLocation <
      U_mono.intraModuleCoLocation := by
  rw [U_mono.totalStructuralCost_eq_code_add_cognitive,
    U_mod.totalStructuralCost_eq_code_add_cognitive]
  unfold cognitiveCost
  rw [U_mono.single_file_monolith_interModuleCoupling_eq_zero hnodes hno_self, hcode]
  omega

end UnifiedArchGraph

/-! ### Certified Unified Structural `ComplexitySystem` and `SoundReduction` -/

/-- Extensional specification over unified architectures parameterized by an abstract
observation boundary `obs : UnifiedArchGraph → Obs`. -/
def unifiedSystem {Obs : Type*} (obs : UnifiedArchGraph → Obs) :
    ComplexitySystem UnifiedArchGraph (Obs → Prop) where
  Satisfies U P := P (obs U)
  cost U := (U.totalStructuralCost : NNReal)

theorem unifiedSystem_respects_obs {Obs : Type*} (obs : UnifiedArchGraph → Obs)
    (P : Obs → Prop) :
    (unifiedSystem obs).RespectsBoundary obs P := by
  intro U₁ U₂ hobs hsat
  change P (obs U₂)
  rw [← hobs]
  exact hsat

/-- **Certified Unified Structural Refactoring Reduction:**
Any observation-preserving architectural refactoring `step` (splitting a God file, splitting
a wide-surface God contract, merging over-fragmented micro-files, or bypassing a wrapper)
fires iff it strictly lowers `totalStructuralCost`, certifying strictly positive extrinsic
complexity with zero false positives across all observation-respecting specs. -/
def unifiedRefactorReduction {Obs : Type*} (obs : UnifiedArchGraph → Obs)
    (step : UnifiedArchGraph → UnifiedArchGraph)
    (hpres : ∀ U, obs (step U) = obs U) :
    (unifiedSystem obs).SoundReduction obs where
  apply U :=
    let U' := step U
    if U'.totalStructuralCost < U.totalStructuralCost then some U' else none
  sound U U' h := by
    dsimp only at h
    split_ifs at h with hlt
    cases h
    refine ⟨hpres U, ?_⟩
    change (( (step U).totalStructuralCost : ℕ) : NNReal) < ((U.totalStructuralCost : ℕ) : NNReal)
    exact_mod_cast hlt

end CodeComplexity.Models
