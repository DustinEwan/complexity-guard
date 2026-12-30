module

public import CodeComplexity.Models.CallGraph

/-!
# Example: On-Prem Library Catalog vs. Library Catalog as a Service

Exercises `Core.Refines`, `Core.extrinsic_strict_anti`, the 3-way decomposition, and
`Models.CallGraph.deadCodeReduction`:
* `onPremCatalogSpec` has intrinsic complexity `8`.
* `saasCatalogSpec` strengthens `onPremCatalogSpec` with intrinsic complexity `26`.
* `bloatedOnPremImpl` (cost `30`) has `E = 22` against On-Prem (`18` spec-excess + `4` dead
  code), dropping strictly to `E = 4` when upgraded to SaaS—while spec-free dead-code
  detection certifies `E ≥ 4` without knowing either spec.
-/

@[expose] public section

open scoped ENNReal
open CodeComplexity.Models

namespace CodeComplexity.Examples

def modCatalogCore : ℕ := 1
def modLocalStorage : ℕ := 2
def modMultiTenantAuth : ℕ := 3
def modK8sOrchestrator : ℕ := 4
def modUnusedLegacy : ℕ := 5

def catalogWeight : ℕ → ℕ
  | 1 => 5   -- Catalog core domain logic
  | 2 => 3   -- Local storage engine
  | 3 => 8   -- Multi-tenant auth & compliance
  | 4 => 10  -- Distributed K8s / HA orchestration
  | 5 => 4   -- Dead legacy XML adapter
  | _ => 1

def onPremCatalogSpec : GraphSpec := fun obs =>
  modCatalogCore ∈ obs.reachableNodes ∧
  modLocalStorage ∈ obs.reachableNodes ∧
  obs.restrictedWeight modCatalogCore ≥ 5 ∧
  obs.restrictedWeight modLocalStorage ≥ 3

def saasCatalogSpec : GraphSpec := fun obs =>
  onPremCatalogSpec obs ∧
  modMultiTenantAuth ∈ obs.reachableNodes ∧
  modK8sOrchestrator ∈ obs.reachableNodes ∧
  obs.restrictedWeight modMultiTenantAuth ≥ 8 ∧
  obs.restrictedWeight modK8sOrchestrator ≥ 10

theorem saas_refines_onPrem :
    graphSystem.Refines saasCatalogSpec onPremCatalogSpec :=
  fun _ h => h.1

def bloatedOnPremImpl : CodeGraph where
  nodes := {modCatalogCore, modLocalStorage, modMultiTenantAuth,
            modK8sOrchestrator, modUnusedLegacy}
  deps := fun u =>
    if u = modCatalogCore then {modLocalStorage, modMultiTenantAuth, modK8sOrchestrator}
    else ∅
  weight := catalogWeight
  roots := {modCatalogCore}

def minimalOnPremImpl : CodeGraph where
  nodes := {modCatalogCore, modLocalStorage}
  deps := fun u => if u = modCatalogCore then {modLocalStorage} else ∅
  weight := catalogWeight
  roots := {modCatalogCore}

def minimalSaaSImpl : CodeGraph where
  nodes := {modCatalogCore, modLocalStorage, modMultiTenantAuth, modK8sOrchestrator}
  deps := fun u =>
    if u = modCatalogCore then {modLocalStorage, modMultiTenantAuth, modK8sOrchestrator}
    else ∅
  weight := catalogWeight
  roots := {modCatalogCore}

theorem bloatedOnPremImpl_totalWeight : bloatedOnPremImpl.totalWeight = 30 := by decide
theorem minimalOnPremImpl_totalWeight : minimalOnPremImpl.totalWeight = 8 := by decide
theorem minimalSaaSImpl_totalWeight : minimalSaaSImpl.totalWeight = 26 := by decide
theorem bloatedOnPremImpl_deadWeight : bloatedOnPremImpl.deadWeight = 4 := by decide

theorem bloatedOnPrem_satisfies_saas :
    graphSystem.Satisfies bloatedOnPremImpl saasCatalogSpec := by
  change saasCatalogSpec bloatedOnPremImpl.observe
  unfold saasCatalogSpec onPremCatalogSpec CodeGraph.observe
  decide

theorem minimalOnPrem_satisfies_onPrem :
    graphSystem.Satisfies minimalOnPremImpl onPremCatalogSpec := by
  change onPremCatalogSpec minimalOnPremImpl.observe
  unfold onPremCatalogSpec CodeGraph.observe
  decide

theorem minimalSaaS_satisfies_saas :
    graphSystem.Satisfies minimalSaaSImpl saasCatalogSpec := by
  change saasCatalogSpec minimalSaaSImpl.observe
  unfold saasCatalogSpec onPremCatalogSpec CodeGraph.observe
  decide

theorem intrinsic_onPremCatalogSpec :
    graphSystem.intrinsic onPremCatalogSpec = 8 := by
  apply le_antisymm
  · have h : graphSystem.intrinsic onPremCatalogSpec ≤
        ((minimalOnPremImpl.totalWeight : NNReal) : ℝ≥0∞) :=
      graphSystem.intrinsic_le_cost minimalOnPrem_satisfies_onPrem
    rw [minimalOnPremImpl_totalWeight] at h
    exact h
  · rw [graphSystem.le_intrinsic_iff]
    intro G hG
    rcases hG with ⟨h1, h2, hw1, hw2⟩
    have hsub : ({modCatalogCore, modLocalStorage} : Finset ℕ) ⊆ G.nodes := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact G.reachable_subset_nodes h1
      · exact G.reachable_subset_nodes h2
    have hsum_le : ({modCatalogCore, modLocalStorage} : Finset ℕ).sum G.weight ≤ G.totalWeight := by
      unfold CodeGraph.totalWeight
      rw [← Finset.sum_sdiff hsub]
      exact Nat.le_add_left _ _
    have hne : modCatalogCore ≠ modLocalStorage := by decide
    rw [Finset.sum_pair hne] at hsum_le
    dsimp only [CodeGraph.observe] at h1 h2 hw1 hw2
    simp only [h1, h2, ↓reduceIte] at hw1 hw2
    have h8 : 8 ≤ G.totalWeight := by omega
    change (8 : ℝ≥0∞) ≤ ((G.totalWeight : NNReal) : ℝ≥0∞)
    exact_mod_cast h8

theorem intrinsic_saasCatalogSpec :
    graphSystem.intrinsic saasCatalogSpec = 26 := by
  apply le_antisymm
  · have h : graphSystem.intrinsic saasCatalogSpec ≤
        ((minimalSaaSImpl.totalWeight : NNReal) : ℝ≥0∞) :=
      graphSystem.intrinsic_le_cost minimalSaaS_satisfies_saas
    rw [minimalSaaSImpl_totalWeight] at h
    exact h
  · rw [graphSystem.le_intrinsic_iff]
    intro G hG
    rcases hG with ⟨⟨h1, h2, hw1, hw2⟩, h3, h4, hw3, hw4⟩
    let S4 : Finset ℕ := {modCatalogCore, modLocalStorage, modMultiTenantAuth, modK8sOrchestrator}
    have hsub : S4 ⊆ G.nodes := by
      intro x hx
      simp only [S4, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact G.reachable_subset_nodes h1
      · exact G.reachable_subset_nodes h2
      · exact G.reachable_subset_nodes h3
      · exact G.reachable_subset_nodes h4
    have hsum_le : S4.sum G.weight ≤ G.totalWeight := by
      unfold CodeGraph.totalWeight
      rw [← Finset.sum_sdiff hsub]
      exact Nat.le_add_left _ _
    have hS4 : S4.sum G.weight =
        G.weight modCatalogCore + G.weight modLocalStorage +
        G.weight modMultiTenantAuth + G.weight modK8sOrchestrator := by
      simp only [S4]
      rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
          Finset.sum_insert (by decide), Finset.sum_singleton]
      omega
    dsimp only [CodeGraph.observe] at h1 h2 h3 h4 hw1 hw2 hw3 hw4
    simp only [h1, h2, h3, h4, ↓reduceIte] at hw1 hw2 hw3 hw4
    have h26 : 26 ≤ G.totalWeight := by omega
    change (26 : ℝ≥0∞) ≤ ((G.totalWeight : NNReal) : ℝ≥0∞)
    exact_mod_cast h26

theorem bloatedOnPrem_extrinsic_onPrem :
    graphSystem.extrinsic bloatedOnPremImpl onPremCatalogSpec = 22 := by
  unfold ComplexitySystem.extrinsic ComplexitySystem.costInf
  rw [intrinsic_onPremCatalogSpec]
  change ((bloatedOnPremImpl.totalWeight : NNReal) : ℝ≥0∞) - 8 = 22
  rw [bloatedOnPremImpl_totalWeight]
  exact ENNReal.sub_eq_of_eq_add (by norm_num) (by norm_num)

theorem bloatedOnPrem_extrinsic_saas :
    graphSystem.extrinsic bloatedOnPremImpl saasCatalogSpec = 4 := by
  unfold ComplexitySystem.extrinsic ComplexitySystem.costInf
  rw [intrinsic_saasCatalogSpec]
  change ((bloatedOnPremImpl.totalWeight : NNReal) : ℝ≥0∞) - 26 = 4
  rw [bloatedOnPremImpl_totalWeight]
  exact ENNReal.sub_eq_of_eq_add (by norm_num) (by norm_num)

theorem bloatedOnPrem_deadCode_certified_without_spec :
    (4 : ℝ≥0∞) ≤ graphSystem.extrinsic bloatedOnPremImpl onPremCatalogSpec ∧
    (4 : ℝ≥0∞) ≤ graphSystem.extrinsic bloatedOnPremImpl saasCatalogSpec := by
  have h1 := deadWeight_le_extrinsic
    (saas_refines_onPrem bloatedOnPremImpl bloatedOnPrem_satisfies_saas)
    (by rw [bloatedOnPremImpl_deadWeight]; decide)
  have h2 := deadWeight_le_extrinsic
    bloatedOnPrem_satisfies_saas
    (by rw [bloatedOnPremImpl_deadWeight]; decide)
  rw [bloatedOnPremImpl_deadWeight] at h1 h2
  exact ⟨by simpa using h1, by simpa using h2⟩

end CodeComplexity.Examples
