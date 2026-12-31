module

public import CodeComplexity.Decomposition
public import CodeComplexity.Models.Cohesion
public import CodeComplexity.Models.Unified

/-!
# Example: Responsibility Cohesion, Hierarchical Rollups, and Cross-Layer Delegation

Exercises the two general theories added for scale-invariant cohesion and hierarchical
specifications:

1. **Cohesive Monolith Protection (`kalmanFilter_protected`):**
   A large single-responsibility Kalman filter (`clusters.card = 1`, surface = 50,
   volatility = 10) has zero cross-contamination and is provably never cheaper to split.
2. **3-Language Horizontal Kitchen-Sink (`horizontalExtractors_extrinsic`):**
   Merging 3 parallel language extractors (TypeScript, Rust, Python) into one horizontal
   module incurs `3 * 2 * 2 * 10 = 120` units of cross-contamination debt; vertical
   slicing strictly reduces complexity even after paying module-header split ceremony.
3. **Hierarchical `cx.extract-ir` Additive Rollup (`extractIR_exact_rollup`):**
   Decomposing `cx.extract-ir` into `{typescript, rust, python}` satisfies exact additive
   intrinsic & extrinsic rollups (`I(parent) = ∑ I(leaf)` and `E(i, parent) = ∑ E(leaf)`).
4. **HIPAA Cross-Layer Delegation (`hipaa_delegated_zero_local_budget`):**
   A requirement delegated to an external infrastructure layer (`encryption_at_rest`) has
   local intrinsic complexity `0`; any local code mapped to it is 100% extrinsic excess.
-/

@[expose] public section

open scoped ENNReal
open CodeComplexity.Models

namespace CodeComplexity.Examples

/-! ### 1. Cohesive Large Monolith (Kalman Filter) Is Protected -/

def kalmanFilterContainer : ContainerScenario Unit where
  clusters := {()}
  consumers := fun _ => 5
  surface := fun _ => 50
  volatility := fun _ => 10
  baseImplCost := 100
  splitCeremony := 2

theorem kalmanFilter_zero_crossContamination :
    kalmanFilterContainer.crossContamination = 0 :=
  kalmanFilterContainer.crossContamination_eq_zero_of_card_le_one (by decide)

theorem kalmanFilter_protected :
    kalmanFilterContainer.mergedCost ≤ kalmanFilterContainer.splitCost :=
  kalmanFilterContainer.cohesive_single_cluster_never_splits (by decide)

/-! ### 2. 3-Language Horizontal Kitchen Sink (TS + Rust + Python) -/

inductive ExtractorLang
  | ts
  | rust
  | python
  deriving DecidableEq

def horizontalExtractors : ContainerScenario ExtractorLang where
  clusters := {.ts, .rust, .python}
  consumers := fun _ => 2
  surface := fun _ => 8
  volatility := fun _ => 2
  baseImplCost := 60
  splitCeremony := 6

theorem horizontalExtractors_crossContamination :
    horizontalExtractors.crossContamination = 120 := by
  have h := horizontalExtractors.parallel_uniform_crossContamination (N := 2) (E := 10)
    (fun r _ => rfl)
    (fun r _ => by rfl)
  have hcard : horizontalExtractors.clusters.card = 3 := by decide
  rw [h, hcard]

theorem horizontalExtractors_vertical_slice_wins :
    horizontalExtractors.splitCost < horizontalExtractors.mergedCost := by
  rw [horizontalExtractors.split_lt_merged_iff, horizontalExtractors_crossContamination]
  norm_num [horizontalExtractors]

/-! ### 3. Hierarchical `cx.extract-ir` Additive Rollup (`own` + `children`) -/

/-- An implementation tracking cross-cutting orchestration/AST metrics (`ownCost`) plus
per-language cost contributions (`ts`, `rust`, `python`). -/
structure ExtractIRImpl where
  ownCost : ℕ
  tsCost : ℕ
  rustCost : ℕ
  pyCost : ℕ

inductive ExtractIRReq
  | ownCore
  | leaf (lang : ExtractorLang)
  | parentExtractIR
  deriving DecidableEq

/-- Minimum required intrinsic cost per language: TS = 10, Rust = 12, Python = 8. -/
def langMinCost : ExtractorLang → ℕ
  | .ts => 10
  | .rust => 12
  | .python => 8

def langImplCost (i : ExtractIRImpl) : ExtractorLang → ℕ
  | .ts => i.tsCost
  | .rust => i.rustCost
  | .python => i.pyCost

def extractIRSystem : ComplexitySystem ExtractIRImpl ExtractIRReq where
  Satisfies i
    | .ownCore => 6 ≤ i.ownCost
    | .leaf l => langMinCost l ≤ langImplCost i l
    | .parentExtractIR => 6 ≤ i.ownCost ∧ ∀ l : ExtractorLang, langMinCost l ≤ langImplCost i l
  cost i := ((i.ownCost + i.tsCost + i.rustCost + i.pyCost : ℕ) : NNReal)

def allLangs : Finset ExtractorLang := {.ts, .rust, .python}

def projOwn (i : ExtractIRImpl) : ExtractIRImpl := ⟨i.ownCost, 0, 0, 0⟩

def projLang : ExtractorLang → ExtractIRImpl → ExtractIRImpl
  | .ts, i => ⟨0, i.tsCost, 0, 0⟩
  | .rust, i => ⟨0, 0, i.rustCost, 0⟩
  | .python, i => ⟨0, 0, 0, i.pyCost⟩

def composeExtractIR (i₀ : ExtractIRImpl) (f : ExtractorLang → ExtractIRImpl) : ExtractIRImpl :=
  ⟨i₀.ownCost, (f .ts).tsCost, (f .rust).rustCost, (f .python).pyCost⟩

theorem extractIR_isHierarchicalDecomp :
    extractIRSystem.IsHierarchicalDecomp .ownCore allLangs ExtractIRReq.leaf .parentExtractIR := by
  intro i
  constructor
  · rintro ⟨hown, hlangs⟩
    exact ⟨hown, fun l _ => hlangs l⟩
  · rintro ⟨hown, hlangs⟩
    exact ⟨hown, fun l => hlangs l (by cases l <;> decide)⟩

theorem extractIR_exact_intrinsic_rollup :
    extractIRSystem.intrinsic .parentExtractIR =
      extractIRSystem.intrinsic .ownCore +
      allLangs.sum (fun l => extractIRSystem.intrinsic (.leaf l)) := by
  refine extractIRSystem.intrinsic_eq_own_add_sum_of_orthogonal
    extractIR_isHierarchicalDecomp
    composeExtractIR ?_ ?_ projOwn projLang ?_ ?_
  · intro i₀ f
    change (((i₀.ownCost + (f .ts).tsCost + (f .rust).rustCost + (f .python).pyCost : ℕ) : NNReal)) ≤
      extractIRSystem.cost i₀ +
      allLangs.sum fun l => extractIRSystem.cost (f l)
    have hsum : allLangs.sum (fun l => extractIRSystem.cost (f l)) =
        extractIRSystem.cost (f .ts) + extractIRSystem.cost (f .rust) + extractIRSystem.cost (f .python) := by
      simp [allLangs, add_assoc]
    rw [hsum]
    dsimp [extractIRSystem]
    norm_cast
    omega
  · intro i₀ f hown hf
    exact ⟨hown, fun l hl => by cases l <;> exact hf _ hl⟩
  · intro i hi
    exact ⟨hi.1, fun l _ => by cases l <;> exact hi.2 _⟩
  · intro i _
    have hsum : extractIRSystem.cost (projOwn i) +
        allLangs.sum (fun l => extractIRSystem.cost (projLang l i)) =
        extractIRSystem.cost i := by
      simp [allLangs, projOwn, projLang, extractIRSystem, add_assoc]
    exact le_of_eq hsum

theorem extractIR_exact_extrinsic_rollup {i : ExtractIRImpl}
    (hi : extractIRSystem.Satisfies i .parentExtractIR) :
    extractIRSystem.extrinsic i .parentExtractIR =
      extractIRSystem.extrinsic (projOwn i) .ownCore +
      allLangs.sum (fun l => extractIRSystem.extrinsic (projLang l i) (.leaf l)) := by
  refine extractIRSystem.extrinsic_eq_own_add_sum_of_orthogonal projOwn projLang
    extractIR_exact_intrinsic_rollup hi hi.1
    (fun l _ => by cases l <;> exact hi.2 _)
    ?_
  simp [allLangs, projOwn, projLang, extractIRSystem, add_assoc]

/-! ### 4. HIPAA Cross-Layer Delegation Zero Local Budget -/

/-- Local application code size (`ℕ`) paired with external infra encryption flag (`Bool`). -/
def hipaaFullSat (_loc : ℕ) (infraEncrypted : Bool) (_req : Unit) : Prop :=
  infraEncrypted = true

/-- When `hipaa.encryption-at-rest` is delegated to infrastructure (`infraEncrypted = true`),
its local intrinsic complexity is `0`, and any local module of cost `c` mapped to it
introduces `c` units of pure extrinsic complexity. -/
theorem hipaa_delegated_zero_local_budget (c : ℕ) :
    (ComplexitySystem.localLayerView hipaaFullSat (fun n : ℕ => (n : NNReal)) true).intrinsic () = 0 ∧
    (ComplexitySystem.localLayerView hipaaFullSat (fun n : ℕ => (n : NNReal)) true).extrinsic c () =
      (c : ℝ≥0∞) := by
  have h := ComplexitySystem.delegated_local_intrinsic_eq_zero
    hipaaFullSat (fun n : ℕ => (n : NNReal)) true ()
    (fun _ => rfl) 0 (by simp)
  exact ⟨h.1, by simpa using h.2 c⟩

/-! ### 5. General `PartitionGraph` Exercises (Zero Magic Knobs!) -/

/-- **Dense Kalman-Filter Graph:** 3 tightly-coupled stages (`predict = 0`, `update = 1`,
`covariance = 2`) where pairwise edge coupling (`20`) dominates pairwise co-location (`3 * 3 = 9`).
By `trivial_optimal_of_coupling_ge_coLocation`, **no** partition can beat the unsplit monolith. -/
def kalmanPartitionGraph : PartitionGraph where
  nodes := {0, 1, 2}
  demand := fun _ => 3
  exposure := fun _ => 3
  unrelated := fun _ _ => false
  edgeWeight := fun u v => if u = v then 0 else 20
  boundaryCeremony := 10

theorem kalmanPartitionGraph_never_splits (part : ℕ → ℕ) :
    kalmanPartitionGraph.partitionCost PartitionGraph.trivialPart ≤
      kalmanPartitionGraph.partitionCost part := by
  apply kalmanPartitionGraph.trivial_optimal_of_all_related
  intro _ _ _ _
  rfl

/-- **Tiny Helper Absorption:** Splitting a small helper (`node 2`, demand = 1, exposure = 1)
out of a cohesive pair (`nodes 0, 1`) pays ceremony `15` + cut `2` > saved `12`, so
`small_node_never_splits_off` proves the helper stays absorbed without any size-cap heuristic. -/
def tinyHelperGraph : PartitionGraph where
  nodes := {0, 1, 2}
  demand
    | 2 => 1
    | _ => 3
  exposure
    | 2 => 1
    | _ => 3
  unrelated := fun u v => u != v
  edgeWeight
    | 0, 2 => 1
    | 1, 2 => 1
    | _, _ => 0
  boundaryCeremony := 15

theorem tinyHelperGraph_stays_absorbed :
    tinyHelperGraph.partitionCost PartitionGraph.trivialPart ≤
      tinyHelperGraph.partitionCost (PartitionGraph.splitOffPart 2) := by
  apply tinyHelperGraph.small_node_never_splits_off (s := 2) (by decide) ⟨0, by decide⟩
  decide

/-- **Hub-and-Spoke 3-Language Extractor (`mod.rs = 0`, `metrics.rs = 1`, `TS = 2`, `Rust = 3`,
`Python = 4`):** Putting hub `{0, 1}` in cluster `0` and each language in its own cluster
`1, 2, 3` eliminates `3 * 2 * (10 * 10) = 600` cross-language co-location while paying only
`3 * 10 = 30` ceremony + `6 * 2 = 12` hub edges—deriving hub separation purely from cost! -/
def hubAndSpokeExtractors : PartitionGraph where
  nodes := {0, 1, 2, 3, 4}
  demand
    | 0 => 2
    | 1 => 2
    | _ => 10
  exposure
    | 0 => 2
    | 1 => 2
    | _ => 10
  -- Only the 3 language branches `{2, 3, 4}` are mutually unrelated; hub `0` reaches all
  -- branches and all branches reach utility leaf `1`!
  unrelated := fun u v => u >= 2 && v >= 2 && u != v
  edgeWeight
    | 0, 2 => 2
    | 0, 3 => 2
    | 0, 4 => 2
    | 2, 1 => 2
    | 3, 1 => 2
    | 4, 1 => 2
    | _, _ => 0
  boundaryCeremony := 10

def verticalSlicePart : ℕ → ℕ
  | 0 => 0
  | 1 => 0
  | 2 => 1
  | 3 => 2
  | 4 => 3
  | _ => 0

theorem hubAndSpokeExtractors_vertical_slice_wins :
    hubAndSpokeExtractors.partitionCost verticalSlicePart <
      hubAndSpokeExtractors.partitionCost PartitionGraph.trivialPart := by
  apply hubAndSpokeExtractors.hub_and_spoke_split_lt_trivial (H := {0, 1})
  · decide
  · decide
  · decide
  · decide

/-! ### 6. Granular Sub-Requirement Retirement (`extract-ir` retiring `.python`) -/

/-- System obtained by retiring `.python` (`none`) from `cx.extract-ir` while retaining
`ownCore`, `.ts`, and `.rust`. -/
def extractIRRetireSystem : ComplexitySystem ExtractIRImpl (Option ExtractIRReq) where
  Satisfies i
    | some r => extractIRSystem.Satisfies i r
    | none => 6 ≤ i.ownCost ∧ 10 ≤ i.tsCost ∧ 12 ≤ i.rustCost
  cost i := extractIRSystem.cost i

/-- Retiring `{.python}` from an optimal implementation of `cx.extract-ir` immediately flips
Python's exact intrinsic complexity (`8`) from intrinsic to detectable extrinsic complexity,
proving why hierarchical decomposition enables granular spec-retirement accounting. -/
theorem extractIR_retire_python_flips_8_to_extrinsic :
    let optImpl : ExtractIRImpl := ⟨6, 10, 12, 8⟩
    extractIRRetireSystem.Satisfies optImpl none ∧
    extractIRRetireSystem.extrinsic optImpl none = (8 : ℝ≥0∞) := by
  intro optImpl
  have hfull : extractIRRetireSystem.IsHierarchicalDecomp
      (some .ownCore) allLangs (fun l => some (.leaf l)) (some .parentExtractIR) := by
    intro i
    simpa [extractIRRetireSystem] using extractIR_isHierarchicalDecomp i
  have hrem : extractIRRetireSystem.IsHierarchicalDecomp
      (some .ownCore) (allLangs \ {.python}) (fun l => some (.leaf l)) none := by
    intro i
    constructor
    · rintro ⟨hown, hts, hrust⟩
      refine ⟨hown, fun l hl => ?_⟩
      have hl_cases : l = .ts ∨ l = .rust := by
        cases l <;> simp [allLangs] at hl ⊢
      rcases hl_cases with rfl | rfl
      · exact hts
      · exact hrust
    · rintro ⟨hown, hsub⟩
      exact ⟨hown, hsub .ts (by decide), hsub .rust (by decide)⟩
  have hI_own : extractIRRetireSystem.intrinsic (some .ownCore) = 6 := by
    apply le_antisymm
    · exact extractIRRetireSystem.intrinsic_le_cost (i := ⟨6, 0, 0, 0⟩) (by simp [extractIRRetireSystem, extractIRSystem])
    · rw [extractIRRetireSystem.le_intrinsic_iff]
      intro i hi
      change ((6 : ℕ) : ℝ≥0∞) ≤ ((i.ownCost + i.tsCost + i.rustCost + i.pyCost : ℕ) : ℝ≥0∞)
      exact_mod_cast Nat.le_trans hi (by omega)
  have hI_ts : extractIRRetireSystem.intrinsic (some (.leaf .ts)) = 10 := by
    apply le_antisymm
    · exact extractIRRetireSystem.intrinsic_le_cost (i := ⟨0, 10, 0, 0⟩) (by simp [extractIRRetireSystem, extractIRSystem, langMinCost, langImplCost])
    · rw [extractIRRetireSystem.le_intrinsic_iff]
      intro i hi
      dsimp [extractIRRetireSystem, extractIRSystem, langMinCost, langImplCost] at hi
      change ((10 : ℕ) : ℝ≥0∞) ≤ ((i.ownCost + i.tsCost + i.rustCost + i.pyCost : ℕ) : ℝ≥0∞)
      exact_mod_cast (show 10 ≤ i.ownCost + i.tsCost + i.rustCost + i.pyCost by omega)
  have hI_rust : extractIRRetireSystem.intrinsic (some (.leaf .rust)) = 12 := by
    apply le_antisymm
    · exact extractIRRetireSystem.intrinsic_le_cost (i := ⟨0, 0, 12, 0⟩) (by simp [extractIRRetireSystem, extractIRSystem, langMinCost, langImplCost])
    · rw [extractIRRetireSystem.le_intrinsic_iff]
      intro i hi
      dsimp [extractIRRetireSystem, extractIRSystem, langMinCost, langImplCost] at hi
      change ((12 : ℕ) : ℝ≥0∞) ≤ ((i.ownCost + i.tsCost + i.rustCost + i.pyCost : ℕ) : ℝ≥0∞)
      exact_mod_cast (show 12 ≤ i.ownCost + i.tsCost + i.rustCost + i.pyCost by omega)
  have hI_py : extractIRRetireSystem.intrinsic (some (.leaf .python)) = 8 := by
    apply le_antisymm
    · exact extractIRRetireSystem.intrinsic_le_cost (i := ⟨0, 0, 0, 8⟩) (by simp [extractIRRetireSystem, extractIRSystem, langMinCost, langImplCost])
    · rw [extractIRRetireSystem.le_intrinsic_iff]
      intro i hi
      dsimp [extractIRRetireSystem, extractIRSystem, langMinCost, langImplCost] at hi
      change ((8 : ℕ) : ℝ≥0∞) ≤ ((i.ownCost + i.tsCost + i.rustCost + i.pyCost : ℕ) : ℝ≥0∞)
      exact_mod_cast (show 8 ≤ i.ownCost + i.tsCost + i.rustCost + i.pyCost by omega)
  have hI_full : extractIRRetireSystem.intrinsic (some .parentExtractIR) =
      extractIRRetireSystem.intrinsic (some .ownCore) +
      allLangs.sum (fun l => extractIRRetireSystem.intrinsic (some (.leaf l))) := by
    have hsum : extractIRRetireSystem.intrinsic (some .ownCore) +
        allLangs.sum (fun l => extractIRRetireSystem.intrinsic (some (.leaf l))) = 36 := by
      simp [allLangs, hI_own, hI_ts, hI_rust, hI_py]; norm_num
    rw [hsum]
    apply le_antisymm
    · exact extractIRRetireSystem.intrinsic_le_cost (i := optImpl) (by
        refine ⟨by decide, fun l => by cases l <;> decide⟩)
    · rw [extractIRRetireSystem.le_intrinsic_iff]
      intro i ⟨hown, hlangs⟩
      have h1 := hlangs .ts
      have h2 := hlangs .rust
      have h3 := hlangs .python
      change ((36 : ℕ) : ℝ≥0∞) ≤ ((i.ownCost + i.tsCost + i.rustCost + i.pyCost : ℕ) : ℝ≥0∞)
      dsimp [langMinCost, langImplCost] at h1 h2 h3
      exact_mod_cast (show 36 ≤ i.ownCost + i.tsCost + i.rustCost + i.pyCost by omega)
  have hI_rem : extractIRRetireSystem.intrinsic none =
      extractIRRetireSystem.intrinsic (some .ownCore) +
      (allLangs \ {.python}).sum (fun l => extractIRRetireSystem.intrinsic (some (.leaf l))) := by
    have hset : allLangs \ {.python} = {.ts, .rust} := by decide
    have hsum : extractIRRetireSystem.intrinsic (some .ownCore) +
        (allLangs \ {.python}).sum (fun l => extractIRRetireSystem.intrinsic (some (.leaf l))) = 28 := by
      rw [hset]; simp [hI_own, hI_ts, hI_rust]; norm_num
    rw [hsum]
    apply le_antisymm
    · exact extractIRRetireSystem.intrinsic_le_cost (i := ⟨6, 10, 12, 0⟩)
        (by exact ⟨by decide, by decide, by decide⟩)
    · rw [extractIRRetireSystem.le_intrinsic_iff]
      intro i ⟨hown, hts, hrust⟩
      change ((28 : ℕ) : ℝ≥0∞) ≤ ((i.ownCost + i.tsCost + i.rustCost + i.pyCost : ℕ) : ℝ≥0∞)
      exact_mod_cast (show 28 ≤ i.ownCost + i.tsCost + i.rustCost + i.pyCost by omega)
  have hopt : extractIRRetireSystem.IsOptimal optImpl (some .parentExtractIR) := by
    rw [extractIRRetireSystem.isOptimal_iff_forall_le]
    refine ⟨⟨by decide, fun l => by cases l <;> decide⟩, fun j ⟨hown, hlangs⟩ => ?_⟩
    have h1 := hlangs .ts
    have h2 := hlangs .rust
    have h3 := hlangs .python
    dsimp [extractIRRetireSystem, extractIRSystem, optImpl, langMinCost, langImplCost] at h1 h2 h3 ⊢
    exact_mod_cast (show 6 + 10 + 12 + 8 ≤ j.ownCost + j.tsCost + j.rustCost + j.pyCost by omega)
  have hres := extractIRRetireSystem.optimal_retire_subset_extrinsic
    (retired := {.python}) (by decide) hfull hrem hI_full hI_rem hopt
  refine ⟨hres.1, ?_⟩
  rw [hres.2]
  simp [hI_py]

/-! ### 7. Two-Sided Cohesion `SoundReduction` (Kitchen Sink AND Over-Fragmentation) -/

/-- **Under-Split Kitchen Sink Certified:** `repartitionReduction` fires on the merged
3-language extractor and proves strictly positive extrinsic complexity for every spec `P`. -/
theorem hubAndSpoke_certified_extrinsic {P : PartitionSpec}
    (hsat : partitionSystem.Satisfies ⟨hubAndSpokeExtractors, PartitionGraph.trivialPart⟩ P) :
    0 < partitionSystem.extrinsic ⟨hubAndSpokeExtractors, PartitionGraph.trivialPart⟩ P := by
  have hlt := hubAndSpokeExtractors_vertical_slice_wins
  have hfire : (repartitionReduction (fun _ => verticalSlicePart)).apply
      ⟨hubAndSpokeExtractors, PartitionGraph.trivialPart⟩ =
      some ⟨hubAndSpokeExtractors, verticalSlicePart⟩ := by
    change (if hubAndSpokeExtractors.partitionCost verticalSlicePart <
        hubAndSpokeExtractors.partitionCost PartitionGraph.trivialPart then
      some (PartitionedGraph.mk hubAndSpokeExtractors verticalSlicePart) else none) = _
    simp [hlt]
  exact ((repartitionReduction (fun _ => verticalSlicePart)).zero_false_positives
    hfire (partitionSystem_respects_graph P) hsat).2

/-- **Over-Fragmented Micro-Files Certified:** Splitting the dense 3-stage Kalman filter
into 3 separate files (`part = id`) incurs heavy cut edges + ceremony (`120 + 20 > 54`),
so `repartitionReduction (fun _ => trivialPart)` fires to merge them and certifies
strictly positive over-fragmentation extrinsic complexity! -/
theorem fragmented_kalman_certified_extrinsic {P : PartitionSpec}
    (hsat : partitionSystem.Satisfies ⟨kalmanPartitionGraph, id⟩ P) :
    0 < partitionSystem.extrinsic ⟨kalmanPartitionGraph, id⟩ P := by
  have hlt : kalmanPartitionGraph.partitionCost PartitionGraph.trivialPart <
      kalmanPartitionGraph.partitionCost id := by
    rw [kalmanPartitionGraph.trivial_lt_partitionCost_iff]
    decide
  have hfire : (repartitionReduction (fun _ => PartitionGraph.trivialPart)).apply
      ⟨kalmanPartitionGraph, id⟩ =
      some ⟨kalmanPartitionGraph, PartitionGraph.trivialPart⟩ := by
    change (if kalmanPartitionGraph.partitionCost PartitionGraph.trivialPart <
        kalmanPartitionGraph.partitionCost id then
      some (PartitionedGraph.mk kalmanPartitionGraph PartitionGraph.trivialPart) else none) = _
    simp [hlt]
  exact ((repartitionReduction (fun _ => PartitionGraph.trivialPart)).zero_false_positives
    hfire (partitionSystem_respects_graph P) hsat).2

/-! ### 8. Cycle Volatility Amplification vs. Dependency Inversion Firewall -/

/-- A 3-module runtime dependency cycle (`0 → 1 → 2 → 0`) with volatilities `3, 4, 5`. -/
def cyclicThreeNodeGraph : ArchGraph where
  nodes := {0, 1, 2}
  deps
    | 0 => {1}
    | 1 => {2}
    | 2 => {0}
    | _ => ∅
  role := fun _ => .concrete
  implCost := fun _ => 5
  surface := fun _ => 2
  volatility
    | 0 => 3
    | 1 => 4
    | 2 => 5
    | _ => 0
  roots := {0}

/-- In the leaky 3-node cycle, every member absorbs the full combined volatility (`12`),
amplifying aggregate volatility exposure to `≥ 36`; turning node `0` into an encapsulating
Dependency Inversion firewall (`leaky 0 = false`) immediately cuts `0`'s volatility to `3`. -/
theorem cyclic_amplification_vs_dip_firewall :
    (∀ u ∈ ({0, 1, 2} : Finset ℕ),
      12 ≤ cyclicThreeNodeGraph.cycleSafeVolatility (fun _ => true) u) ∧
    36 ≤ ({0, 1, 2} : Finset ℕ).sum
      (cyclicThreeNodeGraph.cycleSafeVolatility (fun _ => true)) ∧
    cyclicThreeNodeGraph.cycleSafeVolatility (fun u => u != 0) 0 = 3 := by
  have h01 : cyclicThreeNodeGraph.LeakyReaches (fun _ => true) 0 1 :=
    Relation.ReflTransGen.single ⟨by decide, by decide, rfl, by decide⟩
  have h12 : cyclicThreeNodeGraph.LeakyReaches (fun _ => true) 1 2 :=
    Relation.ReflTransGen.single ⟨by decide, by decide, rfl, by decide⟩
  have h20 : cyclicThreeNodeGraph.LeakyReaches (fun _ => true) 2 0 :=
    Relation.ReflTransGen.single ⟨by decide, by decide, rfl, by decide⟩
  have hSCC : ∀ u ∈ ({0, 1, 2} : Finset ℕ), ∀ v ∈ ({0, 1, 2} : Finset ℕ),
      cyclicThreeNodeGraph.LeakyReaches (fun _ => true) u v := by
    intro u hu v hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
    rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
    · exact Relation.ReflTransGen.refl
    · exact h01
    · exact h01.trans h12
    · exact h12.trans h20
    · exact Relation.ReflTransGen.refl
    · exact h12
    · exact h20
    · exact h20.trans h01
    · exact Relation.ReflTransGen.refl
  have hamp := cyclicThreeNodeGraph.cycle_amplifies_volatility (fun _ => true)
    (C := {0, 1, 2}) (by decide) hSCC
  have hsum : ({0, 1, 2} : Finset ℕ).sum cyclicThreeNodeGraph.volatility = 12 := by decide
  have hcard : ({0, 1, 2} : Finset ℕ).card = 3 := by decide
  rw [hsum, hcard] at hamp
  refine ⟨hamp.1, hamp.2, ?_⟩
  exact cyclicThreeNodeGraph.cycleSafeVolatility_encapsulated (fun u => u != 0)
    (u := 0) (by decide) (by decide)

/-! ### 9. Shared Reuse: Marginal Retirement Strictly Less Than Standalone Intrinsic Cost -/

/-- Implementation with a shared utility (`sharedCost`, required by both `ts` and `rust`)
plus exclusive per-language code (`tsExcl`, `rustExcl`). -/
structure SharedUtilImpl where
  sharedCost : ℕ
  tsExcl : ℕ
  rustExcl : ℕ

inductive SharedUtilReq
  | ts
  | rust
  | both
  deriving DecidableEq

/-- `ts` needs `shared ≥ 5 ∧ tsExcl ≥ 10` (`I = 15`); `rust` needs `shared ≥ 5 ∧ rustExcl ≥ 12`
(`I = 17`); `both` needs `shared ≥ 5 ∧ tsExcl ≥ 10 ∧ rustExcl ≥ 12` (`I = 27 < 15 + 17`). -/
def sharedUtilSystem : ComplexitySystem SharedUtilImpl SharedUtilReq where
  Satisfies i
    | .ts => 5 ≤ i.sharedCost ∧ 10 ≤ i.tsExcl
    | .rust => 5 ≤ i.sharedCost ∧ 12 ≤ i.rustExcl
    | .both => 5 ≤ i.sharedCost ∧ 10 ≤ i.tsExcl ∧ 12 ≤ i.rustExcl
  cost i := ((i.sharedCost + i.tsExcl + i.rustExcl : ℕ) : NNReal)

/-- When `rust` is retired from an optimal implementation of `both`, only Rust's *marginal*
intrinsic cost (`12`) flips to extrinsic—strictly less than `I(rust) = 17`, because the
shared utility (`5`) remains intrinsic for surviving `ts`! -/
theorem shared_util_retire_rust_protects_shared :
    sharedUtilSystem.marginalIntrinsic .both .ts = (12 : ℝ≥0∞) ∧
    sharedUtilSystem.marginalIntrinsic .both .ts < sharedUtilSystem.intrinsic .rust := by
  have hI_ts : sharedUtilSystem.intrinsic .ts = 15 := by
    apply le_antisymm
    · exact sharedUtilSystem.intrinsic_le_cost (i := ⟨5, 10, 0⟩) ⟨by decide, by decide⟩
    · rw [sharedUtilSystem.le_intrinsic_iff]
      intro i ⟨hs, ht⟩
      change ((15 : ℕ) : ℝ≥0∞) ≤ ((i.sharedCost + i.tsExcl + i.rustExcl : ℕ) : ℝ≥0∞)
      exact_mod_cast (show 15 ≤ i.sharedCost + i.tsExcl + i.rustExcl by omega)
  have hI_rust : sharedUtilSystem.intrinsic .rust = 17 := by
    apply le_antisymm
    · exact sharedUtilSystem.intrinsic_le_cost (i := ⟨5, 0, 12⟩) ⟨by decide, by decide⟩
    · rw [sharedUtilSystem.le_intrinsic_iff]
      intro i ⟨hs, hr⟩
      change ((17 : ℕ) : ℝ≥0∞) ≤ ((i.sharedCost + i.tsExcl + i.rustExcl : ℕ) : ℝ≥0∞)
      exact_mod_cast (show 17 ≤ i.sharedCost + i.tsExcl + i.rustExcl by omega)
  have hI_both : sharedUtilSystem.intrinsic .both = 27 := by
    apply le_antisymm
    · exact sharedUtilSystem.intrinsic_le_cost (i := ⟨5, 10, 12⟩) ⟨by decide, by decide, by decide⟩
    · rw [sharedUtilSystem.le_intrinsic_iff]
      intro i ⟨hs, ht, hr⟩
      change ((27 : ℕ) : ℝ≥0∞) ≤ ((i.sharedCost + i.tsExcl + i.rustExcl : ℕ) : ℝ≥0∞)
      exact_mod_cast (show 27 ≤ i.sharedCost + i.tsExcl + i.rustExcl by omega)
  have hmarg : sharedUtilSystem.marginalIntrinsic .both .ts = (12 : ℝ≥0∞) := by
    unfold ComplexitySystem.marginalIntrinsic
    rw [hI_both, hI_ts]
    change ((27 : NNReal) : ℝ≥0∞) - ((15 : NNReal) : ℝ≥0∞) = ((12 : NNReal) : ℝ≥0∞)
    rw [← ENNReal.coe_sub]
    apply congrArg (fun x : NNReal => (x : ℝ≥0∞))
    apply add_left_cancel (a := (15 : NNReal))
    rw [add_tsub_cancel_of_le (by norm_num)]
    norm_num
  refine ⟨hmarg, ?_⟩
  rw [hmarg, hI_rust]
  norm_num

/-! ### 10. Unified Structural Cost: God-File Split vs. 1-File Monolith vs. Micro-Shredding -/

/-- A 1-file monolith (`code = 300`, `inter = 0`, `intraCoLoc = 4000`) has lower raw
`archCost` (`300`) than a 3-module vertical slice (`code = 300`, `inter = 500`, `intraCoLoc = 200`),
yet the vertical slice strictly wins on `totalStructuralCost` (`1000 < 4300`). -/
def monolithUnified : UnifiedArchGraph where
  arch := {
    nodes := {0}
    deps := fun _ => ∅
    role := fun _ => .concrete
    implCost := fun _ => 300
    surface := fun _ => 100
    volatility := fun _ => 0
    roots := {0}
  }
  intraCoLocation := fun _ => 4000

def modularUnified : UnifiedArchGraph where
  arch := {
    nodes := {0, 1, 2}
    deps
      | 0 => {1, 2}
      | _ => ∅
    role := fun _ => .concrete
    implCost := fun _ => 100
    surface := fun _ => 250
    volatility := fun _ => 0
    roots := {0}
  }
  intraCoLocation
    | 0 => 0
    | 1 => 100
    | 2 => 100
    | _ => 0

theorem modular_beats_monolith_despite_higher_archCost :
    monolithUnified.arch.archCost < modularUnified.arch.archCost ∧
    modularUnified.totalStructuralCost < monolithUnified.totalStructuralCost := by
  constructor
  · decide
  · rw [UnifiedArchGraph.modular_beats_monolith_iff monolithUnified modularUnified (m := 0)
      rfl (by decide) (by decide)]
    decide

/-- **Surface-Bearing Schema / Contract Cohesion:**
Even when all declarations in a God-Contract file have `cognitive = 0` (pure interfaces/types),
instantiating `PartitionGraph.exposure` with exported member surface (`30` per domain cluster)
yields a strictly cheaper 2-cluster split (`60 + 20 < 1200`), proving schema cohesion obeys
the exact same `PartitionGraph` theorem as executable code! -/
def godContractPartition : PartitionGraph where
  nodes := {0, 1}
  demand := fun _ => 20
  exposure := fun _ => 30
  unrelated := fun u v => u != v
  edgeWeight := fun _ _ => 0
  boundaryCeremony := 100

theorem godContract_schema_split_wins :
    godContractPartition.partitionCost id <
      godContractPartition.partitionCost PartitionGraph.trivialPart := by
  rw [godContractPartition.partitionCost_lt_trivial_iff]
  decide

end CodeComplexity.Examples
