module

public import CodeComplexity.Decomposition
public import CodeComplexity.Models.Cohesion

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

/-! ### 3. Hierarchical `cx.extract-ir` Additive Rollup -/

/-- An implementation tracking per-language cost contributions (`ts`, `rust`, `python`). -/
structure ExtractIRImpl where
  tsCost : ℕ
  rustCost : ℕ
  pyCost : ℕ

inductive ExtractIRReq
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
    | .leaf l => langMinCost l ≤ langImplCost i l
    | .parentExtractIR => ∀ l : ExtractorLang, langMinCost l ≤ langImplCost i l
  cost i := ((i.tsCost + i.rustCost + i.pyCost : ℕ) : NNReal)

def allLangs : Finset ExtractorLang := {.ts, .rust, .python}

def projLang : ExtractorLang → ExtractIRImpl → ExtractIRImpl
  | .ts, i => ⟨i.tsCost, 0, 0⟩
  | .rust, i => ⟨0, i.rustCost, 0⟩
  | .python, i => ⟨0, 0, i.pyCost⟩

def composeLangs (f : ExtractorLang → ExtractIRImpl) : ExtractIRImpl :=
  ⟨(f .ts).tsCost, (f .rust).rustCost, (f .python).pyCost⟩

theorem extractIR_isFamilyConjunction :
    extractIRSystem.IsFamilyConjunction allLangs ExtractIRReq.leaf .parentExtractIR := by
  intro i
  constructor
  · intro h l _
    exact h l
  · intro h l
    exact h l (by cases l <;> decide)

theorem extractIR_exact_intrinsic_rollup :
    extractIRSystem.intrinsic .parentExtractIR =
      allLangs.sum (fun l => extractIRSystem.intrinsic (.leaf l)) := by
  refine extractIRSystem.intrinsic_eq_sum_of_orthogonal
    (hne := ⟨.ts, by decide⟩)
    extractIR_isFamilyConjunction
    composeLangs ?_ ?_ projLang ?_ ?_
  · intro f
    change (((f .ts).tsCost + (f .rust).rustCost + (f .python).pyCost : ℕ) : NNReal) ≤
      allLangs.sum fun l =>
        (((f l).tsCost + (f l).rustCost + (f l).pyCost : ℕ) : NNReal)
    have hsum : allLangs.sum (fun l =>
        (((f l).tsCost + (f l).rustCost + (f l).pyCost : ℕ) : NNReal)) =
        (((f .ts).tsCost + (f .ts).rustCost + (f .ts).pyCost : ℕ) : NNReal) +
        (((f .rust).tsCost + (f .rust).rustCost + (f .rust).pyCost : ℕ) : NNReal) +
        (((f .python).tsCost + (f .python).rustCost + (f .python).pyCost : ℕ) : NNReal) := by
      simp [allLangs, add_assoc]
    rw [hsum]
    norm_cast
    omega
  · intro f hf l hl
    cases l <;> exact hf _ hl
  · intro i hi l hl
    cases l <;> exact hi _
  · intro i _
    have hsum : allLangs.sum (fun l => extractIRSystem.cost (projLang l i)) =
        extractIRSystem.cost i := by
      simp [allLangs, projLang, extractIRSystem, add_assoc]
    exact le_of_eq hsum

theorem extractIR_exact_extrinsic_rollup {i : ExtractIRImpl}
    (hi : extractIRSystem.Satisfies i .parentExtractIR) :
    extractIRSystem.extrinsic i .parentExtractIR =
      allLangs.sum (fun l => extractIRSystem.extrinsic (projLang l i) (.leaf l)) := by
  refine extractIRSystem.extrinsic_eq_sum_of_orthogonal projLang
    extractIR_exact_intrinsic_rollup hi
    (fun l _ => by cases l <;> exact hi _)
    ?_
  simp [allLangs, projLang, extractIRSystem, add_assoc]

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

end CodeComplexity.Examples
