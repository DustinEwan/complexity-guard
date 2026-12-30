module

public import CodeComplexity.Core
public import Mathlib.Data.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Hierarchical Requirement Decomposition and Cross-Layer Delegation

This module generalizes binary problem composition (`CodeComplexity.Delta`) to:

1. **Hierarchical Requirement Trees (`IsFamilyConjunction`):**
   A parent requirement `parent` decomposed into a finite family of child requirements
   `{ sub r | r ∈ reqs }` (e.g., `cx.extract-ir` → `{typescript, rust, python, git, core}`).
   * `parent_satisfied_of_children`: Satisfying every child requirement suffices to satisfy
     the parent (so a parent with complete children needs no separate direct mapping).
   * `intrinsic_le_parent_of_mem`: Every child's intrinsic complexity is bounded by its
     parent's (`I(sub r) ≤ I(parent)`).
   * `intrinsic_le_sum_of_familyCompose`: Independent composition yields finite
     subadditivity (`I(parent) ≤ ∑ r ∈ reqs, I(sub r)`).
   * `intrinsic_eq_sum_of_orthogonal` & `extrinsic_eq_sum_of_orthogonal`: When
     implementations decompose orthogonally into per-child projections
     (`cost i = ∑ r ∈ reqs, cost (proj r i)`), both intrinsic and extrinsic complexity
     roll up **exactly additively** from leaves to parent.

2. **Cross-Layer Delegation (`DelegatedLayer`):**
   For a multi-layer system (`Impl_local × Impl_ext`), a system-level requirement whose
   satisfaction depends exclusively on the external layer (`DependsOnlyOnExternal`)
   contributes **zero local intrinsic complexity** (provided a zero-cost empty local
   implementation exists). Any positive local code allocated to such a delegated
   requirement is provably 100% extrinsic complexity.
-/

@[expose] public section

open scoped ENNReal

namespace CodeComplexity

namespace ComplexitySystem

variable {Impl Problem : Type*} (S : ComplexitySystem Impl Problem)

private theorem coe_finset_sum {ι : Type*} (s : Finset ι) (f : ι → NNReal) :
    ((s.sum f : NNReal) : ℝ≥0∞) = s.sum (fun x => (f x : ℝ≥0∞)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ENNReal.coe_add, ih]

/-! ### Finite / Hierarchical Requirement Conjunction -/

/-- A parent requirement `parent` is the conjunction of a finite family of child
requirements `{ sub r | r ∈ reqs }` if an implementation satisfies `parent` iff it
satisfies every child `sub r` for `r ∈ reqs`. -/
def IsFamilyConjunction {ι : Type*} (reqs : Finset ι) (sub : ι → Problem)
    (parent : Problem) : Prop :=
  ∀ i, S.Satisfies i parent ↔ ∀ r ∈ reqs, S.Satisfies i (sub r)

/-- **Parent Coverage Theorem:** Satisfying every child requirement automatically
satisfies the parent requirement (justifying why hierarchical parents with children
do not require direct code mappings of their own). -/
theorem parent_satisfied_of_children {ι : Type*} {reqs : Finset ι} {sub : ι → Problem}
    {parent : Problem} (hfam : S.IsFamilyConjunction reqs sub parent) {i : Impl}
    (hchildren : ∀ r ∈ reqs, S.Satisfies i (sub r)) :
    S.Satisfies i parent :=
  (hfam i).mpr hchildren

/-- Parent requirement refines every child requirement `r ∈ reqs`. -/
theorem refines_child_of_mem {ι : Type*} {reqs : Finset ι} {sub : ι → Problem}
    {parent : Problem} (hfam : S.IsFamilyConjunction reqs sub parent)
    {r : ι} (hr : r ∈ reqs) :
    S.Refines parent (sub r) :=
  fun i hi => (hfam i).mp hi r hr

/-- Every child's intrinsic complexity is bounded above by the parent's intrinsic complexity. -/
theorem intrinsic_le_parent_of_mem {ι : Type*} {reqs : Finset ι} {sub : ι → Problem}
    {parent : Problem} (hfam : S.IsFamilyConjunction reqs sub parent)
    {r : ι} (hr : r ∈ reqs) :
    S.intrinsic (sub r) ≤ S.intrinsic parent :=
  S.intrinsic_mono (S.refines_child_of_mem hfam hr)

/-- **Hierarchical Subadditivity:** If any per-child choice of implementations `f : ι → Impl`
can be composed into a single implementation `compose f` whose cost is at most
`∑ r ∈ reqs, cost (f r)` while preserving satisfaction of each `sub r`, then
`I(parent) ≤ ∑ r ∈ reqs, I(sub r)`. -/
theorem intrinsic_le_sum_of_familyCompose {ι : Type*} [DecidableEq ι]
    {reqs : Finset ι} (hne : reqs.Nonempty) {sub : ι → Problem} {parent : Problem}
    (hfam : S.IsFamilyConjunction reqs sub parent)
    (compose : (ι → Impl) → Impl)
    (hcost : ∀ f, S.cost (compose f) ≤ reqs.sum fun r => S.cost (f r))
    (hsat : ∀ f, (∀ r ∈ reqs, S.Satisfies (f r) (sub r)) →
      ∀ r ∈ reqs, S.Satisfies (compose f) (sub r)) :
    S.intrinsic parent ≤ reqs.sum fun r => S.intrinsic (sub r) := by
  by_cases hall : ∀ r ∈ reqs, S.Satisfiable (sub r)
  · have hstep : ∀ (T : Finset ι), T ⊆ reqs →
        ∀ f : ι → Impl, (∀ r ∈ reqs, S.Satisfies (f r) (sub r)) →
        S.intrinsic parent ≤
          (T.sum fun r => S.intrinsic (sub r)) +
          ((reqs \ T).sum fun r => S.costInf (f r)) := by
      intro T
      induction T using Finset.induction_on with
      | empty =>
        intro _ f hf
        simp only [Finset.sum_empty, zero_add, Finset.sdiff_empty]
        have hcomp : S.Satisfies (compose f) parent := (hfam _).mpr (hsat f hf)
        calc S.intrinsic parent
            ≤ S.costInf (compose f) := S.intrinsic_le_cost hcomp
          _ ≤ ((reqs.sum fun r => S.cost (f r) : NNReal) : ℝ≥0∞) :=
                ENNReal.coe_le_coe.mpr (hcost f)
          _ = reqs.sum fun r => S.costInf (f r) := by
                exact coe_finset_sum reqs (fun r => S.cost (f r))
      | @insert a T ha ih =>
        intro hsub f hf
        have ha_reqs : a ∈ reqs := hsub (Finset.mem_insert_self a T)
        have hT_sub : T ⊆ reqs := Finset.Subset.trans (Finset.subset_insert a T) hsub
        rw [Finset.sum_insert ha, add_assoc, ← tsub_le_iff_right]
        rw [S.le_intrinsic_iff]
        intro ia hia
        rw [tsub_le_iff_right]
        let f' : ι → Impl := fun r => if r = a then ia else f r
        have hf' : ∀ r ∈ reqs, S.Satisfies (f' r) (sub r) := by
          intro r hr
          dsimp only [f']
          split_ifs with hra
          · subst hra; exact hia
          · exact hf r hr
        have hbound := ih hT_sub f' hf'
        have ha_sdiff : a ∈ reqs \ T := Finset.mem_sdiff.mpr ⟨ha_reqs, ha⟩
        have hsdiff_eq : (reqs \ T).erase a = reqs \ insert a T := by
          ext x
          simp only [Finset.mem_erase, Finset.mem_sdiff, Finset.mem_insert, not_or]
          tauto
        have hsum_split :
            (reqs \ T).sum (fun r => S.costInf (f' r)) =
            S.costInf ia + (reqs \ insert a T).sum (fun r => S.costInf (f r)) := by
          rw [← Finset.add_sum_erase _ _ ha_sdiff, hsdiff_eq]
          congr 1
          · simp [f']
          · apply Finset.sum_congr rfl
            intro r hr
            have hne_ra : r ≠ a := fun h =>
              (Finset.mem_sdiff.mp hr).2 (Finset.mem_insert.mpr (Or.inl h))
            simp [f', hne_ra]
        rw [hsum_split] at hbound
        calc S.intrinsic parent
            ≤ (T.sum fun r => S.intrinsic (sub r)) +
              (S.costInf ia + (reqs \ insert a T).sum fun r => S.costInf (f r)) := hbound
          _ = S.costInf ia +
              ((T.sum fun r => S.intrinsic (sub r)) +
              (reqs \ insert a T).sum fun r => S.costInf (f r)) := by
                rw [add_left_comm]
    classical
    rcases hne with ⟨r₀, hr₀⟩
    let i₀ : Impl := Classical.choose (hall r₀ hr₀)
    let f : ι → Impl := fun r =>
      if h : r ∈ reqs then Classical.choose (hall r h) else i₀
    have hf : ∀ r ∈ reqs, S.Satisfies (f r) (sub r) := by
      intro r hr
      simp only [f, hr, ↓reduceDIte]
      exact Classical.choose_spec (hall r hr)
    have hfin := hstep reqs Finset.Subset.rfl f hf
    simpa using hfin
  · push Not at hall
    rcases hall with ⟨r, hr, hunsat⟩
    have htop : S.intrinsic (sub r) = ⊤ := S.intrinsic_eq_top_of_not_satisfiable hunsat
    rw [← Finset.add_sum_erase _ _ hr, htop, top_add]
    exact le_top

/-- **Orthogonal Decomposition Lower Bound:** If every implementation satisfying `parent`
projects into per-child sub-implementations `proj r i` satisfying `sub r` whose costs
sum to at most `cost i`, then `∑ r ∈ reqs, I(sub r) ≤ I(parent)`. -/
theorem sum_intrinsic_le_of_orthogonalProj {ι : Type*}
    {reqs : Finset ι} {sub : ι → Problem} {parent : Problem}
    (proj : ι → Impl → Impl)
    (hproj_sat : ∀ i, S.Satisfies i parent → ∀ r ∈ reqs, S.Satisfies (proj r i) (sub r))
    (hproj_cost : ∀ i, S.Satisfies i parent → (reqs.sum fun r => S.cost (proj r i)) ≤ S.cost i) :
    (reqs.sum fun r => S.intrinsic (sub r)) ≤ S.intrinsic parent := by
  rw [S.le_intrinsic_iff]
  intro i hi
  calc (reqs.sum fun r => S.intrinsic (sub r))
      ≤ reqs.sum fun r => S.costInf (proj r i) := by
          apply Finset.sum_le_sum
          intro r hr
          exact S.intrinsic_le_cost (hproj_sat i hi r hr)
    _ = ((reqs.sum fun r => S.cost (proj r i) : NNReal) : ℝ≥0∞) := by
          exact (coe_finset_sum reqs (fun r => S.cost (proj r i))).symm
    _ ≤ S.costInf i := ENNReal.coe_le_coe.mpr (hproj_cost i hi)

/-- **Exact Hierarchical Additive Rollup (Intrinsic):** When a parent requirement
decomposes into independently composable, orthogonally projectable child requirements,
its intrinsic complexity is the **exact sum** of its children's intrinsic complexities:
`I(parent) = ∑ r ∈ reqs, I(sub r)`. -/
theorem intrinsic_eq_sum_of_orthogonal {ι : Type*} [DecidableEq ι]
    {reqs : Finset ι} (hne : reqs.Nonempty) {sub : ι → Problem} {parent : Problem}
    (hfam : S.IsFamilyConjunction reqs sub parent)
    (compose : (ι → Impl) → Impl)
    (hcomp_cost : ∀ f, S.cost (compose f) ≤ reqs.sum fun r => S.cost (f r))
    (hcomp_sat : ∀ f, (∀ r ∈ reqs, S.Satisfies (f r) (sub r)) →
      ∀ r ∈ reqs, S.Satisfies (compose f) (sub r))
    (proj : ι → Impl → Impl)
    (hproj_sat : ∀ i, S.Satisfies i parent → ∀ r ∈ reqs, S.Satisfies (proj r i) (sub r))
    (hproj_cost : ∀ i, S.Satisfies i parent → (reqs.sum fun r => S.cost (proj r i)) ≤ S.cost i) :
    S.intrinsic parent = reqs.sum fun r => S.intrinsic (sub r) :=
  le_antisymm
    (S.intrinsic_le_sum_of_familyCompose hne hfam compose hcomp_cost hcomp_sat)
    (S.sum_intrinsic_le_of_orthogonalProj proj hproj_sat hproj_cost)

/-- **Exact Hierarchical Additive Rollup (Extrinsic):** For any faithful implementation `i`
whose cost splits exactly across orthogonal child projections
(`cost i = ∑ r ∈ reqs, cost (proj r i)`), total extrinsic complexity under `parent`
equals the exact sum of per-child extrinsic complexities:
`E(i, parent) = ∑ r ∈ reqs, E(proj r i, sub r)`. -/
theorem extrinsic_eq_sum_of_orthogonal {ι : Type*} [DecidableEq ι]
    {reqs : Finset ι} {sub : ι → Problem} {parent : Problem}
    (proj : ι → Impl → Impl)
    (hI_eq : S.intrinsic parent = reqs.sum fun r => S.intrinsic (sub r))
    {i : Impl} (hi : S.Satisfies i parent)
    (hproj_sat : ∀ r ∈ reqs, S.Satisfies (proj r i) (sub r))
    (hcost_eq : S.cost i = reqs.sum fun r => S.cost (proj r i)) :
    S.extrinsic i parent = reqs.sum fun r => S.extrinsic (proj r i) (sub r) := by
  have hI_ne : S.intrinsic parent ≠ ⊤ := S.intrinsic_ne_top_of_satisfiable ⟨i, hi⟩
  apply (ENNReal.add_right_inj hI_ne).mp
  calc S.intrinsic parent + S.extrinsic i parent
      = S.costInf i := S.intrinsic_add_extrinsic hi
    _ = ((reqs.sum fun r => S.cost (proj r i) : NNReal) : ℝ≥0∞) := by
          simp [costInf, hcost_eq]
    _ = reqs.sum fun r => S.costInf (proj r i) := by
          exact coe_finset_sum reqs (fun r => S.cost (proj r i))
    _ = reqs.sum fun r => (S.intrinsic (sub r) + S.extrinsic (proj r i) (sub r)) := by
          apply Finset.sum_congr rfl
          intro r hr
          exact (S.intrinsic_add_extrinsic (hproj_sat r hr)).symm
    _ = (reqs.sum fun r => S.intrinsic (sub r)) +
        (reqs.sum fun r => S.extrinsic (proj r i) (sub r)) :=
          Finset.sum_add_distrib
    _ = S.intrinsic parent + reqs.sum fun r => S.extrinsic (proj r i) (sub r) := by
          rw [← hI_eq]

/-! ### Hierarchical Parents with Cross-Cutting Own Requirements (`own` + `children`) -/

/-- A hierarchical requirement `parent` combining its own cross-cutting requirement `own`
(e.g., language-agnostic IR orchestration & shared AST metrics on `cx.extract-ir`) with a
finite family of child requirements `{ sub r | r ∈ reqs }`. -/
def IsHierarchicalDecomp {ι : Type*} (own : Problem) (reqs : Finset ι)
    (sub : ι → Problem) (parent : Problem) : Prop :=
  ∀ i, S.Satisfies i parent ↔ S.Satisfies i own ∧ ∀ r ∈ reqs, S.Satisfies i (sub r)

private def liftOptionReq {ι : Type*} (own : Problem) (sub : ι → Problem) : Option ι → Problem
  | none => own
  | some r => sub r

private def liftOptionFinset {ι : Type*} [DecidableEq ι] (reqs : Finset ι) : Finset (Option ι) :=
  insert none (reqs.map ⟨some, Option.some_injective ι⟩)

private theorem liftOption_isFamilyConjunction {ι : Type*} [DecidableEq ι]
    {own : Problem} {reqs : Finset ι}
    {sub : ι → Problem} {parent : Problem}
    (h : S.IsHierarchicalDecomp own reqs sub parent) :
    S.IsFamilyConjunction (liftOptionFinset reqs) (liftOptionReq own sub) parent := by
  intro i
  rw [h i]
  constructor
  · rintro ⟨hown, hsub⟩ x hx
    simp only [liftOptionFinset, Finset.mem_insert, Finset.mem_map, Function.Embedding.coeFn_mk] at hx
    rcases hx with rfl | ⟨r, hr, rfl⟩
    · exact hown
    · exact hsub r hr
  · intro hall
    refine ⟨hall none (Finset.mem_insert_self _ _), fun r hr => ?_⟩
    exact hall (some r) (Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨r, hr, rfl⟩))

private theorem sum_liftOptionFinset {ι M : Type*} [DecidableEq ι] [AddCommMonoid M]
    (reqs : Finset ι) (f : Option ι → M) :
    (liftOptionFinset reqs).sum f = f none + reqs.sum (fun r => f (some r)) := by
  unfold liftOptionFinset
  have hnotmem : none ∉ reqs.map ⟨some, Option.some_injective ι⟩ := by
    simp
  rw [Finset.sum_insert hnotmem, Finset.sum_map]
  rfl

/-- **Hierarchical Subadditivity with Cross-Cutting Own Cost:**
`I(parent) ≤ I(own) + ∑ r ∈ reqs, I(sub r)`. -/
theorem intrinsic_le_own_add_sum {ι : Type*} [DecidableEq ι]
    {own : Problem} {reqs : Finset ι} {sub : ι → Problem} {parent : Problem}
    (h : S.IsHierarchicalDecomp own reqs sub parent)
    (compose : Impl → (ι → Impl) → Impl)
    (hcost : ∀ i₀ f, S.cost (compose i₀ f) ≤ S.cost i₀ + reqs.sum fun r => S.cost (f r))
    (hsat : ∀ i₀ f, S.Satisfies i₀ own → (∀ r ∈ reqs, S.Satisfies (f r) (sub r)) →
      S.Satisfies (compose i₀ f) own ∧ ∀ r ∈ reqs, S.Satisfies (compose i₀ f) (sub r)) :
    S.intrinsic parent ≤ S.intrinsic own + reqs.sum fun r => S.intrinsic (sub r) := by
  have hfam := S.liftOption_isFamilyConjunction h
  have hne : (liftOptionFinset reqs).Nonempty := ⟨none, Finset.mem_insert_self _ _⟩
  let compOpt : (Option ι → Impl) → Impl := fun g => compose (g none) (fun r => g (some r))
  have hbound := S.intrinsic_le_sum_of_familyCompose hne hfam compOpt
    (fun g => by
      rw [sum_liftOptionFinset reqs (fun x => S.cost (g x))]
      exact hcost (g none) (fun r => g (some r)))
    (fun g hg x hx => by
      have hown : S.Satisfies (g none) own := hg none (Finset.mem_insert_self _ _)
      have hsub : ∀ r ∈ reqs, S.Satisfies (g (some r)) (sub r) := fun r hr =>
        hg (some r) (Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨r, hr, rfl⟩))
      have ⟨ho, hs⟩ := hsat (g none) (fun r => g (some r)) hown hsub
      simp only [liftOptionFinset, Finset.mem_insert, Finset.mem_map,
        Function.Embedding.coeFn_mk] at hx
      rcases hx with rfl | ⟨r, hr, rfl⟩
      · exact ho
      · exact hs r hr)
  rw [sum_liftOptionFinset reqs (fun x => S.intrinsic (liftOptionReq own sub x))] at hbound
  exact hbound

/-- **Exact Orthogonal Hierarchical Rollup (`own` + `children`):**
When a parent requirement's cross-cutting concern `own` and its children `{ sub r | r ∈ reqs }`
are independently composable and orthogonally projectable, intrinsic complexity rolls up
additively: `I(parent) = I(own) + ∑ r ∈ reqs, I(sub r)`. -/
theorem intrinsic_eq_own_add_sum_of_orthogonal {ι : Type*} [DecidableEq ι]
    {own : Problem} {reqs : Finset ι} {sub : ι → Problem} {parent : Problem}
    (h : S.IsHierarchicalDecomp own reqs sub parent)
    (compose : Impl → (ι → Impl) → Impl)
    (hcomp_cost : ∀ i₀ f, S.cost (compose i₀ f) ≤ S.cost i₀ + reqs.sum fun r => S.cost (f r))
    (hcomp_sat : ∀ i₀ f, S.Satisfies i₀ own → (∀ r ∈ reqs, S.Satisfies (f r) (sub r)) →
      S.Satisfies (compose i₀ f) own ∧ ∀ r ∈ reqs, S.Satisfies (compose i₀ f) (sub r))
    (projOwn : Impl → Impl) (projSub : ι → Impl → Impl)
    (hproj_sat : ∀ i, S.Satisfies i parent →
      S.Satisfies (projOwn i) own ∧ ∀ r ∈ reqs, S.Satisfies (projSub r i) (sub r))
    (hproj_cost : ∀ i, S.Satisfies i parent →
      S.cost (projOwn i) + (reqs.sum fun r => S.cost (projSub r i)) ≤ S.cost i) :
    S.intrinsic parent = S.intrinsic own + reqs.sum fun r => S.intrinsic (sub r) := by
  apply le_antisymm (S.intrinsic_le_own_add_sum h compose hcomp_cost hcomp_sat)
  let projOpt : Option ι → Impl → Impl
    | none, i => projOwn i
    | some r, i => projSub r i
  have hlow := S.sum_intrinsic_le_of_orthogonalProj
    (reqs := liftOptionFinset reqs) (sub := liftOptionReq own sub) (parent := parent) projOpt
    (fun i hi x hx => by
      have ⟨ho, hs⟩ := hproj_sat i hi
      simp only [liftOptionFinset, Finset.mem_insert, Finset.mem_map,
        Function.Embedding.coeFn_mk] at hx
      rcases hx with rfl | ⟨r, hr, rfl⟩
      · exact ho
      · exact hs r hr)
    (fun i hi => by
      rw [sum_liftOptionFinset reqs (fun x => S.cost (projOpt x i))]
      exact hproj_cost i hi)
  rw [sum_liftOptionFinset reqs (fun x => S.intrinsic (liftOptionReq own sub x))] at hlow
  exact hlow

/-- **Exact Extrinsic Rollup (`own` + `children`):**
`E(i, parent) = E(projOwn i, own) + ∑ r ∈ reqs, E(projSub r i, sub r)`. -/
theorem extrinsic_eq_own_add_sum_of_orthogonal {ι : Type*} [DecidableEq ι]
    {own : Problem} {reqs : Finset ι} {sub : ι → Problem} {parent : Problem}
    (projOwn : Impl → Impl) (projSub : ι → Impl → Impl)
    (hI_eq : S.intrinsic parent = S.intrinsic own + reqs.sum fun r => S.intrinsic (sub r))
    {i : Impl} (hi : S.Satisfies i parent)
    (hproj_own : S.Satisfies (projOwn i) own)
    (hproj_sub : ∀ r ∈ reqs, S.Satisfies (projSub r i) (sub r))
    (hcost_eq : S.cost i = S.cost (projOwn i) + reqs.sum fun r => S.cost (projSub r i)) :
    S.extrinsic i parent =
      S.extrinsic (projOwn i) own + reqs.sum fun r => S.extrinsic (projSub r i) (sub r) := by
  let projOpt : Option ι → Impl → Impl
    | none, x => projOwn x
    | some r, x => projSub r x
  have hI_opt : S.intrinsic parent =
      (liftOptionFinset reqs).sum fun x => S.intrinsic (liftOptionReq own sub x) := by
    rw [sum_liftOptionFinset reqs (fun x => S.intrinsic (liftOptionReq own sub x))]
    exact hI_eq
  have hcost_opt : S.cost i = (liftOptionFinset reqs).sum fun x => S.cost (projOpt x i) := by
    rw [sum_liftOptionFinset reqs (fun x => S.cost (projOpt x i))]
    exact hcost_eq
  have hres := S.extrinsic_eq_sum_of_orthogonal projOpt hI_opt hi
    (fun x hx => by
      simp only [liftOptionFinset, Finset.mem_insert, Finset.mem_map,
        Function.Embedding.coeFn_mk] at hx
      rcases hx with rfl | ⟨r, hr, rfl⟩
      · exact hproj_own
      · exact hproj_sub r hr)
    hcost_opt
  rw [sum_liftOptionFinset reqs (fun x => S.extrinsic (projOpt x i) (liftOptionReq own sub x))] at hres
  exact hres

/-! ### Spec-Resolution & Granular Sub-Requirement Retirement -/

/-- Retiring any subset `retired ⊆ reqs` from a hierarchically decomposed parent
relaxes the specification: `parent` refines `parent'` (`remaining = reqs \ retired`). -/
theorem refines_of_retire_subset {ι : Type*} [DecidableEq ι]
    {own : Problem} {reqs retired : Finset ι} {sub : ι → Problem} {parent parent' : Problem}
    (hfull : S.IsHierarchicalDecomp own reqs sub parent)
    (hrem : S.IsHierarchicalDecomp own (reqs \ retired) sub parent') :
    S.Refines parent parent' := by
  intro i hi
  have ⟨hown, hsub⟩ := (hfull i).mp hi
  exact (hrem i).mpr ⟨hown, fun r hr => hsub r (Finset.mem_sdiff.mp hr).1⟩

/-- **Granular Sub-Requirement Retirement Theorem (Spec-Resolution Power):**
When a parent requirement is orthogonally decomposed into `own` plus children `reqs`,
retiring any subset `retired ⊆ reqs` produces a relaxed spec `parent'` whose exact
intrinsic complexity drop equals `∑ r ∈ retired, I(sub r)`.
Consequently, any implementation `i` that was 100% optimal (`E = 0`) for `parent`
immediately flips `∑ r ∈ retired, I(sub r)` from intrinsic into detectable extrinsic
complexity `E(i, parent')` without modifying a single line of code!

Under an undecomposed monolithic requirement `parent`, retiring `retired ⊂ reqs` while
retaining `own` and `reqs \ retired` cannot even be expressed—hiding this `E_excess`. -/
theorem optimal_retire_subset_extrinsic {ι : Type*} [DecidableEq ι]
    {own : Problem} {reqs retired : Finset ι} {sub : ι → Problem} {parent parent' : Problem}
    (hsub_ret : retired ⊆ reqs)
    (hfull : S.IsHierarchicalDecomp own reqs sub parent)
    (hrem : S.IsHierarchicalDecomp own (reqs \ retired) sub parent')
    (hI_full : S.intrinsic parent = S.intrinsic own + reqs.sum fun r => S.intrinsic (sub r))
    (hI_rem : S.intrinsic parent' =
      S.intrinsic own + (reqs \ retired).sum fun r => S.intrinsic (sub r))
    {i : Impl} (hopt : S.IsOptimal i parent) :
    S.Satisfies i parent' ∧
    S.extrinsic i parent' = retired.sum fun r => S.intrinsic (sub r) := by
  have href : S.Refines parent parent' := S.refines_of_retire_subset hfull hrem
  have hret := S.optimal_becomes_extrinsic_on_retirement href hopt
  refine ⟨hret.1, ?_⟩
  rw [hret.2, hI_full, hI_rem]
  have hsplit : reqs.sum (fun r => S.intrinsic (sub r)) =
      (reqs \ retired).sum (fun r => S.intrinsic (sub r)) +
      retired.sum (fun r => S.intrinsic (sub r)) := by
    rw [← Finset.sum_sdiff hsub_ret, add_comm]
  rw [hsplit, ← add_assoc]
  have hfin : S.intrinsic own + (reqs \ retired).sum (fun r => S.intrinsic (sub r)) ≠ ⊤ := by
    rw [← hI_rem]
    exact S.intrinsic_ne_top_of_satisfiable ⟨i, hret.1⟩
  exact ENNReal.add_sub_cancel_left hfin

/-! ### Non-Orthogonal Decomposition: Marginal Intrinsic Complexity Under Shared Reuse -/

/-- **Marginal Intrinsic Complexity** `ΔI(parent | parent')`: the exact intrinsic
complexity attributable to the retired requirements separating `parent` from `parent'`.
* For orthogonal requirements: equals `∑ r ∈ retired, I(sub r)`.
* For shared reuse (subadditive): strictly `< ∑ r ∈ retired, I(sub r)` (shared utilities
  stay intrinsic for the surviving requirements!).
* For coupled interactions (superadditive): strictly `> ∑ r ∈ retired, I(sub r)` (retiring
  one side also converts interaction glue into extrinsic complexity!). -/
noncomputable def marginalIntrinsic (parent parent' : Problem) : ℝ≥0∞ :=
  S.intrinsic parent - S.intrinsic parent'

/-- **General Non-Orthogonal Subset Retirement Theorem:**
Without assuming orthogonality (works equally for shared reuse AND coupled interactions!),
retiring any subset `retired ⊆ reqs` from an optimal implementation `i` of `parent`
converts *exactly* `marginalIntrinsic parent parent'` into extrinsic complexity. -/
theorem optimal_retire_subset_eq_marginal {ι : Type*} [DecidableEq ι]
    {own : Problem} {reqs retired : Finset ι} {sub : ι → Problem} {parent parent' : Problem}
    (hfull : S.IsHierarchicalDecomp own reqs sub parent)
    (hrem : S.IsHierarchicalDecomp own (reqs \ retired) sub parent')
    {i : Impl} (hopt : S.IsOptimal i parent) :
    S.Satisfies i parent' ∧
    S.extrinsic i parent' = S.marginalIntrinsic parent parent' :=
  S.optimal_becomes_extrinsic_on_retirement (S.refines_of_retire_subset hfull hrem) hopt

/-- **Shared-Reuse Protection Bound:**
Whenever implementations of the surviving spec `parent'` and the retired sub-requirements
`retired` can be composed without interaction overhead (`cost (compose i' f) ≤ cost i' +
∑ r ∈ retired, cost (f r)`), the marginal extrinsic complexity released upon retiring
`retired` is **at most** `∑ r ∈ retired, I(sub r)` (shared utilities needed by `parent'`
remain protected as intrinsic!). -/
theorem marginalIntrinsic_le_sum_of_compose {ι : Type*} [DecidableEq ι]
    {own : Problem} {reqs retired : Finset ι} {sub : ι → Problem} {parent parent' : Problem}
    (hsub_ret : retired ⊆ reqs)
    (hfull : S.IsHierarchicalDecomp own reqs sub parent)
    (hrem : S.IsHierarchicalDecomp own (reqs \ retired) sub parent')
    (compose : Impl → (ι → Impl) → Impl)
    (hcost : ∀ i' f, S.cost (compose i' f) ≤ S.cost i' + retired.sum fun r => S.cost (f r))
    (hsat : ∀ i' f, S.Satisfies i' parent' → (∀ r ∈ retired, S.Satisfies (f r) (sub r)) →
      S.Satisfies (compose i' f) parent' ∧ ∀ r ∈ retired, S.Satisfies (compose i' f) (sub r)) :
    S.marginalIntrinsic parent parent' ≤ retired.sum fun r => S.intrinsic (sub r) := by
  -- Express `parent` as `IsHierarchicalDecomp parent' retired sub parent`!
  have hdecomp : S.IsHierarchicalDecomp parent' retired sub parent := by
    intro i
    rw [hfull i, hrem i]
    constructor
    · rintro ⟨hown, hall⟩
      exact ⟨⟨hown, fun r hr => hall r (Finset.mem_sdiff.mp hr).1⟩,
        fun r hr => hall r (hsub_ret hr)⟩
    · rintro ⟨⟨hown, hsurv⟩, hret⟩
      refine ⟨hown, fun r hr => ?_⟩
      by_cases hr_ret : r ∈ retired
      · exact hret r hr_ret
      · exact hsurv r (Finset.mem_sdiff.mpr ⟨hr, hr_ret⟩)
  have hle : S.intrinsic parent ≤
      S.intrinsic parent' + retired.sum fun r => S.intrinsic (sub r) :=
    S.intrinsic_le_own_add_sum hdecomp compose hcost hsat
  unfold marginalIntrinsic
  exact tsub_le_iff_left.mpr hle

/-! ### Cross-Layer Delegation (Zero Local Budget for Externally-Delegated Requirements) -/

/-- A two-layer system coupling a local application implementation (`ImplLocal`) with an
external infrastructure/platform layer (`ImplExt`), where complexity is measured on the
local layer while holding the external layer fixed. -/
def localLayerView {ImplLocal ImplExt Problem : Type*}
    (fullSat : ImplLocal → ImplExt → Problem → Prop)
    (localCost : ImplLocal → NNReal)
    (ext : ImplExt) : ComplexitySystem ImplLocal Problem where
  Satisfies loc P := fullSat loc ext P
  cost := localCost

/-- A system-level requirement `P` is **delegated to the external layer** if its
satisfaction depends only on `ext` (independent of `loc`), and `ext` satisfies it. -/
def IsExternallyDelegated {ImplLocal ImplExt Problem : Type*}
    (fullSat : ImplLocal → ImplExt → Problem → Prop)
    (ext : ImplExt) (P : Problem) : Prop :=
  ∀ loc : ImplLocal, fullSat loc ext P

/-- **Cross-Layer Delegation Zero-Budget Theorem:**
If requirement `P` is delegated to the external layer (`IsExternallyDelegated`) and an
empty zero-cost local implementation `emptyLoc` exists (`localCost emptyLoc = 0`), then:
1. The local intrinsic complexity of `P` is **exactly `0`**.
2. Any local implementation `loc` assigned to `P` has local extrinsic complexity equal
   to its **entire local cost** `localCost loc` (100% extrinsic excess). -/
theorem delegated_local_intrinsic_eq_zero {ImplLocal ImplExt Problem : Type*}
    (fullSat : ImplLocal → ImplExt → Problem → Prop)
    (localCost : ImplLocal → NNReal)
    (ext : ImplExt) (P : Problem)
    (hdel : IsExternallyDelegated fullSat ext P)
    (emptyLoc : ImplLocal) (hempty : localCost emptyLoc = 0) :
    (localLayerView fullSat localCost ext).intrinsic P = 0 ∧
    ∀ loc : ImplLocal,
      (localLayerView fullSat localCost ext).extrinsic loc P = (localCost loc : ℝ≥0∞) := by
  let Sloc := localLayerView fullSat localCost ext
  have hI0 : Sloc.intrinsic P = 0 := by
    apply le_antisymm _ zero_le
    calc Sloc.intrinsic P
        ≤ Sloc.costInf emptyLoc := Sloc.intrinsic_le_cost (hdel emptyLoc)
      _ = 0 := by simp [Sloc, localLayerView, costInf, hempty]
  refine ⟨hI0, fun loc => ?_⟩
  change Sloc.extrinsic loc P = (localCost loc : ℝ≥0∞)
  rw [extrinsic, hI0, tsub_zero]
  rfl

end ComplexitySystem

end CodeComplexity
