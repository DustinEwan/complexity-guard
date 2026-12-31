module

public import CodeComplexity.Witness
public import Mathlib.Data.Finset.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Complexity Governance Policies: Allowance Thresholds, Accepted Waivers, and Ratchets

Real engineering teams cannot drive extrinsic complexity to zero overnight, and
intentionally accept certain known complexity tradeoffs (e.g., temporary migration
shims, team conventions, or deferred refactors).

A key correctness principle of this module is **separating truth from policy**:
* Explicitly accepting a finding (`waiver`) removes it from **actionable gate
  violations**, *never* from true extrinsic complexity `E(i, P)`.
* By modeling findings as **composable certified reduction chains** (`ReductionChain`),
  total reported savings never double-count overlapping refactorings and are formally
  proven to satisfy `totalSavings ≤ internalExtrinsic O i ≤ extrinsic i P`.

## Main Definitions & Theorems

* `ReductionChain S O i`: A finite sequence of tagged, sequentially composable,
  boundary-preserving simplifications `i = i₀ → i₁ → ... → i_n`.
* `chain_totalSavings_le_internalExtrinsic`: Exact soundness without double-counting:
  `chain.totalSavings = cost i - cost chain.final ≤ internalExtrinsic O i`.
* `ComplexityPolicy Id`: Pairs a finite set of explicitly accepted finding IDs
  (`accepted : Finset Id`) with an `allowance : NNReal` threshold for unaccepted debt.
* `acceptedSavings_add_actionableSavings` (**Debt Conservation**):
  `acceptedSavings + actionableSavings = totalSavings ≤ extrinsic i P`.
* `ratchet_zero_allowance_iff` (**CI Ratchet Theorem**): With `allowance = 0` and
  frozen legacy waivers, a PR passes the gate iff every detected finding is already
  explicitly accepted (zero silent debt growth).
-/

@[expose] public section

open scoped ENNReal

namespace CodeComplexity

namespace ComplexitySystem

variable {Impl Problem : Type*} (S : ComplexitySystem Impl Problem)

/-! ### Composable Certified Finding Chains (No Double-Counting) -/

/-- A tagged, sequentially composable chain of boundary-preserving simplifications
starting from `start : Impl`. Each step carries an identifier `id : Id` so governance
policies can explicitly accept/waive individual findings. -/
inductive ReductionChain {Behavior : Type*} (O : Impl → Behavior) (Id : Type*) :
    Impl → Type _
  | nil (i : Impl) : ReductionChain O Id i
  | cons {i j : Impl} (id : Id)
      (sameBehavior : O j = O i)
      (cost_lt : S.cost j < S.cost i)
      (rest : ReductionChain O Id j) :
      ReductionChain O Id i

namespace ReductionChain

variable {S} {Behavior : Type*} {O : Impl → Behavior} {Id : Type*}

/-- Final simplified implementation at the end of the chain. -/
def final : ∀ {i : Impl}, S.ReductionChain O Id i → Impl
  | i, .nil _ => i
  | _, .cons _ _ _ rest => rest.final

/-- Exact total certified complexity savings across all steps in the chain. -/
def totalSavings : ∀ {i : Impl}, S.ReductionChain O Id i → NNReal
  | _, .nil _ => 0
  | _, .cons (i := i) (j := j) _ _ _ rest => (S.cost i - S.cost j) + rest.totalSavings

/-- All finding IDs present in the chain. -/
def findingIds [DecidableEq Id] : ∀ {i : Impl}, S.ReductionChain O Id i → Finset Id
  | _, .nil _ => ∅
  | _, .cons id _ _ rest => insert id rest.findingIds

/-- The final implementation has the exact same observable behavior as `i`. -/
theorem final_sameBehavior : ∀ {i : Impl} (c : S.ReductionChain O Id i),
    O c.final = O i
  | _, .nil _ => rfl
  | _, .cons _ hbeh _ rest => rest.final_sameBehavior.trans hbeh

/-- The final implementation's cost is at most the starting cost. -/
theorem final_cost_le : ∀ {i : Impl} (c : S.ReductionChain O Id i),
    S.cost c.final ≤ S.cost i
  | _, .nil _ => le_rfl
  | _, .cons _ _ hlt rest => le_trans rest.final_cost_le (le_of_lt hlt)

/-- **Exact Chain Accounting (Zero Double-Counting):**
`cost final + totalSavings = cost start`. -/
theorem final_cost_add_totalSavings : ∀ {i : Impl} (c : S.ReductionChain O Id i),
    S.cost c.final + c.totalSavings = S.cost i
  | _, .nil _ => by simp [final, totalSavings]
  | _, .cons (i := i) (j := j) _ _ hlt rest => by
    unfold final totalSavings
    calc S.cost rest.final + ((S.cost i - S.cost j) + rest.totalSavings)
        = (S.cost rest.final + rest.totalSavings) + (S.cost i - S.cost j) := by
            rw [add_comm (S.cost i - S.cost j), ← add_assoc]
      _ = S.cost j + (S.cost i - S.cost j) := by rw [rest.final_cost_add_totalSavings]
      _ = S.cost i := add_tsub_cancel_of_le (le_of_lt hlt)

/-- **Soundness of Composed Findings:**
Total savings across a `ReductionChain` is always a valid lower bound on
`internalExtrinsic O i` (and therefore on `extrinsic i P` for every boundary-respecting
specification `P`). -/
theorem totalSavings_le_internalExtrinsic {i : Impl} (c : S.ReductionChain O Id i) :
    (c.totalSavings : ℝ≥0∞) ≤ S.internalExtrinsic O i := by
  have hBI : S.boundaryIntrinsic O i ≤ S.costInf c.final :=
    sInf_le ⟨c.final, c.final_sameBehavior, rfl⟩
  have htsub : c.totalSavings = S.cost i - S.cost c.final := by
    apply add_left_cancel (a := S.cost c.final)
    rw [c.final_cost_add_totalSavings, add_tsub_cancel_of_le c.final_cost_le]
  calc (c.totalSavings : ℝ≥0∞)
      = S.costInf i - S.costInf c.final := by
          rw [htsub]
          simp [costInf, ENNReal.coe_sub]
    _ ≤ S.costInf i - S.boundaryIntrinsic O i := tsub_le_tsub_left hBI _

theorem totalSavings_le_extrinsic {i : Impl} (c : S.ReductionChain O Id i)
    {P : Problem} (hresp : S.RespectsBoundary O P) (hsat : S.Satisfies i P) :
    (c.totalSavings : ℝ≥0∞) ≤ S.extrinsic i P :=
  le_trans c.totalSavings_le_internalExtrinsic (S.internalExtrinsic_le_extrinsic hresp hsat)

end ReductionChain

/-! ### Governance Policies: Explicit Waivers + Allowance Threshold -/

/-- A governance policy controlling how detected extrinsic complexity is enforced:
* `accepted`: Explicitly waived finding IDs (e.g., backed by ADRs / sunset dates).
* `allowance`: Maximum permitted unaccepted (actionable) complexity savings. -/
structure ComplexityPolicy (Id : Type*) where
  accepted : Finset Id
  allowance : NNReal

namespace ComplexityPolicy

variable {S} {Behavior : Type*} {O : Impl → Behavior} {Id : Type*} [DecidableEq Id]

/-- Sum of certified savings from steps explicitly accepted (waived) by `policy`. -/
def acceptedSavings (policy : ComplexityPolicy Id) :
    ∀ {i : Impl}, S.ReductionChain O Id i → NNReal
  | _, .nil _ => 0
  | _, .cons (i := i) (j := j) id _ _ rest =>
      (if id ∈ policy.accepted then S.cost i - S.cost j else 0) +
        policy.acceptedSavings rest

/-- Sum of certified savings from unaccepted (actionable) steps under `policy`. -/
def actionableSavings (policy : ComplexityPolicy Id) :
    ∀ {i : Impl}, S.ReductionChain O Id i → NNReal
  | _, .nil _ => 0
  | _, .cons (i := i) (j := j) id _ _ rest =>
      (if id ∈ policy.accepted then 0 else S.cost i - S.cost j) +
        policy.actionableSavings rest

/-- Enforcement gate predicate: actionable (unwaived) certified complexity is within
the policy's allowance threshold. -/
def passes (policy : ComplexityPolicy Id) {i : Impl} (c : S.ReductionChain O Id i) : Prop :=
  policy.actionableSavings c ≤ policy.allowance

/-- **Debt Conservation Theorem:**
Explicitly accepting findings partitions certified extrinsic complexity into
`acceptedSavings + actionableSavings = totalSavings`—it *never* erases accepted debt
from the true extrinsic complexity bound `extrinsic i P`. -/
theorem acceptedSavings_add_actionableSavings (policy : ComplexityPolicy Id) :
    ∀ {i : Impl} (c : S.ReductionChain O Id i),
      policy.acceptedSavings c + policy.actionableSavings c = c.totalSavings
  | _, .nil _ => by simp [acceptedSavings, actionableSavings, ReductionChain.totalSavings]
  | _, .cons (i := i) (j := j) id _ _ rest => by
    unfold acceptedSavings actionableSavings ReductionChain.totalSavings
    have ih := policy.acceptedSavings_add_actionableSavings rest
    by_cases hmem : id ∈ policy.accepted
    · simp only [hmem, ↓reduceIte, zero_add]
      rw [add_assoc, ih]
    · simp only [hmem, ↓reduceIte, zero_add]
      rw [add_left_comm, ih]

/-- Both accepted and actionable savings together remain bounded by true `extrinsic i P`. -/
theorem accepted_add_actionable_le_extrinsic (policy : ComplexityPolicy Id)
    {i : Impl} (c : S.ReductionChain O Id i) {P : Problem}
    (hresp : S.RespectsBoundary O P) (hsat : S.Satisfies i P) :
    ((policy.acceptedSavings c + policy.actionableSavings c : NNReal) : ℝ≥0∞) ≤
      S.extrinsic i P := by
  rw [policy.acceptedSavings_add_actionableSavings c]
  exact c.totalSavings_le_extrinsic hresp hsat

/-- Adding explicit waivers monotonically decreases (or preserves) actionable complexity. -/
theorem actionableSavings_anti_accepted {p₁ p₂ : ComplexityPolicy Id}
    (hsub : p₁.accepted ⊆ p₂.accepted) :
    ∀ {i : Impl} (c : S.ReductionChain O Id i),
      p₂.actionableSavings c ≤ p₁.actionableSavings c
  | _, .nil _ => le_rfl
  | _, .cons id _ _ rest => by
    unfold actionableSavings
    have ih := actionableSavings_anti_accepted hsub rest
    by_cases h1 : id ∈ p₁.accepted
    · have h2 : id ∈ p₂.accepted := hsub h1
      simp only [h1, h2, ↓reduceIte, zero_add]
      exact ih
    · by_cases h2 : id ∈ p₂.accepted
      · simp only [h1, h2, ↓reduceIte, zero_add]
        exact le_trans ih (le_add_of_nonneg_left zero_le)
      · simp only [h1, h2, ↓reduceIte]
        exact add_le_add le_rfl ih

/-- Adding waivers or increasing the allowance threshold preserves gate passage. -/
theorem passes_mono {p₁ p₂ : ComplexityPolicy Id}
    (hsub : p₁.accepted ⊆ p₂.accepted) (hall : p₁.allowance ≤ p₂.allowance)
    {i : Impl} {c : S.ReductionChain O Id i} (hpass : p₁.passes c) :
    p₂.passes c :=
  le_trans (actionableSavings_anti_accepted hsub c) (le_trans hpass hall)

/-- With zero waivers, passing the gate bounds total certified savings by `allowance`. -/
theorem totalSavings_le_allowance_of_no_waivers {policy : ComplexityPolicy Id}
    (hempty : policy.accepted = ∅) {i : Impl} {c : S.ReductionChain O Id i}
    (hpass : policy.passes c) :
    c.totalSavings ≤ policy.allowance := by
  have hacc : ∀ {k : Impl} (ch : S.ReductionChain O Id k), policy.acceptedSavings ch = 0 := by
    intro k ch
    induction ch with
    | nil _ => rfl
    | cons id _ _ rest ih =>
      simp [acceptedSavings, hempty, ih]
  have htot := policy.acceptedSavings_add_actionableSavings c
  rw [hacc c, zero_add] at htot
  rwa [← htot]

/-- **CI Ratchet Theorem (Zero-Allowance Baseline Freeze):**
When `policy.allowance = 0`, the gate passes iff **every** finding ID in the certified
reduction chain is explicitly listed in `policy.accepted`. No new unwaived extrinsic
complexity can silently sneak in without an explicit waiver decision! -/
theorem ratchet_zero_allowance_iff {policy : ComplexityPolicy Id}
    (hzero : policy.allowance = 0) {i : Impl} (c : S.ReductionChain O Id i) :
    policy.passes c ↔ c.findingIds ⊆ policy.accepted := by
  unfold passes
  rw [hzero]
  induction c with
  | nil _ =>
    simp [actionableSavings, ReductionChain.findingIds]
  | cons id _ hlt rest ih =>
    simp only [actionableSavings, ReductionChain.findingIds, Finset.insert_subset_iff]
    by_cases hmem : id ∈ policy.accepted
    · simp only [hmem, ↓reduceIte, zero_add, true_and]
      exact ih
    · simp only [hmem, ↓reduceIte, false_and, iff_false, not_le]
      have hpos : 0 < S.cost _ - S.cost _ := tsub_pos_of_lt hlt
      exact add_pos_of_pos_of_nonneg hpos zero_le

end ComplexityPolicy

/-! ### Separating Certified Extrinsic Debt from Structural Readability Policies -/

/-- A governance configuration separating two epistemically distinct categories of checks:
* `debtPolicy`: governs **certified extrinsic complexity** (`ReductionChain`, provably a
  lower bound on `extrinsic i P` with zero false positives).
* `acceptedStyleViolations`: explicitly waived **structural/readability policy checks**
  (e.g., per-function cognitive/cyclomatic budgets) that enforce team conventions without
  claiming to prove a lower bound on global `extrinsic i P`. -/
structure CombinedPolicy (Id : Type*) where
  debtPolicy : ComplexityPolicy Id
  acceptedStyleViolations : Finset Id

namespace CombinedPolicy

variable {S} {Behavior : Type*} {O : Impl → Behavior} {Id : Type*} [DecidableEq Id]

/-- Unwaived readability/structural policy violations (disjoint from certified savings). -/
def actionableStyleViolations (policy : CombinedPolicy Id) (styleViolations : Finset Id) :
    Finset Id :=
  styleViolations \ policy.acceptedStyleViolations

/-- Combined CI gate: both certified extrinsic debt is within allowance AND every
structural/readability policy violation is explicitly waived. -/
def passes (policy : CombinedPolicy Id) {i : Impl}
    (c : S.ReductionChain O Id i) (styleViolations : Finset Id) : Prop :=
  policy.debtPolicy.passes c ∧ policy.actionableStyleViolations styleViolations = ∅

/-- **Epistemic Soundness / Non-Corruption Theorem:**
Style/readability policy violations NEVER inflate or corrupt the certified extrinsic
lower bound: regardless of `styleViolations`, certified debt remains strictly bounded
by true `extrinsic i P`. -/
theorem certified_debt_independent_of_style (policy : CombinedPolicy Id)
    {i : Impl} (c : S.ReductionChain O Id i) (_styleViolations : Finset Id)
    {P : Problem} (hresp : S.RespectsBoundary O P) (hsat : S.Satisfies i P) :
    ((policy.debtPolicy.acceptedSavings c + policy.debtPolicy.actionableSavings c : NNReal) : ℝ≥0∞) ≤
      S.extrinsic i P :=
  policy.debtPolicy.accepted_add_actionable_le_extrinsic c hresp hsat

/-- **Combined Zero-Allowance CI Ratchet Theorem:**
With `debtPolicy.allowance = 0`, the combined gate passes iff **every** certified finding
is accepted in `debtPolicy.accepted` AND **every** structural/readability violation is
accepted in `acceptedStyleViolations`. -/
theorem combined_ratchet_iff {policy : CombinedPolicy Id}
    (hzero : policy.debtPolicy.allowance = 0)
    {i : Impl} (c : S.ReductionChain O Id i) (styleViolations : Finset Id) :
    policy.passes c styleViolations ↔
      c.findingIds ⊆ policy.debtPolicy.accepted ∧
      styleViolations ⊆ policy.acceptedStyleViolations := by
  unfold passes actionableStyleViolations
  rw [policy.debtPolicy.ratchet_zero_allowance_iff hzero c, Finset.sdiff_eq_empty_iff_subset]

end CombinedPolicy

/-! ### Scheduled Deferment Bundles, Hard-Fail Expiration, Focus Mode, and Ratchet Pruning -/

/-- A named, time-boxed brownfield cleanup bundle containing frozen finding IDs and an
optional expiration day (`expires : Option ℕ`, e.g. days since epoch). Once `today > d`,
the bundle expires and its findings automatically flip back to actionable. -/
structure DeferredBundle (Id : Type*) where
  findings : Finset Id
  expires : Option ℕ

namespace DeferredBundle

/-- A bundle is active on day `today` iff it has no expiration date or `today ≤ d`. -/
def isActive {Id : Type*} (b : DeferredBundle Id) (today : ℕ) : Prop :=
  match b.expires with
  | none => True
  | some d => today ≤ d

instance {Id : Type*} (b : DeferredBundle Id) (today : ℕ) : Decidable (b.isActive today) := by
  unfold isActive
  cases b.expires <;> infer_instance

end DeferredBundle

/-- A scheduled governance policy cleanly separating:
* `permanent`: long-lived architectural waivers (backed by ADRs),
* `deferred`: named, time-boxed cleanup bundles (`DeferredBundle`),
* `allowance`: unaccepted actionable debt ceiling. -/
structure ScheduledPolicy (Id : Type*) where
  permanent : Finset Id
  deferred : List (DeferredBundle Id)
  allowance : NNReal

namespace ScheduledPolicy

variable {S} {Behavior : Type*} {O : Impl → Behavior} {Id : Type*} [DecidableEq Id]

/-- Union of all finding IDs belonging to non-expired deferred bundles on day `today`. -/
def activeDeferredIds (sp : ScheduledPolicy Id) (today : ℕ) : Finset Id :=
  sp.deferred.foldr
    (fun b acc => if b.isActive today then b.findings ∪ acc else acc)
    ∅

/-- Effective flat `ComplexityPolicy` induced by `sp` on day `today`:
`permanent ∪ activeDeferredIds sp today`. -/
def toPolicy (sp : ScheduledPolicy Id) (today : ℕ) : ComplexityPolicy Id where
  accepted := sp.permanent ∪ sp.activeDeferredIds today
  allowance := sp.allowance

/-- Savings covered specifically by permanent architectural waivers. -/
def permanentSavings (sp : ScheduledPolicy Id) :
    ∀ {i : Impl}, S.ReductionChain O Id i → NNReal
  | _, .nil _ => 0
  | _, .cons (i := i) (j := j) id _ _ rest =>
      (if id ∈ sp.permanent then S.cost i - S.cost j else 0) +
        sp.permanentSavings rest

/-- Savings covered by active (non-expired) deferred bundles and not already permanently waived. -/
def deferredSavings (sp : ScheduledPolicy Id) (today : ℕ) :
    ∀ {i : Impl}, S.ReductionChain O Id i → NNReal
  | _, .nil _ => 0
  | _, .cons (i := i) (j := j) id _ _ rest =>
      (if id ∉ sp.permanent ∧ id ∈ sp.activeDeferredIds today then S.cost i - S.cost j else 0) +
        sp.deferredSavings today rest

/-- **Three-Way Debt Conservation Theorem:**
Across permanent waivers, active deferred bundles, and actionable debt, total certified
savings are conserved identically without double-counting:
`permanentSavings + deferredSavings + actionableSavings = totalSavings ≤ extrinsic i P`. -/
theorem three_way_debt_conservation (sp : ScheduledPolicy Id) (today : ℕ) :
    ∀ {i : Impl} (c : S.ReductionChain O Id i),
      sp.permanentSavings c + sp.deferredSavings today c +
        (sp.toPolicy today).actionableSavings c = c.totalSavings
  | _, .nil _ => by
    simp [permanentSavings, deferredSavings, ComplexityPolicy.actionableSavings,
      ReductionChain.totalSavings]
  | _, .cons (i := i) (j := j) id _ _ rest => by
    unfold permanentSavings deferredSavings ComplexityPolicy.actionableSavings
      ReductionChain.totalSavings
    have ih := sp.three_way_debt_conservation today rest
    change ((if id ∈ sp.permanent then S.cost i - S.cost j else 0) + sp.permanentSavings rest) +
      ((if id ∉ sp.permanent ∧ id ∈ sp.activeDeferredIds today then S.cost i - S.cost j else 0) +
        sp.deferredSavings today rest) +
      ((if id ∈ sp.permanent ∪ sp.activeDeferredIds today then 0 else S.cost i - S.cost j) +
        (sp.toPolicy today).actionableSavings rest) =
      (S.cost i - S.cost j) + rest.totalSavings
    by_cases hp : id ∈ sp.permanent
    · have hun : id ∈ sp.permanent ∪ sp.activeDeferredIds today := Finset.mem_union_left _ hp
      simp only [hp, hun, not_true_eq_false, false_and, ↓reduceIte, zero_add]
      rw [← ih]; ring
    · by_cases hd : id ∈ sp.activeDeferredIds today
      · have hun : id ∈ sp.permanent ∪ sp.activeDeferredIds today := Finset.mem_union_right _ hd
        simp only [hp, hd, hun, not_false_eq_true, and_self, ↓reduceIte, zero_add]
        rw [← ih]; ring
      · have hnun : id ∉ sp.permanent ∪ sp.activeDeferredIds today := by
          simp [hp, hd]
        simp only [hp, hd, hnun, not_false_eq_true, and_false, ↓reduceIte, zero_add]
        rw [← ih]; ring

/-- **Expiration Monotonicity:** Advancing time (`today₁ ≤ today₂`) can only expire bundles,
never activate new ones (`activeDeferredIds today₂ ⊆ activeDeferredIds today₁`). -/
theorem activeDeferredIds_anti_time (sp : ScheduledPolicy Id) {today₁ today₂ : ℕ}
    (hle : today₁ ≤ today₂) :
    sp.activeDeferredIds today₂ ⊆ sp.activeDeferredIds today₁ := by
  unfold activeDeferredIds
  induction sp.deferred with
  | nil => exact Finset.Subset.refl _
  | cons b bs ih =>
    simp only [List.foldr_cons]
    by_cases h2 : b.isActive today₂
    · have h1 : b.isActive today₁ := by
        unfold DeferredBundle.isActive at h2 ⊢
        cases hd : b.expires with
        | none => trivial
        | some d =>
          rw [hd] at h2
          exact le_trans hle h2
      simp only [h1, h2, ↓reduceIte]
      exact Finset.union_subset_union_right ih
    · simp only [h2, ↓reduceIte]
      by_cases h1 : b.isActive today₁
      · simp only [h1, ↓reduceIte]
        exact Finset.Subset.trans ih Finset.subset_union_right
      · simp only [h1, ↓reduceIte]
        exact ih

/-- **Hard-Fail on Expiration Theorem:**
Whenever `today` passes a bundle's expiration so that an active finding `id ∈ c.findingIds`
is no longer covered by `permanent` or any remaining active bundle, the zero-allowance gate
strictly fails (`¬ (sp.toPolicy today).passes c`). -/
theorem expired_finding_fails_zero_allowance {sp : ScheduledPolicy Id} {today : ℕ}
    (hzero : sp.allowance = 0) {i : Impl} {c : S.ReductionChain O Id i}
    {id : Id} (hin : id ∈ c.findingIds)
    (hnot_perm : id ∉ sp.permanent) (hnot_def : id ∉ sp.activeDeferredIds today) :
    ¬ (sp.toPolicy today).passes c := by
  rw [(sp.toPolicy today).ratchet_zero_allowance_iff hzero c]
  intro hsub
  have hmem := hsub hin
  simp only [toPolicy, Finset.mem_union] at hmem
  rcases hmem with hp | hd
  · exact hnot_perm hp
  · exact hnot_def hd

/-- **Focus-Mode Monotonicity:** Temporarily focusing on a subset of deferred bundles
(removing them from `deferred` so they become actionable) never reduces `actionableSavings`
and preserves `totalSavings`. -/
theorem focus_increases_actionable (sp_full sp_focus : ScheduledPolicy Id) (today : ℕ)
    (hperm : sp_focus.permanent = sp_full.permanent)
    (hsub : sp_focus.activeDeferredIds today ⊆ sp_full.activeDeferredIds today)
    {i : Impl} (c : S.ReductionChain O Id i) :
    (sp_full.toPolicy today).actionableSavings c ≤
      (sp_focus.toPolicy today).actionableSavings c := by
  apply ComplexityPolicy.actionableSavings_anti_accepted
  simp only [toPolicy, hperm]
  exact Finset.union_subset_union_right hsub

/-- **Ratchet Prune Soundness Theorem:**
Pruning resolved finding IDs (retaining only `policy.accepted ∩ c.findingIds`) strictly
preserves gate passage (`passes`) while shrinking the accepted set so resolved complexity
cannot silently creep back in later! -/
theorem prune_preserves_passes_zero_allowance {policy : ComplexityPolicy Id}
    (hzero : policy.allowance = 0) {i : Impl} {c : S.ReductionChain O Id i}
    (hpass : policy.passes c) :
    ({ accepted := policy.accepted ∩ c.findingIds, allowance := 0 } : ComplexityPolicy Id).passes c ∧
    policy.accepted ∩ c.findingIds ⊆ policy.accepted := by
  rw [policy.ratchet_zero_allowance_iff hzero c] at hpass
  refine ⟨?_, Finset.inter_subset_left⟩
  rw [ComplexityPolicy.ratchet_zero_allowance_iff (policy := { accepted := policy.accepted ∩ c.findingIds, allowance := 0 }) rfl c]
  exact Finset.subset_inter hpass (Finset.Subset.refl _)

end ScheduledPolicy

end ComplexitySystem

end CodeComplexity
