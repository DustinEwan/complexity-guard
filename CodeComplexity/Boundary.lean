module

public import CodeComplexity.Core

/-!
# Observation Boundaries, Canonical Spec Extraction, and Substrate Splits

This module unifies two modes of complexity analysis:

1. **Direction B (Code without a pre-written spec):** Given an observation boundary
   `O : Impl → Behavior` (public API, I/O traces, latency/resource observables, or
   observed caller usage), an implementation `i` induces a canonical behavioral spec
   `{ j | O j = O i }`. Complexity above the infimum for that behavioral equivalence
   class is **internal extrinsic complexity** (`internalExtrinsic`), detectable purely
   from the code and the observation boundary.
2. **Direction A (Spec + Code):** Given an external specification `P` that respects the
   boundary `O`, total extrinsic complexity splits *exactly* into:
   * **Spec-excess / over-specification** (`specExcess`): observable capabilities or
     guarantees implemented by `i` that `P` never asked for.
   * **Internal / implementation bloat** (`internalExtrinsic`): internal structure that
     makes no observable difference at `O`.

## Key Theorems

* `extrinsic_eq_specExcess_add_internalExtrinsic`: Exact decomposition of extrinsic
  complexity into spec-excess + internal bloat.
* `cost_eq_intrinsic_add_specExcess_add_internalExtrinsic`: Full three-way decomposition
  `C(i) = I(P) + E_excess(i, P, O) + E_int(i, O)`.
* `internalExtrinsic_mono_coarsen` & `specExcess_anti_coarsen`: Coarsening the
  observation boundary (e.g., from all exported symbols to only actually-called APIs)
  shifts complexity from spec-excess into detectable internal bloat.
* `internalExtrinsic_eq_zero_of_injective`: The **Syntactic Spec Trap**—extracting a
  syntactic/injective spec from code yields zero internal extrinsic complexity.
* `extrinsic_eq_substrateOverhead_add_langExtrinsic`: Splitting extrinsic complexity
  into language/platform overhead vs. implementation waste within a substrate `L`.
-/

@[expose] public section

open scoped ENNReal

namespace CodeComplexity

namespace ComplexitySystem

variable {Impl Problem : Type*} (S : ComplexitySystem Impl Problem)

/-! ### Observation Boundaries and Canonical Spec Extraction -/

/-- A specification `P` respects observation boundary `O` if faithfulness depends only
on observable behavior at `O`. -/
def RespectsBoundary {Behavior : Type*} (O : Impl → Behavior) (P : Problem) : Prop :=
  ∀ i j, O i = O j → S.Satisfies i P → S.Satisfies j P

/-- The set of costs of all implementations behaviorally identical to `i` at boundary `O`. -/
def equivalentCosts {Behavior : Type*} (O : Impl → Behavior) (i : Impl) : Set ℝ≥0∞ :=
  { c | ∃ j, O j = O i ∧ c = S.costInf j }

/-- **Boundary-Intrinsic Complexity** `I_O(i)`: the intrinsic complexity of the canonical
behavioral specification extracted from `i` at observation boundary `O`. -/
noncomputable def boundaryIntrinsic {Behavior : Type*}
    (O : Impl → Behavior) (i : Impl) : ℝ≥0∞ :=
  sInf (S.equivalentCosts O i)

/-- **Internal (Implementation) Extrinsic Complexity** `E_int(i, O)`: complexity in `i`
that makes no difference at observation boundary `O`. Well-defined *without* an external
specification. -/
noncomputable def internalExtrinsic {Behavior : Type*}
    (O : Impl → Behavior) (i : Impl) : ℝ≥0∞ :=
  S.costInf i - S.boundaryIntrinsic O i

/-- **Spec-Excess (Over-Specification) Extrinsic Complexity** `E_excess(i, P, O)`:
complexity attributable to observable behavior that `i` exhibits at boundary `O` beyond
what specification `P` requires. -/
noncomputable def specExcess {Behavior : Type*}
    (O : Impl → Behavior) (i : Impl) (P : Problem) : ℝ≥0∞ :=
  S.boundaryIntrinsic O i - S.intrinsic P

theorem boundaryIntrinsic_le_cost {Behavior : Type*} (O : Impl → Behavior) (i : Impl) :
    S.boundaryIntrinsic O i ≤ S.costInf i :=
  sInf_le ⟨i, rfl, rfl⟩

theorem boundaryIntrinsic_lt_top {Behavior : Type*} (O : Impl → Behavior) (i : Impl) :
    S.boundaryIntrinsic O i < ⊤ :=
  lt_of_le_of_lt (S.boundaryIntrinsic_le_cost O i) ENNReal.coe_lt_top

theorem boundaryIntrinsic_ne_top {Behavior : Type*} (O : Impl → Behavior) (i : Impl) :
    S.boundaryIntrinsic O i ≠ ⊤ :=
  ne_of_lt (S.boundaryIntrinsic_lt_top O i)

theorem le_boundaryIntrinsic_iff {Behavior : Type*}
    (O : Impl → Behavior) (i : Impl) (c : ℝ≥0∞) :
    c ≤ S.boundaryIntrinsic O i ↔ ∀ j, O j = O i → c ≤ S.costInf j := by
  simp only [boundaryIntrinsic, le_sInf_iff, equivalentCosts, Set.mem_ofPred_eq]
  constructor
  · intro h j hj
    exact h _ ⟨j, hj, rfl⟩
  · rintro h _ ⟨j, hj, rfl⟩
    exact h j hj

theorem boundaryIntrinsic_congr {Behavior : Type*} (O : Impl → Behavior) {i₁ i₂ : Impl}
    (h : O i₁ = O i₂) : S.boundaryIntrinsic O i₁ = S.boundaryIntrinsic O i₂ := by
  simp [boundaryIntrinsic, equivalentCosts, h]

theorem boundaryIntrinsic_add_internalExtrinsic {Behavior : Type*}
    (O : Impl → Behavior) (i : Impl) :
    S.boundaryIntrinsic O i + S.internalExtrinsic O i = S.costInf i :=
  add_tsub_cancel_of_le (S.boundaryIntrinsic_le_cost O i)

theorem intrinsic_le_boundaryIntrinsic {Behavior : Type*}
    {O : Impl → Behavior} {P : Problem} {i : Impl}
    (hresp : S.RespectsBoundary O P) (hsat : S.Satisfies i P) :
    S.intrinsic P ≤ S.boundaryIntrinsic O i := by
  rw [S.le_boundaryIntrinsic_iff]
  intro j hj
  exact S.intrinsic_le_cost (hresp i j hj.symm hsat)

/-- **Two-Way Extrinsic Split:** Relative to any observation boundary `O` respected by
`P`, total extrinsic complexity splits exactly into spec-excess (over-engineering /
gold-plating) plus internal implementation bloat. -/
theorem extrinsic_eq_specExcess_add_internalExtrinsic {Behavior : Type*}
    {O : Impl → Behavior} {P : Problem} {i : Impl}
    (hresp : S.RespectsBoundary O P) (hsat : S.Satisfies i P) :
    S.extrinsic i P = S.specExcess O i P + S.internalExtrinsic O i := by
  have h1 : S.intrinsic P ≤ S.boundaryIntrinsic O i :=
    S.intrinsic_le_boundaryIntrinsic hresp hsat
  have h2 : S.boundaryIntrinsic O i ≤ S.costInf i :=
    S.boundaryIntrinsic_le_cost O i
  have hI_ne : S.intrinsic P ≠ ⊤ :=
    S.intrinsic_ne_top_of_satisfiable ⟨i, hsat⟩
  have hsum :
      S.intrinsic P + (S.specExcess O i P + S.internalExtrinsic O i) =
      S.intrinsic P + S.extrinsic i P := by
    calc S.intrinsic P + (S.specExcess O i P + S.internalExtrinsic O i)
        = (S.intrinsic P + S.specExcess O i P) + S.internalExtrinsic O i :=
            (add_assoc _ _ _).symm
      _ = S.boundaryIntrinsic O i + S.internalExtrinsic O i := by
            rw [specExcess, add_tsub_cancel_of_le h1]
      _ = S.costInf i := S.boundaryIntrinsic_add_internalExtrinsic O i
      _ = S.intrinsic P + S.extrinsic i P := (S.intrinsic_add_extrinsic hsat).symm
  exact (ENNReal.add_right_inj hI_ne).mp hsum.symm

/-- **Three-Way Decomposition Theorem:**
`C(i) = I(P) + E_excess(i, P, O) + E_int(i, O)`. -/
theorem cost_eq_intrinsic_add_specExcess_add_internalExtrinsic {Behavior : Type*}
    {O : Impl → Behavior} {P : Problem} {i : Impl}
    (hresp : S.RespectsBoundary O P) (hsat : S.Satisfies i P) :
    S.costInf i = S.intrinsic P + S.specExcess O i P + S.internalExtrinsic O i := by
  rw [add_assoc, ← S.extrinsic_eq_specExcess_add_internalExtrinsic hresp hsat,
    S.intrinsic_add_extrinsic hsat]

/-- Internal extrinsic complexity is always a lower bound on total extrinsic complexity
for every specification that respects the boundary `O`. -/
theorem internalExtrinsic_le_extrinsic {Behavior : Type*}
    {O : Impl → Behavior} {P : Problem} {i : Impl}
    (hresp : S.RespectsBoundary O P) (hsat : S.Satisfies i P) :
    S.internalExtrinsic O i ≤ S.extrinsic i P := by
  rw [S.extrinsic_eq_specExcess_add_internalExtrinsic hresp hsat]
  exact le_add_self

/-- **Syntactic Spec Trap:** If the observation boundary `O` is injective (i.e., it
exposes the full syntactic structure of the implementation), then every implementation
appears to have zero internal extrinsic complexity. -/
theorem internalExtrinsic_eq_zero_of_injective {Behavior : Type*}
    {O : Impl → Behavior} (hinj : Function.Injective O) (i : Impl) :
    S.internalExtrinsic O i = 0 := by
  have hbi : S.boundaryIntrinsic O i = S.costInf i := by
    apply le_antisymm (S.boundaryIntrinsic_le_cost O i)
    rw [S.le_boundaryIntrinsic_iff]
    intro j hj
    rw [hinj hj]
  simp [internalExtrinsic, hbi]

/-! ### Boundary Coarsening -/

/-- `FactorsThrough O₂ O₁` means `O₂` is a coarser observation boundary than `O₁`
(every distinction visible at `O₂` is already visible at `O₁`; e.g., `O₂` observes
only endpoints used by actual callers while `O₁` observes all exported symbols). -/
def FactorsThrough {B₁ B₂ : Type*} (O₂ : Impl → B₂) (O₁ : Impl → B₁) : Prop :=
  ∃ f : B₁ → B₂, ∀ i, O₂ i = f (O₁ i)

theorem respectsBoundary_of_factorsThrough {B₁ B₂ : Type*}
    {O₁ : Impl → B₁} {O₂ : Impl → B₂} {P : Problem}
    (hfac : FactorsThrough O₂ O₁) (hresp₂ : S.RespectsBoundary O₂ P) :
    S.RespectsBoundary O₁ P := by
  rcases hfac with ⟨f, hf⟩
  intro i j hij hsat
  apply hresp₂ i j _ hsat
  rw [hf i, hf j, hij]

/-- Coarsening an observation boundary never increases boundary-intrinsic complexity. -/
theorem boundaryIntrinsic_mono_coarsen {B₁ B₂ : Type*}
    {O₁ : Impl → B₁} {O₂ : Impl → B₂} (hfac : FactorsThrough O₂ O₁) (i : Impl) :
    S.boundaryIntrinsic O₂ i ≤ S.boundaryIntrinsic O₁ i := by
  rcases hfac with ⟨f, hf⟩
  rw [S.le_boundaryIntrinsic_iff]
  intro j hj
  refine sInf_le ⟨j, ?_, rfl⟩
  rw [hf j, hf i, hj]

/-- Coarsening an observation boundary reveals *at least as much* internal bloat. -/
theorem internalExtrinsic_mono_coarsen {B₁ B₂ : Type*}
    {O₁ : Impl → B₁} {O₂ : Impl → B₂} (hfac : FactorsThrough O₂ O₁) (i : Impl) :
    S.internalExtrinsic O₁ i ≤ S.internalExtrinsic O₂ i :=
  tsub_le_tsub_left (S.boundaryIntrinsic_mono_coarsen hfac i) (S.costInf i)

/-- Correspondingly, coarsening an observation boundary shifts complexity out of
spec-excess (and into internal bloat). -/
theorem specExcess_anti_coarsen {B₁ B₂ : Type*}
    {O₁ : Impl → B₁} {O₂ : Impl → B₂} (hfac : FactorsThrough O₂ O₁)
    (i : Impl) (P : Problem) :
    S.specExcess O₂ i P ≤ S.specExcess O₁ i P :=
  tsub_le_tsub_right (S.boundaryIntrinsic_mono_coarsen hfac i) (S.intrinsic P)

/-! ### Domain-Restricted Observation & Parameter Specialization -/

/-- Restrict a parameterized behavior evaluator `eval : Impl → Env → Out` to an active
domain `D : Set Env` (e.g., active feature-flag assignments, valid runtime environments,
or the concrete type arguments actually instantiated across callers). -/
def restrictDomain {Env Out : Type*} (D : Set Env) (eval : Impl → Env → Out) :
    Impl → (D → Out) :=
  fun i e => eval i e.1

/-- Shrinking the active domain (`D₂ ⊆ D₁`) is an instance of boundary coarsening:
observing `eval` on `D₂` factors through observing `eval` on `D₁`. -/
theorem restrictDomain_factorsThrough {Env Out : Type*} {D₁ D₂ : Set Env}
    (hsub : D₂ ⊆ D₁) (eval : Impl → Env → Out) :
    FactorsThrough (restrictDomain D₂ eval) (restrictDomain D₁ eval) :=
  ⟨fun f e => f ⟨e.1, hsub e.2⟩, fun _ => rfl⟩

/-- **Domain-Shrinkage Monotonicity:** Narrowing the active domain `D₂ ⊆ D₁` (e.g.,
retiring a feature-flag branch or fixing a generic parameter to a single concrete type)
monotonically reveals *at least as much* internal extrinsic complexity. -/
theorem internalExtrinsic_mono_domain_shrink {Env Out : Type*} {D₁ D₂ : Set Env}
    (hsub : D₂ ⊆ D₁) (eval : Impl → Env → Out) (i : Impl) :
    S.internalExtrinsic (restrictDomain D₁ eval) i ≤
      S.internalExtrinsic (restrictDomain D₂ eval) i :=
  S.internalExtrinsic_mono_coarsen (restrictDomain_factorsThrough hsub eval) i

/-- **General Specialization Bound:** Any simpler implementation `j` that agrees with `i`
on every point of the active domain `D` certifies a lower bound `cost i - cost j` on
`internalExtrinsic (restrictDomain D eval) i` (and thus on `extrinsic i P` for every spec
`P` that depends only on behavior over `D`). -/
theorem specialization_savings_le_internalExtrinsic {Env Out : Type*}
    (D : Set Env) (eval : Impl → Env → Out) {i j : Impl}
    (hagree : ∀ e ∈ D, eval j e = eval i e) :
    S.costInf i - S.costInf j ≤ S.internalExtrinsic (restrictDomain D eval) i := by
  have hobs : restrictDomain D eval j = restrictDomain D eval i := by
    funext ⟨e, he⟩
    exact hagree e he
  have hBI : S.boundaryIntrinsic (restrictDomain D eval) i ≤ S.costInf j :=
    sInf_le ⟨j, hobs, rfl⟩
  exact tsub_le_tsub_left hBI (S.costInf i)

/-! ### Substrate / Language Overhead vs. Implementation Waste -/

/-- Intrinsic complexity of `P` achievable within a restricted substrate/language/platform
`L : Set Impl`. -/
noncomputable def substrateIntrinsic (L : Set Impl) (P : Problem) : ℝ≥0∞ :=
  sInf { c | ∃ i ∈ L, S.Satisfies i P ∧ c = S.costInf i }

/-- Overhead imposed by the choice of substrate `L` relative to the global intrinsic
complexity of `P`. -/
noncomputable def substrateOverhead (L : Set Impl) (P : Problem) : ℝ≥0∞ :=
  S.substrateIntrinsic L P - S.intrinsic P

/-- Extrinsic complexity of an implementation `i ∈ L` relative to the best achievable
within the same substrate `L`. -/
noncomputable def substrateExtrinsic (L : Set Impl) (i : Impl) (P : Problem) : ℝ≥0∞ :=
  S.costInf i - S.substrateIntrinsic L P

theorem intrinsic_le_substrateIntrinsic (L : Set Impl) (P : Problem) :
    S.intrinsic P ≤ S.substrateIntrinsic L P := by
  apply sInf_le_sInf
  rintro c ⟨i, _, hsat, rfl⟩
  exact ⟨i, hsat, rfl⟩

theorem substrateIntrinsic_le_cost {L : Set Impl} {i : Impl} {P : Problem}
    (hiL : i ∈ L) (hsat : S.Satisfies i P) :
    S.substrateIntrinsic L P ≤ S.costInf i :=
  sInf_le ⟨i, hiL, hsat, rfl⟩

/-- **Substrate Decomposition Theorem:** Total extrinsic complexity of an implementation
`i` built in language/platform `L` splits exactly into substrate/tooling overhead plus
implementation waste within `L`. -/
theorem extrinsic_eq_substrateOverhead_add_substrateExtrinsic
    {L : Set Impl} {i : Impl} {P : Problem}
    (hiL : i ∈ L) (hsat : S.Satisfies i P) :
    S.extrinsic i P = S.substrateOverhead L P + S.substrateExtrinsic L i P := by
  have h1 : S.intrinsic P ≤ S.substrateIntrinsic L P :=
    S.intrinsic_le_substrateIntrinsic L P
  have h2 : S.substrateIntrinsic L P ≤ S.costInf i :=
    S.substrateIntrinsic_le_cost hiL hsat
  have hI_ne : S.intrinsic P ≠ ⊤ :=
    S.intrinsic_ne_top_of_satisfiable ⟨i, hsat⟩
  have hsum :
      S.intrinsic P + (S.substrateOverhead L P + S.substrateExtrinsic L i P) =
      S.intrinsic P + S.extrinsic i P := by
    calc S.intrinsic P + (S.substrateOverhead L P + S.substrateExtrinsic L i P)
        = (S.intrinsic P + S.substrateOverhead L P) + S.substrateExtrinsic L i P :=
            (add_assoc _ _ _).symm
      _ = S.substrateIntrinsic L P + S.substrateExtrinsic L i P := by
            rw [substrateOverhead, add_tsub_cancel_of_le h1]
      _ = S.costInf i := add_tsub_cancel_of_le h2
      _ = S.intrinsic P + S.extrinsic i P := (S.intrinsic_add_extrinsic hsat).symm
  exact (ENNReal.add_right_inj hI_ne).mp hsum.symm

end ComplexitySystem

end CodeComplexity
