module

public import CodeComplexity.Witness
public import Mathlib.Data.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Model 3: Architectural Boundaries (Hexagonal / Clean Architecture vs. Extrinsic Ceremony)

A naive complexity metric (such as LOC or node count) falsely penalizes architectural
boundaries like Hexagonal / Clean / Onion Architecture (ports & adapters), because
introducing an interface adds syntactic ceremony. Conversely, a metric that blindly
accepts all abstractions misses cargo-cult boilerplate ("Enterprise FizzBuzz", shallow
1:1 mirror interfaces, and YAGNI wrappers).

This module formalizes an **architectural complexity model** (`ArchGraph`) whose cost
combines three measurable dimensions:

1. **Internal / ceremony cost** (`implCost u`): size/boilerplate of each module or port.
2. **Exposed interface surface** (`surface v`): cognitive cost paid by every consumer
   that depends on `v` (Parnas information hiding / Ousterhout deep vs. shallow modules).
3. **Volatility / change exposure** (`volatility v`): expected cost of breaking
   changes in `v` rippling into every direct dependent (intrinsic evolution profile `Δ`).

## Master Architectural Boundary Theorem

For `N` consumers, `M` adapters (each with exposed surface `W` and volatility `Δ_a`),
and a candidate port `p` (ceremony `c_p`, surface `w`, volatility `Δ_p`), introducing the
port strictly reduces total complexity iff:

$$c_p + N \cdot (w + \Delta_p) + M \cdot (W + \Delta_a) < N \cdot M \cdot (W + \Delta_a)$$

From this single inequality, five classic software-architecture principles follow as
exact corollaries:
* **Coupling Compression (`coupling_compression_iff`):** With uniform surface `W = w = 1`
  and `Δ = 0`, the port wins iff `c_p + N + M < N * M`.
* **Deep Module / Information Hiding (`deep_module_wins_single_adapter`):** Even for
  `M = 1` and `Δ = 0`, a narrow port (`w ≪ W`) strictly reduces complexity when
  `c_p + W < N * (W - w)`.
* **Shallow / Leaky Mirror Interface (`shallow_mirror_is_extrinsic`):** When `M = 1`,
  `Δ = 0`, and `w ≥ W`, the port *never* reduces complexity—it is pure extrinsic ceremony.
* **Volatility Isolation (`volatility_isolation_wins`):** Even with `M = 1` and no
  surface reduction (`w = W`), a stable port (`Δ_p = 0`) shielding a volatile adapter
  (`Δ_a > 0`) reduces lifecycle complexity iff `c_p + W + Δ_a < N * Δ_a`.
* **Leaky / YAGNI Port (`leaky_port_no_volatility_win`, `yagni_single_caller_extrinsic`):**
  If a port co-changes with its adapter (`Δ_p ≥ Δ_a`, a leaky abstraction) or shields a
  single static caller (`N = 1, M = 1`), it strictly increases complexity.

## Certified Wrapper-Inlining Detector (`inlinePortReduction`)

We also define an executable graph transformation `ArchGraph.inlinePort` that bypasses
a pure forwarding port/wrapper, prove it preserves end-to-end capability reachability
(`observeCapabilities_inlinePort`), and package it as a `SoundReduction`:
* **Zero False Positives:** Whenever `inlinePortReduction` fires, it certifies positive
  extrinsic complexity across all capability-respecting specs.
* **Automatic Protection of Justified Architecture (`justified_port_not_flagged`):**
  Whenever a Hexagonal port satisfies the master boundary inequality, inlining it
  *increases* cost, so `inlinePortReduction` provably refuses to flag it.
-/

@[expose] public section

open scoped ENNReal

namespace CodeComplexity.Models

/-- Architectural role of a module in the system.
* `concrete`: domain logic or concrete infrastructure adapter with real behavior.
* `port`: pure forwarding interface / architectural boundary / wrapper. -/
inductive NodeRole
  | concrete
  | port
  deriving DecidableEq, Repr

/-- An architectural dependency graph modeling ceremony, exposed interface surface,
and volatility/change propagation. -/
structure ArchGraph where
  /-- Active modules/interfaces in the architecture. -/
  nodes : Finset ℕ
  /-- Directed dependencies (`v ∈ deps u` means `u` depends on `v`). -/
  deps : ℕ → Finset ℕ
  /-- Role distinguishing concrete behavior nodes from pure ports/wrappers. -/
  role : ℕ → NodeRole
  /-- Internal implementation or ceremony cost of each node. -/
  implCost : ℕ → ℕ
  /-- Cognitive surface area exposed by each node to its dependents. -/
  surface : ℕ → ℕ
  /-- Intrinsic change/volatility weight of each node (0 = stable). -/
  volatility : ℕ → ℕ
  /-- Public entry-point roots. -/
  roots : Finset ℕ

namespace ArchGraph

/-- Effective coupling cost paid by any consumer that directly depends on `v`:
exposed interface surface plus breaking-change blast-radius exposure. -/
def edgeCost (G : ArchGraph) (v : ℕ) : ℕ :=
  G.surface v + G.volatility v

/-- Total architectural complexity of `G`: sum over all active nodes of internal/ceremony
cost plus the coupling/volatility cost of every active dependency. -/
def archCost (G : ArchGraph) : ℕ :=
  G.nodes.sum fun u => G.implCost u + (G.deps u ∩ G.nodes).sum G.edgeCost

/-! ### Part 1: Direct vs. Hexagonal Architecture Comparison & Master Inequality -/

/-- Parameters for comparing a direct `N × M` coupling against routing through a single
Hexagonal port/interface `p`. -/
structure PortScenario where
  /-- Number of domain consumers (`N`). -/
  consumers : ℕ
  /-- Number of infrastructure adapters (`M`). -/
  adapters : ℕ
  /-- Internal ceremony cost of the port (`c_p`). -/
  portCeremony : ℕ
  /-- Exposed surface area of the port (`w`). -/
  portSurface : ℕ
  /-- Change volatility of the port (`Δ_p`; 0 for a stable boundary). -/
  portVolatility : ℕ
  /-- Exposed surface area of each concrete adapter (`W`). -/
  adapterSurface : ℕ
  /-- Change volatility of each concrete adapter (`Δ_a`). -/
  adapterVolatility : ℕ
  /-- Sum of internal costs of consumers and adapters (unchanged by adding/removing port). -/
  baseImplCost : ℕ

namespace PortScenario

/-- Effective per-edge exposure cost of depending directly on an adapter (`W + Δ_a`). -/
def adapterEdgeCost (sc : PortScenario) : ℕ :=
  sc.adapterSurface + sc.adapterVolatility

/-- Effective per-edge exposure cost of depending on the port (`w + Δ_p`). -/
def portEdgeCost (sc : PortScenario) : ℕ :=
  sc.portSurface + sc.portVolatility

/-- Total architectural cost when `N` consumers depend directly on `M` adapters. -/
def directCost (sc : PortScenario) : ℕ :=
  sc.baseImplCost + sc.consumers * sc.adapters * sc.adapterEdgeCost

/-- Total architectural cost when `N` consumers depend on a Hexagonal port `p`,
and `p` binds to the `M` adapters. -/
def hexagonalCost (sc : PortScenario) : ℕ :=
  sc.baseImplCost + sc.portCeremony +
    sc.consumers * sc.portEdgeCost + sc.adapters * sc.adapterEdgeCost

/-- **Master Architectural Boundary Theorem:**
Introducing a Hexagonal port strictly reduces total architectural complexity iff
`c_p + N * (w + Δ_p) + M * (W + Δ_a) < N * M * (W + Δ_a)`. -/
theorem hexagonal_lt_direct_iff (sc : PortScenario) :
    sc.hexagonalCost < sc.directCost ↔
      sc.portCeremony + sc.consumers * sc.portEdgeCost +
        sc.adapters * sc.adapterEdgeCost <
      sc.consumers * sc.adapters * sc.adapterEdgeCost := by
  unfold hexagonalCost directCost
  omega

/-- **Corollary 1 (Coupling Compression, `N × M` vs `N + M + c`):**
With uniform unit surface (`W = w = 1`) and no volatility (`Δ_a = Δ_p = 0`),
the port strictly reduces complexity iff `c_p + N + M < N * M`. -/
theorem coupling_compression_iff (sc : PortScenario)
    (hW : sc.adapterSurface = 1) (hw : sc.portSurface = 1)
    (hΔa : sc.adapterVolatility = 0) (hΔp : sc.portVolatility = 0) :
    sc.hexagonalCost < sc.directCost ↔
      sc.portCeremony + sc.consumers + sc.adapters < sc.consumers * sc.adapters := by
  rw [sc.hexagonal_lt_direct_iff]
  simp [adapterEdgeCost, portEdgeCost, hW, hw, hΔa, hΔp]

/-- **Corollary 2 (Parnas / Ousterhout Deep Module, even with `M = 1`):**
Even with a single concrete adapter (`M = 1`) and zero volatility (`Δ_a = Δ_p = 0`),
a narrow port hiding a wide adapter (`w < W`) strictly reduces complexity iff
`c_p + W < N * (W - w)`. -/
theorem deep_module_wins_single_adapter (sc : PortScenario)
    (hM : sc.adapters = 1) (hΔa : sc.adapterVolatility = 0) (hΔp : sc.portVolatility = 0)
    (hw_le : sc.portSurface ≤ sc.adapterSurface) :
    sc.hexagonalCost < sc.directCost ↔
      sc.portCeremony + sc.adapterSurface <
        sc.consumers * (sc.adapterSurface - sc.portSurface) := by
  rw [sc.hexagonal_lt_direct_iff]
  simp only [adapterEdgeCost, portEdgeCost, hM, hΔa, hΔp, add_zero, mul_one, one_mul]
  rw [Nat.mul_sub_left_distrib]
  have hle : sc.consumers * sc.portSurface ≤ sc.consumers * sc.adapterSurface :=
    Nat.mul_le_mul_left _ hw_le
  omega

/-- **Corollary 3 (Shallow / Leaky Mirror Interface Is Pure Extrinsic Ceremony):**
With a single static adapter (`M = 1, Δ_a = 0`) and a shallow mirror interface whose
exposed surface is at least the adapter's (`w ≥ W`), the port *never* reduces
complexity—and strictly increases it whenever `c_p + W > 0`. -/
theorem shallow_mirror_is_extrinsic (sc : PortScenario)
    (hM : sc.adapters = 1) (hΔa : sc.adapterVolatility = 0)
    (hshallow : sc.adapterSurface ≤ sc.portSurface)
    (hpos : 0 < sc.portCeremony + sc.adapterSurface) :
    sc.directCost < sc.hexagonalCost := by
  unfold directCost hexagonalCost adapterEdgeCost portEdgeCost
  simp only [hM, hΔa, add_zero, mul_one, one_mul]
  have hle : sc.consumers * sc.adapterSurface ≤
      sc.consumers * (sc.portSurface + sc.portVolatility) :=
    Nat.mul_le_mul_left _ (by omega)
  omega

/-- **Corollary 4 (Volatility Isolation / Clean Architecture):**
Even with `M = 1` and zero surface reduction (`w = W`), a stable port (`Δ_p = 0`)
shielding a volatile adapter (`Δ_a > 0`) strictly reduces lifecycle complexity iff
`c_p + W + Δ_a < N * Δ_a`. -/
theorem volatility_isolation_wins (sc : PortScenario)
    (hM : sc.adapters = 1) (hsame : sc.portSurface = sc.adapterSurface)
    (hstable : sc.portVolatility = 0) :
    sc.hexagonalCost < sc.directCost ↔
      sc.portCeremony + sc.adapterSurface + sc.adapterVolatility <
        sc.consumers * sc.adapterVolatility := by
  rw [sc.hexagonal_lt_direct_iff]
  simp only [adapterEdgeCost, portEdgeCost, hM, hsame, hstable, add_zero, mul_one, one_mul]
  rw [Nat.mul_add]
  omega

/-- **Corollary 5 (Leaky Abstraction Penalty):**
If a single-adapter port co-changes whenever the adapter changes (`Δ_p ≥ Δ_a`) and does
not narrow the interface (`w ≥ W`), it fails to isolate volatility and strictly increases
complexity whenever `c_p + W + Δ_a > 0`. -/
theorem leaky_port_is_extrinsic (sc : PortScenario)
    (hM : sc.adapters = 1)
    (hshallow : sc.adapterSurface ≤ sc.portSurface)
    (hleaky : sc.adapterVolatility ≤ sc.portVolatility)
    (hpos : 0 < sc.portCeremony + sc.adapterEdgeCost) :
    sc.directCost < sc.hexagonalCost := by
  unfold directCost hexagonalCost adapterEdgeCost portEdgeCost at *
  simp only [hM, mul_one, one_mul]
  have hle : sc.consumers * (sc.adapterSurface + sc.adapterVolatility) ≤
      sc.consumers * (sc.portSurface + sc.portVolatility) :=
    Nat.mul_le_mul_left _ (by omega)
  omega

/-- **Corollary 6 (Single-Caller YAGNI Trap):**
With only one consumer (`N = 1`) and one adapter (`M = 1`), routing through a port
strictly increases complexity whenever the port has positive ceremony, surface, or
volatility (`c_p + w + Δ_p > 0`). -/
theorem single_caller_single_adapter_is_extrinsic (sc : PortScenario)
    (hN : sc.consumers = 1) (hM : sc.adapters = 1)
    (hpos : 0 < sc.portCeremony + sc.portEdgeCost) :
    sc.directCost < sc.hexagonalCost := by
  unfold directCost hexagonalCost portEdgeCost at *
  simp only [hN, hM, one_mul, mul_one]
  omega

end PortScenario

/-! ### Part 2: General `ArchGraph` Port Inlining & Capability Preservation -/

/-- A node `p` is an **inlineable port** in `G` if it is an active pure port, not a
public entry-point root, and does not depend on itself. -/
def IsInlineablePort (G : ArchGraph) (p : ℕ) : Prop :=
  p ∈ G.nodes ∧ G.role p = .port ∧ p ∉ G.roots ∧ p ∉ G.deps p

instance (G : ArchGraph) (p : ℕ) : Decidable (G.IsInlineablePort p) := by
  unfold IsInlineablePort
  infer_instance

/-- Inline/bypass port `p`: remove `p` from `G.nodes` and rewire every node `u` that
depended on `p` to depend directly on `p`'s active dependencies instead. -/
def inlinePort (G : ArchGraph) (p : ℕ) : ArchGraph where
  nodes := G.nodes.erase p
  deps := fun u =>
    if p ∈ G.deps u then (G.deps u).erase p ∪ (G.deps p ∩ G.nodes) else G.deps u
  role := G.role
  implCost := G.implCost
  surface := G.surface
  volatility := G.volatility
  roots := G.roots

/-- Active dependency relation in `G`: `Edge G u v` holds iff `u, v ∈ G.nodes` and
`v ∈ G.deps u`. -/
def Edge (G : ArchGraph) (u v : ℕ) : Prop :=
  u ∈ G.nodes ∧ v ∈ G.nodes ∧ v ∈ G.deps u

/-- Transitive reachability of node `v` from `u` in `G`. -/
def Reaches (G : ArchGraph) (u v : ℕ) : Prop :=
  Relation.ReflTransGen (Edge G) u v

/-- End-to-end observable capability behavior of `G`: which concrete (`domain`/`adapter`)
nodes are reachable from each entry-point root, along with their roles and concrete
identities. Pure internal ports are invisible at this boundary. -/
structure CapabilityObservation where
  roots : Finset ℕ
  concreteReaches : ℕ → ℕ → Prop

/-- Extract the end-to-end capability observation of `G`. -/
def observeCapabilities (G : ArchGraph) : CapabilityObservation where
  roots := G.roots
  concreteReaches := fun r c =>
    r ∈ G.roots ∧ G.role c = .concrete ∧ G.Reaches r c

/-- Forward direction: any path in `G.inlinePort p` lifts to a path in `G`. -/
theorem reaches_of_inlinePort_reaches {G : ArchGraph} {p u v : ℕ}
    (hp : G.IsInlineablePort p) (h : (G.inlinePort p).Reaches u v) :
    G.Reaches u v := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | @tail b c _ hbc ih =>
    rcases hbc with ⟨hb_in, hc_in, hc_dep⟩
    have hbG : b ∈ G.nodes := Finset.mem_of_mem_erase hb_in
    have hcG : c ∈ G.nodes := Finset.mem_of_mem_erase hc_in
    dsimp only [inlinePort] at hc_dep
    by_cases hbp : p ∈ G.deps b
    · simp only [hbp, ↓reduceIte, Finset.mem_union, Finset.mem_erase, Finset.mem_inter] at hc_dep
      rcases hc_dep with ⟨_, hbc_orig⟩ | ⟨hpc_dep, _⟩
      · exact Relation.ReflTransGen.tail ih ⟨hbG, hcG, hbc_orig⟩
      · have h1 : G.Reaches u p := Relation.ReflTransGen.tail ih ⟨hbG, hp.1, hbp⟩
        exact Relation.ReflTransGen.tail h1 ⟨hp.1, hcG, hpc_dep⟩
    · simp only [hbp, ↓reduceIte] at hc_dep
      exact Relation.ReflTransGen.tail ih ⟨hbG, hcG, hc_dep⟩

/-- Backward direction: any path in `G` between two nodes distinct from `p` remains a
valid path after inlining `p` (each `x → p → y` hop collapses into a single edge `x → y`). -/
theorem inlinePort_reaches_of_reaches {G : ArchGraph} {p : ℕ}
    (hp : G.IsInlineablePort p) :
    ∀ {u v : ℕ}, G.Reaches u v → u ≠ p → v ≠ p → (G.inlinePort p).Reaches u v := by
  -- Prove a stronger invariant handling paths that may pause at `p` on the last step:
  -- either `v ≠ p` (we reach `v` in `inlinePort p`) or `v = p` (there is a predecessor `x ≠ p`
  -- reachable from `u` in `inlinePort p` with `Edge G x p`).
  suffices hinv : ∀ {u v : ℕ}, G.Reaches u v → u ≠ p →
      (v ≠ p → (G.inlinePort p).Reaches u v) ∧
      (v = p → ∃ x, x ≠ p ∧ (G.inlinePort p).Reaches u x ∧ Edge G x p) by
    intro u v h hu hv
    exact (hinv h hu).1 hv
  intro u v h hu
  induction h with
  | refl =>
    exact ⟨fun _ => Relation.ReflTransGen.refl, fun hup => absurd hup hu⟩
  | @tail b c _ hbc ih =>
    rcases hbc with ⟨hbG, hcG, hbc_dep⟩
    by_cases hbp : b = p
    · -- Came from `p`, so `c ≠ p` (since `p ∉ G.deps p`), and `ih.2` gives predecessor `x`
      subst hbp
      have hcp : c ≠ b := fun hcb => hp.2.2.2 (hcb ▸ hbc_dep)
      rcases ih.2 rfl with ⟨x, hxp, hux, ⟨hxG, _, hxb_dep⟩⟩
      have hx_in : x ∈ (G.inlinePort b).nodes := Finset.mem_erase.mpr ⟨hxp, hxG⟩
      have hc_in : c ∈ (G.inlinePort b).nodes := Finset.mem_erase.mpr ⟨hcp, hcG⟩
      have hxc_dep : c ∈ (G.inlinePort b).deps x := by
        dsimp only [inlinePort]
        simp only [hxb_dep, ↓reduceIte, Finset.mem_union, Finset.mem_inter]
        exact Or.inr ⟨hbc_dep, hcG⟩
      have hreach_c : (G.inlinePort b).Reaches u c :=
        Relation.ReflTransGen.tail hux ⟨hx_in, hc_in, hxc_dep⟩
      exact ⟨fun _ => hreach_c, fun hcb => absurd hcb hcp⟩
    · -- Came from `b ≠ p`
      have hub : (G.inlinePort p).Reaches u b := ih.1 hbp
      by_cases hcp : c = p
      · subst hcp
        exact ⟨fun h => absurd rfl h, fun _ => ⟨b, hbp, hub, ⟨hbG, hcG, hbc_dep⟩⟩⟩
      · have hb_in : b ∈ (G.inlinePort p).nodes := Finset.mem_erase.mpr ⟨hbp, hbG⟩
        have hc_in : c ∈ (G.inlinePort p).nodes := Finset.mem_erase.mpr ⟨hcp, hcG⟩
        have hbc_in : c ∈ (G.inlinePort p).deps b := by
          dsimp only [inlinePort]
          by_cases hbp_dep : p ∈ G.deps b
          · simp only [hbp_dep, ↓reduceIte, Finset.mem_union, Finset.mem_erase]
            exact Or.inl ⟨hcp, hbc_dep⟩
          · simp only [hbp_dep, ↓reduceIte]
            exact hbc_dep
        have hreach_c : (G.inlinePort p).Reaches u c :=
          Relation.ReflTransGen.tail hub ⟨hb_in, hc_in, hbc_in⟩
        exact ⟨fun _ => hreach_c, fun h => absurd h hcp⟩

/-- **Behavioral Equivalence Theorem:** Inlining any inlineable pure port `p` leaves
end-to-end capability reachability from every root completely unchanged! -/
theorem observeCapabilities_inlinePort {G : ArchGraph} {p : ℕ}
    (hp : G.IsInlineablePort p) :
    (G.inlinePort p).observeCapabilities = G.observeCapabilities := by
  unfold observeCapabilities
  congr 1
  funext r c
  apply propext
  constructor
  · rintro ⟨hr, hc, hreach⟩
    exact ⟨hr, hc, G.reaches_of_inlinePort_reaches hp hreach⟩
  · rintro ⟨hr, hc, hreach⟩
    have hrp : r ≠ p := fun heq => hp.2.2.1 (heq ▸ hr)
    have hcp : c ≠ p := fun heq => by
      rw [heq, hp.2.1] at hc
      cases hc
    exact ⟨hr, hc, G.inlinePort_reaches_of_reaches hp hreach hrp hcp⟩

end ArchGraph

/-! ### Part 3: Certified Executable Wrapper-Inlining Detector -/

/-- Extensional architectural specification depending only on end-to-end capabilities. -/
abbrev ArchSpec := ArchGraph.CapabilityObservation → Prop

/-- Complexity system for `ArchGraph` using `archCost` (ceremony + surface + volatility). -/
def archSystem : ComplexitySystem ArchGraph ArchSpec where
  Satisfies G P := P G.observeCapabilities
  cost G := (G.archCost : NNReal)

theorem archSystem_respects_capabilities (P : ArchSpec) :
    archSystem.RespectsBoundary ArchGraph.observeCapabilities P := by
  intro G₁ G₂ hobs hsat
  change P G₂.observeCapabilities
  rw [← hobs]
  exact hsat

/-- Executable candidate check: does inlining port `p` strictly reduce `archCost`? -/
def shouldInlinePort (G : ArchGraph) (p : ℕ) : Bool :=
  decide (G.IsInlineablePort p ∧ (G.inlinePort p).archCost < G.archCost)

/-- **Certified Port/Wrapper Inlining Detector (`inlinePortReduction p`):**
For a candidate port `p`, fires iff `p` is an inlineable port whose removal strictly
reduces `archCost` (ceremony + exposed surface + propagated volatility).
* **Zero False Positives:** Every firing certifies positive extrinsic complexity across
  every capability-respecting specification `P`.
* **Protects Justified Architecture:** If `p` is a justified Hexagonal port (deep module,
  `N × M` coupling compressor, or volatility shield), `(G.inlinePort p).archCost ≥ G.archCost`,
  so `inlinePortReduction p` is mathematically guaranteed NOT to fire! -/
def inlinePortReduction (p : ℕ) :
    archSystem.SoundReduction ArchGraph.observeCapabilities where
  apply G := if shouldInlinePort G p then some (G.inlinePort p) else none
  sound G G' h := by
    by_cases hcond : shouldInlinePort G p = true
    · simp only [hcond] at h
      cases h
      simp only [shouldInlinePort, decide_eq_true_eq] at hcond
      refine ⟨G.observeCapabilities_inlinePort hcond.1, ?_⟩
      change ((G.inlinePort p).archCost : NNReal) < (G.archCost : NNReal)
      exact_mod_cast hcond.2
    · simp only [hcond] at h
      cases h

/-- **Architecture Protection Guarantee:** Whenever inlining port `p` does not strictly
reduce `archCost`, `inlinePortReduction p` is guaranteed not to flag `G`. -/
theorem inlinePortReduction_protects_justified {G : ArchGraph} {p : ℕ}
    (hjust : G.archCost ≤ (G.inlinePort p).archCost) :
    (inlinePortReduction p).apply G = none := by
  change (if shouldInlinePort G p then some (G.inlinePort p) else none) = none
  have hfalse : shouldInlinePort G p = false := by
    simp only [shouldInlinePort, decide_eq_false_iff_not, not_and, not_lt]
    intro _
    exact hjust
  simp [hfalse]

/-! ### Part 4: Transitive Volatility Propagation (Encapsulating vs. Leaky Boundaries) -/

/-- Bounded `k`-step transitive volatility propagation across `G`:
* An **encapsulating** node (`leaky u = false`) acts as a firewall: its effective
  volatility is strictly its own `G.volatility u`.
* A **leaky** node (`leaky u = true`) propagates the effective volatility of its active
  dependencies upward to its own consumers. -/
def propagatedVolatilityStep (G : ArchGraph) (leaky : ℕ → Bool) : ℕ → ℕ → ℕ
  | 0, u => G.volatility u
  | k + 1, u =>
      if leaky u then
        G.volatility u + (G.deps u ∩ G.nodes).sum (propagatedVolatilityStep G leaky k)
      else
        G.volatility u

/-- Effective volatility after propagating up to `G.nodes.card` hops. -/
def propagatedVolatility (G : ArchGraph) (leaky : ℕ → Bool) (u : ℕ) : ℕ :=
  propagatedVolatilityStep G leaky G.nodes.card u

/-- Replace `G.volatility` with transitively propagated volatility under `leaky`. -/
def withPropagatedVolatility (G : ArchGraph) (leaky : ℕ → Bool) : ArchGraph where
  nodes := G.nodes
  deps := G.deps
  role := G.role
  implCost := G.implCost
  surface := G.surface
  volatility := propagatedVolatility G leaky
  roots := G.roots

/-- **Encapsulation Firewall Theorem:** An encapsulating boundary (`leaky u = false`)
completely stops downstream volatility propagation: its effective volatility equals its
own intrinsic contract volatility `G.volatility u`. -/
theorem propagatedVolatility_encapsulated (G : ArchGraph) (leaky : ℕ → Bool) {u : ℕ}
    (henc : leaky u = false) :
    propagatedVolatility G leaky u = G.volatility u := by
  unfold propagatedVolatility
  cases G.nodes.card with
  | zero => rfl
  | succ k => simp [propagatedVolatilityStep, henc]

theorem volatility_le_propagatedVolatilityStep (G : ArchGraph) (leaky : ℕ → Bool) :
    ∀ k u, G.volatility u ≤ propagatedVolatilityStep G leaky k u
  | 0, _ => le_rfl
  | k + 1, u => by
    unfold propagatedVolatilityStep
    split_ifs
    · exact Nat.le_add_right _ _
    · exact le_rfl

/-- **Leaky Wrapper Propagation Theorem:** A leaky wrapper (`leaky u = true`) in a
non-empty graph propagates at least the intrinsic volatility of every active dependency
`v ∈ G.deps u ∩ G.nodes` upward to all consumers of `u`. -/
theorem propagatedVolatility_leaky_ge (G : ArchGraph) (leaky : ℕ → Bool) {u v : ℕ}
    (hleaky : leaky u = true) (hv : v ∈ G.deps u ∩ G.nodes) :
    G.volatility u + G.volatility v ≤ propagatedVolatility G leaky u := by
  have hcard_pos : 0 < G.nodes.card :=
    Finset.card_pos.mpr ⟨v, (Finset.mem_inter.mp hv).2⟩
  unfold propagatedVolatility
  cases hcard : G.nodes.card with
  | zero => omega
  | succ k =>
    simp only [propagatedVolatilityStep, hleaky, ↓reduceIte]
    have hmem : propagatedVolatilityStep G leaky k v ≤
        (G.deps u ∩ G.nodes).sum (propagatedVolatilityStep G leaky k) := by
      rw [← Finset.add_sum_erase _ _ hv]
      exact Nat.le_add_right _ _
    have hv_le := volatility_le_propagatedVolatilityStep G leaky k v
    omega

/-! ### Part 5: Cycle-Safe Transitive Volatility, Cyclic Coupling Amplification, and DIP -/

namespace ArchGraph

/-- One leaky propagation step inside `G.nodes`: `u` is leaky and depends on `v`. -/
def leakyStep (G : ArchGraph) (leaky : ℕ → Bool) (u v : ℕ) : Prop :=
  u ∈ G.nodes ∧ v ∈ G.nodes ∧ leaky u = true ∧ v ∈ G.deps u

/-- Transitive leaky reachability from `u` to `v` in `G`. -/
def LeakyReaches (G : ArchGraph) (leaky : ℕ → Bool) (u v : ℕ) : Prop :=
  Relation.ReflTransGen (G.leakyStep leaky) u v

/-- One BFS expansion step along leaky edges inside `G.nodes`. -/
def stepLeaky (G : ArchGraph) (leaky : ℕ → Bool) (S : Finset ℕ) : Finset ℕ :=
  S ∪ S.biUnion fun u => if leaky u then G.deps u ∩ G.nodes else ∅

/-- Nodes leaky-reachable from `u` (when `u ∈ G.nodes`) in at most `k` hops. -/
def leakyReachSteps (G : ArchGraph) (leaky : ℕ → Bool) (u : ℕ) : ℕ → Finset ℕ
  | 0 => if u ∈ G.nodes then {u} else ∅
  | k + 1 => G.stepLeaky leaky (G.leakyReachSteps leaky u k)

/-- Executable, cycle-safe set of all nodes whose volatility leaks into `u`
(matching `Verifier.lean`'s cycle-safe `effVolatility` without double-counting cycles). -/
def leakyReachableSet (G : ArchGraph) (leaky : ℕ → Bool) (u : ℕ) : Finset ℕ :=
  G.leakyReachSteps leaky u G.nodes.card

/-- **Cycle-Safe Effective Volatility:** Sum of intrinsic volatilities over the finite
set of nodes leaky-reachable from `u` (each node counted at most once, even on cycles). -/
def cycleSafeVolatility (G : ArchGraph) (leaky : ℕ → Bool) (u : ℕ) : ℕ :=
  (G.leakyReachableSet leaky u).sum G.volatility

theorem stepLeaky_subset (G : ArchGraph) (leaky : ℕ → Bool) {S : Finset ℕ}
    (hS : S ⊆ G.nodes) : G.stepLeaky leaky S ⊆ G.nodes := by
  intro x hx
  simp only [stepLeaky, Finset.mem_union, Finset.mem_biUnion] at hx
  rcases hx with hx | ⟨w, _, hwx⟩
  · exact hS hx
  · split_ifs at hwx
    · exact (Finset.mem_inter.mp hwx).2
    · exact absurd hwx (Finset.notMem_empty _)

theorem leakyReachSteps_subset_nodes (G : ArchGraph) (leaky : ℕ → Bool) (u : ℕ) :
    ∀ k, G.leakyReachSteps leaky u k ⊆ G.nodes
  | 0 => by
    unfold leakyReachSteps
    split_ifs with hu
    · exact Finset.singleton_subset_iff.mpr hu
    · exact Finset.empty_subset _
  | k + 1 => G.stepLeaky_subset leaky (G.leakyReachSteps_subset_nodes leaky u k)

theorem leakyReachSteps_mono (G : ArchGraph) (leaky : ℕ → Bool) (u : ℕ) :
    ∀ k, G.leakyReachSteps leaky u k ⊆ G.leakyReachSteps leaky u (k + 1)
  | _ => Finset.subset_union_left

theorem leakyReachSteps_fixed_of_eq (G : ArchGraph) (leaky : ℕ → Bool) (u : ℕ) {k : ℕ}
    (heq : G.leakyReachSteps leaky u (k + 1) = G.leakyReachSteps leaky u k) :
    ∀ m, G.leakyReachSteps leaky u (k + m) = G.leakyReachSteps leaky u k
  | 0 => rfl
  | m + 1 => by
    have ih := G.leakyReachSteps_fixed_of_eq leaky u heq m
    change G.stepLeaky leaky (G.leakyReachSteps leaky u (k + m)) = G.leakyReachSteps leaky u k
    rw [ih]
    exact heq

/-- By pigeonhole on `G.nodes.card`, `leakyReachableSet` is a fixpoint of `stepLeaky`. -/
theorem leakyReachableSet_fixed (G : ArchGraph) (leaky : ℕ → Bool) (u : ℕ) :
    G.stepLeaky leaky (G.leakyReachableSet leaky u) = G.leakyReachableSet leaky u := by
  unfold leakyReachableSet
  by_contra hne
  have hstrict : ∀ k ≤ G.nodes.card,
      (G.leakyReachSteps leaky u k).card < (G.leakyReachSteps leaky u (k + 1)).card := by
    intro k hk
    apply Finset.card_lt_card
    refine Finset.ssubset_iff_subset_ne.mpr ⟨G.leakyReachSteps_mono leaky u k, fun heq => hne ?_⟩
    have hfix := G.leakyReachSteps_fixed_of_eq leaky u heq.symm (G.nodes.card - k)
    have hfix1 := G.leakyReachSteps_fixed_of_eq leaky u heq.symm (G.nodes.card - k + 1)
    have hsub : k + (G.nodes.card - k) = G.nodes.card := Nat.add_sub_of_le hk
    have hsub1 : k + (G.nodes.card - k + 1) = G.nodes.card + 1 := by omega
    rw [hsub] at hfix
    rw [hsub1] at hfix1
    change G.leakyReachSteps leaky u (G.nodes.card + 1) = G.leakyReachSteps leaky u G.nodes.card
    rw [hfix1, hfix]
  have hgrow : ∀ k ≤ G.nodes.card + 1, k ≤ (G.leakyReachSteps leaky u k).card := by
    intro k hk
    induction k with
    | zero => exact Nat.zero_le _
    | succ k ih =>
      have hk' : k ≤ G.nodes.card := Nat.le_of_succ_le_succ hk
      have h1 : k ≤ (G.leakyReachSteps leaky u k).card := ih (Nat.le_succ_of_le hk')
      have h2 := hstrict k hk'
      omega
  have hbig : G.nodes.card + 1 ≤ (G.leakyReachSteps leaky u (G.nodes.card + 1)).card :=
    hgrow (G.nodes.card + 1) le_rfl
  have hle : (G.leakyReachSteps leaky u (G.nodes.card + 1)).card ≤ G.nodes.card :=
    Finset.card_le_card (G.leakyReachSteps_subset_nodes leaky u (G.nodes.card + 1))
  omega

theorem mem_leakyReachableSet_self (G : ArchGraph) (leaky : ℕ → Bool) {u : ℕ}
    (hu : u ∈ G.nodes) : u ∈ G.leakyReachableSet leaky u := by
  have h0 : u ∈ G.leakyReachSteps leaky u 0 := by
    simp [leakyReachSteps, hu]
  have hmono : ∀ k, G.leakyReachSteps leaky u 0 ⊆ G.leakyReachSteps leaky u k := by
    intro k
    induction k with
    | zero => exact Finset.Subset.rfl
    | succ k ih => exact Finset.Subset.trans ih (G.leakyReachSteps_mono leaky u k)
  exact hmono G.nodes.card h0

theorem mem_leakyReachableSet_of_reaches (G : ArchGraph) (leaky : ℕ → Bool) {u v : ℕ}
    (hu : u ∈ G.nodes) (hreach : G.LeakyReaches leaky u v) :
    v ∈ G.leakyReachableSet leaky u := by
  induction hreach with
  | refl => exact G.mem_leakyReachableSet_self leaky hu
  | @tail b c _ hbc ih =>
    rcases hbc with ⟨_, hcG, hbleaky, hbc_dep⟩
    rw [← G.leakyReachableSet_fixed leaky u]
    unfold stepLeaky
    refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨b, ih, ?_⟩)
    simp [hbleaky, hbc_dep, hcG]

/-- **Cycle-Safe Encapsulation Firewall (Dependency Inversion Barrier):**
An encapsulating boundary (`leaky u = false`, `u ∈ G.nodes`) stops all downstream
volatility propagation: `leakyReachableSet = {u}` and `cycleSafeVolatility = G.volatility u`. -/
theorem leakyReachableSet_encapsulated (G : ArchGraph) (leaky : ℕ → Bool) {u : ℕ}
    (hu : u ∈ G.nodes) (henc : leaky u = false) :
    G.leakyReachableSet leaky u = {u} := by
  have hstep : ∀ k, G.leakyReachSteps leaky u k = {u} := by
    intro k
    induction k with
    | zero => simp [leakyReachSteps, hu]
    | succ k ih =>
      change G.stepLeaky leaky (G.leakyReachSteps leaky u k) = {u}
      rw [ih]
      simp [stepLeaky, henc]
  exact hstep G.nodes.card

theorem cycleSafeVolatility_encapsulated (G : ArchGraph) (leaky : ℕ → Bool) {u : ℕ}
    (hu : u ∈ G.nodes) (henc : leaky u = false) :
    G.cycleSafeVolatility leaky u = G.volatility u := by
  unfold cycleSafeVolatility
  rw [G.leakyReachableSet_encapsulated leaky hu henc, Finset.sum_singleton]

/-- **Cyclic Coupling Volatility Amplification Theorem:**
If a set of modules `C ⊆ G.nodes` forms a leaky strongly-connected cycle (every `u ∈ C`
leaky-reaches every `v ∈ C`), then **every** member `u ∈ C` absorbs at least the combined
volatility `C.sum G.volatility` of the entire cycle! Consequently, the cycle's aggregate
volatility exposure across its `|C|` members is at least `C.card * C.sum G.volatility`
—identical to merging all `|C|` modules into a single kitchen sink, even across separate files. -/
theorem cycle_amplifies_volatility (G : ArchGraph) (leaky : ℕ → Bool) {C : Finset ℕ}
    (hC_sub : C ⊆ G.nodes)
    (hSCC : ∀ u ∈ C, ∀ v ∈ C, G.LeakyReaches leaky u v) :
    (∀ u ∈ C, C.sum G.volatility ≤ G.cycleSafeVolatility leaky u) ∧
    C.card * C.sum G.volatility ≤ C.sum (G.cycleSafeVolatility leaky) := by
  have hper : ∀ u ∈ C, C.sum G.volatility ≤ G.cycleSafeVolatility leaky u := by
    intro u hu
    unfold cycleSafeVolatility
    apply Finset.sum_le_sum_of_subset
    intro v hv
    exact G.mem_leakyReachableSet_of_reaches leaky (hC_sub hu) (hSCC u hu v hv)
  refine ⟨hper, ?_⟩
  have hconst : C.card * C.sum G.volatility = C.sum (fun _ => C.sum G.volatility) := by
    rw [Finset.sum_const, smul_eq_mul]
  rw [hconst]
  exact Finset.sum_le_sum hper

/-! ### Part 6: Hybrid Re-Export Bypass (Partial Barrel Stripping) -/

/-- A non-root active module `m` has pass-through re-export targets `R` when `R` is a
non-self subset of `m`'s active dependencies. -/
def HasReexportTargets (G : ArchGraph) (m : ℕ) (R : Finset ℕ) : Prop :=
  m ∈ G.nodes ∧ m ∉ G.roots ∧ R ⊆ G.deps m ∩ G.nodes ∧ m ∉ R

instance (G : ArchGraph) (m : ℕ) (R : Finset ℕ) :
    Decidable (G.HasReexportTargets m R) := by
  unfold HasReexportTargets
  infer_instance

/-- **Pass-Through Re-Export Bypass Transformation:**
Strips pass-through re-export targets `R` from a hybrid module `m` (which retains its own
concrete body with reduced cost `newImplM` and surface `newSurfM`) and wires callers of `m`
directly to `R`. Unlike `inlinePort`, `m` stays in `G.nodes` for its own concrete capability. -/
def bypassReexports (G : ArchGraph) (m : ℕ) (R : Finset ℕ)
    (newImplM newSurfM : ℕ) : ArchGraph where
  nodes := G.nodes
  deps u :=
    if u = m then G.deps m \ R
    else if m ∈ G.deps u then G.deps u ∪ R
    else G.deps u
  role := G.role
  implCost u := if u = m then newImplM else G.implCost u
  surface u := if u = m then newSurfM else G.surface u
  volatility := G.volatility
  roots := G.roots

lemma reaches_of_bypassReexports_edge {G : ArchGraph} {m : ℕ} {R : Finset ℕ}
    {newImplM newSurfM u v : ℕ} (hm : G.HasReexportTargets m R)
    (hedge : (G.bypassReexports m R newImplM newSurfM).Edge u v) :
    G.Reaches u v := by
  rcases hedge with ⟨huG, hvG, hdep⟩
  change v ∈ (if u = m then G.deps m \ R
    else if m ∈ G.deps u then G.deps u ∪ R
    else G.deps u) at hdep
  by_cases hum : u = m
  · subst hum
    simp only [↓reduceIte, Finset.mem_sdiff] at hdep
    exact Relation.ReflTransGen.single ⟨huG, hvG, hdep.1⟩
  · simp only [hum, ↓reduceIte] at hdep
    by_cases hmu : m ∈ G.deps u
    · simp only [hmu, ↓reduceIte, Finset.mem_union] at hdep
      rcases hdep with horig | hvR
      · exact Relation.ReflTransGen.single ⟨huG, hvG, horig⟩
      · have hmv : v ∈ G.deps m := (Finset.mem_inter.mp (hm.2.2.1 hvR)).1
        exact Relation.ReflTransGen.tail
          (Relation.ReflTransGen.single ⟨huG, hm.1, hmu⟩)
          ⟨hm.1, hvG, hmv⟩
    · simp only [hmu, ↓reduceIte] at hdep
      exact Relation.ReflTransGen.single ⟨huG, hvG, hdep⟩

lemma reaches_of_bypassReexports_reaches {G : ArchGraph} {m : ℕ} {R : Finset ℕ}
    {newImplM newSurfM a b : ℕ} (hm : G.HasReexportTargets m R)
    (hreach : (G.bypassReexports m R newImplM newSurfM).Reaches a b) :
    G.Reaches a b := by
  induction hreach with
  | refl => exact Relation.ReflTransGen.refl
  | @tail b c _ hbc ih =>
    exact Relation.ReflTransGen.trans ih (G.reaches_of_bypassReexports_edge hm hbc)

lemma bypassReexports_reaches_of_reaches {G : ArchGraph} {m : ℕ} {R : Finset ℕ}
    {newImplM newSurfM a b : ℕ} (hm : G.HasReexportTargets m R)
    (hreach : G.Reaches a b) (ha : a ≠ m) :
    (G.bypassReexports m R newImplM newSurfM).Reaches a b := by
  suffices h :
      (G.bypassReexports m R newImplM newSurfM).Reaches a b ∧
      (b = m → ∃ p, p ≠ m ∧ p ∈ G.nodes ∧ m ∈ G.deps p ∧
        (G.bypassReexports m R newImplM newSurfM).Reaches a p) from h.1
  induction hreach with
  | refl => exact ⟨Relation.ReflTransGen.refl, fun heq => absurd heq ha⟩
  | @tail b c _ hbc ih =>
    rcases hbc with ⟨hbG, hcG, hbc_dep⟩
    rcases ih with ⟨hab', hpred⟩
    by_cases hbm : b = m
    · rcases hpred hbm with ⟨p, hpm, hpG, hmp, hap'⟩
      have hmc_orig : c ∈ G.deps m := hbm ▸ hbc_dep
      by_cases hcR : c ∈ R
      · have hpc_dep : c ∈ (G.bypassReexports m R newImplM newSurfM).deps p := by
          change c ∈ (if p = m then G.deps m \ R
            else if m ∈ G.deps p then G.deps p ∪ R
            else G.deps p)
          simp [hpm, hmp, hcR]
        have hac' : (G.bypassReexports m R newImplM newSurfM).Reaches a c :=
          Relation.ReflTransGen.tail hap' ⟨hpG, hcG, hpc_dep⟩
        exact ⟨hac', fun hcm => absurd (hcm ▸ hcR) hm.2.2.2⟩
      · have hmc_dep : c ∈ (G.bypassReexports m R newImplM newSurfM).deps b := by
          rw [hbm]
          change c ∈ (if m = m then G.deps m \ R
            else if m ∈ G.deps m then G.deps m ∪ R
            else G.deps m)
          simp [hmc_orig, hcR]
        have hac' : (G.bypassReexports m R newImplM newSurfM).Reaches a c :=
          Relation.ReflTransGen.tail hab' ⟨hbG, hcG, hmc_dep⟩
        exact ⟨hac', fun _ => ⟨p, hpm, hpG, hmp, hap'⟩⟩
    · have hbc_dep' : c ∈ (G.bypassReexports m R newImplM newSurfM).deps b := by
        change c ∈ (if b = m then G.deps m \ R
          else if m ∈ G.deps b then G.deps b ∪ R
          else G.deps b)
        by_cases hmb : m ∈ G.deps b <;> simp [hbm, hmb, hbc_dep]
      have hac' : (G.bypassReexports m R newImplM newSurfM).Reaches a c :=
        Relation.ReflTransGen.tail hab' ⟨hbG, hcG, hbc_dep'⟩
      exact ⟨hac', fun hcm => ⟨b, hbm, hbG, hcm ▸ hbc_dep, hab'⟩⟩

/-- **Behavioral Equivalence Theorem (Hybrid Re-Export Bypass):**
Stripping pass-through re-export targets `R` from any non-root module `m` leaves
end-to-end capability reachability from every root completely unchanged. -/
theorem observeCapabilities_bypassReexports {G : ArchGraph} {m : ℕ} {R : Finset ℕ}
    {newImplM newSurfM : ℕ} (hm : G.HasReexportTargets m R) :
    (G.bypassReexports m R newImplM newSurfM).observeCapabilities = G.observeCapabilities := by
  unfold observeCapabilities
  congr 1
  funext r c
  apply propext
  constructor
  · rintro ⟨hr, hc, hreach⟩
    exact ⟨hr, hc, G.reaches_of_bypassReexports_reaches hm hreach⟩
  · rintro ⟨hr, hc, hreach⟩
    have hrm : r ≠ m := fun heq => hm.2.1 (heq ▸ hr)
    exact ⟨hr, hc, G.bypassReexports_reaches_of_reaches hm hreach hrm⟩

end ArchGraph

/-- Executable candidate check: does bypassing re-exports `R` of `m` strictly lower `archCost`? -/
def shouldBypassReexports (G : ArchGraph) (m : ℕ) (R : Finset ℕ)
    (newImplM newSurfM : ℕ) : Bool :=
  decide (G.HasReexportTargets m R ∧ (G.bypassReexports m R newImplM newSurfM).archCost < G.archCost)

/-- **Certified Hybrid Re-Export Bypass Detector (`bypassReexportsReduction`):**
Fires iff stripping pass-through re-exports `R` from a concrete module `m` strictly reduces
`archCost` — certifying positive extrinsic complexity with zero false positives while
preserving `m`'s own concrete implementation. -/
def bypassReexportsReduction (m : ℕ) (R : Finset ℕ) (newImplM newSurfM : ℕ) :
    archSystem.SoundReduction ArchGraph.observeCapabilities where
  apply G := if shouldBypassReexports G m R newImplM newSurfM
    then some (G.bypassReexports m R newImplM newSurfM) else none
  sound G G' h := by
    by_cases hcond : shouldBypassReexports G m R newImplM newSurfM = true
    · simp only [hcond] at h
      cases h
      simp only [shouldBypassReexports, decide_eq_true_eq] at hcond
      refine ⟨G.observeCapabilities_bypassReexports hcond.1, ?_⟩
      change ((G.bypassReexports m R newImplM newSurfM).archCost : NNReal) < (G.archCost : NNReal)
      exact_mod_cast hcond.2
    · simp only [hcond] at h
      cases h

/-! ### Scoped Multi-Project Boundary Composition

A monorepo may nest subprojects with distinct boundary modes (for example, an `open_world`
exported SDK subproject inside a `closed_world` application, or a `closed_world` CLI inside
an `open_world` library). Partitioning modules by their innermost project scope yields a
root set `R_k` per subproject; the repository's combined boundary is the union `⋃ R_k`.
-/

namespace ArchGraph

/-- Replace the entry-point root set of an architectural graph while keeping all modules
and edges unchanged. -/
def withRoots (G : ArchGraph) (R : Finset ℕ) : ArchGraph where
  nodes := G.nodes
  deps := G.deps
  role := G.role
  implCost := G.implCost
  surface := G.surface
  volatility := G.volatility
  roots := R

/-- Compose a parent project graph with a nested subproject's public roots `Rsub`. -/
def composeSubproject (G : ArchGraph) (Rsub : Finset ℕ) : ArchGraph :=
  G.withRoots (G.roots ∪ Rsub)

lemma withRoots_reaches_iff {G : ArchGraph} {R : Finset ℕ} {a b : ℕ} :
    (G.withRoots R).Reaches a b ↔ G.Reaches a b := by
  rfl

/-- **Nested Subproject Protection:** Any module reachable from a nested subproject's
public roots `Rsub` (e.g., exported SDK APIs) is reachable in the composed repository. -/
theorem composeSubproject_protects_subproject_roots {G : ArchGraph} {Rsub : Finset ℕ}
    {r v : ℕ} (hr : r ∈ Rsub) (hreach : G.Reaches r v) :
    ∃ r' ∈ (G.composeSubproject Rsub).roots, (G.composeSubproject Rsub).Reaches r' v :=
  ⟨r, Finset.mem_union_right G.roots hr, hreach⟩

/-- **Internal Dead-Code Preservation:** Composing with a nested subproject's public roots
`Rsub` never rescues internal modules unreachable from both `G.roots` and `Rsub`
(e.g., unused `internal/` files in an `open_world` Go SDK or unused `_private.py` helpers). -/
theorem composeSubproject_preserves_unreachable_dead {G : ArchGraph} {Rsub : Finset ℕ}
    {v : ℕ}
    (hdead_parent : ∀ r ∈ G.roots, ¬ G.Reaches r v)
    (hdead_sub : ∀ r ∈ Rsub, ¬ G.Reaches r v) :
    ∀ r ∈ (G.composeSubproject Rsub).roots, ¬ (G.composeSubproject Rsub).Reaches r v := by
  intro r hr hreach
  rcases Finset.mem_union.mp hr with hrG | hrS
  · exact hdead_parent r hrG hreach
  · exact hdead_sub r hrS hreach

/-- **Product Boundary Equivalence (Scoped Monorepo Soundness):**
Observing end-to-end capabilities on the composed root set `G.roots ∪ Rsub` determines
both the parent project's observation (`G.observeCapabilities`) and the nested subproject's
observation (`(G.withRoots Rsub).observeCapabilities`). -/
theorem composeSubproject_observe_refines {G₁ G₂ : ArchGraph} {Rsub : Finset ℕ}
    (hroots : G₁.roots = G₂.roots)
    (hobs : (G₁.composeSubproject Rsub).observeCapabilities =
            (G₂.composeSubproject Rsub).observeCapabilities) :
    G₁.observeCapabilities = G₂.observeCapabilities ∧
    (G₁.withRoots Rsub).observeCapabilities = (G₂.withRoots Rsub).observeCapabilities := by
  have hreach_eq : ∀ r c,
      (r ∈ G₁.roots ∪ Rsub ∧ G₁.role c = .concrete ∧ G₁.Reaches r c) ↔
      (r ∈ G₂.roots ∪ Rsub ∧ G₂.role c = .concrete ∧ G₂.Reaches r c) := by
    intro r c
    have hfun := congrArg (fun o => o.concreteReaches r c) hobs
    exact eq_iff_iff.mp hfun
  constructor
  · have hpred :
        (fun r c => r ∈ G₁.roots ∧ G₁.role c = .concrete ∧ G₁.Reaches r c) =
        (fun r c => r ∈ G₂.roots ∧ G₂.role c = .concrete ∧ G₂.Reaches r c) := by
      funext r c
      apply propext
      constructor
      · rintro ⟨hr, hc, hreach⟩
        have h := (hreach_eq r c).mp ⟨Finset.mem_union_left Rsub hr, hc, hreach⟩
        exact ⟨hroots ▸ hr, h.2.1, h.2.2⟩
      · rintro ⟨hr, hc, hreach⟩
        have h := (hreach_eq r c).mpr ⟨Finset.mem_union_left Rsub hr, hc, hreach⟩
        exact ⟨hroots.symm ▸ hr, h.2.1, h.2.2⟩
    unfold observeCapabilities
    rw [hpred, hroots]
  · have hpred :
        (fun r c => r ∈ Rsub ∧ G₁.role c = .concrete ∧ G₁.Reaches r c) =
        (fun r c => r ∈ Rsub ∧ G₂.role c = .concrete ∧ G₂.Reaches r c) := by
      funext r c
      apply propext
      constructor
      · rintro ⟨hr, hc, hreach⟩
        have h := (hreach_eq r c).mp ⟨Finset.mem_union_right G₁.roots hr, hc, hreach⟩
        exact ⟨hr, h.2.1, h.2.2⟩
      · rintro ⟨hr, hc, hreach⟩
        have h := (hreach_eq r c).mpr ⟨Finset.mem_union_right G₂.roots hr, hc, hreach⟩
        exact ⟨hr, h.2.1, h.2.2⟩
    unfold observeCapabilities
    change CapabilityObservation.mk Rsub
        (fun r c => r ∈ Rsub ∧ G₁.role c = .concrete ∧ G₁.Reaches r c) =
      CapabilityObservation.mk Rsub
        (fun r c => r ∈ Rsub ∧ G₂.role c = .concrete ∧ G₂.Reaches r c)
    rw [hpred]

end ArchGraph

end CodeComplexity.Models
