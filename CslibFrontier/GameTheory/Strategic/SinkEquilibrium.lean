/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.LinearAlgebra.Matrix.Stochastic
public import CslibFrontier.GameTheory.MixedStrategy
public import CslibFrontier.GameTheory.Strategic.Potential
public import CslibFrontier.GameTheory.Strategic.Smooth
public import Mathlib.Logic.Relation
import CslibFrontier.Tactic.SumRing
import Mathlib.Tactic.Positivity

/-!
# Sink equilibria and smoothness bounds for best-response dynamics

When a finite strategic game lacks pure Nash equilibria (such as weighted nonlinear atomic
congestion games, [Roughgarden2007Routing], Example 18.7, p. 467), Goemans, Mirrokni, and Vetta
[GoemansMirrokniVetta2005] (surveyed in [Roughgarden2007Routing], §18.4.2 Remark 18.26, p. 477, and
§18.6.2, p. 482) introduced **sink equilibria**: terminal strongly connected components (sink SCCs)
of the unilateral best-response dynamics graph.

Unlike pure Nash equilibria, sink equilibria exist in every finite nonempty game and are reachable
from every starting strategy profile. Under any lazy random-player best-response Markov chain
(picking a player uniformly at random when `ι` is nonempty and drawing a best response from a
kernel `K s i`, staying put when `s i` is already a best response; and transitioning via the
identity matrix `1` on the unique empty profile when `ι` is empty), every sink equilibrium `Q` is
closed under positive-probability transitions and therefore supports a stationary distribution `π`
(via `Matrix.exists_vecMul_eq_self_of_mem_rowStochastic`). In particular, the canonical
`lazyUniformBestResponseKernel` breaks ties uniformly over all best responses, whereas
deterministic selectors `BestResponsePolicy` recover Dirac kernels `diracBestResponseKernel`. When
the game combines `(λ, μ)`-smoothness with a bounded unilateral externality constant `α`
(`socialCost (update s i a) - socialCost s ≤ α * cost i (update s i a) - cost i s`) satisfying
`α * μ < 1`, every stationary distribution `π` of any best-response kernel `K` has expected social
cost at most `(α * λ) / (1 - α * μ)` times the social cost of every benchmark profile `s'`.

## Main definitions

* `Cslib.GameTheory.IsSinkComponent`: a nonempty, closed, strongly connected subset (terminal SCC)
  of a directed relation `R`.
* `Cslib.GameTheory.CostGame.IsBestResponse`, `Cslib.GameTheory.CostGame.BestResponseStep`,
  `Cslib.GameTheory.CostGame.IsSinkEquilibrium`: player best responses, strict best-response
  transitions, and sink equilibria on a `CostGame`.
* `Cslib.GameTheory.CostGame.BestResponsePolicy`: a deterministic lazy best-response selection rule.
* `Cslib.GameTheory.CostGame.IsBestResponseKernel`,
  `Cslib.GameTheory.CostGame.IsLazyBestResponseKernel`: randomized best-response kernels (using
  `IsMixedStrategy`) supported on `IsBestResponse`, and their lazy refinement.
* `Cslib.GameTheory.CostGame.diracBestResponseKernel`,
  `Cslib.GameTheory.CostGame.lazyUniformBestResponseKernel`: deterministic Dirac kernels and the
  canonical lazy uniform-over-best-responses kernel.
* `Cslib.GameTheory.CostGame.bestResponseKernelMatrix`,
  `Cslib.GameTheory.CostGame.IsBestResponseKernelStationary`: the random-player best-response
  kernel transition matrix (identity on empty-player games) and its stationary `IsMixedStrategy`
  profile distributions.
* `Cslib.GameTheory.CostGame.bestResponseMatrix`,
  `Cslib.GameTheory.CostGame.IsBestResponseStationary`: deterministic Dirac specializations of
  `bestResponseKernelMatrix` and `IsBestResponseKernelStationary`.
* `Cslib.GameTheory.CostGame.HasBoundedUnilateralExternality`: unilateral social-cost externality
  bound `socialCost (update s i a) - socialCost s ≤ α * cost i (update s i a) - cost i s`.

## Main results

* `Cslib.GameTheory.exists_isSinkComponent_reachable`: every finite directed graph has a terminal
  SCC reachable from any starting vertex.
* `Cslib.GameTheory.CostGame.exists_isSinkEquilibrium_reachable`,
  `Cslib.GameTheory.CostGame.exists_isSinkEquilibrium`: every finite nonempty `CostGame` has a
  sink equilibrium reachable from every profile.
* `Cslib.GameTheory.CostGame.isPureNash_iff_isSinkEquilibrium_singleton`,
  `Cslib.GameTheory.CostGame.isSinkEquilibrium_singleton_of_hasFIP`: singleton sink equilibria
  coincide with pure Nash equilibria, and under the FIP every sink equilibrium is a pure Nash
  singleton.
* `Cslib.GameTheory.CostGame.isLazyBestResponseKernel_lazyUniform`: the canonical lazy uniform
  kernel is a lazy best-response kernel.
* `Cslib.GameTheory.CostGame.bestResponseKernelMatrix_of_isEmpty`,
  `Cslib.GameTheory.CostGame.bestResponseKernelMatrix_mem_rowStochastic`: identity transition in
  zero-player games and row-stochasticity of `bestResponseKernelMatrix`.
* `Cslib.GameTheory.CostGame.exists_isBestResponseKernelStationary_supported`,
  `Cslib.GameTheory.CostGame.exists_isBestResponseStationary_supported`: every sink equilibrium of
  a finite `CostGame` supports a stationary distribution of any lazy best-response kernel (and,
  via Dirac kernels, any deterministic lazy policy).
* `Cslib.GameTheory.CostGame.IsSmooth.expected_socialCost_le_of_isBestResponseKernelStationary`,
  `Cslib.GameTheory.CostGame.IsSmooth.expected_socialCost_le_of_isBestResponseStationary`:
  `(α * λ) / (1 - α * μ)` expected social-cost bound for any stationary distribution of a
  best-response kernel (and its deterministic Dirac specialization) in a `(λ, μ)`-smooth game with
  bounded unilateral externality `α`.

## References

* [M. X. Goemans, V. S. Mirrokni, and A. Vetta, *Sink Equilibria and
  Convergence*][GoemansMirrokniVetta2005]
* [T. Roughgarden, *Routing Games*][Roughgarden2007Routing], Remark 18.26, p. 477, and §18.6.2,
  p. 482
* [T. Roughgarden, *Intrinsic Robustness of the Price of Anarchy*][Roughgarden2015]
-/

public noncomputable section

open Finset Function
open scoped Matrix

namespace Cslib.GameTheory

/-! ### Terminal strongly connected components of finite directed graphs -/

/-- A subset `Q` of vertices is a **terminal strongly connected component** (sink SCC) of a
directed relation `R` if it is nonempty, closed under outgoing `R`-edges, and every pair of
vertices in `Q` is mutually reachable via `Relation.ReflTransGen R`. -/
structure IsSinkComponent {α : Type*} (R : α → α → Prop) (Q : Set α) : Prop where
  /-- A sink component contains at least one vertex. -/
  nonempty : Q.Nonempty
  /-- No outgoing `R`-edge leaves `Q`. -/
  closed : ∀ ⦃u v⦄, u ∈ Q → R u v → v ∈ Q
  /-- Every two vertices in `Q` are mutually reachable via `R`-paths. -/
  stronglyConnected : ∀ ⦃u v⦄, u ∈ Q → v ∈ Q → Relation.ReflTransGen R u v

/-- **Existence of a reachable terminal SCC in every finite directed graph**: starting from any
vertex `x₀` in a finite type `α`, there is a sink component `Q` containing a vertex reachable from
`x₀`. -/
theorem exists_isSinkComponent_reachable {α : Type*} [Finite α] (R : α → α → Prop) (x₀ : α) :
    ∃ Q : Set α, IsSinkComponent R Q ∧ ∃ s ∈ Q, Relation.ReflTransGen R x₀ s := by
  classical
  let := Fintype.ofFinite α
  let reach (x : α) : Finset α := univ.filter fun y => Relation.ReflTransGen R x y
  obtain ⟨u, hu_mem, hu_min⟩ := (reach x₀).exists_min_image (fun x => (reach x).card)
    ⟨x₀, mem_filter.2 ⟨mem_univ _, .refl⟩⟩
  refine ⟨{y | Relation.ReflTransGen R u y}, ⟨⟨u, .refl⟩, fun _ _ hux hxy => hux.tail hxy,
    fun x y hux huy => ?_⟩, u, .refl, (mem_filter.1 hu_mem).2⟩
  have heq : reach x = reach u := eq_of_subset_of_card_le
    (fun z hz => mem_filter.2 ⟨mem_univ _, hux.trans (mem_filter.1 hz).2⟩)
    (hu_min x (mem_filter.2 ⟨mem_univ _, (mem_filter.1 hu_mem).2.trans hux⟩))
  have hu_in : u ∈ reach x := heq ▸ mem_filter.2 ⟨mem_univ u, .refl⟩
  exact (mem_filter.1 hu_in).2.trans huy

namespace CostGame

variable {ι : Type*} {S : ι → Type*} [DecidableEq ι] (G : CostGame ι S)

/-! ### Best-response transitions and sink equilibria -/

/-- Strategy `a : S i` is a **best response** for player `i` at profile `s` if it minimizes `i`'s
cost among all unilateral deviations from `s`. -/
@[expose] def IsBestResponse (i : ι) (s : ∀ j, S j) (a : S i) : Prop :=
  ∀ b : S i, G.cost i (update s i a) ≤ G.cost i (update s i b)

/-- A **strict best-response transition** `s → t`: some player `i` switches to a best response
`a : S i` that strictly lowers `i`'s cost (`G.cost i t < G.cost i s`). -/
@[expose] def BestResponseStep (s t : ∀ i, S i) : Prop :=
  ∃ i, ∃ a : S i, t = update s i a ∧ G.IsBestResponse i s a ∧ G.cost i t < G.cost i s

/-- A **sink equilibrium** of `G` ([GoemansMirrokniVetta2005]; [Roughgarden2007Routing], Remark
18.26, p. 477): a terminal strongly connected component of the best-response graph
`G.BestResponseStep`. -/
@[expose] def IsSinkEquilibrium (Q : Set (∀ i, S i)) : Prop :=
  IsSinkComponent G.BestResponseStep Q

variable {G}

/-- Every strict best-response transition is a unilateral improvement step (`G.Improves t s`). -/
theorem BestResponseStep.improves {s t : ∀ i, S i} (h : G.BestResponseStep s t) :
    G.Improves t s := by
  obtain ⟨i, a, rfl, _, hlt⟩ := h
  exact ⟨i, a, rfl, hlt⟩

/-- **Existence of a reachable sink equilibrium**: from every starting profile `s₀` of a finite
`CostGame`, there exists a sink equilibrium reachable by best-response steps. -/
theorem exists_isSinkEquilibrium_reachable [Finite (∀ i, S i)] (G : CostGame ι S)
    (s₀ : ∀ i, S i) :
    ∃ Q : Set (∀ i, S i), G.IsSinkEquilibrium Q ∧
      ∃ s ∈ Q, Relation.ReflTransGen G.BestResponseStep s₀ s :=
  exists_isSinkComponent_reachable G.BestResponseStep s₀

/-- **Unconditional existence of sink equilibria** ([GoemansMirrokniVetta2005];
[Roughgarden2007Routing], Remark 18.26, p. 477): every finite nonempty `CostGame` admits at least
one sink equilibrium. -/
theorem exists_isSinkEquilibrium [Finite (∀ i, S i)] [Nonempty (∀ i, S i)] (G : CostGame ι S) :
    ∃ Q : Set (∀ i, S i), G.IsSinkEquilibrium Q :=
  let ⟨s₀⟩ := ‹Nonempty (∀ i, S i)›
  let ⟨Q, hQ, _⟩ := G.exists_isSinkEquilibrium_reachable s₀
  ⟨Q, hQ⟩

/-- **Singleton sink equilibria coincide with pure Nash equilibria**: on a game with finite nonempty
strategy sets, `s` is a pure Nash equilibrium if and only if `{s}` is a sink equilibrium. -/
theorem isPureNash_iff_isSinkEquilibrium_singleton [∀ i, Finite (S i)] [∀ i, Nonempty (S i)]
    (G : CostGame ι S) (s : ∀ i, S i) :
    G.IsPureNash s ↔ G.IsSinkEquilibrium {s} := by
  refine ⟨fun hs => ⟨⟨s, rfl⟩, fun _ _ hu ⟨i, a, h, _, hlt⟩ =>
      ((hs i a).not_gt (Set.mem_singleton_iff.1 hu ▸ h ▸ hlt)).elim,
    fun _ _ hu hv => (Set.mem_singleton_iff.1 hu).trans (Set.mem_singleton_iff.1 hv).symm ▸ .refl⟩,
    fun hQ i b => by_contra fun hlt => ?_⟩
  let := Fintype.ofFinite (S i)
  obtain ⟨a, -, ha_min⟩ := univ.exists_min_image (fun c : S i => G.cost i (update s i c))
    univ_nonempty
  have hstrict : G.cost i (update s i a) < G.cost i s :=
    (ha_min b (mem_univ b)).trans_lt (not_le.1 hlt)
  have hmem : update s i a = s :=
    hQ.closed rfl ⟨i, a, rfl, fun c => ha_min c (mem_univ c), hstrict⟩
  exact lt_irrefl _ (hmem ▸ hstrict)

/-- **Under the finite improvement property, every sink equilibrium is a pure Nash singleton**:
a non-singleton sink equilibrium would contain a nontrivial best-response cycle, contradicting
`HasFIP`. -/
theorem isSinkEquilibrium_singleton_of_hasFIP [∀ i, Finite (S i)] [∀ i, Nonempty (S i)]
    {G : CostGame ι S} (hFIP : G.HasFIP) {Q : Set (∀ i, S i)} (hQ : G.IsSinkEquilibrium Q) :
    ∃ s, Q = {s} ∧ G.IsPureNash s := by
  obtain ⟨s, hs⟩ := hQ.nonempty
  have hsingle : Q = {s} := Set.ext fun t => ⟨fun ht => by_contra fun hne => by
    have hne' : t ≠ s := Set.mem_singleton_iff.not.1 hne
    have hlift : ∀ {u v}, Relation.ReflTransGen G.BestResponseStep u v →
        Relation.ReflTransGen (flip G.Improves) u v :=
      fun h => Relation.ReflTransGen.mono (fun _ _ hstep => hstep.improves) _ _ h
    have hst : Relation.TransGen (flip G.Improves) s t :=
      (Relation.reflTransGen_iff_eq_or_transGen.1 (hlift (hQ.stronglyConnected hs ht))).resolve_left
        hne'
    have hts : Relation.TransGen (flip G.Improves) t s :=
      (Relation.reflTransGen_iff_eq_or_transGen.1 (hlift (hQ.stronglyConnected ht hs))).resolve_left
        hne'.symm
    have hcycle : Relation.TransGen G.Improves s s :=
      Relation.transGen_swap.1 (hst.trans hts)
    exact @WellFounded.asymmetric _ _ (hasFIP_iff_wellFounded.1 hFIP).transGen _ _ hcycle hcycle,
    fun ht => ht ▸ hs⟩
  exact ⟨s, hsingle, (G.isPureNash_iff_isSinkEquilibrium_singleton s).2 (hsingle ▸ hQ)⟩

/-! ### Lazy best-response Markov chain and stationary distributions -/

/-- A **lazy best-response policy** selects, for each profile `s` and player `i`, a best response
`choose s i : S i`, staying at `s i` whenever `s i` is already a best response. -/
structure BestResponsePolicy (G : CostGame ι S) where
  /-- Best-response choice for player `i` at profile `s`. -/
  choose : (∀ j, S j) → ∀ i, S i
  /-- `choose s i` minimizes player `i`'s cost against `s`. -/
  isBestResponse : ∀ s i, G.IsBestResponse i s (choose s i)
  /-- If `s i` is already a best response, player `i` does not switch. -/
  lazy : ∀ s i, G.IsBestResponse i s (s i) → choose s i = s i

/-- Every game with finite nonempty strategy sets admits a lazy best-response policy. -/
theorem exists_bestResponsePolicy [∀ i, Finite (S i)] [∀ i, Nonempty (S i)] (G : CostGame ι S) :
    Nonempty G.BestResponsePolicy := by
  classical
  have hchoice (s : ∀ j, S j) (i : ι) :
      ∃ a : S i, G.IsBestResponse i s a ∧ (G.IsBestResponse i s (s i) → a = s i) := by
    by_cases hbr : G.IsBestResponse i s (s i)
    · exact ⟨s i, hbr, fun _ => rfl⟩
    · let := Fintype.ofFinite (S i)
      obtain ⟨a, -, ha⟩ := univ.exists_min_image (fun c : S i => G.cost i (update s i c))
        univ_nonempty
      exact ⟨a, fun c => ha c (mem_univ c), fun h => (hbr h).elim⟩
  exact ⟨⟨fun s i => (hchoice s i).choose, fun s i => (hchoice s i).choose_spec.1,
    fun s i => (hchoice s i).choose_spec.2⟩⟩

/-- Any lazy best-response policy preserves membership in every sink equilibrium `Q`. -/
theorem BestResponsePolicy.update_mem_of_isSinkEquilibrium {G : CostGame ι S}
    (pol : G.BestResponsePolicy) {Q : Set (∀ i, S i)} (hQ : G.IsSinkEquilibrium Q)
    {s : ∀ i, S i} (hs : s ∈ Q) (i : ι) :
    update s i (pol.choose s i) ∈ Q := by
  by_cases hbr : G.IsBestResponse i s (s i)
  · rwa [pol.lazy s i hbr, update_eq_self]
  · obtain ⟨b, hb⟩ : ∃ b, G.cost i (update s i b) < G.cost i s := by
      simpa only [IsBestResponse, not_forall, not_le, update_eq_self] using hbr
    exact hQ.closed hs
      ⟨i, pol.choose s i, rfl, pol.isBestResponse s i, (pol.isBestResponse s i b).trans_lt hb⟩

/-! ### Randomized best-response kernels, Markov chains, and stationary distributions -/

/-- A **best-response kernel** `K` assigns, for each profile `s` and player `i`, a finite
probability distribution `K s i : S i → ℝ` (`IsMixedStrategy (K s i)`) supported entirely on
player `i`'s best responses `G.IsBestResponse i s`. -/
structure IsBestResponseKernel [∀ i, Fintype (S i)] (G : CostGame ι S)
    (K : (∀ j, S j) → ∀ i, S i → ℝ) : Prop where
  /-- At every profile `s`, `K s i` is a mixed strategy (probability distribution) on `S i`. -/
  isMixedStrategy : ∀ s i, IsMixedStrategy (K s i)
  /-- Every strategy assigned positive probability by `K s i` is a best response for player `i`. -/
  supported_on_bestResponse : ∀ s i a, 0 < K s i a → G.IsBestResponse i s a

/-- A **lazy best-response kernel** is a best-response kernel `K` that keeps player `i` at `s i`
with probability `1` (assigning `0` to every `a ≠ s i`) whenever `s i` is already a best response,
ensuring every sink equilibrium is closed under positive-probability transitions. -/
structure IsLazyBestResponseKernel [∀ i, Fintype (S i)] (G : CostGame ι S)
    (K : (∀ j, S j) → ∀ i, S i → ℝ) : Prop extends G.IsBestResponseKernel K where
  /-- When `s i` is already a best response, no strictly different strategy receives mass. -/
  lazy : ∀ s i, G.IsBestResponse i s (s i) → ∀ a, a ≠ s i → K s i a = 0

open Classical in
/-- The **Dirac best-response kernel** associated to a deterministic selector
`br : (∀ j, S j) → ∀ i, S i`: at profile `s`, player `i` places probability `1` on `br s i`. -/
@[expose] def diracBestResponseKernel (br : (∀ j, S j) → ∀ i, S i) :
    (∀ j, S j) → ∀ i, S i → ℝ :=
  fun s i => Pi.single (br s i) 1

open Classical in
private theorem isBestResponseKernel_dirac [∀ i, Fintype (S i)] {G : CostGame ι S}
    {br : (∀ j, S j) → ∀ i, S i} (hbr : ∀ s i, G.IsBestResponse i s (br s i)) :
    G.IsBestResponseKernel (diracBestResponseKernel br) where
  isMixedStrategy s i := isMixedStrategy_single (br s i)
  supported_on_bestResponse s i a ha := by
    have heq : a = br s i := by
      by_contra hne
      rw [diracBestResponseKernel, Pi.single_eq_of_ne hne] at ha
      exact lt_irrefl 0 ha
    exact heq ▸ hbr s i

open Classical in
private theorem BestResponsePolicy.isLazyBestResponseKernel [∀ i, Fintype (S i)]
    {G : CostGame ι S} (pol : G.BestResponsePolicy) :
    G.IsLazyBestResponseKernel (diracBestResponseKernel pol.choose) where
  toIsBestResponseKernel := isBestResponseKernel_dirac pol.isBestResponse
  lazy s i hbr a hne := by
    rw [diracBestResponseKernel, pol.lazy s i hbr]
    exact Pi.single_eq_of_ne hne 1

open Classical in
/-- The **canonical lazy uniform best-response kernel** of `G`: at profile `s`, if `s i` is
already a best response for player `i`, it stays at `s i` with probability `1`; otherwise it
distributes probability uniformly (`1 / |BR_i(s)|`) over all best responses `G.IsBestResponse i s`.
-/
@[expose] def lazyUniformBestResponseKernel [∀ i, Fintype (S i)] (G : CostGame ι S)
    (s : ∀ j, S j) (i : ι) (a : S i) : ℝ :=
  if G.IsBestResponse i s (s i) then
    if a = s i then 1 else 0
  else if G.IsBestResponse i s a then
    1 / ((univ.filter fun b : S i => G.IsBestResponse i s b).card : ℝ)
  else 0

/-- The canonical `lazyUniformBestResponseKernel` is a lazy best-response kernel on any game with
finite strategy sets. -/
theorem isLazyBestResponseKernel_lazyUniform [∀ i, Fintype (S i)] (G : CostGame ι S) :
    G.IsLazyBestResponseKernel (lazyUniformBestResponseKernel G) := by
  classical
  refine ⟨⟨fun s i => ?_, fun s i a ha => ?_⟩, fun s i hbr a hne => ?_⟩
  · by_cases hbr : G.IsBestResponse i s (s i)
    · have hsingle : lazyUniformBestResponseKernel G s i = Pi.single (s i) 1 := by
        funext a
        simp only [lazyUniformBestResponseKernel, hbr, ↓reduceIte, Pi.single_apply]
      rw [hsingle]
      exact isMixedStrategy_single (s i)
    · set B : Finset (S i) := univ.filter fun b : S i => G.IsBestResponse i s b
      obtain ⟨a₀, -, ha₀⟩ := univ.exists_min_image (fun c : S i => G.cost i (update s i c))
        ⟨s i, mem_univ _⟩
      have hB_pos : (0 : ℝ) < (B.card : ℝ) :=
        Nat.cast_pos.2 (Finset.card_pos.2
          ⟨a₀, mem_filter.2 ⟨mem_univ _, fun c => ha₀ c (mem_univ c)⟩⟩)
      refine isMixedStrategy_iff.2 ⟨fun a => ?_, ?_⟩
      · simp only [lazyUniformBestResponseKernel, hbr, ↓reduceIte]
        split_ifs
        · positivity
        · exact le_rfl
      · simp only [lazyUniformBestResponseKernel, hbr, ↓reduceIte, sum_ite, sum_const_zero,
          add_zero, sum_const, nsmul_eq_mul]
        exact mul_one_div_cancel hB_pos.ne'
  · simp only [lazyUniformBestResponseKernel] at ha
    split_ifs at ha with hbr heq habr
    · exact heq ▸ hbr
    · exact (lt_irrefl 0 ha).elim
    · exact habr
    · exact (lt_irrefl 0 ha).elim
  · simp only [lazyUniformBestResponseKernel, hbr, ↓reduceIte, hne]

private theorem IsLazyBestResponseKernel.update_mem_of_isSinkEquilibrium [∀ i, Fintype (S i)]
    {G : CostGame ι S} {K : (∀ j, S j) → ∀ i, S i → ℝ} (hK : G.IsLazyBestResponseKernel K)
    {Q : Set (∀ i, S i)} (hQ : G.IsSinkEquilibrium Q) {s : ∀ i, S i} (hs : s ∈ Q)
    {i : ι} {a : S i} (ha : 0 < K s i a) :
    update s i a ∈ Q := by
  by_cases hbr : G.IsBestResponse i s (s i)
  · have heq : a = s i := by_contra fun hne => ha.ne' (hK.lazy s i hbr a hne)
    rwa [heq, update_eq_self]
  · obtain ⟨b, hb⟩ : ∃ b, G.cost i (update s i b) < G.cost i s := by
      simpa only [IsBestResponse, not_forall, not_le, update_eq_self] using hbr
    have habr := hK.supported_on_bestResponse s i a ha
    exact hQ.closed hs ⟨i, a, rfl, habr, (habr b).trans_lt hb⟩

section MarkovChain

variable [Fintype ι] [∀ i, Fintype (S i)]

open Classical in
/-- **Random-player best-response transition matrix** for a kernel `K`: when `ι` is nonempty, from
profile `s` a player `i : ι` is drawn uniformly at random (`1 / |ι|`) and updates its coordinate
to `a : S i` with probability `K s i a`; in a zero-player game (`Fintype.card ι = 0`), the unique
empty profile transitions to itself with probability `1` (the identity matrix `1`, see
`bestResponseKernelMatrix_of_isEmpty`). -/
@[expose] def bestResponseKernelMatrix (K : (∀ j, S j) → ∀ i, S i → ℝ) :
    Matrix (∀ i, S i) (∀ i, S i) ℝ :=
  fun s t =>
    if Fintype.card ι = 0 then 1
    else (∑ i : ι, ∑ a : S i with update s i a = t, K s i a) / (Fintype.card ι : ℝ)

/-- In a zero-player game (`IsEmpty ι`), `bestResponseKernelMatrix K` is the identity transition
matrix `1`. -/
theorem bestResponseKernelMatrix_of_isEmpty [IsEmpty ι] [DecidableEq (∀ i, S i)]
    (K : (∀ j, S j) → ∀ i, S i → ℝ) :
    bestResponseKernelMatrix K = 1 := by
  ext s t
  have hst : s = t := Subsingleton.elim s t
  simp only [bestResponseKernelMatrix, Fintype.card_eq_zero, ↓reduceIte, Matrix.one_apply, hst]

open Classical in
/-- Entry formula for `bestResponseKernelMatrix K` when the player set `ι` is nonempty. -/
theorem bestResponseKernelMatrix_apply [Nonempty ι] (K : (∀ j, S j) → ∀ i, S i → ℝ)
    (s t : ∀ i, S i) :
    bestResponseKernelMatrix K s t =
      (∑ i : ι, ∑ a : S i with update s i a = t, K s i a) / (Fintype.card ι : ℝ) := by
  simp only [bestResponseKernelMatrix, Fintype.card_ne_zero, ↓reduceIte]

/-- Every row of `bestResponseKernelMatrix K` is a probability distribution whenever each `K s i`
is a mixed strategy (`IsMixedStrategy`), including the zero-player identity transition. -/
theorem bestResponseKernelMatrix_mem_rowStochastic [DecidableEq (∀ i, S i)]
    {K : (∀ j, S j) → ∀ i, S i → ℝ} (hK : ∀ s i, IsMixedStrategy (K s i)) :
    bestResponseKernelMatrix K ∈ Matrix.rowStochastic ℝ (∀ i, S i) := by
  classical
  by_cases h0 : Fintype.card ι = 0
  · have : IsEmpty ι := Fintype.card_eq_zero_iff.1 h0
    rw [bestResponseKernelMatrix_of_isEmpty]
    exact one_mem _
  · have hcard_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero h0)
    refine Matrix.mem_rowStochastic_iff_sum.2 ⟨fun s t => ?_, fun s => ?_⟩
    · simp only [bestResponseKernelMatrix, h0, ↓reduceIte]
      exact div_nonneg
        (sum_nonneg fun i _ => sum_nonneg fun a _ => (hK s i).nonneg a) hcard_pos.le
    · simp only [bestResponseKernelMatrix, h0, ↓reduceIte, ← sum_div,
        div_eq_one_iff_eq hcard_pos.ne']
      rw [sum_comm]
      calc _ = ∑ i : ι, ∑ a : S i, K s i a := sum_congr rfl fun i _ => by
            simp only [sum_filter]
            rw [sum_comm]
            refine sum_congr rfl fun a _ => ?_
            rw [Finset.sum_eq_single (update s i a)]
            · simp only [↓reduceIte]
            · intro t _ ht
              simp only [Ne.symm ht, ↓reduceIte]
            · intro h
              exact (h (mem_univ _)).elim
        _ = ∑ _i : ι, (1 : ℝ) := sum_congr rfl fun i _ => (hK s i).sum_eq_one
        _ = (Fintype.card ι : ℝ) := by simp

/-- A probability vector `π` on profiles is **stationary** for the random-player best-response
Markov chain induced by kernel `K` if `IsMixedStrategy π` (`π ≥ 0`, `∑ s, π s = 1`) and
`π ᵥ* bestResponseKernelMatrix K = π`. -/
structure IsBestResponseKernelStationary (K : (∀ j, S j) → ∀ i, S i → ℝ)
    (π : (∀ i, S i) → ℝ) : Prop where
  /-- `π` is a probability distribution over strategy profiles (`IsMixedStrategy`). -/
  isMixedStrategy : IsMixedStrategy π
  /-- Balance equation `π ᵥ* P = π`. -/
  stationary : π ᵥ* bestResponseKernelMatrix K = π

/-- Deterministic specialization of `bestResponseKernelMatrix` through the Dirac kernel
`diracBestResponseKernel br`. -/
abbrev bestResponseMatrix (br : (∀ j, S j) → ∀ i, S i) :
    Matrix (∀ i, S i) (∀ i, S i) ℝ :=
  bestResponseKernelMatrix (diracBestResponseKernel br)

open Classical in
/-- Entry formula for the deterministic transition matrix `bestResponseMatrix br` when `ι` is
nonempty: `bestResponseMatrix br s t = |{i : ι | update s i (br s i) = t}| / |ι|`. -/
theorem bestResponseMatrix_apply [Nonempty ι] (br : (∀ j, S j) → ∀ i, S i)
    (s t : ∀ i, S i) :
    bestResponseMatrix br s t =
      ((univ.filter fun i : ι => update s i (br s i) = t).card : ℝ) / (Fintype.card ι : ℝ) := by
  rw [bestResponseMatrix, bestResponseKernelMatrix_apply]
  congr 1
  rw [Finset.card_filter, Nat.cast_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_filter]
  simp only [diracBestResponseKernel, Pi.single_apply]
  rw [Finset.sum_eq_single (br s i)]
  · simp only [↓reduceIte, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  · intro a _ ha
    simp [ha]
  · intro h
    exact (h (mem_univ _)).elim

/-- Every row of `bestResponseMatrix br` is a probability distribution (including the zero-player
identity transition). -/
theorem bestResponseMatrix_mem_rowStochastic [DecidableEq (∀ i, S i)]
    (br : (∀ j, S j) → ∀ i, S i) :
    bestResponseMatrix br ∈ Matrix.rowStochastic ℝ (∀ i, S i) := by
  classical
  exact bestResponseKernelMatrix_mem_rowStochastic fun s i => isMixedStrategy_single (br s i)

/-- Deterministic specialization of `IsBestResponseKernelStationary` through the Dirac kernel
`diracBestResponseKernel br`. -/
abbrev IsBestResponseStationary (br : (∀ j, S j) → ∀ i, S i)
    (π : (∀ i, S i) → ℝ) : Prop :=
  IsBestResponseKernelStationary (diracBestResponseKernel br) π

/-- **Existence of a stationary distribution supported on every sink equilibrium** (after
[GoemansMirrokniVetta2005]): for any sink equilibrium `Q` and lazy best-response kernel `K` on a
finite game, there exists a stationary distribution `π` of `bestResponseKernelMatrix K` with
`∀ s, s ∉ Q → π s = 0`. -/
theorem exists_isBestResponseKernelStationary_supported (G : CostGame ι S)
    {K : (∀ j, S j) → ∀ i, S i → ℝ} (hK : G.IsLazyBestResponseKernel K)
    {Q : Set (∀ i, S i)} (hQ : G.IsSinkEquilibrium Q) :
    ∃ π : (∀ i, S i) → ℝ, IsBestResponseKernelStationary K π ∧ ∀ s, s ∉ Q → π s = 0 := by
  classical
  let : Nonempty Q := hQ.nonempty.to_subtype
  have hP := bestResponseKernelMatrix_mem_rowStochastic hK.isMixedStrategy
  have hout {s : Q} {t : ∀ i, S i} (ht : t ∉ Q) : bestResponseKernelMatrix K s.val t = 0 := by
    by_cases h0 : Fintype.card ι = 0
    · have : IsEmpty ι := Fintype.card_eq_zero_iff.1 h0
      exact absurd (Subsingleton.elim s.val t ▸ s.property) ht
    · simp only [bestResponseKernelMatrix, h0, ↓reduceIte, div_eq_zero_iff]
      refine Or.inl (sum_eq_zero fun i _ => sum_eq_zero fun a ha => ?_)
      rcases ((hK.isMixedStrategy s.val i).nonneg a).lt_or_eq with hpos | hzero
      · exact absurd
          ((mem_filter.1 ha).2 ▸ hK.update_mem_of_isSinkEquilibrium hQ s.property hpos) ht
      · exact hzero.symm
  let M : Matrix Q Q ℝ := fun s t => bestResponseKernelMatrix K s.val t.val
  have hM : M ∈ Matrix.rowStochastic ℝ Q := by
    refine Matrix.mem_rowStochastic_iff_sum.2 ⟨fun s t => Matrix.nonneg_of_mem_rowStochastic hP,
      fun s => ?_⟩
    have hsplit := Fintype.sum_subtype_add_sum_subtype (· ∈ Q)
      (fun t : ∀ i, S i => bestResponseKernelMatrix K s.val t)
    rw [Matrix.sum_row_of_mem_rowStochastic hP s.val,
      sum_eq_zero (s := (univ : Finset {t // t ∉ Q})) fun t _ => hout t.property,
      add_zero] at hsplit
    exact hsplit
  obtain ⟨pQ, hpQ_nn, hpQ_sum, hpQ_stat⟩ := Matrix.exists_vecMul_eq_self_of_mem_rowStochastic hM
  let π : (∀ i, S i) → ℝ := fun s => if hs : s ∈ Q then pQ ⟨s, hs⟩ else 0
  have hsum_eq (f : (∀ i, S i) → ℝ) : ∑ s : ∀ i, S i, π s * f s = ∑ s : Q, pQ s * f s.val := by
    rw [← Fintype.sum_subtype_add_sum_subtype (· ∈ Q),
      sum_eq_zero (s := (univ : Finset {s // s ∉ Q})) fun s _ => by simp [π, s.property], add_zero]
    exact sum_congr rfl fun s _ => by simp [π, s.property]
  refine ⟨π, ⟨isMixedStrategy_iff.2 ⟨fun s => ?_, ?_⟩, funext fun t => ?_⟩,
    fun s hs => by simp [π, hs]⟩
  · dsimp only [π]
    split_ifs with hs
    exacts [hpQ_nn ⟨s, hs⟩, le_rfl]
  · simpa only [mul_one] using (hsum_eq fun _ => 1).trans (by simpa only [mul_one] using hpQ_sum)
  · simp only [Matrix.vecMul, dotProduct]
    rw [hsum_eq (fun s => bestResponseKernelMatrix K s t)]
    by_cases ht : t ∈ Q
    · simpa only [Matrix.vecMul, dotProduct, M, π, ht, dite_true] using congrFun hpQ_stat ⟨t, ht⟩
    · simp only [π, ht, dite_false]
      exact sum_eq_zero fun s _ => mul_eq_zero_of_right _ (hout ht)

/-- **Deterministic specialization of `exists_isBestResponseKernelStationary_supported`**: for any
sink equilibrium `Q` and lazy deterministic `BestResponsePolicy` `pol` on a finite game, there
exists a stationary distribution `π` of `bestResponseMatrix pol.choose` with
`∀ s, s ∉ Q → π s = 0`. -/
theorem exists_isBestResponseStationary_supported (G : CostGame ι S)
    (pol : G.BestResponsePolicy) {Q : Set (∀ i, S i)} (hQ : G.IsSinkEquilibrium Q) :
    ∃ π : (∀ i, S i) → ℝ, IsBestResponseStationary pol.choose π ∧ ∀ s, s ∉ Q → π s = 0 :=
  G.exists_isBestResponseKernelStationary_supported pol.isLazyBestResponseKernel hQ

/-! ### Bounded unilateral externality and sink-equilibrium price of anarchy -/

/-- `G` has **bounded unilateral externality `α`** if whenever a single player `i` switches from
`s i` to `a`, total social cost increases by at most `α * cost i (update s i a) - cost i s`. -/
@[expose] def HasBoundedUnilateralExternality (G : CostGame ι S) (α : ℝ) : Prop :=
  ∀ (s : ∀ i, S i) (i : ι) (a : S i),
    G.socialCost (update s i a) - G.socialCost s ≤ α * G.cost i (update s i a) - G.cost i s

/-- Stationarity balance for an arbitrary test function `f`: under any stationary distribution `π`
of `bestResponseKernelMatrix K`, the expected one-step kernel drift
`∑ s, π s * ∑ i, (∑ a, K s i a * f (update s i a) - f s)` is zero. -/
theorem IsBestResponseKernelStationary.sum_drift_eq_zero
    {K : (∀ j, S j) → ∀ i, S i → ℝ} {π : (∀ i, S i) → ℝ}
    (hπ : IsBestResponseKernelStationary K π) (f : (∀ i, S i) → ℝ) :
    ∑ s, π s * ∑ i, (∑ a, K s i a * f (update s i a) - f s) = 0 := by
  classical
  by_cases h0 : Fintype.card ι = 0
  · have : IsEmpty ι := Fintype.card_eq_zero_iff.1 h0
    simp
  · have hcard_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero h0)
    have hrow (s : ∀ i, S i) : ∑ t, bestResponseKernelMatrix K s t * f t =
        (∑ i : ι, ∑ a : S i, K s i a * f (update s i a)) / (Fintype.card ι : ℝ) := by
      simp only [bestResponseKernelMatrix, h0, ↓reduceIte, div_mul_eq_mul_div, ← sum_div, sum_mul]
      congr 1
      rw [sum_comm]
      refine sum_congr rfl fun i _ => ?_
      rw [← sum_fiberwise_of_maps_to (g := fun a => update s i a) (t := univ)
        (fun _ _ => mem_univ _)]
      refine sum_congr rfl fun t _ => sum_congr rfl fun a ha => ?_
      rw [(mem_filter.1 ha).2]
    have hexp : ∑ s, π s * f s =
        (∑ s, π s * ∑ i, ∑ a, K s i a * f (update s i a)) / (Fintype.card ι : ℝ) := by
      calc ∑ s, π s * f s
          = ∑ t, (π ᵥ* bestResponseKernelMatrix K) t * f t := by rw [hπ.stationary]
        _ = ∑ s, π s * ∑ t, bestResponseKernelMatrix K s t * f t := by
            sum_ring [Matrix.vecMul, dotProduct]
        _ = (∑ s, π s * ∑ i, ∑ a, K s i a * f (update s i a)) / (Fintype.card ι : ℝ) := by
            sum_ring [hrow]
    have hmul := (eq_div_iff hcard_pos.ne').1 hexp
    have hconst : ∑ s, π s * ∑ _i : ι, f s = (Fintype.card ι : ℝ) * ∑ s, π s * f s := by sum_ring
    simp only [sum_sub_distrib, mul_sub]
    linarith

/-- Deterministic specialization of `IsBestResponseKernelStationary.sum_drift_eq_zero`: under any
stationary distribution `π` of `bestResponseMatrix br`, the expected one-step drift
`∑ s, π s * ∑ i, (f (update s i (br s i)) - f s)` is zero. -/
theorem IsBestResponseStationary.sum_drift_eq_zero
    {br : (∀ j, S j) → ∀ i, S i} {π : (∀ i, S i) → ℝ}
    (hπ : IsBestResponseStationary br π) (f : (∀ i, S i) → ℝ) :
    ∑ s, π s * ∑ i, (f (update s i (br s i)) - f s) = 0 := by
  classical
  simpa only [diracBestResponseKernel, Pi.single_apply, ite_mul, one_mul, zero_mul, sum_ite_eq',
    mem_univ, ↓reduceIte] using IsBestResponseKernelStationary.sum_drift_eq_zero hπ f

/-- **Price of anarchy for randomized best-response dynamics via smoothness and bounded unilateral
externalities** (independent smoothness formulation after [GoemansMirrokniVetta2005] and
[Roughgarden2007Routing], §18.4.2 Remark 18.26, p. 477): if `G` is `(λ, μ)`-smooth and has bounded
unilateral externality `α ≥ 0` with `α * μ < 1`, then every stationary distribution `π` of any
best-response kernel `K` (`G.IsBestResponseKernel K`) has expected social cost at most
`(α * λ) / (1 - α * μ)` times the social cost of every benchmark profile `s'`. -/
theorem IsSmooth.expected_socialCost_le_of_isBestResponseKernelStationary
    {G : CostGame ι S} {lam μ α : ℝ} (hSmooth : G.IsSmooth lam μ)
    (hExt : G.HasBoundedUnilateralExternality α) (hα : 0 ≤ α) (hαμ : α * μ < 1)
    {K : (∀ j, S j) → ∀ i, S i → ℝ} (hK : G.IsBestResponseKernel K)
    {π : (∀ i, S i) → ℝ} (hπ : IsBestResponseKernelStationary K π) (s' : ∀ i, S i) :
    ∑ s, π s * G.socialCost s ≤ (α * lam) / (1 - α * μ) * G.socialCost s' := by
  have hmul_sum (s : ∀ i, S i) (i : ι) (c : ℝ) : c = ∑ a : S i, K s i a * c := by
    rw [← sum_mul, (hK.isMixedStrategy s i).sum_eq_one, one_mul]
  have hstep1 : 0 ≤ α * (∑ s, π s * ∑ i, ∑ a, K s i a * G.cost i (update s i a)) -
      ∑ s, π s * G.socialCost s := by
    have hinner (s : ∀ i, S i) (i : ι) :
        ∑ a : S i, K s i a * G.socialCost (update s i a) - G.socialCost s ≤
          α * (∑ a : S i, K s i a * G.cost i (update s i a)) - G.cost i s := by
      rw [hmul_sum s i (G.socialCost s), hmul_sum s i (G.cost i s), mul_sum,
        ← sum_sub_distrib, ← sum_sub_distrib]
      refine sum_le_sum fun a _ => ?_
      have hmul := mul_le_mul_of_nonneg_left (hExt s i a) ((hK.isMixedStrategy s i).nonneg a)
      linarith
    have hsum_le :
        ∑ s, π s * ∑ i, (∑ a, K s i a * G.socialCost (update s i a) - G.socialCost s) ≤
        ∑ s, π s * ∑ i, (α * (∑ a, K s i a * G.cost i (update s i a)) - G.cost i s) :=
      sum_le_sum fun s _ => mul_le_mul_of_nonneg_left
        (sum_le_sum fun i _ => hinner s i) (hπ.isMixedStrategy.nonneg s)
    rw [hπ.sum_drift_eq_zero G.socialCost] at hsum_le
    have hrhs : ∑ s, π s * ∑ i, (α * (∑ a, K s i a * G.cost i (update s i a)) - G.cost i s) =
        α * (∑ s, π s * ∑ i, ∑ a, K s i a * G.cost i (update s i a)) -
          ∑ s, π s * G.socialCost s := by
      sum_ring [socialCost]
    linarith
  have hstep34 : ∑ s, π s * ∑ i, ∑ a, K s i a * G.cost i (update s i a) ≤
      lam * G.socialCost s' + μ * ∑ s, π s * G.socialCost s := by
    have hbr_le (s : ∀ i, S i) (i : ι) :
        ∑ a : S i, K s i a * G.cost i (update s i a) ≤ G.cost i (update s i (s' i)) := by
      rw [hmul_sum s i (G.cost i (update s i (s' i)))]
      refine sum_le_sum fun a _ => ?_
      rcases ((hK.isMixedStrategy s i).nonneg a).lt_or_eq with ha | ha
      · exact mul_le_mul_of_nonneg_left (hK.supported_on_bestResponse s i a ha (s' i)) ha.le
      · rw [← ha, zero_mul, zero_mul]
    calc ∑ s, π s * ∑ i, ∑ a, K s i a * G.cost i (update s i a)
        ≤ ∑ s, π s * (lam * G.socialCost s' + μ * G.socialCost s) :=
          sum_le_sum fun s _ => mul_le_mul_of_nonneg_left
            ((sum_le_sum fun i _ => hbr_le s i).trans (hSmooth s s'))
            (hπ.isMixedStrategy.nonneg s)
      _ = (∑ s, π s) * (lam * G.socialCost s') + μ * ∑ s, π s * G.socialCost s := by sum_ring
      _ = lam * G.socialCost s' + μ * ∑ s, π s * G.socialCost s := by
          rw [hπ.isMixedStrategy.sum_eq_one, one_mul]
  rw [div_mul_eq_mul_div, le_div_iff₀ (sub_pos.2 hαμ)]
  nlinarith [mul_le_mul_of_nonneg_left hstep34 hα]

/-- **Deterministic tie-breaking specialization of
`IsSmooth.expected_socialCost_le_of_isBestResponseKernelStationary`**: if `G` is `(λ, μ)`-smooth
and has bounded unilateral externality `α ≥ 0` with `α * μ < 1`, then every stationary
distribution `π` of the deterministic best-response Markov chain `bestResponseMatrix br` has
expected social cost at most `(α * λ) / (1 - α * μ)` times the social cost of every benchmark
profile `s'`. For randomized tie-breaking (such as `lazyUniformBestResponseKernel`), use
`IsSmooth.expected_socialCost_le_of_isBestResponseKernelStationary`. -/
theorem IsSmooth.expected_socialCost_le_of_isBestResponseStationary
    {G : CostGame ι S} {lam μ α : ℝ} (hSmooth : G.IsSmooth lam μ)
    (hExt : G.HasBoundedUnilateralExternality α) (hα : 0 ≤ α) (hαμ : α * μ < 1)
    {br : (∀ j, S j) → ∀ i, S i} (hbr : ∀ s i, G.IsBestResponse i s (br s i))
    {π : (∀ i, S i) → ℝ} (hπ : IsBestResponseStationary br π) (s' : ∀ i, S i) :
    ∑ s, π s * G.socialCost s ≤ (α * lam) / (1 - α * μ) * G.socialCost s' :=
  hSmooth.expected_socialCost_le_of_isBestResponseKernelStationary hExt hα hαμ
    (isBestResponseKernel_dirac hbr) hπ s'

end MarkovChain

end CostGame

end Cslib.GameTheory
