/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.Lean.MaxFlow.Basic
public import Mathlib.Data.Fintype.Sum
import CslibFrontier.Foundations.Combinatorics.WeightedCut
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators

/-!
# Capacitated Bipartite Flow Networks and Subgraphs

Shared vertex type, capacitated `s`-`t` network, flow-conservation and cut-capacity lemmas for
bipartite graphs `G : L × R → Bool` with arbitrary integral left-side capacities `capL : L → ℕ`
and right-side capacities `capR : R → ℕ`, together with the generalized Hakimi–Hall exact
characterization of capacitated bipartite subgraphs (`exists_capacitated_subgraph_iff`) proved via
`Network.exists_maxFlow_eq_minCut`.

Unit-capacity bipartite matching (`CslibFrontier.Algorithms.Lean.MaxFlow.BipartiteMatching`)
specializes `capacitatedBipartiteNetwork` to `capL := fun _ => 1` and `capR := fun _ => 1`.

## Main definitions

* `Cslib.Algorithms.Lean.MaxFlow.BipartiteVertex`: vertex type (`source`, `sink`, `left u`,
  `right v`) of the bipartite `s`-`t` flow network.
* `Cslib.Algorithms.Lean.MaxFlow.bipartiteVertexEquiv`: canonical equivalence
  `BipartiteVertex L R ≃ Bool ⊕ (L ⊕ R)`.
* `Cslib.Algorithms.Lean.MaxFlow.bipartiteCapacity`: the common source-left-right-sink capacity
  matrix, with arbitrary capacities on all three layers.
* `Cslib.Algorithms.Lean.MaxFlow.capacitatedBipartiteNetwork`: `s`-`t` flow network with arc
  capacities `capL u` on `.source → .left u`, unit capacities on `.left u → .right v` for edges of
  `G`, and `capR v` on `.right v → .sink`.

## Main results

* `Cslib.Algorithms.Lean.MaxFlow.bipartiteCapacity_nonneg`: layerwise nonnegative capacities
  give a nonnegative capacity matrix.
* `Cslib.Algorithms.Lean.MaxFlow.capacitatedBipartiteFlow_value_eq_sum_left`,
  `capacitatedBipartiteFlow_value_eq_sum_right`, `capacitatedBipartiteFlow_left_conserve`,
  `capacitatedBipartiteFlow_right_conserve`: flow value and vertex conservation identities on
  `capacitatedBipartiteNetwork`.
* `Cslib.Algorithms.Lean.MaxFlow.capacitatedBipartiteNetwork_cutCapacity_eq`: exact decomposition
  of the capacity of any `s`-`t` cut into left-source, cross-graph, and right-sink contributions.
* `Cslib.Algorithms.Lean.MaxFlow.exists_capacitated_subgraph_iff`: exact Hall-type characterization
  for a finite bipartite edge set `G : Finset (L × R)` (with finite `L` and arbitrary `R`) to
  contain a subgraph `M ⊆ G` with left degrees `≤ capL u` and exact right degrees `= capR v`.
-/

assert_not_exists Real

public section

namespace Cslib.Algorithms.Lean.MaxFlow

section BipartiteNetwork

variable {L R : Type*}

/-- Vertices of the `s`-`t` flow network for a bipartite graph on `(L, R)`:
designated `source` and `sink` together with `left u` (`u : L`) and `right v` (`v : R`). -/
inductive BipartiteVertex (L R : Type*)
  /-- Source vertex `s`. -/
  | source
  /-- Sink vertex `t`. -/
  | sink
  /-- Left-side bipartite vertex. -/
  | left (u : L)
  /-- Right-side bipartite vertex. -/
  | right (v : R)

/-- Canonical equivalence between `BipartiteVertex L R` and `Bool ⊕ (L ⊕ R)`. -/
@[expose] def bipartiteVertexEquiv (L R : Type*) : BipartiteVertex L R ≃ Bool ⊕ (L ⊕ R) where
  toFun
    | .source => .inl false
    | .sink => .inl true
    | .left u => .inr (.inl u)
    | .right v => .inr (.inr v)
  invFun
    | .inl false => .source
    | .inl true => .sink
    | .inr (.inl u) => .left u
    | .inr (.inr v) => .right v
  left_inv x := by cases x <;> rfl
  right_inv y := by rcases y with (_ | _) | (_ | _) <;> rfl

instance instDecidableEqBipartiteVertex [DecidableEq L] [DecidableEq R] :
    DecidableEq (BipartiteVertex L R) :=
  (bipartiteVertexEquiv L R).decidableEq

instance instFintypeBipartiteVertex [Fintype L] [Fintype R] :
    Fintype (BipartiteVertex L R) :=
  Fintype.ofEquiv (Bool ⊕ (L ⊕ R)) (bipartiteVertexEquiv L R).symm

/-- Decompose a sum over `BipartiteVertex L R` into source, sink, left, and right parts. -/
theorem sum_bipartiteVertex {M : Type*} [AddCommMonoid M] [Fintype L] [Fintype R]
    (g : BipartiteVertex L R → M) :
    (∑ x : BipartiteVertex L R, g x) =
      g .source + g .sink + (∑ u : L, g (.left u)) + (∑ v : R, g (.right v)) := by
  rw [← (bipartiteVertexEquiv L R).symm.sum_comp, Fintype.sum_sum_type, Fintype.sum_bool,
    Fintype.sum_sum_type]
  simp only [bipartiteVertexEquiv, Equiv.coe_fn_symm_mk]
  rw [add_comm (g .sink) (g .source), ← add_assoc]

/-- Capacity matrix of a four-part bipartite flow network. The only possibly nonzero arcs are
`.source → .left u`, `.left u → .right v`, and `.right v → .sink`. Unlike
`capacitatedBipartiteNetwork`, this construction retains the coefficient type and all three
capacity functions, so it also covers fractional transport and market-flow networks. -/
@[simp] abbrev bipartiteCapacity {K : Type*} [Zero K] (capL : L → K) (capM : L → R → K)
    (capR : R → K) : BipartiteVertex L R → BipartiteVertex L R → K
  | .source, .left u => capL u
  | .left u, .right v => capM u v
  | .right v, .sink => capR v
  | _, _ => 0

/-- A bipartite capacity matrix is nonnegative when each layer's capacities are nonnegative. -/
theorem bipartiteCapacity_nonneg {K : Type*} [Preorder K] [Zero K]
    {capL : L → K} {capM : L → R → K} {capR : R → K}
    (hL : ∀ u, 0 ≤ capL u) (hM : ∀ u v, 0 ≤ capM u v) (hR : ∀ v, 0 ≤ capR v)
    (u v : BipartiteVertex L R) : 0 ≤ bipartiteCapacity capL capM capR u v := by
  rcases u <;> rcases v <;> simp_all [bipartiteCapacity]

/-- Capacitated `s`-`t` flow network for a bipartite graph `G : L × R → Bool` with capacities
`capL u` on `.source → .left u`, unit capacities on `.left u → .right v` when `G (u, v) = true`,
and `capR v` on `.right v → .sink`. -/
@[expose] def capacitatedBipartiteNetwork (G : L × R → Bool)
    (capL : L → ℕ) (capR : R → ℕ) : Network (BipartiteVertex L R) where
  cap := bipartiteCapacity capL (fun u v => if G (u, v) then 1 else 0) capR
  s := .source
  t := .sink

/-- The source and sink of `capacitatedBipartiteNetwork` are distinct. -/
theorem capacitatedBipartiteNetwork_s_ne_t (G : L × R → Bool) (capL : L → ℕ) (capR : R → ℕ) :
    (capacitatedBipartiteNetwork G capL capR).s ≠
      (capacitatedBipartiteNetwork G capL capR).t := by
  simp [capacitatedBipartiteNetwork]

section FlowAndCutProperties

variable [Fintype L] [Fintype R] {G : L × R → Bool} {capL : L → ℕ} {capR : R → ℕ}

/-- The net value of any feasible flow on `capacitatedBipartiteNetwork G capL capR` equals the
total flow leaving `.source` into left vertices. -/
theorem capacitatedBipartiteFlow_value_eq_sum_left
    (f : (capacitatedBipartiteNetwork G capL capR).Flow) :
    f.value = ∑ u : L, (f .source (.left u) : ℤ) := by
  rw [Network.Flow.value, Network.Flow.netOut_eq_sum_sub]
  simp [sum_bipartiteVertex, f.eq_zero_of_cap_eq_zero, capacitatedBipartiteNetwork.eq_def]

/-- Conservation at a left vertex `.left u`: total flow leaving `.left u` into right vertices
equals the flow entering `.left u` from `.source`. -/
theorem capacitatedBipartiteFlow_left_conserve
    (f : (capacitatedBipartiteNetwork G capL capR).Flow) (u : L) :
    (∑ v : R, f (.left u) (.right v)) = f .source (.left u) := by
  have hcons := f.conserve (.left u) (by simp [capacitatedBipartiteNetwork])
    (by simp [capacitatedBipartiteNetwork])
  simpa [sum_bipartiteVertex, f.eq_zero_of_cap_eq_zero, capacitatedBipartiteNetwork.eq_def]
    using hcons.symm

/-- Conservation at a right vertex `.right v`: total flow entering `.right v` from left vertices
equals the flow leaving `.right v` into `.sink`. -/
theorem capacitatedBipartiteFlow_right_conserve
    (f : (capacitatedBipartiteNetwork G capL capR).Flow) (v : R) :
    (∑ u : L, f (.left u) (.right v)) = f (.right v) .sink := by
  have hcons := f.conserve (.right v) (by simp [capacitatedBipartiteNetwork])
    (by simp [capacitatedBipartiteNetwork])
  simpa [sum_bipartiteVertex, f.eq_zero_of_cap_eq_zero, capacitatedBipartiteNetwork.eq_def]
    using hcons

/-- The net value of any feasible flow on `capacitatedBipartiteNetwork G capL capR` equals the
total flow entering `.sink` from right vertices. -/
theorem capacitatedBipartiteFlow_value_eq_sum_right
    (f : (capacitatedBipartiteNetwork G capL capR).Flow) :
    f.value = ∑ v : R, (f (.right v) .sink : ℤ) := by
  rw [capacitatedBipartiteFlow_value_eq_sum_left, ← Nat.cast_sum, ← Nat.cast_sum, Nat.cast_inj]
  calc ∑ u : L, f .source (.left u)
      = ∑ u : L, ∑ v : R, f (.left u) (.right v) :=
        Finset.sum_congr rfl fun u _ => (capacitatedBipartiteFlow_left_conserve f u).symm
    _ = ∑ v : R, ∑ u : L, f (.left u) (.right v) := Finset.sum_comm
    _ = ∑ v : R, f (.right v) .sink :=
        Finset.sum_congr rfl fun v _ => capacitatedBipartiteFlow_right_conserve f v

/-- Exact decomposition of the capacity of an `s`-`t` cut `S` in
`capacitatedBipartiteNetwork G capL capR` into left-source arcs, cross-graph arcs, and right-sink
arcs. -/
theorem capacitatedBipartiteNetwork_cutCapacity_eq [DecidableEq L] [DecidableEq R]
    {S : Finset (BipartiteVertex L R)}
    (hS : (capacitatedBipartiteNetwork G capL capR).IsCut S) :
    (capacitatedBipartiteNetwork G capL capR).cutCapacity S =
      (∑ u : L, if .left u ∉ S then capL u else 0) +
        (∑ u : L, ∑ v : R,
          if .left u ∈ S ∧ .right v ∉ S ∧ G (u, v) = true then 1 else 0) +
        (∑ v : R, if .right v ∈ S then capR v else 0) := by
  obtain ⟨hs, ht⟩ : BipartiteVertex.source ∈ S ∧ BipartiteVertex.sink ∉ S := hS
  change Cslib.WeightedCut.cutWeight
    (bipartiteCapacity capL (fun u v => if G (u, v) then 1 else 0) capR) S = _
  simp only [Cslib.WeightedCut.cutWeight_eq_sum_ite, sum_bipartiteVertex, bipartiteCapacity,
    hs, ht, true_and, false_and, not_false_eq_true, and_true, ite_self,
    Finset.sum_const_zero, add_zero, zero_add, ← ite_and, and_assoc]

end FlowAndCutProperties

end BipartiteNetwork

/-! ### Generalized Hakimi–Hall characterization of capacitated bipartite subgraphs -/

/-- **Capacitated Bipartite Subgraph Theorem (Generalized Hakimi–Hall):** for a finite left vertex
type `L`, arbitrary right vertex type `R`, finite bipartite edge set `G : Finset (L × R)`, left
capacities `capL : L → ℕ`, and right demands `capR : R → ℕ`, there exists a subgraph `M ⊆ G` with
left degrees `≤ capL u` and exact right degrees `= capR v` if and only if every finite subset
`U : Finset R` satisfies `∑ v ∈ U, capR v ≤ ∑ u : L, min (capL u) |{v ∈ U | (u, v) ∈ G}|`. -/
theorem exists_capacitated_subgraph_iff {L R : Type*} [Fintype L] [DecidableEq L] [DecidableEq R]
    (G : Finset (L × R)) (capL : L → ℕ) (capR : R → ℕ) :
    (∃ M : Finset (L × R), M ⊆ G ∧
      (∀ u : L, (M.filter fun p => p.1 = u).card ≤ capL u) ∧
      (∀ v : R, (M.filter fun p => p.2 = v).card = capR v)) ↔
    ∀ U : Finset R, ∑ v ∈ U, capR v ≤
      ∑ u : L, min (capL u) (U.filter fun v => (u, v) ∈ G).card := by
  constructor
  · rintro ⟨M, hMG, hL, hR⟩ U
    calc ∑ v ∈ U, capR v
        = ∑ v ∈ U, (M.filter fun p => p.2 = v).card :=
          Finset.sum_congr rfl fun v _ => (hR v).symm
      _ = (M.filter fun p => p.2 ∈ U).card :=
          Finset.sum_card_fiberwise_eq_card_filter M U Prod.snd
      _ = ∑ u : L, ((M.filter fun p => p.2 ∈ U).filter fun p => p.1 = u).card :=
          Finset.card_eq_sum_card_fiberwise fun _ _ => Finset.mem_univ _
      _ ≤ ∑ u : L, min (capL u) (U.filter fun v => (u, v) ∈ G).card := by
          refine Finset.sum_le_sum fun u _ => le_min ?_ ?_
          · rw [Finset.filter_comm]
            exact (Finset.card_le_card (Finset.filter_subset _ _)).trans (hL u)
          · refine Finset.card_le_card_of_injOn Prod.snd (fun p hp => ?_) (fun p₁ hp₁ p₂ hp₂ h =>
              Prod.ext ((Finset.mem_filter.mp hp₁).2.trans (Finset.mem_filter.mp hp₂).2.symm) h)
            rcases Finset.mem_filter.mp hp with ⟨hp', hpu⟩
            rcases Finset.mem_filter.mp hp' with ⟨hpM, hpU⟩
            exact Finset.mem_filter.mpr ⟨hpU, hpu ▸ hMG hpM⟩
  · intro hHall
    let R₀ : Finset R := G.image Prod.snd
    have hcapR_zero : ∀ v ∉ R₀, capR v = 0 := fun v hv => by
      have hempty (u : L) : ({v} : Finset R).filter (fun w => (u, w) ∈ G) = ∅ :=
        Finset.filter_eq_empty_iff.mpr fun w hw hG =>
          hv ((Finset.mem_singleton.mp hw) ▸ Finset.mem_image_of_mem Prod.snd hG)
      simpa only [Finset.sum_singleton, hempty, Finset.card_empty, Nat.min_zero,
        Finset.sum_const_zero, Nat.le_zero] using hHall {v}
    let G₀ : L × R₀ → Bool := fun p => decide ((p.1, p.2.val) ∈ G)
    let N := capacitatedBipartiteNetwork G₀ capL (fun v : R₀ => capR v.val)
    obtain ⟨f, S, _, hS_min, hval⟩ :=
      N.exists_maxFlow_eq_minCut (capacitatedBipartiteNetwork_s_ne_t G₀ capL _)
    let U : Finset R :=
      (Finset.univ.filter fun v : R₀ => BipartiteVertex.right v ∉ S).image Subtype.val
    have hsum_split :
        ∑ v : R₀, capR v.val =
          (∑ v ∈ U, capR v) + ∑ v : R₀, if BipartiteVertex.right v ∈ S then capR v.val else 0 := by
      rw [Finset.sum_image (fun _ _ _ _ h => Subtype.ext h), Finset.sum_filter,
        ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun v _ => by split_ifs <;> omega
    have hleft_le (u : L) :
        min (capL u) (U.filter fun v => (u, v) ∈ G).card ≤
          (if BipartiteVertex.left u ∉ S then capL u else 0) +
            ∑ v : R₀, if BipartiteVertex.left u ∈ S ∧ BipartiteVertex.right v ∉ S ∧
              G₀ (u, v) = true then 1 else 0 := by
      by_cases hu : BipartiteVertex.left u ∈ S
      · refine (Nat.min_le_right _ _).trans (le_add_of_nonneg_of_le (Nat.zero_le _) ?_)
        rw [← Finset.card_filter]
        refine (Finset.card_le_card ?_).trans (Finset.card_image_le (f := Subtype.val))
        intro v hv
        rcases Finset.mem_filter.mp hv with ⟨hvU, hG⟩
        rcases Finset.mem_image.mp hvU with ⟨w, hw, rfl⟩
        exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, hu, (Finset.mem_filter.mp hw).2, decide_eq_true hG⟩)
      · simp only [hu, not_false_eq_true, ↓reduceIte]
        exact (Nat.min_le_left _ _).trans (Nat.le_add_right _ _)
    have hcut_ge : ∑ v : R₀, capR v.val ≤ N.cutCapacity S := by
      rw [capacitatedBipartiteNetwork_cutCapacity_eq hS_min.1, hsum_split]
      have h1 := (hHall U).trans
        ((Finset.sum_le_sum fun u _ => hleft_le u).trans_eq Finset.sum_add_distrib)
      omega
    have hf_eq : ∑ v : R₀, f (.right v) .sink = N.cutCapacity S := by
      rw [← Nat.cast_inj (R := ℤ), Nat.cast_sum, ← capacitatedBipartiteFlow_value_eq_sum_right,
        hval]
    have hsat : ∀ v : R₀, f (.right v) .sink = capR v.val := fun v =>
      (Finset.sum_eq_sum_iff_of_le (fun w _ => f.le_cap (.right w) .sink)).mp
        (le_antisymm (Finset.sum_le_sum fun w _ => f.le_cap (.right w) .sink) (hf_eq ▸ hcut_ge))
        v (Finset.mem_univ v)
    have h01 (u : L) (v : R₀) :
        (if 0 < f (.left u) (.right v) then 1 else 0) = f (.left u) (.right v) := by
      have hcap := f.le_cap (.left u) (.right v)
      simp only [N, capacitatedBipartiteNetwork, bipartiteCapacity] at hcap
      split_ifs at hcap ⊢ <;> omega
    let M₀ : Finset (L × R₀) :=
      Finset.univ.filter fun p : L × R₀ => 0 < f (.left p.1) (.right p.2)
    have hinj : Function.Injective (fun p : L × R₀ => (p.1, p.2.val)) :=
      fun _ _ h => Prod.ext (Prod.mk.inj h).1 (Subtype.ext (Prod.mk.inj h).2)
    let M : Finset (L × R) := M₀.image fun p => (p.1, p.2.val)
    have hMG : M ⊆ G := fun q hq => by
      rcases Finset.mem_image.mp hq with ⟨⟨u, v⟩, hp, rfl⟩
      have hpos : 0 < f (.left u) (.right v) := (Finset.mem_filter.mp hp).2
      have hcap := f.le_cap (.left u) (.right v)
      simp only [N, capacitatedBipartiteNetwork, bipartiteCapacity, G₀] at hcap
      split_ifs at hcap with h
      · exact of_decide_eq_true h
      · omega
    refine ⟨M, hMG, fun u => ?_, fun v => ?_⟩
    · rw [Finset.filter_image, Finset.card_image_of_injective _ hinj, Finset.filter_filter,
        Finset.card_filter, Fintype.sum_prod_type_right]
      simp only [and_comm, ite_and, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, h01,
        capacitatedBipartiteFlow_left_conserve]
      exact f.le_cap .source (.left u)
    · by_cases hv : v ∈ R₀
      · rw [Finset.filter_image, Finset.card_image_of_injective _ hinj, Finset.filter_filter,
          Finset.card_filter, Fintype.sum_prod_type]
        simp only [show ∀ w : R₀, w.val = v ↔ w = ⟨v, hv⟩ from
            fun _ => ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩,
          and_comm, ite_and, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, h01,
          capacitatedBipartiteFlow_right_conserve, hsat]
      · rw [Finset.filter_eq_empty_iff.mpr fun q hq (hqv : q.2 = v) =>
          hv (hqv ▸ Finset.mem_image_of_mem Prod.snd (hMG hq)), Finset.card_empty, hcapR_zero v hv]

end Cslib.Algorithms.Lean.MaxFlow
