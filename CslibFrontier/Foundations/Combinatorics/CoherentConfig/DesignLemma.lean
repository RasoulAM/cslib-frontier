/-
Copyright (c) 2026 Troy Lee, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Troy Lee, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Combinatorics.CoherentConfig.Basic
public import CslibFrontier.Foundations.Combinatorics.CoherentConfig.Classical

import CslibFrontier.Tactic.FinsetCard
import CslibFrontier.Tactic.UpdateSimp
import Mathlib.Tactic.FinCases

/-!
# Babai's Design Lemma, Colored Partitions, and Permutation Canonicity

Formalizes the existential/combinatorial core of **Babai's Design Lemma**
([Babai2017GraphIsomorphism], Theorem 6.1.1; matching Helfgott-Bajpai-Dona, Proposition 5.1; the
algorithmic `n^{O(k)}` construction is not part of this module) for `k`-ary coherent configurations
over arbitrary color types `α`, together with admissible colored `t`-partitions (Babai,
Definition 5.1.1), the structural dichotomy into colored `t`-partitions or uniprimitive classical
coherent configurations on more than `t` points, exact `Equiv.Perm` relabeling canonicity, and the
classical (`k = 2`) and Johnson-scheme specializations.

## Main definitions

* `Cslib.Combinatorics.CoherentConfig.DesignGood`: the Design Lemma target property at a list `x`
  of individualized vertices (either no vertex class of size `> t`, or `x.length + 2 ≤ k` with a
  dominant vertex class on which `skel2 c x` is not a clique).
* `Cslib.Combinatorics.CoherentConfig.ColoredPartition`,
  `Cslib.Combinatorics.CoherentConfig.IsColoredPartition`: admissible colored `t`-partitions of a
  finite set `S` (Babai, Definition 5.1.1).
* `Cslib.Combinatorics.CoherentConfig.ColoredPartition.relabel`,
  `Cslib.Combinatorics.CoherentConfig.ColoredPartition.ofColoring`,
  `Cslib.Combinatorics.CoherentConfig.ColoredPartition.ofColorComp`: permutation relabeling and
  canonical constructors from vertex colorings and disconnected color components.
* `Cslib.Combinatorics.CoherentConfig.toTuple2`: lifting a binary coloring `c : V → V → α` to a
  `2`-ary tuple coloring `(Fin 2 → V) → α`.

## Main results

* `Cslib.Combinatorics.CoherentConfig.skel1_refine`,
  `Cslib.Combinatorics.CoherentConfig.skel1_append_ne`,
  `Cslib.Combinatorics.CoherentConfig.cls1_relabel`,
  `Cslib.Combinatorics.CoherentConfig.cls1_eq_of_lt_card`: refinement, separation, equivariance,
  and uniqueness of dominant individualized vertex classes.
* `Cslib.Combinatorics.CoherentConfig.isTwin_of_skel_eq`: a pair of vertices indistinguishable in
  all individualized `1`-skeletons of length `< k` and symmetric in all individualized
  `2`-skeletons of length `≤ k - 2` are `k`-ary twins.
* `Cslib.Combinatorics.CoherentConfig.design_lemma`: existential/combinatorial core of
  **Babai's Design Lemma** for every threshold `t` with `|V| ≤ 2 * t + 1` (selecting at most
  `k - 2` vertices).
* `Cslib.Combinatorics.CoherentConfig.designGood_comp_equiv_iff`,
  `Cslib.Combinatorics.CoherentConfig.designGood_relabel_iff`: exact equivalence and `Equiv.Perm`
  relabeling canonicity for `DesignGood`.
* `Cslib.Combinatorics.CoherentConfig.design_lemma_dichotomy`,
  `Cslib.Combinatorics.CoherentConfig.design_lemma_classical`: structural dichotomy producing
  either an admissible colored `t`-partition of `V` or a uniprimitive classical coherent
  configuration on a dominant fiber of size `> t` (`Aut(c)`-canonical for `k = 2`).
* `Cslib.Combinatorics.CoherentConfig.JohnsonEmbedding.relabel`,
  `Cslib.Combinatorics.CoherentConfig.isTwin2_johnsonColor_iff`: permutation relabeling of
  embedded Johnson schemes and sharp twin-freeness of `J(m, t)`.

## References

* Adapted from Troy Lee ([Lee2026GraphIso]), `https://github.com/troyjlee/graph-iso-lean`
  (Apache-2.0, commit `70d55e26b7fbf8a8725b5faf65c3372a2aa5c26a`),
  [Design.lean](https://github.com/troyjlee/graph-iso-lean/blob/70d55e26b7fbf8a8725b5faf65c3372a2aa5c26a/lean/GraphIso/Coherent/Design.lean)
  and
  [Output.lean](https://github.com/troyjlee/graph-iso-lean/blob/70d55e26b7fbf8a8725b5faf65c3372a2aa5c26a/lean/GraphIso/SplitJohnson/Output.lean).
  Modified per Apache-2.0 Section 4(b): generalized the Design Lemma and colored `t`-partitions to
  arbitrary color types `α`, factored the twin-reconstruction and dominant-class erasure steps into
  reusable lemmas, added exact `Equiv.Perm` relabeling canonicity for `DesignGood`,
  `ColoredPartition`, and `JohnsonEmbedding`, proved the classical (`k = 2`) and uniprimitive
  dichotomy corollaries, proved sharp twin-freeness of `johnsonColor m t` for all `(m, t) ≠ (4, 2)`
  with a `J(4, 2)` failing twin witness, and added boundary witnesses for `n = 0`, `n = 1`,
  `J(5, 2)`, `J(6, 3)`, and `J(4, 2)`.
* László Babai, *Graph Isomorphism in Quasipolynomial Time*, `arXiv:1512.03547v2` (2016) and
  [Babai2017GraphIsomorphism], Definition 5.1.1 and Theorem 6.1.1.
* Harald Andrés Helfgott, Jitendra Bajpai, and Daniele Dona, *Graph isomorphisms in
  quasi-polynomial time*, `arXiv:1710.04574v1` (2017), Section 5.1 (Proposition 5.1).
-/

public section

assert_not_exists Real
assert_not_exists Complex

namespace Cslib.Combinatorics.CoherentConfig

open Finset Function
open Cslib.ForMathlib.SimpleGraph

/-! ### Individualization refinement, separation, and relabeling -/

section Individualization

variable {V W α : Type*} {k : ℕ}

/-- The vertex coloring individualized at `y ++ [z]` refines the vertex coloring individualized
at `y`. -/
theorem skel1_refine {c : (Fin k → V) → α} (hc : IsConfig c) {y : List V}
    (hy : y.length + 2 ≤ k) (z : V) {a b : V}
    (h : skel1 c (y ++ [z]) a = skel1 c (y ++ [z]) b) : skel1 c y a = skel1 c y b := by
  let τ : Fin k → Fin k := fun i => if i.val < y.length then i else ⟨y.length + 1, by omega⟩
  have hpad (u : V) : pad1 k (y ++ [z]) u ∘ τ = pad1 k y u := funext fun i => by
    by_cases hi : i.val < y.length
    · rw [comp_apply, show τ i = i from ite_eq_left hi,
        pad1_lt _ _ _ (by simp; omega), pad1_lt _ _ _ hi, List.getElem_append_left hi]
    · rw [comp_apply, show τ i = ⟨y.length + 1, by omega⟩ from ite_eq_right hi,
        pad1_ge _ _ _ (by simp), pad1_ge _ _ _ (Nat.le_of_not_lt hi)]
  rw [skel1_apply, skel1_apply] at h ⊢
  have hc' := hc.comp h τ
  rwa [hpad a, hpad b] at hc'

/-- The vertex coloring individualized at `y ++ [z]` separates `z` from every other vertex. -/
theorem skel1_append_ne {c : (Fin k → V) → α} (hc : IsConfig c) {y : List V}
    (hy : y.length + 2 ≤ k) {z w : V} (hw : w ≠ z) :
    skel1 c (y ++ [z]) z ≠ skel1 c (y ++ [z]) w := by
  intro h
  rw [skel1_apply, skel1_apply] at h
  have heq := hc.eq_iff h ⟨y.length, by omega⟩ ⟨y.length + 1, by omega⟩
  rw [pad1_lt _ _ _ (by simp), pad1_ge _ _ _ (by simp),
    pad1_lt _ _ _ (by simp), pad1_ge _ _ _ (by simp)] at heq
  simp only [List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_singleton] at heq
  exact hw (heq.mp trivial).symm

/-- Pulling back `skel1` along an equivalence `e : V ≃ W`. -/
theorem skel1_comp_equiv (c : (Fin k → W) → α) (e : V ≃ W) (x : List V) (u : V) :
    skel1 (fun y => c (⇑e ∘ y)) x u = skel1 c (x.map e) (e u) := by
  rw [skel1_apply, skel1_apply]
  refine congrArg c (funext fun i => ?_)
  by_cases hi : i.val < x.length
  · rw [comp_apply, pad1_lt _ _ _ hi, pad1_lt _ _ _ (by simpa using hi), List.getElem_map]
  · rw [comp_apply, pad1_ge _ _ _ (Nat.le_of_not_lt hi),
      pad1_ge _ _ _ (by simpa using Nat.le_of_not_lt hi)]

/-- Pulling back `skel2` along an equivalence `e : V ≃ W`. -/
theorem skel2_comp_equiv (c : (Fin k → W) → α) (e : V ≃ W) (x : List V) (u v : V) :
    skel2 (fun y => c (⇑e ∘ y)) x u v = skel2 c (x.map e) (e u) (e v) := by
  rw [skel2_apply, skel2_apply]
  refine congrArg c (funext fun i => ?_)
  by_cases hi : i.val < x.length
  · rw [comp_apply, pad2_lt _ _ _ _ hi, pad2_lt _ _ _ _ (by simpa using hi), List.getElem_map]
  · by_cases hi' : i.val = x.length
    · rw [comp_apply, pad2_eq _ _ _ _ hi', pad2_eq _ _ _ _ (by simpa using hi')]
    · rw [comp_apply, pad2_gt _ _ _ _ (by omega), pad2_gt _ _ _ _ (by simp; omega)]

/-- Pulling back `cls1` along an equivalence `e : V ≃ W`. -/
theorem cls1_comp_equiv [Fintype V] [Fintype W] [DecidableEq α] (c : (Fin k → W) → α)
    (e : V ≃ W) (x : List V) (u : V) :
    (cls1 (fun y => c (⇑e ∘ y)) x u).map e.toEmbedding = cls1 c (x.map e) (e u) := by
  refine Finset.ext fun w => ?_
  simp only [mem_map, mem_cls1, Equiv.coe_toEmbedding]
  refine ⟨fun ⟨v, hv, hvw⟩ => hvw ▸ by simpa only [skel1_comp_equiv] using hv, fun hw => ?_⟩
  refine ⟨e.symm w, ?_, e.apply_symm_apply w⟩
  simpa only [skel1_comp_equiv, e.apply_symm_apply] using hw

/-- Equivariance of `cls1` under vertex permutations. -/
theorem cls1_relabel [Fintype V] [DecidableEq α] (c : (Fin k → V) → α) (π : Equiv.Perm V)
    (x : List V) (u : V) :
    cls1 (fun y => c (⇑π.symm ∘ y)) (x.map π) (π u) = (cls1 c x u).map π.toEmbedding := by
  refine Finset.ext fun w => ?_
  simp only [mem_cls1, mem_map, Equiv.coe_toEmbedding]
  refine ⟨fun hw => ⟨π.symm w, ?_, π.apply_symm_apply w⟩, fun ⟨v, hv, hvw⟩ => ?_⟩
  · simpa only [← skel1_relabel c π x, π.apply_symm_apply] using hw
  · subst hvw
    rw [skel1_relabel, skel1_relabel]
    exact hv

/-- Permutation relabeling preserves the cardinality of individualized vertex classes. -/
@[simp]
theorem card_cls1_relabel [Fintype V] [DecidableEq α] (c : (Fin k → V) → α) (π : Equiv.Perm V)
    (x : List V) (u : V) :
    (cls1 (fun y => c (⇑π.symm ∘ y)) (x.map π) (π u)).card = (cls1 c x u).card := by
  rw [cls1_relabel, card_map]

/-- Two individualized vertex classes of size strictly greater than `t` coincide whenever
`|V| ≤ 2 * t + 1`. -/
theorem cls1_eq_of_lt_card [Fintype V] [DecidableEq α] {c : (Fin k → V) → α} {x : List V} {t : ℕ}
    (ht : Fintype.card V ≤ 2 * t + 1) {u v : V} (hu : t < (cls1 c x u).card)
    (hv : t < (cls1 c x v).card) : cls1 c x u = cls1 c x v := by
  classical
  have hmeet : (cls1 c x u ∩ cls1 c x v).Nonempty := by
    rw [← card_pos]
    have h1 := card_union_add_card_inter (cls1 c x u) (cls1 c x v)
    have h2 : (cls1 c x u ∪ cls1 c x v).card ≤ Fintype.card V := card_le_univ _
    omega
  obtain ⟨a, ha⟩ := hmeet
  obtain ⟨hau, hav⟩ := (mem_inter.mp ha).imp mem_cls1.mp mem_cls1.mp
  exact Finset.ext fun w => by rw [mem_cls1, mem_cls1, ← hau, hav]

end Individualization

/-! ### Babai's Design Lemma -/

section DesignLemma

variable {V W α : Type*} {k : ℕ}

/-- The conclusion of Babai's Design Lemma at an individualized vertex list `x`: either every
vertex class of `skel1 c x` has size `≤ t`, or `x.length + 2 ≤ k` and there is a dominant class
of size `> t` on which `skel2 c x` is not a clique. -/
def DesignGood [Fintype V] [DecidableEq α] (c : (Fin k → V) → α) (t : ℕ) (x : List V) : Prop :=
  (∀ u, (cls1 c x u).card ≤ t) ∨
    (x.length + 2 ≤ k ∧ ∃ u, t < (cls1 c x u).card ∧ ¬ IsClique (skel2 c x) (cls1 c x u))

/-- Characterization of `DesignGood`. -/
theorem designGood_iff [Fintype V] [DecidableEq α] {c : (Fin k → V) → α} {t : ℕ} {x : List V} :
    DesignGood c t x ↔
      (∀ u, (cls1 c x u).card ≤ t) ∨
        (x.length + 2 ≤ k ∧ ∃ u, t < (cls1 c x u).card ∧ ¬ IsClique (skel2 c x) (cls1 c x u)) := by
  rw [DesignGood]

/-- Decidability of `DesignGood`. -/
instance [Fintype V] [DecidableEq V] [DecidableEq α] (c : (Fin k → V) → α) (t : ℕ) (x : List V) :
    Decidable (DesignGood c t x) :=
  decidable_of_iff' _ designGood_iff

/-- `DesignGood` is invariant under arbitrary vertex equivalences `e : V ≃ W`. -/
theorem designGood_comp_equiv_iff [Fintype V] [Fintype W] [DecidableEq α]
    (c : (Fin k → W) → α) (t : ℕ) (e : V ≃ W) (x : List V) :
    DesignGood (fun y => c (⇑e ∘ y)) t x ↔ DesignGood c t (x.map e) := by
  have hcard (u : V) : (cls1 (fun y => c (⇑e ∘ y)) x u).card = (cls1 c (x.map e) (e u)).card := by
    rw [← cls1_comp_equiv, card_map]
  have hclq (u : V) :
      IsClique (skel2 (fun y => c (⇑e ∘ y)) x) (cls1 (fun y => c (⇑e ∘ y)) x u) ↔
        IsClique (skel2 c (x.map e)) (cls1 c (x.map e) (e u)) := by
    rw [← cls1_comp_equiv, isClique_iff, isClique_iff]
    constructor
    · intro h a ha b hb a' ha' b' hb' hab ha'b'
      obtain ⟨u₁, hu₁, rfl⟩ := mem_map.mp ha
      obtain ⟨v₁, hv₁, rfl⟩ := mem_map.mp hb
      obtain ⟨u₂, hu₂, rfl⟩ := mem_map.mp ha'
      obtain ⟨v₂, hv₂, rfl⟩ := mem_map.mp hb'
      simpa only [Equiv.coe_toEmbedding, ← skel2_comp_equiv] using
        h u₁ hu₁ v₁ hv₁ u₂ hu₂ v₂ hv₂ (e.injective.ne_iff.mp hab) (e.injective.ne_iff.mp ha'b')
    · intro h u₁ hu₁ v₁ hv₁ u₂ hu₂ v₂ hv₂ h₁ h₂
      simpa only [skel2_comp_equiv] using h (e u₁) (mem_map_of_mem _ hu₁) (e v₁)
        (mem_map_of_mem _ hv₁) (e u₂) (mem_map_of_mem _ hu₂) (e v₂) (mem_map_of_mem _ hv₂)
        (e.injective.ne h₁) (e.injective.ne h₂)
  rw [designGood_iff, designGood_iff, List.length_map]
  exact or_congr ⟨fun h w => by
      simpa only [e.apply_symm_apply] using (hcard (e.symm w)).symm.trans_le (h (e.symm w)),
      fun h u => by rw [hcard]; exact h (e u)⟩
    (and_congr_right fun _ => ⟨fun ⟨u, hu, hnc⟩ => ⟨e u, hcard u ▸ hu, (hclq u).not.mp hnc⟩,
      fun ⟨w, hw, hnc⟩ => ⟨e.symm w, by simpa only [hcard, e.apply_symm_apply] using hw,
        by simpa only [hclq, e.apply_symm_apply] using hnc⟩⟩)

/-- Exact `Equiv.Perm` relabeling canonicity of `DesignGood`. -/
@[simp]
theorem designGood_relabel_iff [Fintype V] [DecidableEq α] (c : (Fin k → V) → α) (t : ℕ)
    (π : Equiv.Perm V) (x : List V) :
    DesignGood (fun y => c (⇑π.symm ∘ y)) t (x.map π) ↔ DesignGood c t x := by
  have h := designGood_comp_equiv_iff c t π.symm (x.map π)
  have hx : (x.map π).map π.symm = x := by
    rw [List.map_map]
    exact List.map_id'' (fun v => π.symm_apply_apply v) x
  rwa [hx] at h

private theorem swap_comp_pad1 [DecidableEq V] {u v : V} {xs : List V}
    (hxs : ∀ a ∈ xs, a ≠ u ∧ a ≠ v) (a : V) :
    ⇑(Equiv.swap u v) ∘ pad1 k xs a = pad1 k xs (Equiv.swap u v a) := funext fun i => by
  by_cases hi : i.val < xs.length
  · rw [comp_apply, pad1_lt _ _ _ hi, pad1_lt _ _ _ hi]
    exact Equiv.swap_apply_of_ne_of_ne (hxs _ (List.getElem_mem hi)).1
      (hxs _ (List.getElem_mem hi)).2
  · rw [comp_apply, pad1_ge _ _ _ (Nat.le_of_not_lt hi), pad1_ge _ _ _ (Nat.le_of_not_lt hi)]

private theorem swap_comp_pad2 [DecidableEq V] {u v : V} {xs : List V}
    (hxs : ∀ a ∈ xs, a ≠ u ∧ a ≠ v) :
    ⇑(Equiv.swap u v) ∘ pad2 k xs u v = pad2 k xs v u := funext fun i => by
  by_cases hi : i.val < xs.length
  · rw [comp_apply, pad2_lt _ _ _ _ hi, pad2_lt _ _ _ _ hi]
    exact Equiv.swap_apply_of_ne_of_ne (hxs _ (List.getElem_mem hi)).1
      (hxs _ (List.getElem_mem hi)).2
  · by_cases hi' : i.val = xs.length
    · rw [comp_apply, pad2_eq _ _ _ _ hi', pad2_eq _ _ _ _ hi', Equiv.swap_apply_left]
    · rw [comp_apply, pad2_gt _ _ _ _ (by omega), pad2_gt _ _ _ _ (by omega),
        Equiv.swap_apply_right]

/-- If `u` and `v` have equal individualized `1`-skeleton colors for every list of `< k` points
outside `{u, v}` and symmetric individualized `2`-skeleton colors for every list of `≤ k - 2`
points outside `{u, v}`, then `u` and `v` are `k`-ary twins. -/
theorem isTwin_of_skel_eq [DecidableEq V] {c : (Fin k → V) → α} (hc : IsConfig c) {u v : V}
    (h1 : ∀ xs : List V, xs.length < k → u ∉ xs → v ∉ xs → skel1 c xs u = skel1 c xs v)
    (h2 : ∀ xs : List V, xs.length + 2 ≤ k → u ∉ xs → v ∉ xs →
      skel2 c xs u v = skel2 c xs v u) : IsTwin c u v := by
  by_cases huv : u = v
  · exact huv ▸ IsTwin.refl c u
  refine isTwin_iff.mpr fun w => ?_
  set F := (univ.image w).filter fun a => a ≠ u ∧ a ≠ v
  set xs := F.toList
  have hxs_mem (a : V) : a ∈ xs ↔ a ∈ univ.image w ∧ a ≠ u ∧ a ≠ v := by simp [xs, F]
  have hxs_ne (a : V) (ha : a ∈ xs) : a ≠ u ∧ a ≠ v := ((hxs_mem a).mp ha).2
  have hux : u ∉ xs := fun h => (hxs_ne u h).1 rfl
  have hvx : v ∉ xs := fun h => (hxs_ne v h).2 rfl
  have himg : (univ.image w).card ≤ k := card_image_le.trans (by simp)
  have hlen : xs.length = F.card := Finset.length_toList F
  have hcomp (ŵ : Fin k → V) (hŵ : ∀ i, ∃ j, ŵ j = w i)
      (heq : c (⇑(Equiv.swap u v) ∘ ŵ) = c ŵ) : c (⇑(Equiv.swap u v) ∘ w) = c w := by
    choose σ hσ using hŵ
    exact (show w = ŵ ∘ σ from funext fun i => (hσ i).symm) ▸ hc.comp heq σ
  have hsingle (a b : V) (hab : (a = u ∧ b = v) ∨ (a = v ∧ b = u)) (ha : a ∈ univ.image w)
      (hb : b ∉ univ.image w) (heq : xs.length < k → skel1 c xs b = skel1 c xs a) :
      c (⇑(Equiv.swap u v) ∘ w) = c w := by
    have hswap : Equiv.swap u v a = b :=
      hab.elim (fun ⟨h1, h2⟩ => by simp [h1, h2]) fun ⟨h1, h2⟩ => by simp [h1, h2]
    have hanF : a ∉ F := fun h =>
      hab.elim (fun ⟨h1, _⟩ => (mem_filter.mp h).2.1 h1) fun ⟨h1, _⟩ => (mem_filter.mp h).2.2 h1
    have hcard : xs.length + 1 ≤ k := by
      have hs : insert a F ⊆ univ.image w := insert_subset ha (filter_subset _ _)
      finset_card
    refine hcomp (pad1 k xs a) (fun i => ?_) (by
      rw [swap_comp_pad1 hxs_ne a, hswap]
      exact (skel1_apply c xs b).symm.trans ((heq (by omega)).trans (skel1_apply c xs a)))
    by_cases hia : w i = a
    · exact ⟨⟨xs.length, by omega⟩, by rw [pad1_ge _ _ _ le_rfl, hia]⟩
    · have hib : w i ≠ b := fun e => hb (e ▸ mem_image_of_mem w (mem_univ i))
      have hj := List.idxOf_lt_length_iff.mpr ((hxs_mem _).mpr ⟨mem_image_of_mem w (mem_univ i),
        hab.elim (fun ⟨h1, h2⟩ => ⟨h1 ▸ hia, h2 ▸ hib⟩) fun ⟨h1, h2⟩ => ⟨h2 ▸ hib, h1 ▸ hia⟩⟩)
      exact ⟨⟨xs.idxOf (w i), by omega⟩, by rw [pad1_lt _ _ _ hj, List.getElem_idxOf hj]⟩
  by_cases hui : u ∈ univ.image w <;> by_cases hvi : v ∈ univ.image w
  · have hcard : xs.length + 2 ≤ k := by
      have hs : insert u (insert v F) ⊆ univ.image w :=
        insert_subset hui (insert_subset hvi (filter_subset _ _))
      have huF : u ∉ insert v F := by simp [F, huv]
      have hvF : v ∉ F := by simp [F]
      finset_card
    refine hcomp (pad2 k xs u v) (fun i => ?_) (by
      rw [swap_comp_pad2 hxs_ne]
      exact (skel2_apply c xs v u).symm.trans ((h2 xs hcard hux hvx).symm.trans
        (skel2_apply c xs u v)))
    by_cases hiu : w i = u
    · exact ⟨⟨xs.length, by omega⟩, by rw [pad2_eq _ _ _ _ rfl, hiu]⟩
    · by_cases hiv : w i = v
      · exact ⟨⟨xs.length + 1, by omega⟩, by rw [pad2_gt _ _ _ _ (Nat.lt_succ_self _), hiv]⟩
      · have hj := List.idxOf_lt_length_iff.mpr
          ((hxs_mem _).mpr ⟨mem_image_of_mem w (mem_univ i), hiu, hiv⟩)
        exact ⟨⟨xs.idxOf (w i), by omega⟩, by rw [pad2_lt _ _ _ _ hj, List.getElem_idxOf hj]⟩
  · exact hsingle u v (Or.inl ⟨rfl, rfl⟩) hui hvi fun hk' => (h1 xs hk' hux hvx).symm
  · exact hsingle v u (Or.inr ⟨rfl, rfl⟩) hvi hui fun hk' => h1 xs hk' hux hvx
  · exact congrArg c (funext fun i => Equiv.swap_apply_of_ne_of_ne
      (fun e => hui (e ▸ mem_image_of_mem w (mem_univ i)))
      fun e => hvi (e ▸ mem_image_of_mem w (mem_univ i)))

private theorem skel1_append_eq_of_large_clique [Fintype V] [DecidableEq α]
    {c : (Fin k → V) → α} (hc : IsCoherent c) {t : ℕ} (ht : Fintype.card V ≤ 2 * t + 1)
    {y : List V} (hy : y.length + 2 ≤ k) (z : V) {u' a b : V}
    (hu' : t < (cls1 c y u').card) (hcl : IsClique (skel2 c y) (cls1 c y u'))
    (ha : a ∈ cls1 c y u') (hb : b ∈ cls1 c y u') (haz : a ≠ z) (hbz : b ≠ z) :
    skel1 c (y ++ [z]) a = skel1 c (y ++ [z]) b := by
  classical
  have hc2 := isCoherent2_skel2 hc hy
  have hfib : fiber (skel2 c y) (skel1 c y u') = cls1 c y u' :=
    Finset.ext fun w => by simp [mem_fiber, mem_cls1, skel2_self]
  have htwin : IsTwin2 (skel2 c y) a b :=
    isTwin2_of_large_clique hc2 (κ := skel1 c y u') (by rw [hfib]; omega) (hfib ▸ hcl)
      (by rw [skel2_self]; exact mem_cls1.mp ha) (by rw [skel2_self]; exact mem_cls1.mp hb)
  rw [skel1_append, skel1_append]
  have htw := isTwin2_iff.mp htwin z a
  rw [Equiv.swap_apply_of_ne_of_ne haz.symm hbz.symm, Equiv.swap_apply_left] at htw
  exact htw.symm

/-- When a dominant `cls1` class at `y` is a clique in `skel2 c y`, individualizing a single
vertex `z` shrinks any dominant class at `y ++ [z]` to `(cls1 c y u').erase z`. -/
theorem cls1_append_eq_erase [Fintype V] [DecidableEq V] [DecidableEq α]
    {c : (Fin k → V) → α} (hc : IsCoherent c) {t : ℕ} (ht : Fintype.card V ≤ 2 * t + 1)
    (ht1 : 1 ≤ t) {y : List V} (hy : y.length + 2 ≤ k) (z : V) {u' u : V}
    (hu' : t < (cls1 c y u').card) (hcl : IsClique (skel2 c y) (cls1 c y u'))
    (hu : t < (cls1 c (y ++ [z]) u).card) :
    cls1 c (y ++ [z]) u = (cls1 c y u').erase z := by
  set Dy := cls1 c y u'
  set Dx := cls1 c (y ++ [z]) u
  have hsub : Dx ⊆ Dy := fun w hw => by
    have hmeet : (Dx ∩ Dy).Nonempty := by
      rw [← card_pos]
      have h1 := card_union_add_card_inter Dx Dy
      have h2 : (Dx ∪ Dy).card ≤ Fintype.card V := card_le_univ _
      omega
    obtain ⟨a, ha⟩ := hmeet
    obtain ⟨hax, hay⟩ := mem_inter.mp ha
    exact mem_cls1.mpr <|
      (skel1_refine hc.toIsConfig hy z ((mem_cls1.mp hw).trans (mem_cls1.mp hax).symm)).trans
        (mem_cls1.mp hay)
  have hzx : z ∉ Dx := fun hz => by
    obtain ⟨w, hw, hwz⟩ := exists_mem_ne (show 1 < Dx.card by omega) z
    exact skel1_append_ne hc.toIsConfig hy hwz ((mem_cls1.mp hz).trans (mem_cls1.mp hw).symm)
  obtain ⟨w₀, hw₀⟩ : Dx.Nonempty := card_pos.mp (by omega)
  have hw₀z : w₀ ≠ z := fun h => hzx (h ▸ hw₀)
  refine Finset.ext fun w => ?_
  rw [mem_erase]
  exact ⟨fun hw => ⟨fun h => hzx (h ▸ hw), hsub hw⟩, fun ⟨hwz, hw⟩ =>
    mem_cls1.mpr ((skel1_append_eq_of_large_clique hc ht hy z hu' hcl hw (hsub hw₀) hwz hw₀z).trans
      (mem_cls1.mp hw₀))⟩

/-- **Babai's Design Lemma (combinatorial core)** for every threshold `t` with `|V| ≤ 2 * t + 1`
(the existential/combinatorial core of [Babai2017GraphIsomorphism], Theorem 6.1.1, matching
Helfgott-Bajpai-Dona, Proposition 5.1; the algorithmic `n^{O(k)}` construction is not part of this
module): if `c` is a `k`-ary coherent configuration with `|V| ≤ 2 * t + 1` and no set of more than
`t` pairwise twins, then some list `x` of at most `k - 2` points (`x = []` when `k ≤ 2`) satisfies
`DesignGood c t x`. -/
theorem design_lemma [Fintype V] [DecidableEq V] [DecidableEq α] {t : ℕ}
    {c : (Fin k → V) → α} (hc : IsCoherent c) (ht : Fintype.card V ≤ 2 * t + 1)
    (htw : ∀ T : Finset V, (∀ u ∈ T, ∀ v ∈ T, IsTwin c u v) → T.card ≤ t) :
    ∃ x : List V, x.length ≤ k - 2 ∧ DesignGood c t x := by
  by_contra hcon
  have hdom (x : List V) (hx : x.length ≤ k - 2) : ∃ u, t < (cls1 c x u).card := by
    by_contra h
    push Not at h
    exact hcon ⟨x, hx, designGood_iff.mpr (Or.inl h)⟩
  have hcl (x : List V) (hx : x.length + 2 ≤ k) (u : V) (hu : t < (cls1 c x u).card) :
      IsClique (skel2 c x) (cls1 c x u) := by
    by_contra h
    exact hcon ⟨x, by omega, designGood_iff.mpr (Or.inr ⟨hx, u, hu, h⟩)⟩
  obtain ⟨u₀, hu₀⟩ := hdom [] (Nat.zero_le _)
  have ht1 : 1 ≤ t := by
    have := htw {u₀} fun u hu v hv => by
      rw [mem_singleton.mp hu, mem_singleton.mp hv]
      exact IsTwin.refl c u₀
    simpa using this
  set C := cls1 c [] u₀
  have hmain (x : List V) : x.length ≤ k - 2 → ∀ u, t < (cls1 c x u).card →
      cls1 c x u = C \ x.toFinset := by
    induction x using List.reverseRecOn with
    | nil =>
      intro _ u hu
      simpa using cls1_eq_of_lt_card ht hu hu₀
    | append_singleton y z ih =>
      intro hx u hu
      have hy : y.length + 2 ≤ k := by
        simp only [List.length_append, List.length_singleton] at hx
        omega
      obtain ⟨u', hu'⟩ := hdom y (by omega)
      rw [cls1_append_eq_erase hc ht ht1 hy z hu' (hcl y hy u' hu') hu, ih (by omega) u' hu']
      refine Finset.ext fun w => ?_
      simp only [mem_erase, mem_sdiff, List.mem_toFinset, List.mem_append, List.mem_singleton]
      tauto
  have hmem (ys : List V) (hys : ys.length ≤ k - 2) {w u' : V} (hwC : w ∈ C) (hw : w ∉ ys)
      (hu' : t < (cls1 c ys u').card) : w ∈ cls1 c ys u' := by
    rw [hmain ys hys u' hu']
    simp [hwC, hw]
  have hCtw : ∀ u ∈ C, ∀ v ∈ C, IsTwin c u v := fun u hu v hv =>
    isTwin_of_skel_eq hc.toIsConfig
      (fun xs hxs hux hvx => by
        by_cases hle : xs.length ≤ k - 2
        · obtain ⟨u', hu'⟩ := hdom xs hle
          exact (mem_cls1.mp (hmem xs hle hu hux hu')).trans
            (mem_cls1.mp (hmem xs hle hv hvx hu')).symm
        · cases xs using List.reverseRecOn with
          | nil => exact absurd (Nat.zero_le _) hle
          | append_singleton y z =>
            simp only [List.length_append, List.length_singleton, List.mem_append,
              List.mem_singleton, not_or] at hxs hle hux hvx
            have hy : y.length + 2 ≤ k := by omega
            obtain ⟨u', hu'⟩ := hdom y (by omega)
            exact skel1_append_eq_of_large_clique hc ht hy z hu' (hcl y hy u' hu')
              (hmem y (by omega) hu hux.1 hu') (hmem y (by omega) hv hvx.1 hu') hux.2 hvx.2)
      (fun xs hxs hux hvx => by
        by_cases huv : u = v
        · exact huv ▸ rfl
        obtain ⟨u', hu'⟩ := hdom xs (by omega)
        exact (hcl xs hxs u' hu').symm (hmem xs (by omega) hu hux hu')
          (hmem xs (by omega) hv hvx hu') huv)
  exact absurd (htw C hCtw) (not_le.mpr hu₀)

end DesignLemma

/-! ### Admissible colored `t`-partitions and permutation canonicity -/

section ColoredPartitions

variable {V α : Type*}

/-- A colored partition of a finite vertex set: a vertex coloring `col` together with a block map
`blk` assigning each vertex its containing block. -/
@[ext] structure ColoredPartition (V α : Type*) where
  /-- Vertex color assigned to each point. -/
  col : V → α
  /-- Block containing each point. -/
  blk : V → Finset V

/-- **An admissible colored `t`-partition of `S`** (Babai, Definition 5.1.1): the blocks partition
`S`, colors are constant on blocks, equal-color blocks have equal size, singleton blocks are
singleton color classes, and every block has at most `t` points. -/
structure IsColoredPartition (S : Finset V) (t : ℕ) (p : ColoredPartition V α) : Prop where
  /-- Every point of `S` belongs to its own block. -/
  mem_blk : ∀ v ∈ S, v ∈ p.blk v
  /-- Every block of a point in `S` is contained in `S`. -/
  blk_sub : ∀ v ∈ S, p.blk v ⊆ S
  /-- Points in the same block determine the same block. -/
  blk_eq : ∀ v ∈ S, ∀ w ∈ p.blk v, p.blk w = p.blk v
  /-- Colors are constant on blocks. -/
  col_eq : ∀ v ∈ S, ∀ w ∈ p.blk v, p.col w = p.col v
  /-- Blocks of the same color have the same cardinality. -/
  card_eq : ∀ v ∈ S, ∀ w ∈ S, p.col v = p.col w → (p.blk v).card = (p.blk w).card
  /-- Admissibility: a singleton block is an entire color class. -/
  admissible : ∀ v ∈ S, (p.blk v).card = 1 → ∀ w ∈ S, p.col w = p.col v → w = v
  /-- Size bound: every block has at most `t` points. -/
  card_le : ∀ v ∈ S, (p.blk v).card ≤ t

/-- Relabel a colored partition by a permutation `π : Equiv.Perm V`. -/
def ColoredPartition.relabel (π : Equiv.Perm V) (p : ColoredPartition V α) :
    ColoredPartition V α where
  col v := p.col (π.symm v)
  blk v := (p.blk (π.symm v)).map π.toEmbedding

/-- Evaluating the color of a relabeled colored partition. -/
@[simp, scoped grind =]
theorem ColoredPartition.relabel_col (π : Equiv.Perm V) (p : ColoredPartition V α) (v : V) :
    (p.relabel π).col v = p.col (π.symm v) := by rw [ColoredPartition.relabel]

/-- Evaluating the block of a relabeled colored partition. -/
@[simp, scoped grind =]
theorem ColoredPartition.relabel_blk (π : Equiv.Perm V) (p : ColoredPartition V α) (v : V) :
    (p.relabel π).blk v = (p.blk (π.symm v)).map π.toEmbedding := by rw [ColoredPartition.relabel]

/-- Relabeling by the identity permutation is the identity. -/
@[simp, scoped grind =]
theorem ColoredPartition.relabel_one (p : ColoredPartition V α) : p.relabel 1 = p :=
  ColoredPartition.ext (funext fun _ => rfl) (funext fun v => Finset.ext fun a => by
    simp [ColoredPartition.relabel, Equiv.Perm.one_def])

/-- Relabeling is compatible with permutation composition. -/
theorem ColoredPartition.relabel_mul (π σ : Equiv.Perm V) (p : ColoredPartition V α) :
    p.relabel (π * σ) = (p.relabel σ).relabel π :=
  ColoredPartition.ext (funext fun _ => rfl) (funext fun v => Finset.ext fun a => by
    simp only [ColoredPartition.relabel, mem_map, Equiv.coe_toEmbedding]
    exact ⟨fun ⟨b, hb, hba⟩ => ⟨σ b, ⟨b, hb, rfl⟩, hba⟩,
      fun ⟨_, ⟨b, hb, rfl⟩, hba⟩ => ⟨b, hb, hba⟩⟩)

/-- `IsColoredPartition` is preserved by permutation relabeling. -/
theorem isColoredPartition_relabel_iff {S : Finset V} {t : ℕ} (π : Equiv.Perm V)
    (p : ColoredPartition V α) :
    IsColoredPartition (S.map π.toEmbedding) t (p.relabel π) ↔ IsColoredPartition S t p := by
  have hfwd : ∀ (T : Finset V) (σ : Equiv.Perm V) (q : ColoredPartition V α),
      IsColoredPartition T t q → IsColoredPartition (T.map σ.toEmbedding) t (q.relabel σ) := by
    intro T σ q h
    refine ⟨fun v hv => ?_, fun v hv w hw => ?_, fun v hv w hw => ?_, fun v hv w hw => ?_,
      fun v hv w hw he => ?_, fun v hv h1 w hw he => ?_, fun v hv => ?_⟩
    · obtain ⟨u, hu, rfl⟩ := mem_map.mp hv
      simpa only [ColoredPartition.relabel_blk, Equiv.coe_toEmbedding, σ.symm_apply_apply] using
        mem_map_of_mem σ.toEmbedding (h.mem_blk u hu)
    · obtain ⟨u, hu, rfl⟩ := mem_map.mp hv
      simp only [ColoredPartition.relabel_blk, Equiv.coe_toEmbedding, σ.symm_apply_apply,
        mem_map] at hw
      obtain ⟨z, hz, rfl⟩ := hw
      exact mem_map_of_mem σ.toEmbedding (h.blk_sub u hu hz)
    · obtain ⟨u, hu, rfl⟩ := mem_map.mp hv
      simp only [ColoredPartition.relabel_blk, Equiv.coe_toEmbedding, σ.symm_apply_apply,
        mem_map] at hw ⊢
      obtain ⟨z, hz, rfl⟩ := hw
      rw [σ.symm_apply_apply, h.blk_eq u hu z hz]
    · obtain ⟨u, hu, rfl⟩ := mem_map.mp hv
      simp only [ColoredPartition.relabel_blk, Equiv.coe_toEmbedding, σ.symm_apply_apply,
        mem_map] at hw
      obtain ⟨z, hz, rfl⟩ := hw
      simpa only [ColoredPartition.relabel_col, Equiv.coe_toEmbedding, σ.symm_apply_apply] using
        h.col_eq u hu z hz
    · obtain ⟨u, hu, rfl⟩ := mem_map.mp hv
      obtain ⟨z, hz, rfl⟩ := mem_map.mp hw
      simp only [ColoredPartition.relabel_col, Equiv.coe_toEmbedding, σ.symm_apply_apply] at he
      simpa only [ColoredPartition.relabel_blk, Equiv.coe_toEmbedding, σ.symm_apply_apply,
        card_map] using h.card_eq u hu z hz he
    · obtain ⟨u, hu, rfl⟩ := mem_map.mp hv
      obtain ⟨z, hz, rfl⟩ := mem_map.mp hw
      simp only [ColoredPartition.relabel_blk, ColoredPartition.relabel_col,
        Equiv.coe_toEmbedding, σ.symm_apply_apply, card_map] at h1 he
      exact congrArg σ (h.admissible u hu h1 z hz he)
    · obtain ⟨u, hu, rfl⟩ := mem_map.mp hv
      simpa only [ColoredPartition.relabel_blk, Equiv.coe_toEmbedding, σ.symm_apply_apply,
        card_map] using h.card_le u hu
  refine ⟨fun h => ?_, hfwd S π p⟩
  have hback := hfwd (S.map π.toEmbedding) π.symm (p.relabel π) h
  have hS : (S.map π.toEmbedding).map π.symm.toEmbedding = S := by
    rw [Finset.map_map]
    exact Finset.ext fun x => by simp
  have hp : (p.relabel π).relabel π.symm = p := by
    rw [← ColoredPartition.relabel_mul]
    have hmul : π.symm * π = 1 := Equiv.Perm.inv_def π ▸ inv_mul_cancel π
    rw [hmul, ColoredPartition.relabel_one]
  rwa [hS, hp] at hback

/-- The colored partition of `S` whose blocks are the color classes of `f`. -/
def ColoredPartition.ofColoring [DecidableEq α] (S : Finset V) (f : V → α) :
    ColoredPartition V α where
  col := f
  blk v := S.filter fun w => f w = f v

/-- Unfolding `ColoredPartition.ofColoring` on colors. -/
@[simp, scoped grind =]
theorem ColoredPartition.ofColoring_col [DecidableEq α] (S : Finset V) (f : V → α) (v : V) :
    (ColoredPartition.ofColoring S f).col v = f v := by rw [ColoredPartition.ofColoring]

/-- Unfolding `ColoredPartition.ofColoring` on blocks. -/
@[simp, scoped grind =]
theorem ColoredPartition.ofColoring_blk [DecidableEq α] (S : Finset V) (f : V → α) (v : V) :
    (ColoredPartition.ofColoring S f).blk v = S.filter fun w => f w = f v := by
  rw [ColoredPartition.ofColoring]

/-- `ColoredPartition.ofColoring` is an admissible colored `t`-partition whenever every color
class on `S` has cardinality at most `t`. -/
theorem isColoredPartition_ofColoring [DecidableEq α] {S : Finset V} {t : ℕ} {f : V → α}
    (hcard : ∀ v ∈ S, (S.filter fun w => f w = f v).card ≤ t) :
    IsColoredPartition S t (ColoredPartition.ofColoring S f) where
  mem_blk v hv := mem_filter.mpr ⟨hv, rfl⟩
  blk_sub _ _ := filter_subset _ _
  blk_eq _ _ _ hw := filter_congr fun _ _ => by rw [(mem_filter.mp hw).2]
  col_eq _ _ _ hw := (mem_filter.mp hw).2
  card_eq _ _ _ _ he := by
    rw [ColoredPartition.ofColoring_col, ColoredPartition.ofColoring_col] at he
    exact congrArg card (filter_congr fun _ _ => by rw [he])
  admissible v hv h1 w hw he := by
    rw [ColoredPartition.ofColoring_col, ColoredPartition.ofColoring_col] at he
    obtain ⟨a, ha⟩ := card_eq_one.mp h1
    have hv' : v = a := mem_singleton.mp (ha ▸ mem_filter.mpr ⟨hv, rfl⟩)
    have hw' : w = a := mem_singleton.mp (ha ▸ mem_filter.mpr ⟨hw, he⟩)
    exact hw'.trans hv'.symm
  card_le := hcard

/-- Permutation relabeling commutes with `ColoredPartition.ofColoring`. -/
theorem ColoredPartition.ofColoring_relabel [DecidableEq α] (S : Finset V) (f : V → α)
    (π : Equiv.Perm V) :
    (ColoredPartition.ofColoring S f).relabel π =
      ColoredPartition.ofColoring (S.map π.toEmbedding) (fun v => f (π.symm v)) :=
  ColoredPartition.ext (funext fun _ => rfl) (funext fun v => Finset.ext fun w => by
    simp only [relabel_blk, ofColoring_blk, mem_map, mem_filter, Equiv.coe_toEmbedding]
    exact ⟨fun ⟨z, ⟨hz, hfz⟩, hzw⟩ => ⟨⟨z, hz, hzw⟩, by rwa [← hzw, π.symm_apply_apply]⟩,
      fun ⟨⟨z, hz, hzw⟩, hfw⟩ => ⟨z, ⟨hz, by rwa [← hzw, π.symm_apply_apply] at hfw⟩, hzw⟩⟩)

/-- Equivariance of `colorComp` under vertex permutations. -/
theorem colorComp_relabel [DecidableEq V] [DecidableEq α] (S : Finset V) (c : V → V → α)
    (r : α) (π : Equiv.Perm V) (x : V) :
    colorComp (S.map π.toEmbedding) (fun a b => c (π.symm a) (π.symm b)) r (π x) =
      (colorComp S c r x).map π.toEmbedding := by
  refine Finset.ext fun y => ?_
  simp only [mem_colorComp, mem_map, Equiv.coe_toEmbedding]
  have hadj (a b : V) :
      ColorAdj (S.map π.toEmbedding) (fun u v => c (π.symm u) (π.symm v)) r a b ↔
        ColorAdj S c r (π.symm a) (π.symm b) := by
    simp only [colorAdj_iff, mem_map, Equiv.coe_toEmbedding]
    constructor
    · rintro ⟨⟨a', ha', hae⟩, ⟨b', hb', hbe⟩, hcol⟩
      rw [← hae, ← hbe, π.symm_apply_apply, π.symm_apply_apply] at hcol ⊢
      exact ⟨ha', hb', hcol⟩
    · rintro ⟨ha, hb, hcol⟩
      exact ⟨⟨π.symm a, ha, π.apply_symm_apply a⟩, ⟨π.symm b, hb, π.apply_symm_apply b⟩, hcol⟩
  constructor
  · rintro ⟨⟨z, hz, hzx⟩, hreach⟩
    have hxS : x ∈ S := (π.injective hzx) ▸ hz
    refine ⟨π.symm y, ⟨hxS, ?_⟩, π.apply_symm_apply y⟩
    simpa only [Function.onFun, π.symm_apply_apply] using
      hreach.lift π.symm fun a b hab => (hadj a b).mp hab
  · rintro ⟨z, ⟨hxS, hreach⟩, rfl⟩
    refine ⟨⟨x, hxS, rfl⟩, ?_⟩
    exact hreach.lift π fun a b hab =>
      (hadj (π a) (π b)).mpr (by simpa only [π.symm_apply_apply] using hab)

/-- The colored partition splitting a single `f`-color class `C` into its `colorComp C c r`
blocks while keeping all other `f`-color classes intact. -/
def ColoredPartition.ofColorComp [DecidableEq V] [DecidableEq α] (S C : Finset V) (c : V → V → α)
    (r : α) (f : V → α) : ColoredPartition V α where
  col := f
  blk v := if v ∈ C then colorComp C c r v else S.filter fun w => f w = f v

/-- Unfolding `ColoredPartition.ofColorComp` on colors. -/
@[simp, scoped grind =]
theorem ColoredPartition.ofColorComp_col [DecidableEq V] [DecidableEq α] (S C : Finset V)
    (c : V → V → α) (r : α) (f : V → α) (v : V) :
    (ColoredPartition.ofColorComp S C c r f).col v = f v := by rw [ColoredPartition.ofColorComp]

/-- Unfolding `ColoredPartition.ofColorComp` on blocks. -/
@[simp, scoped grind =]
theorem ColoredPartition.ofColorComp_blk [DecidableEq V] [DecidableEq α] (S C : Finset V)
    (c : V → V → α) (r : α) (f : V → α) (v : V) :
    (ColoredPartition.ofColorComp S C c r f).blk v =
      if v ∈ C then colorComp C c r v else S.filter fun w => f w = f v := by
  rw [ColoredPartition.ofColorComp]

/-- Splitting a dominant homogeneous coherent fiber `C` along a disconnected off-diagonal color
`r` produces an admissible colored `t`-partition of `S`. -/
theorem isColoredPartition_ofColorComp [DecidableEq V] [DecidableEq α] {S C : Finset V}
    {c : V → V → α} {r : α} {f : V → α} {t : ℕ} (hCS : C ⊆ S) (hSt : S.card ≤ 2 * t + 1)
    (hCt : t < C.card) (hCfib : ∃ κ, ∀ v ∈ S, v ∈ C ↔ f v = κ)
    (hc : IsCoh2On C c) (hh : IsHomog C c) (hr : r ∈ offCols C c)
    (hdisc : ∃ w ∈ C, colorComp C c r w ≠ C) :
    IsColoredPartition S t (ColoredPartition.ofColorComp S C c r f) := by
  obtain ⟨κ, hκ⟩ := hCfib
  obtain ⟨w₀, hw₀, hw₀ne⟩ := hdisc
  have hcomp_ne (v : V) (hv : v ∈ C) : colorComp C c r v ≠ C := fun heq => by
    have hcard := hc.card_colorComp_eq hh r hv hw₀
    rw [heq] at hcard
    exact hw₀ne (eq_of_subset_of_card_le (colorComp_subset C c r w₀) hcard.le)
  refine ⟨fun v hv => ?_, fun v hv => ?_, fun v hv w hw => ?_, fun v hv w hw => ?_,
    fun v hv w hw he => ?_, fun v hv h1 w hw he => ?_, fun v hv => ?_⟩
  · simp only [ColoredPartition.ofColorComp_blk]
    split_ifs with hvC
    · exact self_mem_colorComp hvC
    · exact mem_filter.mpr ⟨hv, rfl⟩
  · simp only [ColoredPartition.ofColorComp_blk]
    split_ifs with hvC
    · exact (colorComp_subset C c r v).trans hCS
    · exact filter_subset _ _
  · simp only [ColoredPartition.ofColorComp_blk] at hw ⊢
    split_ifs at hw with hvC
    · have hwC := colorComp_subset C c r v hw
      rw [ite_eq_left hvC, ite_eq_left hwC, colorComp_eq_of_mem hw]
    · obtain ⟨hwS, hfw⟩ := mem_filter.mp hw
      have hwC : w ∉ C := fun h => hvC ((hκ v hv).mpr (hfw.symm.trans ((hκ w hwS).mp h)))
      rw [ite_eq_right hvC, ite_eq_right hwC]
      exact filter_congr fun _ _ => by rw [hfw]
  · simp only [ColoredPartition.ofColorComp_col, ColoredPartition.ofColorComp_blk] at hw ⊢
    split_ifs at hw with hvC
    · exact ((hκ w (hCS (colorComp_subset C c r v hw))).mp (colorComp_subset C c r v hw)).trans
        ((hκ v hv).mp hvC).symm
    · exact (mem_filter.mp hw).2
  · simp only [ColoredPartition.ofColorComp_col, ColoredPartition.ofColorComp_blk] at he ⊢
    by_cases hvC : v ∈ C
    · have hwC : w ∈ C := (hκ w hw).mpr (he.symm.trans ((hκ v hv).mp hvC))
      rw [ite_eq_left hvC, ite_eq_left hwC]
      exact hc.card_colorComp_eq hh r hvC hwC
    · have hwC : w ∉ C := fun h => hvC ((hκ v hv).mpr (he.trans ((hκ w hw).mp h)))
      rw [ite_eq_right hvC, ite_eq_right hwC]
      exact congrArg card (filter_congr fun _ _ => by rw [he])
  · simp only [ColoredPartition.ofColorComp_col, ColoredPartition.ofColorComp_blk] at h1 he
    by_cases hvC : v ∈ C
    · rw [ite_eq_left hvC] at h1
      have := hc.two_le_card_colorComp hh hr hvC
      omega
    · rw [ite_eq_right hvC] at h1
      obtain ⟨a, ha⟩ := card_eq_one.mp h1
      have hv' : v = a := mem_singleton.mp (ha ▸ mem_filter.mpr ⟨hv, rfl⟩)
      have hw' : w = a := mem_singleton.mp (ha ▸ mem_filter.mpr ⟨hw, he⟩)
      exact hw'.trans hv'.symm
  · simp only [ColoredPartition.ofColorComp_blk]
    split_ifs with hvC
    · have hhalf := hc.two_mul_card_colorComp_le hh r (hcomp_ne v hvC)
      have hCS_card := card_le_card hCS
      omega
    · have hdisj : Disjoint C (S.filter fun w => f w = f v) :=
        disjoint_left.mpr fun z hzC hzf =>
          hvC ((hκ v hv).mpr ((mem_filter.mp hzf).2.symm.trans ((hκ z (hCS hzC)).mp hzC)))
      have hsub := union_subset hCS (filter_subset (fun w => f w = f v) S)
      finset_card

/-- Permutation relabeling commutes with `ColoredPartition.ofColorComp`. -/
theorem ColoredPartition.ofColorComp_relabel [DecidableEq V] [DecidableEq α] (S C : Finset V)
    (c : V → V → α) (r : α) (f : V → α) (π : Equiv.Perm V) :
    (ColoredPartition.ofColorComp S C c r f).relabel π =
      ColoredPartition.ofColorComp (S.map π.toEmbedding) (C.map π.toEmbedding)
        (fun a b => c (π.symm a) (π.symm b)) r (fun v => f (π.symm v)) :=
  ColoredPartition.ext (funext fun _ => rfl) (funext fun v => by
    simp only [relabel_blk, ofColorComp_blk]
    by_cases hv : π.symm v ∈ C
    · have hv' : v ∈ C.map π.toEmbedding :=
        mem_map.mpr ⟨π.symm v, hv, π.apply_symm_apply v⟩
      rw [ite_eq_left hv, ite_eq_left hv']
      simpa only [π.apply_symm_apply] using (colorComp_relabel C c r π (π.symm v)).symm
    · have hv' : v ∉ C.map π.toEmbedding := fun h => by
        obtain ⟨u, hu, huv⟩ := mem_map.mp h
        exact hv ((π.symm_apply_eq.mpr huv.symm) ▸ hu)
      rw [ite_eq_right hv, ite_eq_right hv']
      refine Finset.ext fun w => ?_
      simp only [mem_map, mem_filter, Equiv.coe_toEmbedding]
      exact ⟨fun ⟨z, ⟨hz, hfz⟩, hzw⟩ => ⟨⟨z, hz, hzw⟩, by rwa [← hzw, π.symm_apply_apply]⟩,
        fun ⟨⟨z, hz, hzw⟩, hfw⟩ => ⟨z, ⟨hz, by rwa [← hzw, π.symm_apply_apply] at hfw⟩, hzw⟩⟩)

end ColoredPartitions

/-! ### Structural dichotomy, classical (`k = 2`) specialization, and Johnson relabeling -/

section DichotomyAndClassical

variable {V R α : Type*} {k : ℕ}

/-- Every diagonal fiber of a classical coherent configuration is coherent on itself. -/
theorem IsCoherent2.isCoh2On_fiber [Fintype V] [DecidableEq α] {c : V → V → α}
    (hc : IsCoherent2 c) (κ : α) : IsCoh2On (fiber c κ) c :=
  hc.isCoh2On_univ.subset (subset_univ _) fun _ ha _ _ e =>
    mem_fiber.mpr (e.symm.trans (mem_fiber.mp ha))

/-- Every diagonal fiber of a binary coloring is homogeneous. -/
theorem isHomog_fiber [Fintype V] [DecidableEq α] (c : V → V → α) (κ : α) :
    IsHomog (fiber c κ) c :=
  isHomog_iff.mpr fun _ ha _ hb => (mem_fiber.mp ha).trans (mem_fiber.mp hb).symm

/-- **Design Lemma structural dichotomy**: for any `k`-ary coherent configuration with
`|V| ≤ 2 * t + 1` and no set of `> t` pairwise twins, some list `x` of at most `k - 2` vertices
(`x = []` when `k ≤ 2`) yields either (a) an explicit admissible colored `t`-partition of `V`
(from `skel1 c x` or from a disconnected off-diagonal color on a dominant fiber `cls1 c x u`), or
(b) `x.length + 2 ≤ k` and a dominant fiber `C = cls1 c x u` (`t < C.card`) on which `skel2 c x`
is a uniprimitive classical coherent configuration. -/
theorem design_lemma_dichotomy [Fintype V] [DecidableEq V] [DecidableEq α] {t : ℕ}
    {c : (Fin k → V) → α} (hc : IsCoherent c) (ht : Fintype.card V ≤ 2 * t + 1)
    (htw : ∀ T : Finset V, (∀ u ∈ T, ∀ v ∈ T, IsTwin c u v) → T.card ≤ t) :
    ∃ x : List V, x.length ≤ k - 2 ∧
      ((IsColoredPartition univ t (ColoredPartition.ofColoring univ (skel1 c x)) ∨
        (x.length + 2 ≤ k ∧ ∃ u : V, t < (cls1 c x u).card ∧
          ∃ r ∈ offCols (cls1 c x u) (skel2 c x),
            IsColoredPartition univ t
              (ColoredPartition.ofColorComp univ (cls1 c x u) (skel2 c x) r (skel1 c x)))) ∨
        (x.length + 2 ≤ k ∧ ∃ u : V, t < (cls1 c x u).card ∧
          IsCoh2On (cls1 c x u) (skel2 c x) ∧ IsUniprimitive (cls1 c x u) (skel2 c x))) := by
  obtain ⟨x, hx, hgood⟩ := design_lemma hc ht htw
  refine ⟨x, hx, ?_⟩
  rcases designGood_iff.mp hgood with hsmall | ⟨hx2, u, hu, hnc⟩
  · refine Or.inl (Or.inl (isColoredPartition_ofColoring fun v _ => ?_))
    have hcls : (univ.filter fun w => skel1 c x w = skel1 c x v) = cls1 c x v :=
      Finset.ext fun w => by simp [mem_cls1]
    rw [hcls]
    exact hsmall v
  · set C := cls1 c x u
    have hfib : fiber (skel2 c x) (skel1 c x u) = C :=
      Finset.ext fun w => by simp [C, mem_fiber, mem_cls1, skel2_self]
    have hc2 : IsCoh2On C (skel2 c x) :=
      hfib ▸ (isCoherent2_skel2 hc hx2).isCoh2On_fiber (skel1 c x u)
    have hh : IsHomog C (skel2 c x) := hfib ▸ isHomog_fiber (skel2 c x) (skel1 c x u)
    by_cases hprim : IsPrimitive C (skel2 c x)
    · exact Or.inr ⟨hx2, u, hu, hc2, ⟨hprim, hnc⟩⟩
    · rw [isPrimitive_iff_offCols] at hprim
      push Not at hprim
      obtain ⟨r, hr, a, ha, b, hb, hnr⟩ := hprim hh
      have hdisc : ∃ w ∈ C, colorComp C (skel2 c x) r w ≠ C :=
        ⟨a, ha, fun heq => hnr (mem_colorComp.mp (by rwa [heq])).2⟩
      exact Or.inl (Or.inr ⟨hx2, u, hu, r, hr,
        isColoredPartition_ofColorComp (subset_univ C) (by simpa using ht) hu
          ⟨skel1 c x u, fun v _ => mem_cls1⟩ hc2 hh hr hdisc⟩)

/-- Lift a binary coloring `c : V → V → α` to a `2`-ary tuple coloring `(Fin 2 → V) → α`. -/
def toTuple2 (c : V → V → α) (x : Fin 2 → V) : α := c (x 0) (x 1)

/-- Evaluating `toTuple2`. -/
@[simp, scoped grind =]
theorem toTuple2_apply (c : V → V → α) (x : Fin 2 → V) : toTuple2 c x = c (x 0) (x 1) := by
  rw [toTuple2]

/-- `skel1` of `toTuple2 c` at the empty list is the diagonal coloring. -/
@[simp, scoped grind =]
theorem skel1_toTuple2_nil (c : V → V → α) (u : V) : skel1 (toTuple2 c) [] u = c u u := by
  rw [skel1_apply, toTuple2_apply, pad1_ge _ _ _ (Nat.zero_le _), pad1_ge _ _ _ (Nat.zero_le _)]

/-- `skel1` of `toTuple2 c` at a singleton `[z]` is the row coloring `c z`. -/
@[simp, scoped grind =]
theorem skel1_toTuple2_singleton (c : V → V → α) (z u : V) :
    skel1 (toTuple2 c) [z] u = c z u := by
  rw [skel1_apply, toTuple2_apply, pad1_lt _ _ _ Nat.zero_lt_one, pad1_ge _ _ _ le_rfl]
  rfl

/-- `skel2` of `toTuple2 c` at the empty list recovers `c`. -/
@[simp, scoped grind =]
theorem skel2_toTuple2_nil (c : V → V → α) (u v : V) : skel2 (toTuple2 c) [] u v = c u v := by
  rw [skel2_apply, toTuple2_apply, pad2_eq _ _ _ _ rfl,
    pad2_gt _ _ _ _ (show ([] : List V).length < (1 : Fin 2).val from Nat.zero_lt_one)]

/-- `cls1` of `toTuple2 c` at the empty list is the diagonal fiber of `u`. -/
@[simp, scoped grind =]
theorem cls1_toTuple2_nil [Fintype V] [DecidableEq α] (c : V → V → α) (u : V) :
    cls1 (toTuple2 c) [] u = fiber c (c u u) :=
  Finset.ext fun w => by simp [mem_cls1, mem_fiber]

/-- `IsTwin` on `toTuple2 c` coincides with `IsTwin2 c`. -/
@[simp, scoped grind =]
theorem isTwin_toTuple2_iff [DecidableEq V] (c : V → V → α) (u v : V) :
    IsTwin (toTuple2 c) u v ↔ IsTwin2 c u v := by
  refine ⟨fun h => isTwin2_iff.mpr fun a b => ?_, fun h => isTwin_iff.mpr fun x =>
    isTwin2_iff.mp h (x 0) (x 1)⟩
  simpa only [toTuple2_apply, comp_apply, ↓reduceIte,
    show (1 : Fin 2) ≠ 0 by decide] using
      isTwin_iff.mp h (fun i : Fin 2 => if i = 0 then a else b)

/-- Every classical coherent configuration `IsCoherent2 c` lifts to a `2`-ary coherent
configuration `IsCoherent (toTuple2 c)`. -/
theorem isCoherent_toTuple2 [Finite V] {c : V → V → α} (hc : IsCoherent2 c) :
    IsCoherent (toTuple2 c) where
  eq_iff {x y} h i j := by
    fin_cases i <;> fin_cases j
    · simp
    · exact hc.diag_iff h
    · exact hc.diag_iff (hc.transpose_eq h)
    · simp
  comp {x y} h τ := by
    generalize h0 : τ 0 = a
    generalize h1 : τ 1 = b
    fin_cases a <;> fin_cases b
    · simp only [toTuple2_apply, comp_apply, h0, h1]; exact hc.left_diag_eq h
    · simp only [toTuple2_apply, comp_apply, h0, h1]; exact h
    · simp only [toTuple2_apply, comp_apply, h0, h1]; exact hc.transpose_eq h
    · simp only [toTuple2_apply, comp_apply, h0, h1]; exact hc.right_diag_eq h
  card_cvec_eq {x y} h r := by
    have hcard (w : Fin 2 → V) :
        Nat.card {z : V // cvec (toTuple2 c) w z = r} =
          Nat.card {z : V // c (w 0) z = r 1 ∧ c z (w 1) = r 0} :=
      Nat.card_congr <| Equiv.subtypeEquiv (.refl V) fun z => by
        simp only [Equiv.refl_apply]
        constructor
        · intro hz
          have h1 := congrFun hz 1
          have h0 := congrFun hz 0
          simp only [cvec_apply, toTuple2_apply] at h1 h0
          update_simp at h1 h0
          exact ⟨h1, h0⟩
        · rintro ⟨h1, h0⟩
          funext j
          fin_cases j
          · simp only [cvec_apply, toTuple2_apply, Fin.zero_eta]
            update_simp
            exact h0
          · simp only [cvec_apply, toTuple2_apply, Fin.mk_one]
            update_simp
            exact h1
    rw [hcard x, hcard y]
    exact hc.inter_card_eq h (r 1) (r 0)

/-- **Classical (`k = 2`) Design Lemma dichotomy**: for any classical coherent configuration `c`
with `|V| ≤ 2 * t + 1` and no set of `> t` pairwise `IsTwin2` twins, either `V` admits an
`Aut(c)`-canonical admissible colored `t`-partition (from its diagonal fibers or from a
disconnected off-diagonal color on a dominant diagonal fiber), or there is a dominant diagonal
fiber `C` (`t < C.card`) on which `c` is uniprimitive (`IsUniprimitive C c`). -/
theorem design_lemma_classical [Fintype V] [DecidableEq V] [DecidableEq α] {t : ℕ}
    {c : V → V → α} (hc : IsCoherent2 c) (ht : Fintype.card V ≤ 2 * t + 1)
    (htw : ∀ T : Finset V, (∀ u ∈ T, ∀ v ∈ T, IsTwin2 c u v) → T.card ≤ t) :
    (IsColoredPartition univ t (ColoredPartition.ofColoring univ fun v => c v v) ∨
      ∃ κ : α, t < (fiber c κ).card ∧ ∃ r ∈ offCols (fiber c κ) c,
        IsColoredPartition univ t
          (ColoredPartition.ofColorComp univ (fiber c κ) c r fun v => c v v)) ∨
      ∃ κ : α, t < (fiber c κ).card ∧ IsCoh2On (fiber c κ) c ∧ IsUniprimitive (fiber c κ) c := by
  have htw' : ∀ T : Finset V, (∀ u ∈ T, ∀ v ∈ T, IsTwin (toTuple2 c) u v) → T.card ≤ t :=
    fun T hT => htw T fun u hu v hv => (isTwin_toTuple2_iff c u v).mp (hT u hu v hv)
  obtain ⟨x, hxlen, hres⟩ := design_lemma_dichotomy (k := 2) (isCoherent_toTuple2 hc) ht htw'
  cases x with
  | cons _ _ => simp at hxlen
  | nil =>
    have hsk1 : skel1 (toTuple2 c) [] = fun v => c v v := funext (skel1_toTuple2_nil c)
    have hsk2 : skel2 (toTuple2 c) [] = c :=
      funext fun a => funext fun b => skel2_toTuple2_nil c a b
    rcases hres with (hcol | ⟨_, u, hu, r, hr, hcomp⟩) | ⟨_, u, hu, hcoh, hunip⟩
    · exact Or.inl (Or.inl (hsk1 ▸ hcol))
    · rw [cls1_toTuple2_nil] at hu hr hcomp
      rw [hsk2] at hr hcomp
      rw [hsk1] at hcomp
      exact Or.inl (Or.inr ⟨c u u, hu, r, hr, hcomp⟩)
    · rw [cls1_toTuple2_nil] at hu hcoh hunip
      rw [hsk2] at hcoh hunip
      exact Or.inr ⟨c u u, hu, hcoh, hunip⟩

/-- Relabeling a `JohnsonEmbedding` by a permutation `π : Equiv.Perm R`. -/
def JohnsonEmbedding.relabel {S : Finset R} {c : R → R → α} {m t : ℕ}
    (E : JohnsonEmbedding S c m t) (π : Equiv.Perm R) :
    JohnsonEmbedding (S.map π.toEmbedding) (fun x y => c (π.symm x) (π.symm y)) m t where
  equiv :=
    (Equiv.subtypeEquiv π.symm fun x => by
      simp only [mem_map, Equiv.coe_toEmbedding]
      exact ⟨fun ⟨u, hu, hux⟩ => (π.symm_apply_eq.mpr hux.symm) ▸ hu,
        fun hx => ⟨π.symm x, hx, π.apply_symm_apply x⟩⟩).trans E.equiv
  color_eq_iff u v u' v' := by
    let e := Equiv.subtypeEquiv π.symm (p := (· ∈ S.map π.toEmbedding)) (q := (· ∈ S)) fun x => by
      simp only [mem_map, Equiv.coe_toEmbedding]
      exact ⟨fun ⟨a, ha, hax⟩ => (π.symm_apply_eq.mpr hax.symm) ▸ ha,
        fun hx => ⟨π.symm x, hx, π.apply_symm_apply x⟩⟩
    exact E.color_eq_iff (e u) (e v) (e u') (e v')

/-- Applying a relabeled `JohnsonEmbedding` to `π u` recovers `E.equiv u`. -/
@[simp, scoped grind =]
theorem JohnsonEmbedding.relabel_equiv_apply {S : Finset R} {c : R → R → α} {m t : ℕ}
    (E : JohnsonEmbedding S c m t) (π : Equiv.Perm R) (u : S) :
    (E.relabel π).equiv ⟨π u.val, mem_map_of_mem _ u.property⟩ = E.equiv u := by
  simp [JohnsonEmbedding.relabel]

private theorem not_isTwin2_of_insert_erase {m t : ℕ} {u v : JohnsonVertex m t} {b c : Fin m}
    (hbu : b ∈ u.val) (hcu : c ∉ u.val)
    (hwv : (⟨insert c (u.val.erase b), by
      have := u.property
      have : c ∉ u.val.erase b := fun hc => hcu (mem_of_mem_erase hc)
      finset_card⟩ : JohnsonVertex m t) ≠ v)
    (hcvw : 2 ≤ (v.val \ insert c (u.val.erase b)).card) :
    ¬ IsTwin2 (johnsonColor m t) u v := by
  intro h
  let w : JohnsonVertex m t := ⟨insert c (u.val.erase b), by
    have := u.property
    have : c ∉ u.val.erase b := fun hc => hcu (mem_of_mem_erase hc)
    finset_card⟩
  have hwu : w ≠ u := fun e => hcu (e ▸ mem_insert_self c _)
  have hcuw : johnsonColor m t u w = 1 := by
    rw [johnsonColor_eq_card_sdiff]
    have heq : u.val \ w.val = {b} := Finset.ext fun z => by
      simp only [w, mem_sdiff, mem_insert, mem_erase, mem_singleton, not_or, not_and]
      refine ⟨fun ⟨hzu, _, h2⟩ => by_contra fun hzb => h2 hzb hzu, ?_⟩
      rintro rfl
      exact ⟨hbu, fun hc => hcu (hc ▸ hbu), fun h _ => h rfl⟩
    rw [heq, card_singleton]
  have htw := isTwin2_iff.mp h u w
  rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hwu hwv, hcuw,
    johnsonColor_eq_card_sdiff] at htw
  change (v.val \ insert c (u.val.erase b)).card = 1 at htw
  omega

private theorem not_isTwin2_johnsonColor_of_compl {m t : ℕ} (ht : 2 ≤ t)
    {u v : JohnsonVertex m t} (huv : u ≠ v) (hcompl : (u.val ∪ v.val)ᶜ.Nonempty) :
    ¬ IsTwin2 (johnsonColor m t) u v := by
  have hsd : (u.val \ v.val).Nonempty := by
    by_contra hemp
    rw [not_nonempty_iff_eq_empty, sdiff_eq_empty_iff_subset] at hemp
    exact huv (Subtype.ext (eq_of_subset_of_card_le hemp (by rw [u.property, v.property])))
  obtain ⟨a, ha⟩ := hsd
  obtain ⟨hau, hav⟩ := mem_sdiff.mp ha
  obtain ⟨b, hb⟩ : (u.val.erase a).Nonempty := card_pos.mp <| by have := u.property; finset_card
  obtain ⟨hba, hbu⟩ := mem_erase.mp hb
  obtain ⟨c, hc⟩ := hcompl
  rw [mem_compl, mem_union, not_or] at hc
  refine not_isTwin2_of_insert_erase hbu hc.1 (fun e => hc.2 (e ▸ mem_insert_self c _)) ?_
  have hsub : v.val ∩ insert c (u.val.erase b) ⊆ (v.val ∩ u.val).erase b := fun z hz => by
    obtain ⟨hzv, hzw⟩ := mem_inter.mp hz
    rcases mem_insert.mp hzw with rfl | hze
    · exact absurd hzv hc.2
    · exact mem_erase.mpr ⟨(mem_erase.mp hze).1, mem_inter.mpr ⟨hzv, (mem_erase.mp hze).2⟩⟩
  have hcard_inter : (v.val ∩ insert c (u.val.erase b)).card + 2 ≤ t := by
    have hu := u.property
    by_cases hbv : b ∈ v.val
    · have hss : v.val ∩ u.val ⊂ u.val := Finset.ssubset_iff_subset_ne.mpr
        ⟨inter_subset_right, fun e => hav (mem_inter.mp (e.symm ▸ hau)).1⟩
      have hbvu : b ∈ v.val ∩ u.val := mem_inter.mpr ⟨hbv, hbu⟩
      finset_card
    · have hsub2 : v.val ∩ u.val ⊆ (u.val.erase a).erase b := fun z hz => by
        obtain ⟨hzv, hzu⟩ := mem_inter.mp hz
        exact mem_erase.mpr ⟨fun e => hbv (e ▸ hzv), mem_erase.mpr ⟨fun e => hav (e ▸ hzv), hzu⟩⟩
      have hba' : b ∈ u.val.erase a := mem_erase.mpr ⟨hba, hbu⟩
      have hsub3 := hsub.trans (erase_subset _ _)
      finset_card
  have hv := v.property
  finset_card

private theorem not_isTwin2_johnsonColor_of_disjoint {m t : ℕ} (ht : 3 ≤ t)
    {u v : JohnsonVertex m t} (hdisj : Disjoint u.val v.val) :
    ¬ IsTwin2 (johnsonColor m t) u v := by
  obtain ⟨b, hbu⟩ : u.val.Nonempty := card_pos.mp (by rw [u.property]; omega)
  obtain ⟨c, hcv⟩ : v.val.Nonempty := card_pos.mp (by rw [v.property]; omega)
  have hcu : c ∉ u.val := disjoint_right.mp hdisj hcv
  refine not_isTwin2_of_insert_erase hbu hcu (fun e => by
    obtain ⟨a, ha⟩ : (u.val.erase b).Nonempty := card_pos.mp <| by have := u.property; finset_card
    exact disjoint_left.mp hdisj (mem_of_mem_erase ha) (e ▸ mem_insert_of_mem ha)) ?_
  have heq : v.val \ insert c (u.val.erase b) = v.val.erase c := Finset.ext fun z => by
    simp only [mem_sdiff, mem_insert, mem_erase, not_or, not_and]
    exact ⟨fun ⟨hzv, hzc, _⟩ => ⟨hzc, hzv⟩, fun ⟨hzc, hzv⟩ =>
      ⟨hzv, hzc, fun _ hzu => disjoint_left.mp hdisj hzu hzv⟩⟩
  have hv := v.property
  rw [heq]
  finset_card

private theorem isTwin2_johnsonColor_of_two_mul_le {m t : ℕ} (ht : 2 ≤ t) (hm : 2 * t ≤ m)
    (hne : ¬ (m = 4 ∧ t = 2)) (u v : JohnsonVertex m t) :
    IsTwin2 (johnsonColor m t) u v ↔ u = v := by
  refine ⟨fun h => by_contra fun huv => ?_, fun h => h ▸ IsTwin2.refl _ u⟩
  by_cases hcompl : (u.val ∪ v.val)ᶜ.Nonempty
  · exact not_isTwin2_johnsonColor_of_compl ht huv hcompl h
  · have hu := u.property
    have hv := v.property
    have hfin : Fintype.card (Fin m) = m := Fintype.card_fin m
    have hzero : (u.val ∪ v.val)ᶜ.card = 0 :=
      card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp hcompl)
    have hdisj : Disjoint u.val v.val := by
      rw [disjoint_iff_inter_eq_empty, ← card_eq_zero]
      finset_card
    have hm_eq : m = 2 * t := by finset_card
    exact not_isTwin2_johnsonColor_of_disjoint (by omega) hdisj h

/-- Sharp twin-freeness of the Johnson association scheme `J(m, t)`: whenever `2 ≤ t`, `t + 2 ≤ m`,
and `(m, t) ≠ (4, 2)`, `johnsonColor m t` has no distinct twins. -/
theorem isTwin2_johnsonColor_iff {m t : ℕ} (ht : 2 ≤ t) (hm : t + 2 ≤ m)
    (hne : ¬ (m = 4 ∧ t = 2)) (u v : JohnsonVertex m t) :
    IsTwin2 (johnsonColor m t) u v ↔ u = v := by
  by_cases hlo : 2 * t ≤ m
  · exact isTwin2_johnsonColor_of_two_mul_le ht hlo hne u v
  · let φ := johnsonComplIso (m := m) (t := t) (by omega)
    have hcol (a b : JohnsonVertex m t) :
        johnsonColor m (m - t) (φ a) (φ b) = johnsonColor m t a b := by
      rw [johnsonColor_eq_card_sdiff, johnsonColor_comm a b, johnsonColor_eq_card_sdiff]
      exact congrArg card <| Finset.ext fun z => by simp [φ, and_comm]
    have hfun : johnsonColor m t = fun a b => johnsonColor m (m - t) (φ.toEquiv a) (φ.toEquiv b) :=
      funext fun a => funext fun b => (hcol a b).symm
    rw [hfun, isTwin2_comp_equiv_iff (johnsonColor m (m - t)) φ.toEquiv,
      isTwin2_johnsonColor_of_two_mul_le (by omega) (by omega) (by omega),
      φ.toEquiv.injective.eq_iff]

end DichotomyAndClassical

/-! ### Boundary witnesses (`n = 0`, `n = 1`, `J(5, 2)`, `J(6, 3)`, and `J(4, 2)`) -/

section Witnesses

private example :
    let c : (Fin 2 → Fin 0) → ℕ := fun _ => 0
    DesignGood c 0 [] ∧ IsColoredPartition (univ : Finset (Fin 0)) 0
      (ColoredPartition.ofColoring univ (skel1 c [])) :=
  ⟨designGood_iff.mpr (Or.inl fun u => u.elim0),
    isColoredPartition_ofColoring fun u => u.elim0⟩

private example :
    let c : (Fin 2 → Fin 1) → ℕ := fun _ => 0
    DesignGood c 1 [] ∧ IsColoredPartition (univ : Finset (Fin 1)) 1
      (ColoredPartition.ofColoring univ (skel1 c [])) := by
  intro c
  refine ⟨designGood_iff.mpr (Or.inl fun u => ?_), isColoredPartition_ofColoring fun u _ => ?_⟩
  · have : (cls1 c [] u).card ≤ Fintype.card (Fin 1) := card_le_univ _
    simpa using this
  · have : (univ.filter fun w : Fin 1 => skel1 c [] w = skel1 c [] u).card ≤
        Fintype.card (Fin 1) := card_le_univ _
    simpa using this

private example :
    let c := johnsonColor 5 2
    DesignGood (toTuple2 c) 5 [] ∧
      IsUniprimitive (univ : Finset (JohnsonVertex 5 2)) c ∧
      (∀ T : Finset (JohnsonVertex 5 2), (∀ u ∈ T, ∀ v ∈ T, IsTwin2 c u v) → T.card ≤ 5) ∧
      Nonempty (JohnsonEmbedding (univ : Finset (JohnsonVertex 5 2)) c 5 2) := by
  intro c
  have hcard : Fintype.card (JohnsonVertex 5 2) = 10 := by
    simp only [JohnsonVertex, Fintype.card_finset_len, Fintype.card_fin]; rfl
  have hunip : IsUniprimitive (univ : Finset (JohnsonVertex 5 2)) c :=
    isUniprimitive_johnsonColor (by omega) (by omega) (by omega)
  have hu0 : Nonempty (JohnsonVertex 5 2) := nonempty_johnsonVertex.mpr (by omega)
  obtain ⟨u₀⟩ := hu0
  have hcls : cls1 (toTuple2 c) [] u₀ = univ :=
    Finset.ext fun w => by simp [c]
  have hsk2 : skel2 (toTuple2 c) [] = c :=
    funext fun a => funext fun b => skel2_toTuple2_nil c a b
  refine ⟨designGood_iff.mpr (Or.inr ⟨le_rfl, u₀, ?_, ?_⟩), hunip, fun T hT => ?_,
    ⟨⟨Equiv.subtypeUnivEquiv mem_univ, fun _ _ _ _ => Iff.rfl⟩⟩⟩
  · rw [hcls, card_univ, hcard]; omega
  · rw [hcls, hsk2]; exact hunip.not_isClique
  · by_cases hemp : T = ∅
    · simp [hemp]
    · obtain ⟨a, ha⟩ := ne_empty_iff_nonempty.mp hemp
      have hsub : T ⊆ {a} := fun b hb => mem_singleton.mpr <|
        (isTwin2_johnsonColor_iff (by omega) (by omega) (by omega) b a).mp (hT b hb a ha)
      exact (card_le_card hsub).trans (by simp)

private example (u v : JohnsonVertex 6 3) :
    IsTwin2 (johnsonColor 6 3) u v ↔ u = v :=
  isTwin2_johnsonColor_iff (by omega) (by omega) (by omega) u v

private example :
    let c := johnsonColor 4 2
    IsColoredPartition (univ : Finset (JohnsonVertex 4 2)) 3
      (ColoredPartition.ofColorComp univ univ c 2 fun x => c x x) ∧
      ∃ u v : JohnsonVertex 4 2, u ≠ v ∧ IsTwin2 c u v := by
  intro c
  let u : JohnsonVertex 4 2 := ⟨{0, 1}, by decide⟩
  let v : JohnsonVertex 4 2 := ⟨{2, 3}, by decide⟩
  let w : JohnsonVertex 4 2 := ⟨{0, 2}, by decide⟩
  have hcard : (univ : Finset (JohnsonVertex 4 2)).card = 6 := by
    simp only [card_univ, JohnsonVertex, Fintype.card_finset_len, Fintype.card_fin]
    rfl
  have hr : (2 : ℕ) ∈ offCols (univ : Finset (JohnsonVertex 4 2)) c :=
    mem_offCols.mpr ⟨u, mem_univ u, v, mem_univ v, by decide, by
      rw [show c u v = (u.val \ v.val).card from johnsonColor_eq_card_sdiff u v]
      decide⟩
  have hdisc : ∃ a ∈ (univ : Finset (JohnsonVertex 4 2)), colorComp univ c 2 a ≠ univ := by
    refine ⟨u, mem_univ u, fun heq => ?_⟩
    have hmem : w ∈ colorComp univ c 2 u := by
      rw [heq]
      exact mem_univ w
    have hinv : ∀ x, Relation.ReflTransGen (ColorAdj univ c 2) u x → x = u ∨ x = v := by
      intro x hx
      induction hx with
      | refl => exact Or.inl rfl
      | @tail a b _ hab ih =>
        obtain ⟨_, _, hcol⟩ := colorAdj_iff.mp hab
        have h2 : johnsonColor 4 2 a b = 2 :=
          hcol.elim id fun h => (johnsonColor_comm a b).trans h
        rw [johnsonColor_eq_card_sdiff] at h2
        have hdisj : Disjoint a.val b.val := by
          rw [disjoint_iff_inter_eq_empty, ← card_eq_zero]
          have := card_sdiff_add_card_inter a.val b.val
          have := a.property
          omega
        have hcompl : b.val = a.valᶜ := eq_of_subset_of_card_le
          (subset_compl_iff_disjoint_left.mpr hdisj)
          (by rw [card_compl, Fintype.card_fin, a.property, b.property])
        rcases ih with rfl | rfl
        · exact Or.inr (Subtype.ext (hcompl.trans (by decide)))
        · exact Or.inl (Subtype.ext (hcompl.trans (by decide)))
    rcases hinv w (mem_colorComp.mp hmem).2 with h | h <;> exact absurd h (by decide)
  refine ⟨isColoredPartition_ofColorComp Subset.rfl (by omega) (by omega)
      ⟨0, fun x _ => by simp [c]⟩ (isCoherent2_johnsonColor 4 2).isCoh2On_univ
      (isHomog_johnsonColor 4 2) hr hdisc,
    u, v, by decide, ?_⟩
  rw [isTwin2_iff]
  simp only [c, johnsonColor_eq_card_sdiff]
  decide

end Witnesses

end Cslib.Combinatorics.CoherentConfig
