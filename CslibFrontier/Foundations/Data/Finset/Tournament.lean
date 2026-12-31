/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate (Mathlib, new `Mathlib/Combinatorics/Tournament.lean`)

public import CslibFrontier.Init
public import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import CslibFrontier.Foundations.Data.Finset.SumAveraging
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Data.Finset.Max

/-!
# Kings and dominating sets of tournaments

Let `R` be a total relation on a finite set `T`: for all `x, y ∈ T`, `R x y` or `R y x`, as in a
tournament; read `R x y` as "`y` covers `x`". A vertex covering the most vertices is a *king*:
it can reach every vertex in at most two steps. Counting the pairs, some `y ∈ T` covers at least
half of `T` (`Finset.exists_card_le_two_mul_card_filter_rel`). Taking such a `y` and recursing
on the elements it does not cover, fewer than `2 ^ k` elements are dominated by at most `k` of
them: every element is covered by one of them
(`Finset.exists_dominating_subset_of_card_lt_two_pow`).
This is the combinatorial core of Ko's theorem that P-selective sets have polynomial advice:
the at most `2 ^ n` members of length `n` are dominated by at most `n + 1` of them [Ko1983].

## Main results

* `Cslib.ForMathlib.Finset.exists_forall_rel_comp_of_total`: a nonempty finite set with a total
  relation has a king.
* `Finset.exists_card_le_two_mul_card_filter_rel`: some element covers at least half of `T`.
* `Finset.exists_dominating_subset_of_card_lt_two_pow`: a set of fewer than `2 ^ k` elements has
  a dominating subset of at most `k` elements.

## References

* [K.-I. Ko, *On self-reducibility and weak P-selectivity*][Ko1983]
-/

public section

namespace Cslib.ForMathlib.Finset

open _root_.Finset

/-- **A king of a tournament.** For a relation `R` total on a nonempty finite set `T`, some
`y ∈ T` covers every `x ∈ T` in two steps, allowing repetitions since `R` is reflexive on `T`.
The relation may hold in both directions. -/
theorem exists_forall_rel_comp_of_total {α : Type*} (T : Finset α) (R : α → α → Prop)
    (htot : ∀ x ∈ T, ∀ y ∈ T, R x y ∨ R y x) (hT : T.Nonempty) :
    ∃ y ∈ T, ∀ x ∈ T, ∃ z ∈ T, R x z ∧ R z y := by
  classical
  let covered (y : α) := T.filter fun x => R x y
  obtain ⟨y, hy, hmax⟩ := T.exists_max_image (fun y => (covered y).card) hT
  refine ⟨y, hy, fun x hx => ?_⟩
  by_cases hxy : R x y
  · exact ⟨y, hy, hxy, (htot y hy y hy).elim id id⟩
  by_contra hnone
  have hsub : covered y ⊆ covered x := by
    intro z hz
    obtain ⟨hzT, hzy⟩ := mem_filter.1 hz
    exact mem_filter.2 ⟨hzT, (htot z hzT x hx).resolve_right fun hxz =>
      hnone ⟨z, hzT, hxz, hzy⟩⟩
  have hxx : x ∈ covered x := mem_filter.2 ⟨hx, (htot x hx x hx).elim id id⟩
  have hstrict : covered y ⊂ covered x := by
    refine _root_.Finset.ssubset_iff_subset_ne.2 ⟨hsub, fun heq => ?_⟩
    have hx' : x ∈ covered y := heq.symm ▸ hxx
    exact hxy (mem_filter.1 hx').2
  exact (hmax x hx).not_gt (card_lt_card hstrict)

end Cslib.ForMathlib.Finset

namespace Finset

variable {α : Type*}

/-- **A good vertex of a tournament.** If `R` is total on a nonempty finite set `T`, some `y ∈ T`
covers at least half of `T`: `R x y` for at least `|T| / 2` elements `x ∈ T`. -/
theorem exists_card_le_two_mul_card_filter_rel (T : Finset α) (R : α → α → Prop)
    [DecidableRel R] (htot : ∀ x ∈ T, ∀ y ∈ T, R x y ∨ R y x) (hT : T.Nonempty) :
    ∃ y ∈ T, T.card ≤ 2 * (T.filter fun x => R x y).card := by
  classical
  have hswap : ∑ y ∈ T, (T.filter fun x => R x y).card =
      ∑ y ∈ T, (T.filter fun x => R y x).card :=
    (sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := T) (t := T) R).symm
  have hpair : ∀ y ∈ T,
      T.card ≤ (T.filter fun x => R x y).card + (T.filter fun x => R y x).card := fun y hy => by
    rw [← card_filter_add_card_filter_not (s := T) (p := fun x => R x y)]
    refine Nat.add_le_add_left (card_le_card fun x hx => ?_) _
    obtain ⟨hxT, hn⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨hxT, (htot x hxT y hy).resolve_left hn⟩
  refine exists_le_of_card_mul_le_sum hT ?_
  have hle := sum_le_sum hpair
  simp only [sum_add_distrib, ← hswap, sum_const, smul_eq_mul] at hle
  rw [Nat.cast_id, ← mul_sum]; omega

/-- **Dominating sets of tournaments.** If `R` is total on a finite set `T` of fewer than `2 ^ k`
elements, some `S ⊆ T` of at most `k` elements dominates `T`: every `x ∈ T` is covered by some
`y ∈ S`, i.e. `R x y`. -/
theorem exists_dominating_subset_of_card_lt_two_pow (R : α → α → Prop) :
    ∀ (k : ℕ) (T : Finset α), (∀ x ∈ T, ∀ y ∈ T, R x y ∨ R y x) → T.card < 2 ^ k →
      ∃ S ⊆ T, S.card ≤ k ∧ ∀ x ∈ T, ∃ y ∈ S, R x y
  | 0, T, _, hT => ⟨∅, empty_subset _, le_rfl, fun x hx => by
      rw [pow_zero, Nat.lt_one_iff, card_eq_zero] at hT
      exact absurd hx (hT ▸ notMem_empty x)⟩
  | k + 1, T, htot, hT => by
    classical
    rcases T.eq_empty_or_nonempty with rfl | hne
    · exact ⟨∅, le_rfl, Nat.zero_le _, fun x hx => absurd hx (notMem_empty x)⟩
    obtain ⟨y, hy, hcnt⟩ := exists_card_le_two_mul_card_filter_rel T R htot hne
    have hsplit := card_filter_add_card_filter_not (s := T) (fun x => R x y)
    have hlt : (T.filter fun x => ¬R x y).card < 2 ^ k := by
      rw [pow_succ] at hT
      omega
    obtain ⟨S', hS'T, hS'card, hS'⟩ := exists_dominating_subset_of_card_lt_two_pow R k _
      (fun x hx z hz => htot x (mem_filter.1 hx).1 z (mem_filter.1 hz).1) hlt
    refine ⟨insert y S', insert_subset hy (hS'T.trans (filter_subset _ _)),
      (card_insert_le _ _).trans (by omega), fun x hx => ?_⟩
    by_cases hxy : R x y
    · exact ⟨y, mem_insert_self _ _, hxy⟩
    · obtain ⟨z, hz, hxz⟩ := hS' x (mem_filter.2 ⟨hx, hxy⟩)
      exact ⟨z, mem_insert_of_mem hz, hxz⟩

end Finset
