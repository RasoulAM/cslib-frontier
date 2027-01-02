/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.Order.Group.Defs
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Order.Bounds.Defs
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Order.Preorder.Finite
import Mathlib.Data.Set.Finite.Lemmas

/-!
# Certificates for tropical convex hulls

Following [MaclaganSturmfels2014], §5.2, we work with finite-valued coordinates and the min-plus
convention. A generator covers coordinate `j` if translating it to touch the query there
leaves every other coordinate above the query. The test `contains` checks coverage.
All representatives of a projective point have the same membership.
-/

public section

namespace Cslib.Algorithms.Tropical

variable {ι G : Type*} [AddCommGroup G] [LinearOrder G]
  {V : Set (ι → G)} {x y z : ι → G}

/-- Closure under binary min-plus combinations (Definition 5.2.1). -/
@[expose] def Convex (V : Set (ι → G)) : Prop :=
  ∀ x ∈ V, ∀ y ∈ V, ∀ a b : G, (fun j => min (a + x j) (b + y j)) ∈ V

/-- The smallest tropically convex superset of the generators. -/
@[expose] def hull (V : Set (ι → G)) : Set (ι → G) :=
  {x | ∀ S, V ⊆ S → Convex S → x ∈ S}

/-- Membership of a generator in component `j` of the type of `x`, equation (5.2.5). -/
@[expose] def Covers (v x : ι → G) (j : ι) : Prop :=
  ∀ k, x k - x j ≤ v k - v j

theorem Covers.trans {j : ι} (h : Covers z y j) (g : Covers y x j) : Covers z x j :=
  fun k => (g k).trans (h k)

theorem subset_hull : V ⊆ hull V := fun _ hx _ h _ => h hx

theorem convex_hull : Convex (hull V) :=
  fun _ hx _ hy a b S h c => c _ (hx S h c) _ (hy S h c) a b

/-- Changing the projective representative preserves the membership verdict. -/
theorem translate_mem_hull_iff (a : G) :
    (fun k => a + x k) ∈ hull V ↔ x ∈ hull V := by
  have shift {y : ι → G} (hy : y ∈ hull V) (b : G) :
      (fun k => b + y k) ∈ hull V := by
    simpa only [min_self] using convex_hull _ hy _ hy b b
  refine ⟨fun h => ?_, fun h => shift h a⟩
  simpa only [neg_add_cancel_left] using shift h (-a)

variable [IsOrderedAddMonoid G]

/-- Every coordinate of a hull point is covered by an original generator. -/
theorem exists_cover (hx : x ∈ hull V) (j : ι) : ∃ v ∈ V, Covers v x j := by
  apply hx {y | ∃ v ∈ V, Covers v y j} (fun v hv => ⟨v, hv, fun _ => le_rfl⟩)
  rintro u ⟨v, hv, huv⟩ w ⟨t, ht, hwt⟩ a b
  rcases le_total (a + u j) (b + w j) with h | h
  · refine ⟨v, hv, fun k => ?_⟩
    simp only [min_eq_left h]
    apply (sub_le_sub_right (min_le_left _ _) _).trans
    rw [add_sub_add_left_eq_sub]
    exact huv k
  · refine ⟨t, ht, fun k => ?_⟩
    simp only [min_eq_right h]
    apply (sub_le_sub_right (min_le_right _ _) _).trans
    rw [add_sub_add_left_eq_sub]
    exact hwt k

omit [IsOrderedAddMonoid G] in
private theorem finite_support (hx : x ∈ hull V) :
    ∃ S : Set (ι → G), S.Finite ∧ S ⊆ V ∧ x ∈ hull S := by
  apply hx {y | ∃ S : Set (ι → G), S.Finite ∧ S ⊆ V ∧ y ∈ hull S}
  · exact fun v hv => ⟨{v}, Set.finite_singleton _, Set.singleton_subset_iff.mpr hv,
      subset_hull (Set.mem_singleton_self v)⟩
  rintro y ⟨S, hs, hsv, hy⟩ z ⟨T, ht, htv, hz⟩ a b
  refine ⟨S ∪ T, hs.union ht, Set.union_subset hsv htv, ?_⟩
  exact fun U h c => c _ (hy U (Set.Subset.trans Set.subset_union_left h) c)
    _ (hz U (Set.Subset.trans Set.subset_union_right h) c) a b

section Nonempty

variable [Nonempty ι]

/-- Choose a shift at one contact per active generator. The same shift works at every
other contact of that generator, even if there are infinitely many coordinates. -/
private theorem combination_of_cover (hV : V.Finite) (h : ∀ j, ∃ v ∈ V, Covers v x j) :
    ∃ s : Finset (ι → G), ↑s ⊆ V ∧ ∃ a : (ι → G) → G,
      ∀ j, IsLeast ((fun v => a v + v j) '' (s : Set (ι → G))) (x j) := by
  classical
  let S := {v ∈ V | ∃ j, Covers v x j}
  have hs : S.Finite := hV.subset fun _ hv => hv.1
  choose! i hi using show ∀ v ∈ S, ∃ j, Covers v x j from fun _ hv => hv.2
  let a (v : ι → G) := x (i v) - v (i v)
  have low (v : ι → G) (hv : v ∈ S) (k : ι) : x k ≤ a v + v k := by
    rw [← sub_le_iff_le_add]
    simpa only [a, sub_le_sub_iff, add_comm (x (i v))] using hi v hv k
  refine ⟨hs.toFinset, fun v hv => ((hs.mem_toFinset).mp hv).1, a, fun j => ?_⟩
  obtain ⟨v, hv, hc⟩ := h j
  have hm : v ∈ S := ⟨hv, j, hc⟩
  refine ⟨⟨v, hs.mem_toFinset.mpr hm, le_antisymm ?_ (low v hm j)⟩, ?_⟩
  · rw [← le_sub_iff_add_le]
    simpa only [a, sub_le_sub_iff, add_comm (x j)] using hc (i v)
  · rintro _ ⟨w, hw, rfl⟩
    exact low w (hs.mem_toFinset.mp hw) j

/-- Proposition 5.2.6. A hull point is precisely an attained finite pointwise minimum
of translates. Only the support of the combination needs to be finite. -/
theorem mem_hull_iff_combination :
    x ∈ hull V ↔ ∃ s : Finset (ι → G), ↑s ⊆ V ∧ ∃ a : (ι → G) → G,
      ∀ j, IsLeast ((fun v => a v + v j) '' (s : Set (ι → G))) (x j) := by
  classical
  constructor
  · intro hx
    obtain ⟨S, hs, hsv, hm⟩ := finite_support hx
    obtain ⟨s, hsub, ha⟩ := combination_of_cover hs (exists_cover hm)
    exact ⟨s, hsub.trans hsv, ha⟩
  rintro ⟨s, hs, a, h⟩
  obtain ⟨v, hv, _⟩ := (h (Classical.arbitrary ι)).1
  have hn : s.Nonempty := ⟨v, hv⟩
  have he : x = fun j => s.inf' hn (fun w => a w + w j) := by
    funext j
    obtain ⟨w, hw, he⟩ := (h j).1
    exact le_antisymm (Finset.le_inf' hn _ fun u hu => (h j).2 ⟨u, hu, rfl⟩)
      ((Finset.inf'_le (fun u => a u + u j) hw).trans_eq he)
  rw [he]
  clear he h hv
  induction hn using Finset.Nonempty.cons_induction with
  | singleton w =>
    simp only [Finset.inf'_singleton]
    exact (translate_mem_hull_iff _).mpr (subset_hull (hs (by simp)))
  | cons w t hw ht ih =>
    have hm := convex_hull w (subset_hull (hs (by simp))) _ (ih fun u hu =>
      hs (Finset.mem_cons.mpr (.inr hu))) (a w) 0
    simpa only [Finset.cons_eq_insert, Finset.inf'_insert ht, zero_add] using hm

/-- With finite generators, coverage suffices even for infinitely many coordinates. -/
theorem mem_hull_iff_of_finite (hV : V.Finite) :
    x ∈ hull V ↔ ∀ j, ∃ v ∈ V, Covers v x j :=
  ⟨exists_cover, fun h => mem_hull_iff_combination.mpr (combination_of_cover hV h)⟩

/-- For finitely many coordinates one can restrict to one generator per coordinate. -/
theorem mem_hull_iff [Finite ι] : x ∈ hull V ↔ ∀ j, ∃ v ∈ V, Covers v x j := by
  refine ⟨exists_cover, fun h => ?_⟩
  choose v hv hc using h
  have hs : (Set.range v).Finite := by
    simpa using (Set.finite_univ (α := ι)).image v
  have hm := (mem_hull_iff_of_finite (x := x) hs).mpr
    fun j => ⟨v j, Set.mem_range_self _, hc j⟩
  exact fun U hU c => hm U ((Set.range_subset_iff.mpr hv).trans hU) c

end Nonempty

section Fintype

variable [Fintype ι]

/-- Finite decision procedure for min-plus hull membership. Even in zero coordinates,
a combination needs at least one generator. -/
@[expose] def contains {α : Type*} [Fintype α] (v : α → ι → G) (x : ι → G) : Bool :=
  decide ((∃ _ : α, True) ∧ ∀ j, ∃ i, ∀ k, x k - x j ≤ v i k - v i j)

theorem contains_eq_true {α : Type*} [Fintype α] (v : α → ι → G) :
    contains v x = true ↔ x ∈ hull (Set.range v) := by
  rcases isEmpty_or_nonempty α with ha | ha
  · have h : hull (Set.range v) ⊆ ∅ :=
      fun _ hx => hx ∅ (by simpa using ha) (by simp [Convex])
    simp [contains, Set.eq_empty_of_subset_empty h]
  rcases isEmpty_or_nonempty ι with hi | hi
  · have i := Classical.choice ha
    have hx : x ∈ hull (Set.range v) :=
      subset_hull ⟨i, funext fun j => isEmptyElim j⟩
    simp [contains, hx]
  simp [contains, mem_hull_iff, Covers]

private example : contains (fun i j : Bool => if i = j then (0 : ℤ) else 2)
    (fun _ => 0) = true := by decide

private example : contains (fun i j : Bool => if i = j then (0 : ℤ) else 2)
    (fun j => if j then 3 else 0) = false := by decide

private example : contains (fun _ : Empty => fun _ : Bool => (0 : ℤ))
    (fun _ => 0) = false := by decide

private example : contains (fun _ : Empty => fun _ : Empty => (0 : ℤ))
    (fun _ => 0) = false := by decide

private example : contains (fun _ : Unit => fun _ : Empty => (0 : ℤ))
    (fun _ => 0) = true := by decide

variable [Nonempty ι]

/-- Tropical Carathéodory (Proposition 5.2.7). One witness per coordinate suffices. -/
theorem exists_small_generators (hx : x ∈ hull V) :
    ∃ s : Finset (ι → G), ↑s ⊆ V ∧ s.card ≤ Fintype.card ι ∧ x ∈ hull ↑s := by
  classical
  choose v hv hc using exists_cover hx
  refine ⟨Finset.univ.image v, ?_, Finset.card_image_le.trans_eq (Finset.card_univ),
    mem_hull_iff.mpr fun j => ⟨v j, Finset.mem_image_of_mem _ (Finset.mem_univ j), hc j⟩⟩
  intro y hy
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy
  exact hv j

end Fintype

/-- Tropical Farkas lemma (Proposition 5.2.10). A separating form has a minimizing
index at the query that never minimizes anywhere on the hull. -/
theorem notMem_hull_iff_separates [Finite ι] [Nonempty ι] :
    x ∉ hull V ↔ ∃ (a : ι → G) (j : ι), (∀ k, a j + x j ≤ a k + x k) ∧
      ∀ y ∈ hull V, ∃ k, a k + y k < a j + y j := by
  constructor
  · rw [mem_hull_iff]
    intro h
    obtain ⟨j, hj⟩ := not_forall.mp h
    refine ⟨fun i => -x i, j, by simp, fun y hy => ?_⟩
    obtain ⟨v, hv, hc⟩ := exists_cover hy j
    have hbad : ¬ Covers y x j := fun g => hj ⟨v, hv, hc.trans g⟩
    obtain ⟨k, hk⟩ := not_forall.mp hbad
    refine ⟨k, ?_⟩
    rw [add_comm, add_comm (-x j), ← sub_eq_add_neg, ← sub_eq_add_neg]
    simpa only [sub_lt_sub_iff, add_comm (y j)] using lt_of_not_ge hk
  · rintro ⟨a, j, hj, h⟩ hx
    obtain ⟨k, hk⟩ := h x hx
    exact (hj k).not_gt hk

omit [IsOrderedAddMonoid G] in
private theorem eq_of_covers {o j : ι} (hx : x o = 0) (hy : y o = 0)
    (h : Covers x y j) (g : Covers y x j) : x = y := by
  have eq (k : ι) := (g k).antisymm (h k)
  have hj := eq o
  rw [hx, hy, zero_sub, zero_sub, neg_inj] at hj
  funext k
  simpa only [hj, sub_left_inj] using eq k

/-- Proposition 5.2.17. With one coordinate fixed to zero, there is a finite least
generating set, even when compared with infinite presentations of the same hull. -/
theorem exists_least_generators (hV : V.Finite) (o : ι) :
    ∃ W : Set (ι → G), W.Finite ∧
      IsLeast {U | hull U = hull V ∧ ∀ u ∈ U, u o = 0} W := by
  have : Nonempty ι := ⟨o⟩
  let norm (v : ι → G) := fun k => v k - v o
  let S := norm '' V
  have hs : S.Finite := hV.image norm
  have hz : ∀ v ∈ S, v o = 0 := by
    rintro _ ⟨v, _, rfl⟩
    exact sub_self _
  have he : hull S = hull V := by
    ext x
    rw [mem_hull_iff_of_finite hs, mem_hull_iff_of_finite hV]
    simp [S, Covers, norm, sub_sub_sub_cancel_right]
  let W := {v ∈ S | ∃ j, ∀ w ∈ S, Covers w v j → w = v}
  have hw : W ⊆ S := fun _ h => h.1
  refine ⟨W, hs.subset hw, ⟨?_, fun v hv => hz v (hw hv)⟩, ?_⟩
  · rw [← he]
    ext x
    rw [mem_hull_iff_of_finite (hs.subset hw), mem_hull_iff_of_finite hs]
    refine ⟨fun h j => ?_, fun h j => ?_⟩
    · obtain ⟨v, hv, hc⟩ := h j
      exact ⟨v, hw hv, hc⟩
    obtain ⟨v, hv, hc⟩ := h j
    let T := {w ∈ S | Covers w x j}
    have ht : T.Finite := hs.subset fun _ h => h.1
    obtain ⟨w, ⟨hw', hwx⟩, hmax⟩ := ht.exists_maximalFor
      (fun w k => w k - w j) T ⟨v, hv, hc⟩
    refine ⟨w, ⟨hw', j, fun u hu huw => ?_⟩, hwx⟩
    have hwu : Covers w u j := hmax ⟨hu, huw.trans hwx⟩ huw
    exact eq_of_covers (hz _ hu) (hz _ hw') huw hwu
  · rintro U ⟨hu, h0⟩ v ⟨hv, j, hj⟩
    obtain ⟨u, hu', huv⟩ := exists_cover (show v ∈ hull U by
      rw [hu, ← he]; exact subset_hull hv) j
    obtain ⟨w, hw', hwu⟩ := exists_cover (show u ∈ hull S by
      rw [he, ← hu]; exact subset_hull hu') j
    obtain rfl := hj w hw' (hwu.trans huv)
    rwa [eq_of_covers (hz _ hv) (h0 _ hu') hwu huv]

end Cslib.Algorithms.Tropical
