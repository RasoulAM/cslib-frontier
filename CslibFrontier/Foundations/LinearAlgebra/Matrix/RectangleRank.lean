/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Rank of a weighted sum of rectangle indicators

`Cslib.ForMathlib.Matrix.rank_le_card_weightedRectangleSupport` groups equal rectangles before
bounding the column span. It counts neither empty rectangles nor rectangles whose total weight
vanishes in the coefficient ring. Only the sum has to be finite, not the row or
column type.

In particular, with `rect := rectInter C`, the terms may be arbitrary intersections of
a family `C` of rectangles on a common product. The empty set of labels gives the constant term.
-/

public section

namespace Cslib.ForMathlib.Matrix

open _root_.Finset

variable {X Y κ α R : Type*}

/-- Intersect each side of the rectangles labelled by `t`. -/
@[expose] def rectInter (C : κ → Set X × Set Y) (t : Finset κ) : Set X × Set Y :=
  ({x | ∀ i ∈ t, x ∈ (C i).1}, {y | ∀ i ∈ t, y ∈ (C i).2})

/-- With no constraints both sides are universal. -/
@[simp] theorem rectInter_empty (C : κ → Set X × Set Y) :
    rectInter C ∅ = (Set.univ, Set.univ) := by
  ext <;> simp [rectInter]

open Classical in
/-- Distinct nonempty rectangles with nonzero combined weight in the finite family `D`. -/
noncomputable def weightedRectangleSupport [AddCommMonoid R] (D : Finset α)
    (rect : α → Set X × Set Y) (w : α → R) : Finset (Set X × Set Y) :=
  (D.image rect).filter fun P =>
    P.1.Nonempty ∧ P.2.Nonempty ∧ (∑ t ∈ D with rect t = P, w t) ≠ 0

open Classical in
/-- A nonzero sum already implies that the rectangle occurs in the family. -/
@[simp] theorem mem_weightedRectangleSupport [AddCommMonoid R] {D : Finset α}
    {rect : α → Set X × Set Y} {w : α → R} {P : Set X × Set Y} :
    P ∈ weightedRectangleSupport D rect w ↔
      P.1.Nonempty ∧ P.2.Nonempty ∧ (∑ t ∈ D with rect t = P, w t) ≠ 0 := by
  simp only [weightedRectangleSupport, mem_filter, mem_image, and_iff_right_iff_imp]
  rintro ⟨_, _, h⟩
  by_contra hn
  exact h (sum_eq_zero fun t ht => (hn ⟨t, mem_filter.mp ht⟩).elim)

/-- Forgetting grouping and cancellation gives the original term count. -/
theorem card_weightedRectangleSupport_le [AddCommMonoid R] (D : Finset α)
    (rect : α → Set X × Set Y) (w : α → R) :
    (weightedRectangleSupport D rect w).card ≤ D.card := by
  classical
  unfold weightedRectangleSupport
  exact (card_filter_le ..).trans card_image_le

open Classical in
/-- The rank of a weighted sum of rectangle indicators is bounded by the number of nonempty
rectangles with nonzero total weight. Each supplies at most one generating column. -/
theorem rank_le_card_weightedRectangleSupport [Ring R] [StrongRankCondition R]
    {D : Finset α} {rect : α → Set X × Set Y} {w : α → R} {M : Matrix X Y R}
    (hM : ∀ x y, M x y = ∑ t ∈ D, if x ∈ (rect t).1 ∧ y ∈ (rect t).2 then w t else 0) :
    M.rank ≤ (weightedRectangleSupport D rect w).card := by
  let b (P : Set X × Set Y) := ∑ t ∈ D with rect t = P, w t
  let E := weightedRectangleSupport D rect w
  let U : Matrix X E R := fun x P => if x ∈ P.val.1 then 1 else 0
  have hspan : Submodule.span R (Set.range M.col) ≤ Submodule.span R (Set.range U.col) := by
    rw [Submodule.span_le]
    rintro _ ⟨y, rfl⟩
    have hcol : M.col y = ∑ P : E, (if y ∈ P.val.2 then b P.val else 0) • U.col P := by
      ext x
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.col_apply, hM]
      simp only [U, mul_ite, mul_one, mul_zero, ← ite_and]
      rw [sum_coe_sort E fun P => if x ∈ P.1 ∧ y ∈ P.2 then b P else 0]
      rw [← sum_fiberwise_of_maps_to (fun t ht => mem_image_of_mem rect ht)]
      refine Eq.trans ?_ (sum_subset (s₁ := E) (s₂ := D.image rect)
        (f := fun P => if x ∈ P.1 ∧ y ∈ P.2 then b P else 0) (filter_subset ..) ?_).symm
      · refine sum_congr rfl fun P _ => ?_
        by_cases h : x ∈ P.1 ∧ y ∈ P.2
        · rw [ite_eq_left h]
          exact sum_congr rfl fun t ht => ite_eq_left ((mem_filter.mp ht).2.symm ▸ h)
        · rw [ite_eq_right h]
          exact sum_eq_zero fun t ht => ite_eq_right ((mem_filter.mp ht).2.symm ▸ h)
      · intro P _ hn
        split
        next h =>
          exact Classical.byContradiction fun hb =>
            hn (mem_weightedRectangleSupport.mpr ⟨⟨x, h.1⟩, ⟨y, h.2⟩, hb⟩)
        next => rfl
    rw [hcol]
    exact Submodule.sum_mem _ fun P _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨P, rfl⟩)
  exact (Cardinal.toNat_le_toNat
    ((Submodule.rank_mono hspan).trans (Matrix.cRank_le_card_width U))
    Cardinal.natCast_lt_aleph0).trans_eq (by simp [E])

end Cslib.ForMathlib.Matrix
