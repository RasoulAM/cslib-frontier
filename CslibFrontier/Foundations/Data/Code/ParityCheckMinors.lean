/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.Code.ParityCheck
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Minimum distance from maximal parity-check minors

A nonzero vector in the kernel with at most `r` nonzero entries gives a null
vector of a square minor whose `r` columns include its support. In the other
direction a null vector of a minor extends by zero to a short codeword.

## Main results

* `Cslib.Code.le_minDist_parityCheckCode_iff_det`: the maximal-minor test.

## References

* [R. M. Roth, *Introduction to Coding Theory*, §2.3 and Problem 5.3][Roth2006]
-/

public section

namespace Cslib.Code

open Finset Matrix

variable {F ι : Type*} [Field F] [Fintype ι] [DecidableEq F] {r : ℕ}

/-- The minimum distance of an `r`-row check matrix is at least `r+1` iff
every choice of `r` columns is nonsingular. There must be at least `r` columns. -/
theorem le_minDist_parityCheckCode_iff_det (H : Matrix (Fin r) ι F)
    (hr : r ≤ Fintype.card ι) :
    ((r + 1 : ℕ) : ℕ∞) ≤ minDist (parityCheckCode H : Set (ι → F)) ↔
      ∀ e : Fin r ↪ ι, (H.submatrix id e).det ≠ 0 := by
  classical
  rw [le_minDist_iff_hammingNorm]
  constructor
  · intro h e hsing
    obtain ⟨y, hy, hyH⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hsing
    let x := Function.extend e y 0
    have he (i : Fin r) : x (e i) = y i := e.injective.extend_apply y 0 i
    have hzero (i : ι) (hi : i ∉ univ.image e) : x i = 0 := by
      apply Function.extend_apply' (f := e) y (0 : ι → F) i
      simpa only [mem_image, mem_univ, true_and] using hi
    have hx : x ∈ parityCheckCode H := by
      rw [mem_parityCheckCode]
      funext i
      have hi := congrFun hyH i
      simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id_eq, Pi.zero_apply] at hi ⊢
      rw [← sum_subset (subset_univ (univ.image e)), sum_image e.injective.injOn]
      · simpa only [he] using hi
      · exact fun j _ hj => by rw [hzero j hj, mul_zero]
    have hx0 : x ≠ 0 := fun h0 =>
      hy (funext fun i => (he i).symm.trans (congrFun h0 (e i)))
    have hw : hammingNorm x ≤ r := by
      calc hammingNorm x ≤ #(univ.image e) :=
            card_le_card fun i hi => by_contra fun h => (mem_filter.mp hi).2 (hzero i h)
        _ = r := by rw [card_image_of_injective _ e.injective, card_univ, Fintype.card_fin]
    have hl := ENat.natCast_le_natCast.mp (h x hx hx0)
    omega
  · intro h x hx hx0
    apply ENat.natCast_le_natCast.mpr
    by_contra! hw
    let s : Finset ι := univ.filter fun i => x i ≠ 0
    obtain ⟨t, hst, ht⟩ := exists_superset_card_eq (s := s) (n := r)
      (show #s ≤ r from Nat.le_of_lt_succ hw) hr
    let e : Fin r ≃ t := (Fintype.equivFinOfCardEq
      (show Fintype.card t = r by rw [Fintype.card_coe, ht])).symm
    let f : Fin r ↪ ι := e.toEmbedding.trans ⟨Subtype.val, Subtype.val_injective⟩
    have hzero (j : ι) (hj : j ∉ t) : x j = 0 := by
      by_contra hne
      exact hj (hst (mem_filter.mpr ⟨mem_univ _, hne⟩))
    have hy : H.submatrix id f *ᵥ (fun i => x (f i)) = 0 := by
      funext i
      have hi := congrFun (mem_parityCheckCode.mp hx) i
      simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id_eq, Pi.zero_apply] at hi ⊢
      rw [← sum_subset (subset_univ t)] at hi
      · exact (e.sum_comp fun j : t => H i j * x j).trans
          ((sum_coe_sort t (fun j => H i j * x j)).trans hi)
      · exact fun j _ hj => by rw [hzero j hj, mul_zero]
    have hxf := Matrix.eq_zero_of_mulVec_eq_zero (h f) hy
    apply hx0
    funext i
    by_cases hi : i ∈ t
    · have ha := congrFun hxf (e.symm ⟨i, hi⟩)
      change x (e (e.symm ⟨i, hi⟩)) = 0 at ha
      rwa [e.apply_symm_apply] at ha
    · exact hzero i hi

end Cslib.Code
