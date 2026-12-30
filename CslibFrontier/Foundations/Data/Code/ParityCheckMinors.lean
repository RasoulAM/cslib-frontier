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

A code has minimum distance at least `r + 1` when every `r` columns of its
parity-check matrix are linearly independent. Over a commutative ring an `r × r`
submatrix with invertible determinant shows this independence. Over a field with
exactly `r` rows, independence is the same as a nonzero determinant.

## Main results

* `Cslib.Code.le_minDist_parityCheckCode_of_isUnit_det`: the bound from invertible minors.
* `Cslib.Code.le_minDist_parityCheckCode_iff_det`: the maximal-minor test.

## References

* [R. M. Roth, *Introduction to Coding Theory*, §2.3, Problem 2.20(3) and
  Problem 5.3][Roth2006]
-/

public section

namespace Cslib.Code

open Finset Matrix

variable {F ι : Type*} [Field F] [Fintype ι] [DecidableEq F] {r : ℕ}

/-- If every set of `r` columns of `H` contains an `r × r` submatrix with invertible determinant,
the code has minimum distance at least `r + 1` over any commutative ring, [Roth2006],
Problem 2.20(3), p. 43. There must be at least `r` columns. -/
theorem le_minDist_parityCheckCode_of_isUnit_det {R κ : Type*} [CommRing R] [DecidableEq R]
    [DecidableEq ι] (H : Matrix κ ι R) (hr : r ≤ Fintype.card ι)
    (h : ∀ S : Finset ι, #S = r → ∃ e : S → κ, IsUnit (H.submatrix e ((↑) : S → ι)).det) :
    ((r + 1 : ℕ) : ℕ∞) ≤ minDist (parityCheckCode H : Set (ι → R)) := by
  rw [Nat.cast_add_one, ENat.natCast_add_one_le_iff, ← not_le,
    minDist_parityCheckCode_le_iff_exists_dependent_columns H hr]
  rintro ⟨S, hS, hdep⟩
  obtain ⟨e, he⟩ := h S hS
  have hi := Matrix.linearIndependent_cols_of_isUnit ((Matrix.isUnit_iff_isUnit_det _).mpr he)
  exact hdep (hi.of_comp (LinearMap.funLeft R R e))

/-- The minimum distance of an `r`-row check matrix is at least `r+1` iff
every choice of `r` columns is nonsingular. There must be at least `r` columns. -/
theorem le_minDist_parityCheckCode_iff_det (H : Matrix (Fin r) ι F)
    (hr : r ≤ Fintype.card ι) :
    ((r + 1 : ℕ) : ℕ∞) ≤ minDist (parityCheckCode H : Set (ι → F)) ↔
      ∀ e : Fin r ↪ ι, (H.submatrix id e).det ≠ 0 := by
  classical
  constructor
  · intro h e
    have hS := (le_minDist_parityCheckCode_iff_linearIndepOn H).mp h (univ.map e) (by simp)
    have hc : LinearIndependent F (H.submatrix id e).col :=
      LinearIndependent.comp hS (fun i => ⟨e i, by simp⟩) fun i j hij =>
        e.injective (congrArg Subtype.val hij)
    exact ((Matrix.isUnit_iff_isUnit_det _).mp
      (Matrix.linearIndependent_col_iff_isUnit.mp hc)).ne_zero
  · intro h
    refine le_minDist_parityCheckCode_of_isUnit_det H hr fun S hS => ?_
    let e : S ≃ Fin r := S.equivFinOfCardEq hS
    refine ⟨e, isUnit_iff_ne_zero.mpr ?_⟩
    rw [← Matrix.det_submatrix_equiv_self e.symm, Matrix.submatrix_submatrix,
      e.self_comp_symm]
    exact h (e.symm.toEmbedding.trans (Function.Embedding.subtype _))

end Cslib.Code
