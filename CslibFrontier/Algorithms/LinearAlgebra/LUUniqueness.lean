/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.LinearAlgebra.Matrix.Block
import CslibFrontier.Foundations.LinearAlgebra.Matrix.LDL

/-!
# Uniqueness of triangular factors

[GolubVanLoan2013], §3.2.5, Theorem 3.2.1, p. 114. Once a unit lower and upper
factorization exists, the diagonal of the upper factor gives the determinant
even for singular inputs. The uniqueness proof strengthens the nonsingular case
by allowing a zero final pivot, which is never needed as a divisor.
-/

public section

namespace Cslib.LinearAlgebra

open Matrix

variable {n : ℕ} {F : Type*} {L U L' U' : Matrix (Fin n) (Fin n) F}

/-- The determinant is the product of the pivots, including a possibly zero final pivot. -/
theorem det_mul_of_unitLower_upper {ι : Type*} [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    [CommRing F] {L U : Matrix ι ι F}
    (hL : L.IsLowerTriangular) (hd : ∀ i, L i i = 1)
    (hU : U.IsUpperTriangular) : (L * U).det = ∏ i, U i i := by
  simp [det_mul, det_of_isLowerTriangular L hL, det_of_isUpperTriangular hU, hd]

variable [Field F]

/-- Unit lower and upper factors are unique if all pivots of the first
factorization except possibly the last are nonzero. -/
theorem lu_unique (hL : L.IsLowerTriangular) (hd : ∀ i, L i i = 1) (hU : U.IsUpperTriangular)
    (hL' : L'.IsLowerTriangular) (hd' : ∀ i, L' i i = 1) (hU' : U'.IsUpperTriangular)
    (h : L * U = L' * U') (hne : ∀ j : Fin n, j.val + 1 < n → U j j ≠ 0) :
    L = L' ∧ U = U' := by
  let := (Matrix.isUnit_of_isLowerTriangular hL' hd').invertible
  have he : L'⁻¹ * L * U = U' := by
    rw [Matrix.mul_assoc, h, inv_mul_cancel_left_of_invertible]
  have hi : (L'⁻¹).IsLowerTriangular := blockTriangular_inv_of_blockTriangular hL'
  have hlo : (L'⁻¹ * L).IsLowerTriangular := hi.mul hL
  have hup : ∀ i j : Fin n, j < i → (L'⁻¹ * L) i j = 0 := by
    intro i j
    induction j using WellFoundedLT.induction with
    | ind j ih =>
      intro hji
      have hz := congrArg (fun A : Matrix (Fin n) (Fin n) F => A i j) he
      change (L'⁻¹ * L * U) i j = U' i j at hz
      rw [hU' hji, Matrix.mul_apply, Finset.sum_eq_single j] at hz
      · exact (mul_eq_zero.mp hz).resolve_right (hne j (by omega))
      · intro k _ hkj
        rcases lt_or_gt_of_ne hkj with hlt | hgt
        · rw [ih k hlt (hlt.trans hji), zero_mul]
        · rw [hU hgt, mul_zero]
      · simp
  have hone : L'⁻¹ * L = 1 := by
    ext i j
    rcases lt_trichotomy i j with hij | rfl | hij
    · rw [hlo hij, one_apply_ne hij.ne]
    · have hdiag : L.diag = L'.diag := funext fun j => (hd j).trans (hd' j).symm
      exact congrFun (by rw [hi.diag_mul hL, hdiag, ← hi.diag_mul hL',
        inv_mul_of_invertible] : (L'⁻¹ * L).diag = (1 : Matrix (Fin n) (Fin n) F).diag) i
    · rw [hup i j hij, one_apply_ne hij.ne']
  rw [hone, Matrix.one_mul] at he
  rw [inv_mul_eq_iff_eq_mul_of_invertible, Matrix.mul_one] at hone
  exact ⟨hone, he⟩

-- A singular matrix can have two different unit lower factors.
private example :
    let L : Matrix (Fin 2) (Fin 2) ℚ := transvection 1 0 1
    L.IsLowerTriangular ∧ (∀ i, L i i = 1) ∧ L ≠ 1 ∧
      L * 0 = 1 * (0 : Matrix (Fin 2) (Fin 2) ℚ) := by
  dsimp only
  refine ⟨blockTriangular_transvection (by decide) _, ?_, ?_, by simp⟩
  · intro i
    rw [transvection, Matrix.add_apply, Matrix.one_apply_eq, single_apply_of_ne, add_zero]
    rintro ⟨rfl, h⟩
    exact zero_ne_one h
  · intro h
    have := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℚ => M 1 0) h
    simp [transvection] at this

end Cslib.LinearAlgebra
