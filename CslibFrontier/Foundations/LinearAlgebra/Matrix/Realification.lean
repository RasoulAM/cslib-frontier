/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Brandon Weeks
-/

module
-- upstream: candidate (Mathlib, matrix realification)

public import CslibFrontier.Init
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Data.Matrix.Block
import Mathlib.Tactic.Ring

/-!
# Realification of complex matrices

Writing the real coordinates before the imaginary coordinates identifies the
action of a complex matrix with a real block matrix of twice the dimension.
-/

public section

open Matrix
open scoped MatrixOrder ComplexOrder ComplexConjugate

namespace Cslib.ForMathlib.Matrix

variable {ι : Type*}

/-- Standard realification `A ↦ [[Re A, -Im A], [Im A, Re A]]` of a complex matrix into a real
matrix of twice the size. -/
@[expose] def realifyMatrix (A : Matrix (ι) (ι) ℂ) :
    Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ :=
  Matrix.fromBlocks (A.map Complex.re) (-(A.map Complex.im)) (A.map Complex.im) (A.map Complex.re)

variable [Fintype ι]

/-- Realification preserves multiplication. -/
theorem realifyMatrix_mul (A B : Matrix (ι) (ι) ℂ) :
    realifyMatrix (A * B) = realifyMatrix A * realifyMatrix B := by
  dsimp only [realifyMatrix]
  rw [Matrix.fromBlocks_multiply]
  ext p r
  cases p <;> cases r <;>
    simp only [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
      Matrix.fromBlocks_apply₂₂, Matrix.add_apply, Matrix.neg_apply, Matrix.mul_apply,
      Matrix.map_apply, Complex.re_sum, Complex.im_sum, Complex.mul_re, Complex.mul_im,
      Matrix.neg_mul, Matrix.mul_neg, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  · exact Finset.sum_congr rfl fun _ _ => by ring
  · exact Finset.sum_congr rfl fun _ _ => by ring
  · exact Finset.sum_congr rfl fun _ _ => by ring
  · exact Finset.sum_congr rfl fun _ _ => by ring

omit [Fintype ι] in
/-- Complex adjoints become real transposes. -/
theorem realifyMatrix_conjTranspose (A : Matrix (ι) (ι) ℂ) :
    realifyMatrix Aᴴ = (realifyMatrix A)ᵀ := by
  ext p r
  cases p <;> cases r <;>
    simp only [realifyMatrix, Matrix.transpose_apply, Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
      Matrix.map_apply, Matrix.neg_apply, Matrix.conjTranspose_apply, Complex.star_def,
      Complex.conj_re, Complex.conj_im, neg_neg]

/-- Realification doubles the real part of the trace. -/
theorem trace_realifyMatrix (A : Matrix (ι) (ι) ℂ) :
    (realifyMatrix A).trace = 2 * A.trace.re := by
  dsimp only [realifyMatrix]
  rw [Matrix.trace_fromBlocks, Matrix.trace, Matrix.trace, Complex.re_sum]
  simp only [Matrix.diag_apply, Matrix.map_apply]
  ring

omit [Fintype ι] in
/-- Realification preserves positive semidefiniteness. -/
theorem posSemidef_realifyMatrix [Finite ι] {A : Matrix (ι) (ι) ℂ}
    (hA : A.PosSemidef) : (realifyMatrix A).PosSemidef := by
  classical
  let := Fintype.ofFinite ι
  obtain ⟨C, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hA.nonneg
  rw [Matrix.star_eq_conjTranspose, realifyMatrix_mul, realifyMatrix_conjTranspose]
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.posSemidef_conjTranspose_mul_self (realifyMatrix C)

variable [DecidableEq ι]

/-- The determinant of the real representation is the squared modulus of the
complex determinant. A complex shear gives a triangular block matrix. -/
theorem det_realifyMatrix (A : Matrix ι ι ℂ) :
    (realifyMatrix A).det = Complex.normSq A.det := by
  let X := (A.map Complex.re).map Complex.ofReal
  let Y := (A.map Complex.im).map Complex.ofReal
  let U : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ :=
    fromBlocks (1 : Matrix ι ι ℂ) (Complex.I • (1 : Matrix ι ι ℂ)) 0 1
  have hu : U.det = 1 := by simp [U, det_fromBlocks_zero₂₁]
  have hx : X + Complex.I • Y = A := by
    ext i j
    simp [X, Y, Complex.ext_iff]
  have hy : A.map conj + Complex.I • Y = X := by
    ext i j
    simp [X, Y, Complex.ext_iff]
  have hm : (realifyMatrix A).map Complex.ofReal = fromBlocks X (-Y) Y X := by
    ext i j
    cases i <;> cases j <;> simp [X, Y, realifyMatrix]
  have he : U * (realifyMatrix A).map Complex.ofReal =
      fromBlocks A 0 Y (A.map conj) * U := by
    rw [hm]
    unfold U
    simp only [fromBlocks_multiply, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
      Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, hx]
    rw [add_comm (Complex.I • Y), hy]
    congr 1
    rw [← hx, smul_add, smul_smul, Complex.I_mul_I, neg_one_smul, add_comm]
  have hd := congrArg Matrix.det he
  rw [det_mul, det_mul, hu, one_mul, mul_one, det_fromBlocks_zero₁₂] at hd
  apply Complex.ofReal_injective
  rw [show ((realifyMatrix A).det : ℂ) = ((realifyMatrix A).map Complex.ofReal).det from
    Complex.ofRealHom.map_det _, hd, ← Complex.mul_conj]
  exact congrArg (A.det * ·) (RingHom.map_det (starRingEnd ℂ) A).symm

/-- Realification commutes with matrix inversion for nonsingular matrices. -/
theorem realifyMatrix_inv {A : Matrix ι ι ℂ} (h : IsUnit A.det) :
    realifyMatrix A⁻¹ = (realifyMatrix A)⁻¹ := by
  have he : realifyMatrix (1 : Matrix ι ι ℂ) = 1 := by
    ext i j
    cases i <;> cases j <;> simp [realifyMatrix, Matrix.one_apply,
      apply_ite Complex.im]
  symm
  apply Matrix.inv_eq_left_inv
  rw [← realifyMatrix_mul, Matrix.nonsing_inv_mul _ h, he]

omit [DecidableEq ι] in
/-- The real quadratic form of the block matrix is the real part of the Hermitian
quadratic form on the complex vector. -/
theorem realifyMatrix_quadratic (A : Matrix ι ι ℂ) (x : ι → ℂ) :
    let y := Sum.elim (fun i => (x i).re) (fun i => (x i).im)
    y ⬝ᵥ (realifyMatrix A) *ᵥ y = (star x ⬝ᵥ A *ᵥ x).re := by
  simp only [dotProduct, mulVec, realifyMatrix, Fintype.sum_sum_type, Sum.elim_inl,
    Sum.elim_inr, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁,
    fromBlocks_apply₂₂, Matrix.map_apply, Matrix.neg_apply, Complex.re_sum,
    Complex.mul_re, Complex.im_sum, Complex.mul_im, Pi.star_apply, Complex.star_def,
    Complex.conj_re, Complex.conj_im, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    neg_mul, Finset.sum_neg_distrib]
  simp only [mul_add, mul_sub, mul_neg, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_neg_distrib]
  ring

end Cslib.ForMathlib.Matrix
