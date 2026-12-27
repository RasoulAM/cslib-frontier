/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.Code.ParityCheck
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.LinearAlgebra.Lagrange
import CslibFrontier.Foundations.Data.Code.GeneralizedReedSolomonMDS

/-!
# Vandermonde generators for GRS parity checks

The Lagrange basis identifies the inverse of the Vandermonde matrix used in
the normalized checks. Its last columns generate the parity-check kernel.

## Main results

* `Cslib.Code.inv_vandermonde_transpose_eq_lagrange`: [Roth2006], Problem 5.6(1).

## References

* [R. M. Roth, *Introduction to Coding Theory*, Problems 5.6–5.7][Roth2006]
-/

public section

namespace Cslib.Code

open Finset Polynomial Matrix

variable {F : Type*} [Field F]

/-- The inverse of Roth's Vandermonde matrix has the Lagrange polynomials
as its rows, in increasing coefficient order [Roth2006], Problem 5.6(1). -/
theorem inv_vandermonde_transpose_eq_lagrange {n : ℕ} {α : Fin n → F}
    (hα : Function.Injective α) :
    (Matrix.vandermonde α).transpose⁻¹ =
      Matrix.of (fun i (j : Fin n) => (Lagrange.basis univ α i).coeff (j : ℕ)) := by
  classical
  apply Matrix.inv_eq_left_inv
  ext i j
  have hdeg : (Lagrange.basis univ α i).natDegree < n := by
    rw [Lagrange.natDegree_basis hα.injOn (mem_univ i), card_univ, Fintype.card_fin]
    exact Nat.sub_lt (Fin.pos i) Nat.one_pos
  simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.transpose_apply, Matrix.vandermonde_apply]
  have he :
      (∑ l : Fin n, (Lagrange.basis univ α i).coeff l * α j ^ (l : ℕ)) =
        (Lagrange.basis univ α i).eval (α j) :=
    (Fin.sum_univ_eq_sum_range
      (fun l => (Lagrange.basis univ α i).coeff l * α j ^ l) n).trans
      (eval_eq_sum_range' hdeg (α j)).symm
  rw [he]
  by_cases hij : i = j
  · subst j
    rw [Lagrange.eval_basis_self hα.injOn (mem_univ i), Matrix.one_apply_eq]
  · rw [Lagrange.eval_basis_of_ne hij (mem_univ j), Matrix.one_apply_ne hij]

/-- The last column of the inverse Vandermonde matrix consists of the reciprocals
of the nodal derivative at the locators [Roth2006], Problem 5.6(2). -/
theorem inv_vandermonde_transpose_apply_last {n : ℕ} {α : Fin (n + 1) → F}
    (hα : Function.Injective α) (i : Fin (n + 1)) :
    (Matrix.vandermonde α).transpose⁻¹ i (Fin.last n) =
      ((Lagrange.nodal univ α).derivative.eval (α i))⁻¹ := by
  rw [inv_vandermonde_transpose_eq_lagrange hα, Matrix.of_apply]
  have hd := Lagrange.natDegree_basis hα.injOn (mem_univ i)
  rw [card_univ, Fintype.card_fin, Nat.add_sub_cancel] at hd
  change (Lagrange.basis univ α i).coeff n = _
  calc
    _ = (Lagrange.basis univ α i).leadingCoeff :=
      (congrArg (Lagrange.basis univ α i).coeff hd).symm
    _ = Lagrange.nodalWeight univ α i := by
      rw [Lagrange.leadingCoeff_basis hα.injOn (mem_univ i), Lagrange.nodalWeight,
        prod_inv_distrib]
    _ = _ := Lagrange.nodalWeight_eq_eval_derivative_nodal (mem_univ i)

/-- Multiplying the normalized parity check by the inverse Vandermonde selects
the first `r` coordinates [Roth2006], Problem 5.7(2). In particular its last
`n-r` columns are zero. -/
theorem grsParityCheck_mul_inv_vandermonde_transpose {n r : ℕ} {α : Fin n → F}
    (hα : Function.Injective α) (hr : r ≤ n) :
    grsParityCheck α 1 r * (Matrix.vandermonde α).transpose⁻¹ =
      (1 : Matrix (Fin n) (Fin n) F).submatrix (Fin.castLE hr) id := by
  have hdet : IsUnit (Matrix.vandermonde α).transpose.det := by
    rw [Matrix.det_transpose, isUnit_iff_ne_zero]
    exact Matrix.det_vandermonde_ne_zero_iff.mpr hα
  have h := Matrix.mul_nonsing_inv (Matrix.vandermonde α).transpose hdet
  ext i j
  have hij := congrFun (congrFun h (Fin.castLE hr i)) j
  simpa only [Matrix.mul_apply, grsParityCheck, Matrix.of_apply, Pi.one_apply, one_mul,
    Matrix.submatrix_apply, Function.id_def, Matrix.transpose_apply, Matrix.vandermonde_apply,
    Fin.val_castLE] using hij

/-- The normalized parity check of codimension one has a one-dimensional kernel
spanned by the barycentric weights. Thus the weights in [Roth2006], Problem 5.7(1)
are determined up to a common scalar. -/
theorem mem_grsParityCheck_iff_smul_nodalWeight {n : ℕ} {α : Fin (n + 1) → F}
    {w : Fin (n + 1) → F} (hα : Function.Injective α) :
    w ∈ parityCheckCode (grsParityCheck α 1 n) ↔
      ∃ b : F, w = fun i => b * Lagrange.nodalWeight univ α i := by
  have h := parityCheckCode_grsParityCheck (k := 1) (N := n + 1)
    (v := (1 : Fin (n + 1) → F)) (by omega) hα (fun _ => one_ne_zero)
  rw [show n + 1 - 1 = n by omega] at h
  simp only [Pi.one_apply, div_one] at h
  rw [h, mem_generalizedReedSolomon]
  constructor
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨p, hp, rfl⟩ := mem_reedSolomon.mp hy
    have hp' : p.natDegree = 0 := by
      by_cases hz : p = 0
      · simp only [hz, natDegree_zero]
      · have ht := (natDegree_lt_iff_degree_lt hz).mpr hp
        omega
    refine ⟨p.coeff 0, funext fun i => ?_⟩
    change Lagrange.nodalWeight univ α i * p.eval (α i) =
      p.coeff 0 * Lagrange.nodalWeight univ α i
    have he : p.eval (α i) = p.coeff 0 :=
      (congrArg (eval (α i)) (eq_C_of_natDegree_eq_zero hp')).trans eval_C
    rw [he, mul_comm]
  · rintro ⟨b, rfl⟩
    refine ⟨fun _ => b, ?_, funext fun i => mul_comm _ _⟩
    exact mem_reedSolomon.mpr ⟨C b, degree_C_le.trans_lt (by decide), funext fun _ => eval_C⟩


/-- The last columns of the inverse Vandermonde generate the normalized
parity-check kernel [Roth2006], Problem 5.7(3). Transposing the displayed
generator gives Roth's last rows. -/
theorem parityCheckCode_grsParityCheck_eq_range_inv_vandermonde_transpose
    {r k : ℕ} {α : Fin (r + k) → F} (hα : Function.Injective α) :
    parityCheckCode (grsParityCheck α 1 r) =
      LinearMap.range
        (((Matrix.vandermonde α).transpose⁻¹).submatrix id (Fin.natAdd r)).mulVecLin := by
  let X := (Matrix.vandermonde α).transpose
  let B := X⁻¹
  have hdet : IsUnit X.det := by
    rw [Matrix.det_transpose, isUnit_iff_ne_zero]
    exact Matrix.det_vandermonde_ne_zero_iff.mpr hα
  have hXB : X * B = 1 := Matrix.mul_nonsing_inv _ hdet
  have hBX : B * X = 1 := Matrix.nonsing_inv_mul _ hdet
  have hcheck (w : Fin (r + k) → F) (i : Fin r) :
      (grsParityCheck α 1 r *ᵥ w) i = (X *ᵥ w) (i.castAdd k) := by
    simp only [Matrix.mulVec, dotProduct, grsParityCheck, Matrix.of_apply, Pi.one_apply,
      one_mul, X, Matrix.transpose_apply, Matrix.vandermonde_apply, Fin.val_castAdd]
  have htail (w : Fin k → F) :
      (B.submatrix id (Fin.natAdd r)) *ᵥ w = B *ᵥ Fin.addCases 0 w := by
    ext i
    simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id_eq, Fin.sum_univ_add,
      Fin.addCases_left, Fin.addCases_right, Pi.zero_apply, mul_zero, sum_const_zero, zero_add]
  ext w
  rw [mem_parityCheckCode, LinearMap.mem_range]
  constructor
  · intro hw
    let u := X *ᵥ w
    have hu (i : Fin r) : u (i.castAdd k) = 0 :=
      (hcheck w i).symm.trans (congrFun hw i)
    have heq : Fin.addCases (0 : Fin r → F) (fun i => u (Fin.natAdd r i)) = u := by
      funext i
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · rw [Fin.addCases_left, hu]
        rfl
      · rw [Fin.addCases_right]
    refine ⟨fun i => u (Fin.natAdd r i), ?_⟩
    change (B.submatrix id (Fin.natAdd r)) *ᵥ _ = w
    rw [htail, heq, Matrix.mulVec_mulVec, hBX, Matrix.one_mulVec]
  · rintro ⟨u, rfl⟩
    change grsParityCheck α 1 r *ᵥ ((B.submatrix id (Fin.natAdd r)) *ᵥ u) = 0
    funext i
    rw [hcheck, htail, Matrix.mulVec_mulVec, hXB, Matrix.one_mulVec, Fin.addCases_left]

end Cslib.Code
