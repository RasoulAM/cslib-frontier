/-
Copyright (c) 2026 SiliconRaven. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SiliconRaven
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.Polynomial.CoeffNorm1
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import CslibFrontier.Foundations.Data.Polynomial.HankelVandermonde
import CslibFrontier.Foundations.LinearAlgebra.Matrix.DeterminantWeight

/-!
# Degree and coefficient bounds for polynomial minors

A bound of `b` on the exponent permits coefficients of absolute value at most `2 ^ b`,
including both endpoints. Therefore a signed representation can use one sign bit and
`b + 1` magnitude bits. The estimates apply even when the determinant vanishes.

## Main results

* `Cslib.Complexity.OCT.Minors.Small.det` bounds all coefficients of a determinant
  from the coefficient norms of its entries. The norm estimate is independent of
  the degrees, which control only the number of coefficient slots.

## References

Adapted from SiliconRaven's [OCT/Minors.lean][original].

[original]: https://github.com/SiliconRaven/odd-cycle-transversal/blob/8be4150a4016b828457e43c7ce3eda03986eff50/OCT/Minors.lean
-/

public section

namespace Cslib.Complexity.OCT.Minors

/-- Simultaneous degree and absolute coefficient bounds for an integer polynomial. -/
@[expose] def Small (p : Polynomial ℤ) (d b : ℕ) : Prop :=
  p.natDegree ≤ d ∧ ∀ k, |p.coeff k| ≤ (2 : ℤ) ^ b

namespace Small
variable {p : Polynomial ℤ} {d e b a : ℕ}

/-- Both bounds may be enlarged independently. -/
theorem mono (h : Small p d b) (hd : d ≤ e) (hb : b ≤ a) : Small p e a :=
  ⟨h.1.trans hd, fun k => (h.2 k).trans (pow_le_pow_right₀ (by decide) hb)⟩

/-- A determinant of order `n` has at most `n!` signed products of `n` entries.
Bounding the coefficient norm of each product avoids a degree factor in its bit bound. -/
theorem det {α : Type*} [Fintype α] [DecidableEq α] (A : Matrix α α (Polynomial ℤ))
    (hdeg : ∀ i j, (A i j).natDegree ≤ d) (hnorm : ∀ i j, (A i j).coeffNorm1 ≤ 2 ^ b) :
    let n := Fintype.card α
    Small A.det (n * d) (n * (b + n)) := by
  let n := Fintype.card α
  refine ⟨?_, fun k => ?_⟩
  · let e := (Fintype.equivFin α).symm
    simpa only [Matrix.det_submatrix_equiv_self] using
      ForMathlib.Polynomial.natDegree_det_le_of_forall (A.submatrix e e)
        (fun i j => hdeg (e i) (e j))
  · have h := ForMathlib.Matrix.det_weight_le Polynomial.coeffNorm1_zero
      Polynomial.coeffNorm1_one.le Polynomial.coeffNorm1_add_le Polynomial.coeffNorm1_mul_le
      Polynomial.coeffNorm1_neg A hnorm
    have hf : n.factorial ≤ (2 ^ n) ^ n :=
      n.factorial_le_pow.trans (Nat.pow_le_pow_left Nat.lt_two_pow_self.le n)
    have hk : (A.det.coeff k).natAbs ≤ 2 ^ (n * (b + n)) := by
      refine (A.det.natAbs_coeff_le_coeffNorm1 k).trans (h.trans ?_)
      rw [mul_comm n, pow_mul, add_comm b, pow_add, mul_pow]
      exact Nat.mul_le_mul_right _ hf
    rw [← Int.natCast_natAbs]
    exact_mod_cast hk

end Small

end Cslib.Complexity.OCT.Minors
