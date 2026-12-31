/-
Copyright (c) 2026 Richard Dodson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Richard Dodson
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.Polynomial.Coeff

/-!
# Coefficients of powers of a linear polynomial

`Cslib.ForMathlib.Polynomial.coeff_C_mul_X_add_C_pow` allows a nonunit leading coefficient.
It gives the coefficient of a chosen degree in a product of identical linear factors.
-/

public section

namespace Cslib.ForMathlib.Polynomial

open _root_.Polynomial

/-- The coefficient of degree `k` in `(a X + b) ^ n`, including the case `n < k`. -/
theorem coeff_C_mul_X_add_C_pow {R : Type*} [CommSemiring R] (a b : R) (n k : ℕ) :
    ((C a * X + C b) ^ n).coeff k = a ^ k * b ^ (n - k) * n.choose k := by
  rw [add_pow, finsetSum_coeff]
  simp only [mul_pow, ← C_pow, coeff_mul_natCast, coeff_mul_C, coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single k]
  · simp
  · intro i _ h
    simp [Ne.symm h]
  · intro hk
    simp [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge (mt Finset.mem_range_succ_iff.mpr hk))]

end Cslib.ForMathlib.Polynomial
