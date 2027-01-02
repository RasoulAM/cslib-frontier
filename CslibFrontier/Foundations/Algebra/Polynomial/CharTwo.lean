/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.FieldTheory.Perfect

/-!
# Derivatives of polynomials in characteristic two

The second derivative vanishes, so a derivative has only even powers of the variable. Over a
perfect ring, in particular over a finite field, it is a square.

## Main results

* `Cslib.ForMathlib.Polynomial.derivative_derivative_eq_zero`: the second derivative is zero.
* `Cslib.ForMathlib.Polynomial.isSquare_derivative`: every derivative is a square.

## References

* [R. M. Roth, *Introduction to Coding Theory*][Roth2006], Problem 6.4, p. 205.
-/

public section

open Polynomial

namespace Cslib.ForMathlib.Polynomial

/-- Over any semiring of characteristic `2`, the second formal derivative of every
polynomial vanishes identically. -/
theorem derivative_derivative_eq_zero {R : Type*} [Semiring R] [CharP R 2] (p : R[X]) :
    derivative (derivative p) = 0 := by
  ext k
  simp only [Polynomial.coeff_derivative, Polynomial.coeff_zero]
  have heven : 2 ∣ (k + 1) * (k + 2) :=
    even_iff_two_dvd.mp (Nat.even_mul_succ_self (k + 1))
  have hcast : (((k + 1 + 1) * (k + 1) : ℕ) : R) = 0 :=
    (CharP.cast_eq_zero_iff R 2 _).mpr (by rwa [mul_comm])
  rw [mul_assoc, ← Nat.cast_succ, ← Nat.cast_succ, ← Nat.cast_mul, hcast, mul_zero]

/-- The step used in [Roth2006], Problem 6.4, p. 205. A derivative over a perfect ring of
characteristic two, such as a finite field, is a square. -/
theorem isSquare_derivative {R : Type*} [CommSemiring R] [CharP R 2] [PerfectRing R 2] (p : R[X]) :
    IsSquare (derivative p) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h : expand R 2 (contract 2 (derivative p)) = derivative p := by
    ext k
    rw [coeff_expand two_pos, coeff_contract two_ne_zero]
    split_ifs with hk
    · rw [Nat.div_mul_cancel hk]
    · have h2 : 2 ∣ k + 1 := by omega
      have : ((k + 1 : ℕ) : R) = 0 := (CharP.cast_eq_zero_iff R 2 _).mpr h2
      rw [coeff_derivative, ← Nat.cast_succ, this, mul_zero]
  rw [← h, polynomial_expand_eq]
  exact ⟨_, pow_two _⟩

end Cslib.ForMathlib.Polynomial
