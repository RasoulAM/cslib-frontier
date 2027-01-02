/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate (Mathlib, `Mathlib/Data/Nat/Factorial/DoubleFactorial.lean`)

public import CslibFrontier.Init
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Data.Nat.Factorial.DoubleFactorial
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Double-factorial identities

Elementary identities relating factorials, odd double factorials, and multinomial coefficients.

## Main results

* `Cslib.ForMathlib.factorial_two_mul_eq`: `(2 * n)! = 2 ^ n * n ! * (2 * n - 1)‼`.
* `Cslib.ForMathlib.doubleFactorial_mul_multinomial`:
  `(2 * k - 1)‼ * multinomial s a = multinomial s (2 * a ·) * ∏ i ∈ s, (2 * a i - 1)‼`
  whenever `∑ i ∈ s, a i = k`.
-/

public section

open scoped BigOperators Nat

namespace Cslib.ForMathlib

/-- Factorization of `(2 * n)!` into powers of `2`, `n!`, and the odd double factorial
`(2 * n - 1)‼`. -/
theorem factorial_two_mul_eq :
    ∀ n : ℕ, (2 * n)! = 2 ^ n * n ! * (2 * n - 1)‼
  | 0 => rfl
  | k + 1 => by
    rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, Nat.factorial_eq_mul_doubleFactorial,
      show 2 * k + 1 + 1 = 2 * (k + 1) by omega, Nat.doubleFactorial_two_mul,
      show 2 * (k + 1) - 1 = 2 * k + 1 by omega]

/-- Double-factorial identity for multinomial coefficients: if `∑ i ∈ s, a i = k`, then
`(2 * k - 1)‼ * multinomial s a = multinomial s (fun i => 2 * a i) * ∏ i ∈ s, (2 * a i - 1)‼`. -/
theorem doubleFactorial_mul_multinomial {ι : Type*} {s : Finset ι} {k : ℕ} {a : ι → ℕ}
    (ha : ∑ i ∈ s, a i = k) :
    (2 * k - 1)‼ * Nat.multinomial s a =
      Nat.multinomial s (fun i => 2 * a i) * ∏ i ∈ s, (2 * a i - 1)‼ := by
  have hP_pos : 0 < 2 ^ k * ∏ i ∈ s, (a i)! :=
    Nat.mul_pos (pow_pos (by norm_num) k) (Finset.prod_pos fun i _ => Nat.factorial_pos _)
  refine Nat.eq_of_mul_eq_mul_left hP_pos ?_
  have hprod_fact : (∏ i ∈ s, (2 * a i)!) =
      (2 ^ k * ∏ i ∈ s, (a i)!) * ∏ i ∈ s, (2 * a i - 1)‼ := by
    simp_rw [factorial_two_mul_eq, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, ha]
  calc (2 ^ k * ∏ i ∈ s, (a i)!) * ((2 * k - 1)‼ * Nat.multinomial s a)
      = 2 ^ k * ((∏ i ∈ s, (a i)!) * Nat.multinomial s a) * (2 * k - 1)‼ := by ring
    _ = (2 * k)! := by
          rw [Nat.multinomial_spec, ha, ← factorial_two_mul_eq]
    _ = (∏ i ∈ s, (2 * a i)!) * Nat.multinomial s (fun i => 2 * a i) := by
          rw [Nat.multinomial_spec, ← Finset.mul_sum, ha]
    _ = (2 ^ k * ∏ i ∈ s, (a i)!) *
          (Nat.multinomial s (fun i => 2 * a i) * ∏ i ∈ s, (2 * a i - 1)‼) := by
          rw [hprod_fact]
          ring

end Cslib.ForMathlib
