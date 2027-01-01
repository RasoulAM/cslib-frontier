/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate (cslib, addition to Cslib/Foundations/Data/Nat/Factorial.lean)

public import CslibFrontier.Init
public import Cslib.Foundations.Data.Nat.Factorial
public import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Analysis.Complex.Exponential

/-!
# Factorial estimates

Elementary bounds comparing factorials and powers.

## Main results

* `Nat.pow_self_le_three_pow_mul_factorial`: `n ^ n ≤ 3 ^ n * n!`.
* `Nat.choose_mul_pow_le_three_mul_pow`: `m.choose k * k ^ k ≤ (3 * m) ^ k`.
* `Nat.half_pow_half_le_factorial`: `(n / 2) ^ (n / 2) ≤ n!`.
* `Nat.factorial_mul_pow_le`: `a! * a ^ b ≤ b! * a ^ a`.
-/

public section

namespace Nat

/-- Elementary factorial estimate: `n ^ n ≤ 3 ^ n * n!`, from `n ^ n / n! ≤ exp n` and `e ≤ 3`. -/
theorem pow_self_le_three_pow_mul_factorial (n : ℕ) :
    n ^ n ≤ 3 ^ n * n.factorial := by
  have h := Real.pow_div_factorial_le_exp (x := (n : ℝ)) (by positivity) n
  have he : Real.exp (n : ℝ) ≤ (3 : ℝ) ^ n := by
    calc
      Real.exp (n : ℝ) = Real.exp 1 ^ n := by
        rw [← Real.exp_natCast_mul, mul_one]
      _ ≤ (3 : ℝ) ^ n := by
        apply pow_le_pow_left₀ (Real.exp_pos 1).le
        exact (Real.exp_le_two_add_div_two_sub zero_le_one one_lt_two).trans (by norm_num)
  have hf : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  have hn := (div_le_iff₀ hf).mp (h.trans he)
  exact_mod_cast hn

/-- Elementary binomial-power estimate: `m.choose k * k ^ k ≤ (3 * m) ^ k`. -/
theorem choose_mul_pow_le_three_mul_pow (m k : ℕ) : m.choose k * k ^ k ≤ (3 * m) ^ k := by
  refine Nat.le_of_mul_le_mul_right ?_ (Nat.factorial_pos k)
  rw [mul_right_comm, mul_comm (m.choose k), ← Nat.descFactorial_eq_factorial_mul_choose,
    mul_pow, mul_comm (3 ^ k) (m ^ k), mul_assoc]
  exact Nat.mul_le_mul (Nat.descFactorial_le_pow m k) (Nat.pow_self_le_three_pow_mul_factorial k)

/-- Elementary lower bound on factorials: `(n / 2) ^ (n / 2) ≤ n!`. -/
theorem half_pow_half_le_factorial (n : ℕ) : (n / 2) ^ (n / 2) ≤ n.factorial := by
  have h := Nat.factorial_mul_pow_sub_le_factorial (Nat.le_add_right (n / 2) (n / 2))
  rw [Nat.add_sub_cancel_left] at h
  exact (Nat.le_mul_of_pos_left _ (Nat.factorial_pos _)).trans
    (h.trans (Nat.factorial_le (by omega)))

/-- Factorial-power comparison: `a! * a ^ b ≤ b! * a ^ a` for all `a b : ℕ`.
When `a ≤ b`, this rearranges `Nat.factorial_mul_pow_sub_le_factorial`; when `b ≤ a`,
each factor `b + 1, …, a` in `a! / b!` is at most `a`. -/
theorem factorial_mul_pow_le (a b : ℕ) : a.factorial * a ^ b ≤ b.factorial * a ^ a := by
  rcases le_total a b with hle | hle
  · have hsub := Nat.factorial_mul_pow_sub_le_factorial hle
    calc a.factorial * a ^ b
        = a.factorial * a ^ (b - a) * a ^ a := by
            rw [Nat.mul_assoc, ← Nat.pow_add, Nat.sub_add_cancel hle]
      _ ≤ b.factorial * a ^ a := Nat.mul_le_mul_right _ hsub
  · have hfac : a.factorial ≤ b.factorial * a ^ (a - b) := by
      rw [← Nat.factorial_mul_descFactorial (Nat.sub_le a b), show a - (a - b) = b by omega]
      exact Nat.mul_le_mul_left _ (Nat.descFactorial_le_pow _ _)
    calc a.factorial * a ^ b
        ≤ (b.factorial * a ^ (a - b)) * a ^ b := Nat.mul_le_mul_right _ hfac
      _ = b.factorial * a ^ a := by
            rw [Nat.mul_assoc, ← Nat.pow_add, Nat.sub_add_cancel hle]

end Nat
