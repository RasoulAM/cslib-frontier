/-
Copyright (c) 2026 Samuel Schlesinger, Richard Dodson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Richard Dodson
-/

module
-- upstream: candidate (Mathlib, `Mathlib/Data/Nat/Choose/Sum.lean`)

public import CslibFrontier.Init
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Order.Ring.Defs
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Nat.Choose.Sum

/-!
# Alternating binomial sums

Summing the first terms of the binomial expansion of `(1 - 1)^d` bounds the indicator
of `d = 0` from below at even length and from above at odd length. These are the
pointwise inequalities behind the Bonferroni bounds. Multiplying by a second binomial
coefficient gives the exact-count indicator used in binomial inversion.

## Main results

* `Cslib.ForMathlib.sum_Icc_alternating_choose_mul_choose`
* `Cslib.ForMathlib.sum_neg_one_pow_mul_choose_zero`
* `Cslib.ForMathlib.sum_neg_one_pow_mul_choose_even_le`
* `Cslib.ForMathlib.le_sum_neg_one_pow_mul_choose_odd`
-/

public section

namespace Cslib.ForMathlib

open Finset

private theorem sum_Icc_alternating_choose_mul_choose_int {s b : ℕ} (hsb : s ≤ b) (t : ℕ) :
    ∑ r ∈ Icc t b, (-1 : ℤ) ^ (r - t) * (s.choose r : ℤ) * (r.choose t : ℤ) =
      if s = t then 1 else 0 := by
  rw [← sum_subset (Icc_subset_Icc_right hsb) fun r hr hnot => by
    simp only [mem_Icc] at hr hnot
    rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, mul_zero, zero_mul]]
  by_cases hts : t ≤ s
  · rw [← Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range, Nat.sub_add_comm hts]
    have hterm (j : ℕ) :
        (-1 : ℤ) ^ (t + j - t) * (s.choose (t + j) : ℤ) * ((t + j).choose t : ℤ) =
          (s.choose t : ℤ) * ((-1 : ℤ) ^ j * ((s - t).choose j : ℤ)) := by
      have hcm := Nat.choose_mul (n := s) (Nat.le_add_right t j)
      rw [Nat.add_sub_cancel_left] at hcm ⊢
      rw [mul_assoc, show (s.choose (t + j) : ℤ) * ((t + j).choose t : ℤ) =
        (s.choose t : ℤ) * ((s - t).choose j : ℤ) by exact_mod_cast hcm, mul_left_comm]
    rw [sum_congr rfl fun j _ => hterm j, ← mul_sum, Int.alternating_sum_range_choose]
    rcases eq_or_ne s t with rfl | hne
    · simp
    · simp [hne, Nat.sub_ne_zero_of_lt (lt_of_le_of_ne hts hne.symm)]
  · rw [ite_eq_right (by omega)]
    exact sum_eq_zero fun r hr => by
      have := (mem_Icc.mp hr).1
      rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, mul_zero, zero_mul]

/-- The alternating binomial inversion kernel is `1` at `s = t` and `0` otherwise.
Extending the upper endpoint past `s` contributes only zero summands. -/
theorem sum_Icc_alternating_choose_mul_choose {R : Type*} [Ring R] {s b : ℕ} (hsb : s ≤ b) (t : ℕ) :
    ∑ r ∈ Icc t b, (-1 : R) ^ (r - t) * (s.choose r : R) * (r.choose t : R) =
      if s = t then 1 else 0 := by
  have h := congrArg (Int.castRingHom R) (sum_Icc_alternating_choose_mul_choose_int hsb t)
  simpa only [map_sum, map_mul, map_pow, map_neg, map_one, map_zero, apply_ite,
    Int.coe_castRingHom, Int.cast_natCast] using h

variable (R : Type*) [Ring R]

/-- A partial alternating binomial sum in any ring, by casting the integer identity. -/
private theorem sum_neg_one_pow_mul_choose_succ (d m : ℕ) :
    ∑ r ∈ range (m + 1), (-1 : R) ^ r * ((d + 1).choose r : R) =
      (-1 : R) ^ m * (d.choose m : R) := by
  simpa using congrArg (Int.cast (R := R))
    (Int.alternating_sum_range_choose_eq_choose (n := d) (m := m))

/-- At order zero every nonempty partial sum consists of one followed by zeros. -/
theorem sum_neg_one_pow_mul_choose_zero {n : ℕ} (hn : 0 < n) :
    ∑ r ∈ range n, (-1 : R) ^ r * ((0 : ℕ).choose r : R) = 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  simp [sum_range_succ']

variable [PartialOrder R] [IsOrderedRing R]

/-- An even number of terms gives a lower bound on the indicator of `d = 0`. -/
theorem sum_neg_one_pow_mul_choose_even_le (d m : ℕ) :
    ∑ r ∈ range (2 * m), (-1 : R) ^ r * (d.choose r : R) ≤ if d = 0 then 1 else 0 := by
  cases m with
  | zero => simp [apply_ite]
  | succ m =>
    cases d with
    | zero => rw [sum_neg_one_pow_mul_choose_zero R (by omega), ite_eq_left rfl]
    | succ d =>
      rw [ite_eq_right (Nat.succ_ne_zero d), Nat.mul_succ, sum_neg_one_pow_mul_choose_succ,
        pow_succ, pow_mul, neg_one_sq, one_pow, one_mul, neg_one_mul]
      exact neg_nonpos.mpr (Nat.cast_nonneg _)

/-- An odd number of terms gives an upper bound on the indicator of `d = 0`. -/
theorem le_sum_neg_one_pow_mul_choose_odd (d m : ℕ) :
    (if d = 0 then 1 else 0) ≤ ∑ r ∈ range (2 * m + 1), (-1 : R) ^ r * (d.choose r : R) := by
  cases d with
  | zero => rw [sum_neg_one_pow_mul_choose_zero R (Nat.succ_pos _), ite_eq_left rfl]
  | succ d =>
    rw [ite_eq_right (Nat.succ_ne_zero d), sum_neg_one_pow_mul_choose_succ, pow_mul, neg_one_sq,
      one_pow, one_mul]
    exact Nat.cast_nonneg _

end Cslib.ForMathlib
