/-
Copyright (c) 2026 Bolton Bailey, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bolton Bailey, Samuel Schlesinger
-/

module
-- upstream: candidate (Mathlib, Algebra/Order/GroupWithZero/Basic)

public import CslibFrontier.Init
public import Mathlib.Algebra.Order.GroupWithZero.Basic

/-!
# Discrete log-convexity on a finite interval

For a nonnegative sequence, the adjacent inequalities `a (n+1) ^ 2 ≤ a n * a (n+2)`
imply the three-point interpolation inequality throughout the interval. Cross multiplication
avoids both division by zero and any need for logarithms. This works for the second moments
of a walk on a graph and for the absolute moments of a finite family.

## Main results

* `pow_le_pow_mul_pow_of_sq_le_mul` interpolates between the two endpoints.
-/

public section

namespace Cslib.ForMathlib

attribute [local instance] PosMulMono.toMulPosMono

variable {R : Type*} [CommMonoidWithZero R] [LinearOrder R]
  [PosMulStrictMono R] {a : ℕ → R} {i j k : ℕ}

/-- Compare the ratios of consecutive terms without dividing by either term. -/
private theorem step_le_step (ha : ∀ n, i ≤ n → n ≤ k → 0 ≤ a n)
    (h : ∀ n, i ≤ n → n + 2 ≤ k → a (n + 1) ^ 2 ≤ a n * a (n + 2))
    {s t : ℕ} (his : i ≤ s) (hst : s ≤ t) (htk : t < k) :
    a (s + 1) * a t ≤ a s * a (t + 1) := by
  induction t, hst using Nat.le_induction with
  | base => rw [mul_comm]
  | succ t hst ih =>
    rcases (ha (t + 1) (by omega) (by omega)).eq_or_lt with hz | hpos
    · rw [← hz, mul_zero]
      exact mul_nonneg (ha s his (by omega)) (ha _ (by omega) htk)
    refine le_of_mul_le_mul_left ?_ hpos
    calc
      _ = a (s + 1) * a (t + 1) ^ 2 := by rw [sq, mul_left_comm]
      _ ≤ a (s + 1) * (a t * a (t + 2)) :=
        mul_le_mul_of_nonneg_left (h t (his.trans hst) htk) (ha _ (by omega) (by omega))
      _ = a (s + 1) * a t * a (t + 2) := (mul_assoc ..).symm
      _ ≤ a s * a (t + 1) * a (t + 2) :=
        mul_le_mul_of_nonneg_right (ih (by omega)) (ha _ (by omega) htk)
      _ = _ := by rw [mul_assoc, mul_left_comm]

/-- Three-point interpolation for a nonnegative sequence that is log-convex on `[i, k]`.
Zero terms and coinciding indices are allowed. -/
theorem pow_le_pow_mul_pow_of_sq_le_mul [ZeroLEOneClass R] (hij : i ≤ j) (hjk : j ≤ k)
    (ha : ∀ n, i ≤ n → n ≤ k → 0 ≤ a n)
    (h : ∀ n, i ≤ n → n + 2 ≤ k → a (n + 1) ^ 2 ≤ a n * a (n + 2)) :
    a j ^ (k - i) ≤ a i ^ (k - j) * a k ^ (j - i) := by
  -- Bound the growth from i to j by using the later step at t for every factor.
  have shift (t : ℕ) (hjt : j ≤ t) (htk : t < k) :
      a j * a t ^ (j - i) ≤ a i * a (t + 1) ^ (j - i) := by
    induction j, hij using Nat.le_induction with
    | base => simp
    | succ j hij ih =>
      rw [Nat.succ_sub hij, pow_succ, pow_succ]
      calc
        _ = a t ^ (j - i) * (a (j + 1) * a t) := by ac_rfl
        _ ≤ a t ^ (j - i) * (a j * a (t + 1)) :=
          mul_le_mul_of_nonneg_left (step_le_step ha h hij (by omega) htk)
            (pow_nonneg (ha _ (by omega) (by omega)) _)
        _ = (a j * a t ^ (j - i)) * a (t + 1) := by ac_rfl
        _ ≤ (a i * a (t + 1) ^ (j - i)) * a (t + 1) :=
          mul_le_mul_of_nonneg_right (ih (by omega) (by omega)) (ha _ (by omega) htk)
        _ = _ := mul_assoc ..
  suffices ∀ t, j ≤ t → t ≤ k → a j ^ (t - i) ≤ a i ^ (t - j) * a t ^ (j - i) from
    this k hjk le_rfl
  intro t hjt htk
  induction t, hjt using Nat.le_induction with
  | base => simp
  | succ t hjt ih =>
    rw [Nat.succ_sub (hij.trans hjt), Nat.succ_sub hjt, pow_succ, pow_succ]
    calc
      _ ≤ a i ^ (t - j) * a t ^ (j - i) * a j :=
        mul_le_mul_of_nonneg_right (ih (by omega)) (ha _ hij hjk)
      _ = a i ^ (t - j) * (a j * a t ^ (j - i)) := by ac_rfl
      _ ≤ a i ^ (t - j) * (a i * a (t + 1) ^ (j - i)) :=
        mul_le_mul_of_nonneg_left (shift t hjt htk) (pow_nonneg (ha _ le_rfl (hij.trans hjk)) _)
      _ = _ := (mul_assoc ..).symm

end Cslib.ForMathlib
