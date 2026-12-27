/-
Copyright (c) 2026 SiliconRaven. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SiliconRaven
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith

/-!
# Counting coefficient rows and candidate regions

A pair of degree-`j` monomials in two blocks of `2m` variables indexes one coefficient row.
At the last degree, take a frequency threshold whose `b`th power strictly exceeds the
number of rows. The same threshold controls the sizes of the resulting regions.

## Main definitions

* `Cslib.Complexity.OCT.Dimension.d` counts pairs of monomials.
* `Cslib.Complexity.OCT.Dimension.B` rounds the threshold up strictly, even at integral ratios.
* `Cslib.Complexity.OCT.maxRegions` allows for the layers and the subsets of the last layer.

## Main results

* `Cslib.Complexity.OCT.Dimension.saturation` proves the strict inequality for the last degree.
* `Cslib.Complexity.OCT.Dimension.count` bounds the number of candidates exponentially.

## References

Adapted from SiliconRaven's [OCT/Dimension.lean][original].

[original]: https://github.com/SiliconRaven/odd-cycle-transversal/blob/8be4150a4016b828457e43c7ce3eda03986eff50/OCT/Dimension.lean
-/

public section

namespace Cslib.Complexity.OCT

namespace Dimension

open Finset Real

/-- Number of slots for a polynomial of bidegree (j,j) in two blocks of size 2m. -/
@[expose] def d (m j : ℕ) := ((2 * m + j - 1).choose j) ^ 2

/-- The least natural number strictly above the ratio for positive block size. -/
@[expose] def B (m b : ℕ) := 100 * m ^ 2 / b ^ 2 + 1

/-- Even with strict rounding, the threshold times the squared degree stays quadratic. -/
theorem region_bound {m b : ℕ} (hm : b ≤ m) : B m b * b * b ≤ 101 * m ^ 2 := by
  calc
    _ = (100 * m ^ 2 / b ^ 2) * b ^ 2 + b ^ 2 := by unfold B; ring
    _ ≤ 100 * m ^ 2 + m ^ 2 := add_le_add (Nat.div_mul_le_self _ _) (Nat.pow_le_pow_left hm 2)
    _ = _ := by ring

/-- For a positive block width, increasing the degree cannot decrease the dimension. -/
theorem mono {m : ℕ} (hm : 0 < m) : Monotone (d m) := by
  apply monotone_nat_of_le_succ
  intro j
  unfold d
  rw [show 2 * m + (j + 1) - 1 = (2 * m + j - 1) + 1 by omega, Nat.choose_succ_succ']
  exact Nat.pow_le_pow_left (Nat.le_add_right _ _) 2

private theorem bound {m b : ℕ} (hm : b ≤ m) :
    (d m b : ℝ) ≤ (9 * (m : ℝ) / b) ^ (2 * b) := by
  let n := 2 * m + b - 1
  have hn : b ≤ n := by unfold n; omega
  have hn' : (n : ℝ) ≤ 3 * m := by exact_mod_cast (by unfold n; omega : n ≤ 3 * m)
  have h : (n.choose b : ℝ) ≤ (9 * (m : ℝ) / b) ^ b := calc
    _ ≤ ∑ j ∈ range (b + 1), (n.choose j : ℝ) :=
        single_le_sum (fun j _ => Nat.cast_nonneg _) (mem_range.mpr (Nat.lt_succ_self b))
    _ ≤ (exp 1 / b * n) ^ b := sum_choose_le_exp_pow hn
    _ ≤ (3 / (b : ℝ) * (3 * m)) ^ b := by gcongr; exact exp_one_lt_three.le
    _ = _ := by ring
  rw [d, Nat.cast_pow, mul_comm 2 b, pow_mul]
  exact pow_le_pow_left₀ (Nat.cast_nonneg _) h _

/-- The threshold raised to the final degree strictly dominates the dimension. -/
theorem saturation {m b : ℕ} (hb : 0 < b) (hm : b ≤ m) : d m b < B m b ^ b := by
  have hn : 100 * m ^ 2 < B m b * b ^ 2 :=
    (Nat.div_lt_iff_lt_mul (by positivity)).1 (Nat.lt_succ_self _)
  have hr : (100 : ℝ) * (m : ℝ) ^ 2 < B m b * (b : ℝ) ^ 2 := by exact_mod_cast hn
  have hlt : (9 * (m : ℝ) / b) ^ 2 < B m b := by
    rw [div_pow, div_lt_iff₀ (by positivity)]
    nlinarith
  have h := bound hm
  rw [pow_mul] at h
  exact_mod_cast h.trans_lt (pow_lt_pow_left₀ hlt (sq_nonneg _) hb.ne')

end Dimension

open Finset

/-- Count space for all layers through degree `b` and every subset of each last-layer set. -/
@[expose] def maxRegions (m b : ℕ) :=
  (∑ j ∈ range (b + 1), Dimension.d m j) + 2 ^ b * Dimension.d m b

namespace Dimension

open Real

/-- A common exponential bound on the layer and subset contributions. -/
theorem count {m b : ℕ} (hb : 0 < b) (hm : b ≤ m) :
    (maxRegions m b : ℝ) ≤
      exp (10 * b * log (2 * (m : ℝ) / b)) := by
  unfold maxRegions
  have ht : (∑ j ∈ range (b + 1), d m j) ≤ (b + 1) * d m b := calc
    _ ≤ ∑ _ ∈ range (b + 1), d m b :=
      sum_le_sum (fun j hj => mono (hb.trans_le hm) (Nat.le_of_lt_succ (mem_range.mp hj)))
    _ = _ := by simp
  have htwo : b + 1 ≤ 2 ^ b := Nat.lt_two_pow_self
  have hfour : b + 1 + 2 ^ b ≤ 4 ^ b := by
    rw [show 4 = 2 * 2 by rfl, mul_pow]
    nlinarith
  have hsum : (∑ j ∈ range (b + 1), d m j) + 2 ^ b * d m b ≤ 4 ^ b * d m b := calc
    _ ≤ (b + 1 + 2 ^ b) * d m b := by rw [add_mul]; exact Nat.add_le_add_right ht _
    _ ≤ _ := Nat.mul_le_mul_right _ hfour
  let x := 2 * (m : ℝ) / b
  have hx : 2 ≤ x := (le_div_iff₀ (by positivity)).2 (by gcongr)
  have hx' : 0 < x := by linarith
  have he : (81 : ℝ) ≤ x ^ 8 :=
    (by norm_num : (81 : ℝ) ≤ 2 ^ 8).trans (pow_le_pow_left₀ (by norm_num) hx 8)
  calc
    _ ≤ (4 : ℝ) ^ b * d m b := by exact_mod_cast hsum
    _ ≤ 4 ^ b * (9 * (m : ℝ) / b) ^ (2 * b) :=
      mul_le_mul_of_nonneg_left (bound hm) (by positivity)
    _ = (81 * x ^ 2) ^ b := by rw [pow_mul, ← mul_pow]; congr 1; unfold x; ring
    _ ≤ (x ^ 8 * x ^ 2) ^ b := by gcongr
    _ = x ^ (10 * b) := by rw [← pow_add, ← pow_mul]
    _ = exp (10 * b * log x) := by rw [← exp_log (pow_pos hx' _), log_pow]; push_cast; rfl

end Dimension

end Cslib.Complexity.OCT
