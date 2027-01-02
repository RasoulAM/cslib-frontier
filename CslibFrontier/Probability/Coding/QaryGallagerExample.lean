/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Probability.Coding.QaryGallager
public import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Binary Gallager exponent at crossover probability one tenth

Roth's binary example evaluates capacity, the critical rate and the optimized
Gallager exponent at rate zero. The channel formulas are in nats, so the
numerical bounds below divide their values by `log 2` to give bits.
-/

public section

namespace Cslib.Code

open Real Cslib.Probability.PMF

private theorem sqrt_nine_tenths_eq_three_mul_sqrt_tenth : sqrt (9 / 10) = 3 * sqrt (1 / 10) := by
  rw [show (9 / 10 : ℝ) = 9 * (1 / 10) by ring, sqrt_mul (by norm_num : (0 : ℝ) ≤ 9),
    show (9 : ℝ) = 3 ^ 2 by norm_num, sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]

/-- At crossover probability `1/10` the tilted crossover at Gallager parameter one
is exactly `1/4`, as used in [Roth2006], Example 4.7, p. 146. -/
theorem gallagerCriticalCrossover_binary_tenth :
    gallagerCriticalCrossover 2 (1 / 10) = 1 / 4 := by
  rw [gallagerCriticalCrossover_eq (by decide) (by positivity)]
  norm_num only [Nat.cast_ofNat, Nat.cast_one, sub_self,
    show (2 - 1 : ℝ) = 1 by norm_num, mul_one]
  rw [sqrt_nine_tenths_eq_three_mul_sqrt_tenth]
  have h : sqrt (1 / 10) ≠ 0 := (sqrt_pos.2 (by norm_num)).ne'
  field_simp
  norm_num

/-- The binary channel capacity in bits at crossover probability `1/10` rounds
to `0.5310` at four decimal places [Roth2006], Example 4.7, p. 146. -/
theorem gallagerCapacity_binary_tenth_bounds :
    0.53095 < (log 2 - qaryEntropy 2 (1 / 10)) / log 2 ∧
      (log 2 - qaryEntropy 2 (1 / 10)) / log 2 < 0.53105 := by
  have hcap : log 2 - qaryEntropy 2 (1 / 10) = (9 / 5) * log 3 - log 5 := by
    rw [qaryEntropy_two, binEntropy_eq_negMulLog_add_negMulLog_one_sub]
    unfold negMulLog
    rw [show (1 - 1 / 10 : ℝ) = 9 / 10 by norm_num]
    rw [log_div (by norm_num : (1 : ℝ) ≠ 0) (by norm_num : (10 : ℝ) ≠ 0),
      log_div (by norm_num : (9 : ℝ) ≠ 0) (by norm_num : (10 : ℝ) ≠ 0),
      show log 9 = 2 * log 3 by
        rw [show (9 : ℝ) = 3 ^ 2 by norm_num, log_pow]
        norm_num,
      log_one, log_ten_eq]
    ring
  rw [hcap]
  have h2 : 0 < log 2 := log_pos (by norm_num)
  constructor
  · refine (lt_div_iff₀ h2).2 ?_
    linarith [log_two_lt_d9, log_three_gt_d9, log_five_lt_d9]
  · refine (div_lt_iff₀ h2).2 ?_
    linarith [log_two_gt_d9, log_three_lt_d9, log_five_gt_d9]

/-- The critical rate in bits for the binary channel at crossover probability
`1/10` rounds to `0.1887` at four decimal places [Roth2006], Example 4.7, p. 146. -/
theorem gallagerCriticalRate_binary_tenth_bounds :
    0.18865 < (log 2 - qaryEntropy 2 (gallagerCriticalCrossover 2 (1 / 10))) / log 2 ∧
      (log 2 - qaryEntropy 2 (gallagerCriticalCrossover 2 (1 / 10))) / log 2 < 0.18875 := by
  have hcrit : log 2 - qaryEntropy 2 (gallagerCriticalCrossover 2 (1 / 10)) =
      (3 / 4) * log 3 - log 2 := by
    rw [gallagerCriticalCrossover_binary_tenth, qaryEntropy_two,
      binEntropy_eq_negMulLog_add_negMulLog_one_sub]
    unfold negMulLog
    rw [show (1 - 1 / 4 : ℝ) = 3 / 4 by norm_num]
    rw [log_div (by norm_num : (1 : ℝ) ≠ 0) (by norm_num : (4 : ℝ) ≠ 0),
      log_div (by norm_num : (3 : ℝ) ≠ 0) (by norm_num : (4 : ℝ) ≠ 0),
      log_one, log_four_eq]
    ring
  rw [hcrit]
  have h2 : 0 < log 2 := log_pos (by norm_num)
  constructor
  · refine (lt_div_iff₀ h2).2 ?_
    linarith [log_two_lt_d9, log_three_gt_d9]
  · refine (div_lt_iff₀ h2).2 ?_
    linarith [log_two_gt_d9, log_three_lt_d9]

/-- The optimized Gallager exponent in bits at rate zero for crossover probability
`1/10` rounds to `0.3219` at four decimal places [Roth2006], Example 4.7, p. 146. -/
theorem gallagerRateExponent_binary_tenth_zero_bounds
    (hp : (1 / 10 : ℝ) ∈ Set.Icc 0 1) :
    0.32185 < gallagerRateExponent (qarySymmetric (F := ZMod 2) hp) 0 / log 2 ∧
      gallagerRateExponent (qarySymmetric (F := ZMod 2) hp) 0 / log 2 < 0.32195 := by
  have h2 : 0 < log 2 := log_pos (by norm_num)
  have hcrit : 0 ≤ log (Fintype.card (ZMod 2)) -
      qaryEntropy (Fintype.card (ZMod 2))
        (gallagerCriticalCrossover (Fintype.card (ZMod 2)) (1 / 10)) := by
    rw [ZMod.card]
    have hb := (lt_div_iff₀ h2).1 gallagerCriticalRate_binary_tenth_bounds.1
    linarith
  rw [gallagerRateExponent_qarySymmetric_eq_linear hp hcrit, ZMod.card]
  have hl : 2 * log (3 * sqrt (1 / 10) + sqrt (1 / 10)) = 3 * log 2 - log 5 := by
    rw [show 3 * sqrt (1 / 10) + sqrt (1 / 10) = 4 * sqrt (1 / 10) by ring,
      log_mul (by norm_num : (4 : ℝ) ≠ 0) (sqrt_pos.2 (by norm_num : (0 : ℝ) < 1 / 10)).ne',
      log_sqrt (by norm_num),
      log_div (by norm_num : (1 : ℝ) ≠ 0) (by norm_num : (10 : ℝ) ≠ 0),
      log_one, log_four_eq, log_ten_eq]
    ring
  norm_num only [Nat.cast_ofNat, Nat.cast_one,
    show (2 - 1 : ℝ) = 1 by norm_num, mul_one, sub_zero]
  rw [sqrt_nine_tenths_eq_three_mul_sqrt_tenth, hl]
  constructor
  · refine (lt_div_iff₀ h2).2 ?_
    linarith [log_two_lt_d9, log_five_gt_d9]
  · refine (div_lt_iff₀ h2).2 ?_
    linarith [log_two_gt_d9, log_five_lt_d9]

end Cslib.Code
