/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Probability.AdditiveChannel
public import CslibFrontier.Probability.BinaryKL
import CslibFrontier.Probability.Entropy.Fano
import CslibFrontier.Probability.PMF.Marginal
import CslibFrontier.Probability.PMF.ToReal

/-!
# Information capacity of the binary Z-channel

Exercise 6.8 of [GuruswamiRudraSudan2025]. The gap to capacity is the divergence of
the output from a coin with bias one fifth. This computes single-use information capacity.
-/

public section

namespace Cslib.Probability.PMF

open Real

/-- A zero is noiseless and a one becomes a fair bit. -/
noncomputable def halfZChannel (x : Bool) : PMF Bool :=
  if x then coin ⟨1 / 2, by constructor <;> norm_num⟩ else PMF.pure false

/-- The maximizing input assigns mass two fifths to one. -/
theorem mutualInfo_halfZChannel (μ : PMF Bool) :
    mutualInfo (channelJoint μ halfZChannel) =
      logb 2 (5 / 4) - binaryKL ((μ true).toReal / 2) (1 / 5) / log 2 := by
  have hl := Real.log_pos one_lt_two
  have hout : (μ.bind halfZChannel true).toReal = (μ true).toReal / 2 := by
    rw [bind_apply_toReal, Fintype.sum_bool]
    simp [halfZChannel, coin_apply_toReal, PMF.pure_apply, div_eq_mul_inv]
  have hc : conditionalEntropy (channelJoint μ halfZChannel) = (μ true).toReal := by
    rw [channelJoint, conditionalEntropy_bind_pair, Fintype.sum_bool]
    simp [halfZChannel, entropy_coin, one_div, binEntropy_two_inv, hl.ne']
  rw [mutualInfo_eq_entropy_map_snd_sub_conditionalEntropy, hc, channelJoint, map_snd_bind_pair,
    entropy_bool, hout, binaryKL_eq_neg_binEntropy_sub (by norm_num) (by norm_num),
    show (1 : ℝ) - 1 / 5 = 4 / 5 by norm_num, logb,
    log_div (by norm_num) (by norm_num), log_div (by norm_num) (by norm_num),
    log_div (by norm_num) (by norm_num), log_one,
    show log 4 = 2 * log 2 by
      rw [show (4 : ℝ) = 2 * 2 by norm_num, log_mul (by norm_num) (by norm_num), two_mul]]
  field_simp
  ring

/-- Exercise 6.8, in bits per channel use. -/
theorem infoCapacity_halfZChannel : infoCapacity halfZChannel = logb 2 (5 / 4) := by
  apply infoCapacity_eq_of_isGreatest (coin ⟨2 / 5, by constructor <;> norm_num⟩)
  · intro μ
    rw [mutualInfo_halfZChannel]
    exact sub_le_self _ (div_nonneg (binaryKL_nonneg
      ⟨by positivity, by linarith [toReal_apply_le_one μ true]⟩
      (by constructor <;> norm_num)) (log_pos one_lt_two).le)
  · rw [mutualInfo_halfZChannel, coin_apply_toReal]
    norm_num [show (2 : ℝ) / 5 / 2 = 1 / 5 by norm_num, binaryKL_self]

end Cslib.Probability.PMF
