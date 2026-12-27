/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.BooleanAnalysis.Tribes
public import CslibFrontier.Foundations.BooleanAnalysis.Influence
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import CslibFrontier.Foundations.Analysis.SpecialFunctions.ExpBounds
import CslibFrontier.Foundations.BooleanAnalysis.TribesInfluence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sharp asymptotics for nearly balanced Tribes

For width `w` write `s = tribesSize w` and `n = s w`. The maximality of `s`
puts `(1 - 2^(-w))^s` at least one half. Taking logarithms and keeping a
quadratic term shows that the deficit of `s` from `(ln 2) 2^w` stays bounded
away from zero.

## Main results

* `Cslib.BitString.tribesSize_gap` and
  `Cslib.BitString.tribes_length_gap` give explicit bounds on the deficits.
* `Cslib.BitString.tendsto_tribes_length_ratio` gives the ratio of consecutive input lengths.
* `Cslib.BitString.tendsto_log_tribes_length_div`,
  `Cslib.BitString.tendsto_tribes_length_div_log_mul_inv_pow` and
  `Cslib.BitString.tendsto_tribes_width_sub`
  relate the width to the input length.
* `Cslib.BitString.tribes_bias_le` bounds the bias in terms of the input length.
* `Cslib.BitString.eventually_influence_tribes_div_log` and
  `Cslib.BitString.tendsto_totalInfluence_tribes_div_log`
  identify the leading constants of the influences.

## References

* [R. O'Donnell, *Analysis of Boolean Functions*][ODonnell2014], §4.2,
  Propositions 4.12 and 4.13, p. 97.
-/

public section

namespace Cslib.BitString

open Filter Real
open scoped Topology BigOperators

/-- **Number of tribes** [O'Donnell, Proposition 4.12][ODonnell2014].
The constants bounding the deficit are explicit. Multiplication by `w` gives
the corresponding linear deficit for the input length. -/
theorem tribesSize_gap (w : ℕ) :
    1 / 4 ≤ log 2 * 2 ^ w - tribesSize w ∧ log 2 * 2 ^ w - tribesSize w ≤ 1 + log 2 := by
  rcases Nat.eq_zero_or_pos w with rfl | hw
  · have h : tribesSize 0 = 0 := by
      simpa using tribesSize_lt_two_pow 0
    have hl := one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
    rw [h, Nat.cast_zero, pow_zero, mul_one, sub_zero]
    constructor <;> linarith
  let p := (2⁻¹ : ℝ) ^ w
  have hp : 0 < p := by
    unfold p
    positivity
  have hp' : p < 1 := pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
  have hcancel : (2 : ℝ) ^ w * p = 1 := by simp [p]
  have hbase := sub_pos.mpr hp'
  have h₁ := log_le_log (by norm_num) (one_div_two_le_pow_tribesSize w)
  have h₂ := log_le_log (pow_pos hbase _) (pow_tribesSize_add_one_lt_one_div_two w).le
  rw [log_pow, one_div, log_inv] at h₁ h₂
  rw [Nat.cast_add, Nat.cast_one] at h₂
  have hs : (2 : ℝ) ^ (w - 1) ≤ tribesSize w := by
    exact_mod_cast two_pow_sub_one_le_tribesSize hw
  constructor
  · have hhalf : 1 / 2 ≤ tribesSize w * p := by
      have he : (2 : ℝ) ^ w = 2 ^ (w - 1) * 2 := by rw [← pow_succ, Nat.sub_add_cancel hw]
      rw [he] at hcancel
      nlinarith [mul_le_mul_of_nonneg_right hs hp.le]
    have hquad : log (1 - p) ≤ -(p + p ^ 2 / 2) := by
      have ht := one_add_le_exp_sub_sq_div_two_add_cube_div_three (-p)
      rw [← sub_eq_add_neg, ← log_le_iff_le_exp hbase] at ht
      linarith only [ht, pow_pos hp 3]
    have hu := mul_le_mul_of_nonneg_left hquad
      (Nat.cast_nonneg (tribesSize w) : (0 : ℝ) ≤ _)
    apply le_of_mul_le_mul_right _ hp
    linarith only [h₁.trans hu, congrArg (log 2 * ·) hcancel,
      mul_le_mul_of_nonneg_right hhalf hp.le]
  · have hl := mul_le_mul_of_nonneg_left (one_sub_inv_le_log_of_pos hbase)
      (by positivity : (0 : ℝ) ≤ tribesSize w + 1)
    have hb := mul_le_mul_of_nonneg_right (hl.trans h₂) hbase.le
    have he : (1 - (1 - p)⁻¹) * (1 - p) = -p := by
      rw [sub_mul, inv_mul_cancel₀ hbase.ne']
      ring
    rw [mul_assoc, he] at hb
    apply le_of_mul_le_mul_right _ hp
    linarith only [hb, congrArg (log 2 * ·) hcancel]

/-- The input length falls short of its leading term by an amount linear in the width. -/
theorem tribes_length_gap (w : ℕ) :
    (w : ℝ) / 4 ≤ log 2 * w * 2 ^ w - tribesSize w * w ∧
      log 2 * w * 2 ^ w - tribesSize w * w ≤ (1 + log 2) * w := by
  obtain ⟨h₁, h₂⟩ := tribesSize_gap w
  have hp := Nat.cast_nonneg (α := ℝ) w
  constructor
  · linarith only [mul_le_mul_of_nonneg_right h₁ hp]
  · linarith only [mul_le_mul_of_nonneg_right h₂ hp]

private theorem tendsto_inv_two_pow :
    Tendsto (fun w : ℕ => (2⁻¹ : ℝ) ^ w) atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

private theorem tendsto_tribesSize_mul_inv_pow :
    Tendsto (fun w : ℕ => tribesSize w * (2⁻¹ : ℝ) ^ w) atTop (𝓝 (log 2)) := by
  have hlo := (tendsto_const_nhds (x := log 2)).sub (tendsto_inv_two_pow.const_mul (1 + log 2))
  rw [mul_zero, sub_zero] at hlo
  have hb : ∀ w : ℕ,
      log 2 - (1 + log 2) * (2⁻¹ : ℝ) ^ w ≤ tribesSize w * (2⁻¹ : ℝ) ^ w ∧
      tribesSize w * (2⁻¹ : ℝ) ^ w ≤ log 2 := by
    intro w
    have hp : (0 : ℝ) ≤ 2⁻¹ ^ w := by positivity
    have h₁ := mul_le_mul_of_nonneg_right (tribesSize_gap w).1 hp
    have h₂ := mul_le_mul_of_nonneg_right (tribesSize_gap w).2 hp
    rw [sub_mul, mul_assoc, ← mul_pow, mul_inv_cancel₀ two_ne_zero, one_pow, mul_one] at h₁ h₂
    constructor <;> linarith
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlo tendsto_const_nhds
    (fun w => (hb w).1) (fun w => (hb w).2)

private theorem tribesSize_pos {w : ℕ} (hw : 1 ≤ w) : (0 : ℝ) < tribesSize w :=
  Nat.cast_pos.mpr (lt_of_lt_of_le Nat.one_le_two_pow (two_pow_sub_one_le_tribesSize hw))

/-- Consecutive input lengths for the nearly balanced Tribes have ratio tending to two. -/
theorem tendsto_tribes_length_ratio :
    Tendsto (fun w : ℕ => (tribesSize (w + 1) * (w + 1) : ℝ) / (tribesSize w * w))
      atTop (𝓝 2) := by
  have h := tendsto_tribesSize_mul_inv_pow
  have hl := (h.comp (tendsto_add_atTop_nat 1)).div h (log_pos (by norm_num : (1 : ℝ) < 2)).ne'
  have hw := tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hr := (hl.mul (hw.const_add 1)).const_mul 2
  rw [div_self (log_pos (by norm_num : (1 : ℝ) < 2)).ne', add_zero, one_mul, mul_one] at hr
  refine hr.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with w hw
  have hsp := tribesSize_pos hw
  have hwp : (0 : ℝ) < w := Nat.cast_pos.mpr hw
  simp only [Pi.div_apply, Function.comp_apply, pow_succ, inv_pow]
  field_simp

/-- The natural logarithm of the Tribes input length divided by its width tends to `ln 2`. -/
theorem tendsto_log_tribes_length_div :
    Tendsto (fun w : ℕ => log (tribesSize w * w : ℝ) / w) atTop (𝓝 (log 2)) := by
  have h₁ := (tendsto_tribesSize_mul_inv_pow.log
    (log_pos (by norm_num : (1 : ℝ) < 2)).ne').div_atTop tendsto_natCast_atTop_atTop
  have h₂ := Cslib.ForMathlib.Real.tendsto_log_pow_div_natCast 1
  simp only [pow_one] at h₂
  have h := (h₁.add h₂).add_const (log 2)
  rw [add_zero, zero_add] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with w hw
  have hsp := tribesSize_pos hw
  have hwp : (0 : ℝ) < w := Nat.cast_pos.mpr hw
  rw [log_mul hsp.ne' (by positivity), log_pow, log_inv, log_mul hsp.ne' hwp.ne']
  field_simp
  ring

/-- The input length divided by its natural logarithm is asymptotic to `2^w`. -/
theorem tendsto_tribes_length_div_log_mul_inv_pow :
    Tendsto (fun w : ℕ => (tribesSize w * w : ℝ) / log (tribesSize w * w : ℝ) * 2⁻¹ ^ w)
      atTop (𝓝 1) := by
  have hlog := log_pos (by norm_num : (1 : ℝ) < 2)
  have h := tendsto_tribesSize_mul_inv_pow.div tendsto_log_tribes_length_div hlog.ne'
  rw [div_self hlog.ne'] at h
  exact h.congr fun w => by
    simp only [Pi.div_apply, div_div_eq_mul_div]
    ring

private theorem two_pow_le_tribes_length {w : ℕ} (hw : 2 ≤ w) :
    (2 : ℝ) ^ w ≤ tribesSize w * w := by
  have hw' : 1 ≤ w := by omega
  have h := Nat.mul_le_mul (two_pow_sub_one_le_tribesSize hw') hw
  rw [← pow_succ, Nat.sub_add_cancel hw'] at h
  exact_mod_cast h

/-- Writing `n = s w`, the difference between `w` and `log₂ n - log₂(ln n)` tends to zero. -/
theorem tendsto_tribes_width_sub :
    Tendsto (fun w : ℕ => (w : ℝ) -
      (log (tribesSize w * w : ℝ) - log (log (tribesSize w * w : ℝ))) / log 2)
      atTop (𝓝 0) := by
  have h := (tendsto_tribes_length_div_log_mul_inv_pow.log one_ne_zero).neg.div_const (log 2)
  rw [log_one, neg_zero, zero_div] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with w hw
  have hn := (one_lt_pow₀ (by norm_num : (1 : ℝ) < 2) (by omega : w ≠ 0)).trans_le
    (two_pow_le_tribes_length hw)
  have hn' := zero_lt_one.trans hn
  have hl := log_pos hn
  have htwo := log_pos (by norm_num : (1 : ℝ) < 2)
  rw [log_mul (by positivity) (by positivity), log_div hn'.ne' hl.ne', log_pow, log_inv]
  field_simp
  ring

/-- At every positive width the probability of truth falls short of one half
by at most `log n / n`, where `n` is the input length. At width one the shortfall is zero. -/
theorem tribes_bias_le {w : ℕ} (hw : 1 ≤ w) :
    0 ≤ 1 / 2 - (𝔼 x, bitVal ℝ (tribes w (tribesSize w) x)) ∧
      1 / 2 - (𝔼 x, bitVal ℝ (tribes w (tribesSize w) x)) ≤
        log (tribesSize w * w : ℝ) / (tribesSize w * w : ℝ) := by
  have h₁ := one_div_two_le_pow_tribesSize w
  constructor
  · rw [expect_bitVal_tribes]
    linarith
  rcases hw.eq_or_lt with rfl | hw
  · have h : tribesSize 1 = 1 := by
      have hl := two_pow_sub_one_le_tribesSize (le_refl 1)
      have hu := tribesSize_lt_two_pow 1
      norm_num at hl hu
      omega
    norm_num [h, expect_bitVal_tribes]
  have hb := abs_expect_bitVal_tribes_sub_half_le h₁ (pow_tribesSize_add_one_lt_one_div_two w)
  refine le_trans ?_ (hb.trans ?_)
  · rw [abs_sub_comm]
    exact le_abs_self _
  have hn := two_pow_le_tribes_length hw
  have hl := log_le_log (by positivity) hn
  rw [log_pow] at hl
  rw [le_div_iff₀ (lt_of_lt_of_le (by positivity) hn), inv_pow, ← div_eq_inv_mul,
    div_le_iff₀ (by positivity)]
  apply le_trans _ (mul_le_mul_of_nonneg_right hl (by positivity))
  linarith only [(tribes_length_gap w).1, Nat.cast_nonneg (α := ℝ) w]

private theorem tendsto_pow_tribesSize :
    Tendsto (fun w : ℕ => (1 - (2⁻¹ : ℝ) ^ w) ^ tribesSize w) atTop (𝓝 (1 / 2)) := by
  have hi := tendsto_inv_two_pow.const_add (1 / 2)
  rw [add_zero] at hi
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hi
    one_div_two_le_pow_tribesSize fun w => ?_
  have h := abs_expect_bitVal_tribes_sub_half_le (one_div_two_le_pow_tribesSize w)
    (pow_tribesSize_add_one_lt_one_div_two w)
  rw [expect_bitVal_tribes, abs_le] at h
  linarith

/-- **Sharp total influence of Tribes** [O'Donnell, Proposition 4.13][ODonnell2014].
The ratio to the natural logarithm of the input length tends to one. -/
theorem tendsto_totalInfluence_tribes_div_log :
    Tendsto (fun w : ℕ => totalInfluence (fun x => signVal (tribes w (tribesSize w) x)) /
      log (tribesSize w * w : ℝ)) atTop (𝓝 1) := by
  have hbase := tendsto_inv_two_pow.const_sub 1
  rw [sub_zero] at hbase
  have h := tendsto_tribes_length_div_log_mul_inv_pow.mul
    ((tendsto_pow_tribesSize.const_mul 2).div hbase one_ne_zero)
  rw [div_one, one_mul, show (2 : ℝ) * (1 / 2) = 1 by norm_num] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with w hw
  have hs := Nat.one_le_two_pow.trans (two_pow_sub_one_le_tribesSize hw)
  have hp : 0 < 1 - (2⁻¹ : ℝ) ^ w :=
    sub_pos.mpr (pow_lt_one₀ (by norm_num) (by norm_num) (by omega))
  have he : (2⁻¹ : ℝ) ^ (w - 1) = 2 * 2⁻¹ ^ w := by
    conv =>
      rhs
      rw [← Nat.sub_add_cancel hw, pow_succ]
    ring
  have he' : (1 - (2⁻¹ : ℝ) ^ w) ^ tribesSize w / (1 - 2⁻¹ ^ w) =
      (1 - 2⁻¹ ^ w) ^ (tribesSize w - 1) := by
    rw [div_eq_iff hp.ne', ← pow_succ, Nat.sub_add_cancel hs]
  simp only [Pi.div_apply]
  rw [totalInfluence_tribes, Nat.cast_mul, he, mul_div_assoc 2, he']
  ring

/-- **Sharp individual influences of Tribes** [O'Donnell, Proposition 4.13][ODonnell2014].
The relative error tends to zero uniformly in the choice of coordinate. -/
theorem eventually_influence_tribes_div_log {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ w : ℕ in atTop, ∀ i : Fin (tribesSize w * w),
      |influence i (fun x => signVal (tribes w (tribesSize w) x)) /
        (log (tribesSize w * w : ℝ) / (tribesSize w * w : ℝ)) - 1| < ε := by
  filter_upwards [(Metric.tendsto_nhds.mp tendsto_totalInfluence_tribes_div_log) ε hε] with w hw i
  rw [Real.dist_eq, totalInfluence_tribes, Nat.cast_mul] at hw
  rw [influence_tribes, div_div_eq_mul_div, mul_comm]
  exact hw

end Cslib.BitString
