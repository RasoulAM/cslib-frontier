/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.Lean.SpeechCoding.IMBE.Pitch
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Spectral amplitude enhancement in the IMBE vocoder

The decoder of the Project 25 IMBE vocoder changes the decoded amplitudes of the harmonics before it
synthesizes the speech, to improve how the speech sounds. It multiplies every amplitude by a weight,
which it limits to the interval from 0.5 to 1.2, and leaves the lowest eighth of the harmonics as
they are. Then it scales all amplitudes by one factor.

This file defines the enhancement and proves that it is well defined, that it keeps the energy of
the frame, that no amplitude changes by more than a fixed factor, and that it does not depend on the
loudness of the speech.

The amplitudes are a function `M` on the natural numbers, of which only the values at `1, …, L` are
used. They are real numbers, and `ω` is the fundamental frequency in radians per sample.

## Main definitions

* `Cslib.IMBE.amplitudeEnergy`, `Cslib.IMBE.amplitudeCorrelation`: the sums (105) and (106).
* `Cslib.IMBE.weightRatio`: the quotient in the weight (107).
* `Cslib.IMBE.enhancementGain`: the factor of a harmonic in (108).
* `Cslib.IMBE.enhance`: the enhanced amplitudes (110).

## Main results

* `Cslib.IMBE.amplitudeEnergy_enhance`: the enhanced amplitudes have the energy of the decoded ones.
* `Cslib.IMBE.enhance_mem_Icc`: an enhanced amplitude is between 5/12 and 12/5 times the decoded
  one.
* `Cslib.IMBE.weightRatio_pos`: the quotient in (107) and its denominator are positive.
* `Cslib.IMBE.mul_harmonicCount_lt_pi`: the number of harmonics of the standard satisfies the upper
  bound in `weightRatio_pos`.
* `Cslib.IMBE.enhance_const_mul`: enhancement commutes with a change of the loudness.

## References

* [TIA, *Project 25 Vocoder Description*, ANSI/TIA-102.BABA][TIA102BABA], §8, pp. 47–48
-/

public section

namespace Cslib.IMBE

open Finset Real

/-- The energy (105) of the amplitudes `M` of the harmonics `1, …, L`. -/
@[expose] def amplitudeEnergy (L : ℕ) (M : ℕ → ℝ) : ℝ := ∑ l ∈ Icc 1 L, M l ^ 2

/-- The sum (106), for the fundamental frequency `ω`. -/
@[expose] noncomputable def amplitudeCorrelation (ω : ℝ) (L : ℕ) (M : ℕ → ℝ) : ℝ :=
  ∑ l ∈ Icc 1 L, M l ^ 2 * cos (ω * l)

/-- The quotient in (107), of which the weight takes the fourth root. -/
@[expose] noncomputable def weightRatio (ω : ℝ) (L : ℕ) (M : ℕ → ℝ) (l : ℕ) : ℝ :=
  let r := amplitudeEnergy L M
  let c := amplitudeCorrelation ω L M
  0.96 * π * (r ^ 2 + c ^ 2 - 2 * r * c * cos (ω * l)) / (ω * r * (r ^ 2 - c ^ 2))

/-- The factor of harmonic `l` in (108): the weight (107), limited to the interval from 0.5 to 1.2,
or one for the lowest eighth of the harmonics. If the amplitude is negative, its square root is zero
by convention, and the factor is 0.5 outside the lowest eighth. -/
@[expose] noncomputable def enhancementGain (ω : ℝ) (L : ℕ) (M : ℕ → ℝ) (l : ℕ) : ℝ :=
  if 8 * l ≤ L then 1 else max 0.5 (min 1.2 (√(M l) * weightRatio ω L M l ^ (1 / 4 : ℝ)))

/-- The enhanced amplitude (110): the product of (108), scaled by (109). If all amplitudes are zero,
the quotient in (109) is zero by convention, and the enhanced amplitudes are zero. -/
@[expose] noncomputable def enhance (ω : ℝ) (L : ℕ) (M : ℕ → ℝ) (l : ℕ) : ℝ :=
  √(amplitudeEnergy L M / amplitudeEnergy L fun k => enhancementGain ω L M k * M k) *
    (enhancementGain ω L M l * M l)

variable {ω : ℝ} {L : ℕ} {M : ℕ → ℝ}

private theorem amplitudeEnergy_nonneg (L : ℕ) (M : ℕ → ℝ) : 0 ≤ amplitudeEnergy L M :=
  sum_nonneg fun _ _ => sq_nonneg _

private theorem amplitudeEnergy_const_mul (a : ℝ) (L : ℕ) (M : ℕ → ℝ) :
    amplitudeEnergy L (fun l => a * M l) = a ^ 2 * amplitudeEnergy L M := by
  simp only [amplitudeEnergy, mul_pow, mul_sum]

private theorem enhancementGain_mem_Icc (ω : ℝ) (L : ℕ) (M : ℕ → ℝ) (l : ℕ) :
    enhancementGain ω L M l ∈ Set.Icc 0.5 1.2 := by
  rw [enhancementGain]
  split_ifs
  · constructor <;> norm_num
  · exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

private theorem energy_gain_bounds (ω : ℝ) (L : ℕ) (M : ℕ → ℝ) :
    0.5 ^ 2 * amplitudeEnergy L M ≤ amplitudeEnergy L (fun k => enhancementGain ω L M k * M k) ∧
      amplitudeEnergy L (fun k => enhancementGain ω L M k * M k) ≤
        1.2 ^ 2 * amplitudeEnergy L M := by
  simp only [amplitudeEnergy, mul_sum, mul_pow]
  constructor <;> refine sum_le_sum fun k _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  · exact pow_le_pow_left₀ (by norm_num) (enhancementGain_mem_Icc ω L M k).1 2
  · exact pow_le_pow_left₀ (le_trans (by norm_num) (enhancementGain_mem_Icc ω L M k).1)
      (enhancementGain_mem_Icc ω L M k).2 2

/-- **Enhancement keeps the energy**: the enhanced amplitudes have the same sum of squares as the
decoded ones. -/
theorem amplitudeEnergy_enhance (ω : ℝ) (L : ℕ) (M : ℕ → ℝ) :
    amplitudeEnergy L (enhance ω L M) = amplitudeEnergy L M := by
  have h := energy_gain_bounds ω L M
  have h0 := amplitudeEnergy_nonneg L M
  unfold enhance
  rw [amplitudeEnergy_const_mul]
  generalize amplitudeEnergy L (fun k => enhancementGain ω L M k * M k) = e at h ⊢
  rcases h0.eq_or_lt with h0 | h0
  · rw [← h0]
    simp
  · have he : 0 < e := lt_of_lt_of_le (by positivity) h.1
    rw [sq_sqrt (by positivity), div_mul_cancel₀ _ he.ne']

/-- **No amplitude changes by more than a fixed factor**: the enhanced amplitude is between 5/12 and
12/5 times the decoded one. -/
theorem enhance_mem_Icc {l : ℕ} (hl : l ∈ Icc 1 L) (hM : 0 ≤ M l) :
    enhance ω L M l ∈ Set.Icc (5 / 12 * M l) (12 / 5 * M l) := by
  have h := energy_gain_bounds ω L M
  have hg := enhancementGain_mem_Icc ω L M l
  have hE : M l ^ 2 ≤ amplitudeEnergy L M :=
    single_le_sum (f := fun k => M k ^ 2) (fun _ _ => sq_nonneg _) hl
  rcases hM.eq_or_lt with h0 | h0
  · simp [enhance, ← h0]
  have hr : 0 < amplitudeEnergy L M := lt_of_lt_of_le (by positivity) hE
  rw [enhance]
  generalize amplitudeEnergy L (fun k => enhancementGain ω L M k * M k) = e at h ⊢
  generalize amplitudeEnergy L M = r at h hr ⊢
  generalize enhancementGain ω L M l = g at hg ⊢
  have he : 0 < e := lt_of_lt_of_le (by positivity) h.1
  have h1 : 5 / 6 ≤ √(r / e) := le_sqrt_of_sq_le (by rw [le_div_iff₀ he]; linarith [h.2])
  have h2 : √(r / e) ≤ 2 := sqrt_le_iff.2 ⟨by norm_num, by rw [div_le_iff₀ he]; linarith [h.1]⟩
  have hg0 : (0 : ℝ) ≤ g := le_trans (by norm_num) hg.1
  rw [← mul_assoc]
  constructor <;> refine mul_le_mul_of_nonneg_right ?_ hM
  · calc (5 / 12 : ℝ) = 5 / 6 * 0.5 := by norm_num
      _ ≤ _ := mul_le_mul h1 hg.1 (by norm_num) (sqrt_nonneg _)
  · calc √(r / e) * g ≤ 2 * 1.2 := mul_le_mul h2 hg.2 hg0 (by norm_num)
      _ = 12 / 5 := by norm_num

/-- The sum (106) is less than the energy. -/
private theorem abs_amplitudeCorrelation_lt (hω : 0 < ω) (hL : ω * L < π)
    (hM : ∃ l ∈ Icc 1 L, M l ≠ 0) :
    |amplitudeCorrelation ω L M| < amplitudeEnergy L M := by
  have hc (l : ℕ) (hl : l ∈ Icc 1 L) : |cos (ω * l)| < 1 := by
    obtain ⟨h1, h2⟩ := mem_Icc.1 hl
    have h1' : (1 : ℝ) ≤ l := by exact_mod_cast h1
    have h2' : (l : ℝ) ≤ L := by exact_mod_cast h2
    have := sin_pos_of_pos_of_lt_pi (show 0 < ω * l by positivity)
      ((mul_le_mul_of_nonneg_left h2' hω.le).trans_lt hL)
    rw [← sq_lt_one_iff_abs_lt_one]
    nlinarith [sin_sq_add_cos_sq (ω * l)]
  refine (abs_sum_le_sum_abs _ _).trans_lt (sum_lt_sum (fun l hl => ?_) ?_)
  · rw [abs_mul, abs_sq]
    exact mul_le_of_le_one_right (sq_nonneg _) (hc l hl).le
  · obtain ⟨l, hl, h⟩ := hM
    refine ⟨l, hl, ?_⟩
    rw [abs_mul, abs_sq]
    exact mul_lt_of_lt_one_right (by positivity) (hc l hl)

/-- **The weights are well defined**: if some amplitude is not zero and all harmonics are below half
the sampling rate, the quotient in (107) is positive, and so is its denominator. -/
theorem weightRatio_pos (hω : 0 < ω) (hL : ω * L < π) (hM : ∃ l ∈ Icc 1 L, M l ≠ 0) (l : ℕ) :
    0 < ω * amplitudeEnergy L M *
        (amplitudeEnergy L M ^ 2 - amplitudeCorrelation ω L M ^ 2) ∧
      0 < weightRatio ω L M l := by
  have h := abs_amplitudeCorrelation_lt hω hL hM
  simp only [weightRatio]
  generalize amplitudeEnergy L M = r at h ⊢
  generalize amplitudeCorrelation ω L M = c at h ⊢
  have hr : 0 < r := (abs_nonneg c).trans_lt h
  have hd : 0 < r ^ 2 - c ^ 2 := sub_pos.2 (sq_lt_sq.2 (by rwa [abs_of_pos hr]))
  have hn : 0 < r ^ 2 + c ^ 2 - 2 * r * c * cos (ω * l) := by
    have h1 : c * cos (ω * l) ≤ |c| := (le_abs_self _).trans (by
      rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _))
    nlinarith [sq_abs c, mul_le_mul_of_nonneg_left h1 hr.le, pow_pos (sub_pos.2 h) 2]
  exact ⟨by positivity, by positivity⟩

private theorem mul_rpow_of_pos {x : ℝ} (hx : 0 < x) (y z : ℝ) : (x * y) ^ z = x ^ z * y ^ z := by
  rcases le_or_gt 0 y with hy | hy
  · exact mul_rpow hx.le hy
  · rw [rpow_def_of_neg (mul_neg_of_pos_of_neg hx hy), rpow_def_of_neg hy, rpow_def_of_pos hx,
      log_mul hx.ne' hy.ne, add_mul, exp_add, mul_assoc]

/-- **Enhancement does not depend on the loudness**: louder amplitudes give the same enhanced
amplitudes, louder by the same factor. -/
theorem enhance_const_mul {a : ℝ} (ha : 0 ≤ a) (l : ℕ) :
    enhance ω L (fun k => a * M k) l = a * enhance ω L M l := by
  rcases ha.eq_or_lt with rfl | ha
  · simp [enhance]
  have hc : amplitudeCorrelation ω L (fun k => a * M k) = a ^ 2 * amplitudeCorrelation ω L M := by
    simp only [amplitudeCorrelation, mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  have hw (k : ℕ) : weightRatio ω L (fun k => a * M k) k = (a ^ 2)⁻¹ * weightRatio ω L M k := by
    simp only [weightRatio, hc, amplitudeEnergy_const_mul]
    field_simp
  have hg (k : ℕ) : enhancementGain ω L (fun k => a * M k) k = enhancementGain ω L M k := by
    have h4 : ((a ^ 2)⁻¹ : ℝ) ^ (1 / 4 : ℝ) = (√a)⁻¹ := by
      rw [inv_rpow (by positivity), ← rpow_natCast, ← rpow_mul ha.le, sqrt_eq_rpow]
      norm_num
    simp only [enhancementGain, hw]
    rw [sqrt_mul ha.le, mul_rpow_of_pos (by positivity), h4]
    congr 3
    field_simp
  simp only [enhance, hg, mul_left_comm _ a, amplitudeEnergy_const_mul]
  rw [mul_div_mul_left _ _ (by positivity)]

/-- The harmonics of the standard are below half the sampling rate, for any frequency. -/
theorem mul_harmonicCount_lt_pi (ω : ℝ) : ω * harmonicCount ω < π := by
  rcases le_or_gt ω 0 with hω | hω
  · exact (mul_nonpos_of_nonpos_of_nonneg hω (Nat.cast_nonneg _)).trans_lt pi_pos
  have hn := Nat.floor_le (show 0 ≤ π / ω + 0.25 by positivity)
  rw [harmonicCount]
  generalize ⌊π / ω + 0.25⌋₊ = n at hn ⊢
  rcases n.eq_zero_or_pos with rfl | h0
  · simp [pi_pos]
  have h0' : (0 : ℝ) < n := by exact_mod_cast h0
  have hc : ⌊(0.9254 : ℝ) * n⌋₊ < n := (Nat.floor_lt (by positivity)).2 (by linarith)
  have hc' : (⌊(0.9254 : ℝ) * n⌋₊ : ℝ) + 1 ≤ n := by exact_mod_cast hc
  calc ω * ⌊(0.9254 : ℝ) * n⌋₊ < ω * (π / ω) := mul_lt_mul_of_pos_left (by linarith) hω
    _ = π := mul_div_cancel₀ _ hω.ne'

end Cslib.IMBE
