/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.Lean.SpeechCoding.SpectralInterpolation
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Prediction of the spectral amplitudes in the IMBE vocoder

IMBE is the full-rate speech coder of Project 25 digital radio. It does not code the logarithms of
the spectral amplitudes of a frame directly. The encoder predicts them from the decoded amplitudes
of the previous frame and codes the differences, the prediction residuals. The decoder makes the
same prediction and adds it to the decoded residuals. If the number of harmonics changes, the
amplitudes of the previous frame are first interpolated at the new harmonics. The prediction is
their deviation from the mean, times a coefficient of at most 0.7.

A frame that is received with errors therefore spoils the frames after it. This file proves that
the effect dies out: if two decoders start with different amplitudes and then receive the same
residuals, a bound on their difference shrinks in every frame by the coefficient of the frame.

The logarithms are real numbers, and harmonics are numbered from one, as in the standard. All frames
are decoded from their residuals. The standard repeats the previous frame if there are too many
errors, which is not included.

## Main definitions

* `Cslib.IMBE.predict`: the prediction in equations (54) and (77) of the standard.
* `Cslib.IMBE.SpreadLE`: values lie in an interval of a given length that contains zero.
* `Cslib.IMBE.logAmplitudes`: the logarithms of the amplitudes of all frames in the decoder.

## Main results

* `Cslib.IMBE.SpreadLE.predict_mul`: the prediction shrinks this interval by its coefficient.
* `Cslib.IMBE.abs_logAmplitudes_sub_le`: the decoder recovers from errors.
* `Cslib.IMBE.abs_logAmplitudes_sub_le_pow`: after `t` frames the difference is at most a constant
  times `0.7 ^ t`.

## References

* [TIA, *Project 25 Vocoder Description*][TIA102BABA], §6.3, pp. 26–27, and §6.4.2, p. 35
-/

public section

namespace Cslib.IMBE

open Finset

/-! ### The prediction -/

/-- The prediction coefficient, equation (55). -/
@[expose] noncomputable def predictionCoeff (L : ℕ) : ℝ :=
  if L ≤ 15 then 0.4 else if L ≤ 24 then 0.03 * L - 0.05 else 0.7

/-- The prediction coefficient is not negative. -/
theorem predictionCoeff_nonneg (L : ℕ) : 0 ≤ predictionCoeff L := by
  unfold predictionCoeff
  split_ifs with h
  · norm_num
  · have : (15 : ℝ) < L := by exact_mod_cast not_le.1 h
    linarith
  · norm_num

/-- The prediction coefficient is at most 0.7. -/
theorem predictionCoeff_le (L : ℕ) : predictionCoeff L ≤ 0.7 := by
  unfold predictionCoeff
  split_ifs with h h'
  · norm_num
  · have : (L : ℝ) ≤ 24 := by exact_mod_cast h'
    linarith
  · norm_num

/-- The logarithms `x` of the amplitudes of a frame with `L` harmonics, continued to all indices by
(56) and (57). At index zero it is the logarithm of one. -/
@[expose] def extendAmplitudes (L : ℕ) (x : ℕ → ℝ) (l : ℕ) : ℝ :=
  if l = 0 then 0 else x (min l L)

/-- The logarithms for a frame with `L'` harmonics, interpolated at harmonic `l` of a frame with `L`
harmonics, as in (52) to (54). -/
@[expose] noncomputable def resample (L' L : ℕ) (x : ℕ → ℝ) (l : ℕ) : ℝ :=
  interpolate (extendAmplitudes L' x) (L' / L * l)

/-- The prediction for a frame with `L` harmonics from the logarithms `x` for the previous frame
with `L'` harmonics, as in (54) and (77). -/
@[expose] noncomputable def predict (L' L : ℕ) (x : ℕ → ℝ) (l : ℕ) : ℝ :=
  predictionCoeff L * resample L' L x l -
    predictionCoeff L / L * ∑ i ∈ Icc 1 L, resample L' L x i

private theorem resample_sub (L' L : ℕ) (x y : ℕ → ℝ) (l : ℕ) :
    resample L' L x l - resample L' L y l = resample L' L (x - y) l := by
  rw [resample, resample, resample, ← interpolate_sub]
  congr 1
  ext n
  simp only [extendAmplitudes, Pi.sub_apply]
  split_ifs <;> simp

/-- The prediction for a difference is the difference of the predictions. -/
theorem predict_sub (L' L : ℕ) (x y : ℕ → ℝ) (l : ℕ) :
    predict L' L x l - predict L' L y l = predict L' L (x - y) l := by
  simp only [predict, ← resample_sub, sum_sub_distrib]
  ring

/-! ### Recovery from errors -/

/-- The values `d 1, …, d L` and zero lie in an interval of length `w`. -/
@[expose] def SpreadLE (L : ℕ) (d : ℕ → ℝ) (w : ℝ) : Prop :=
  ∃ a b, a ≤ 0 ∧ 0 ≤ b ∧ b - a ≤ w ∧ ∀ l ∈ Icc 1 L, d l ∈ Set.Icc a b

private theorem resample_mem {L' : ℕ} (hL : 1 ≤ L') (L : ℕ) {d : ℕ → ℝ} {a b : ℝ} (ha : a ≤ 0)
    (hb : 0 ≤ b) (h : ∀ l ∈ Icc 1 L', d l ∈ Set.Icc a b) (l : ℕ) :
    resample L' L d l ∈ Set.Icc a b := by
  refine interpolate_mem_Icc (by positivity) fun l => ?_
  unfold extendAmplitudes
  split_ifs with hl
  · exact ⟨ha, hb⟩
  · exact h _ (mem_Icc.2 ⟨le_min (Nat.one_le_iff_ne_zero.2 hl) hL, min_le_right _ _⟩)

/-- The prediction shrinks the interval by the coefficient: interpolation stays in it, and the mean,
which is subtracted, is in it too. -/
theorem SpreadLE.predict_mul {L' L : ℕ} (hL' : 1 ≤ L') (hL : 1 ≤ L) {d : ℕ → ℝ} {w : ℝ}
    (h : SpreadLE L' d w) : SpreadLE L (predict L' L d) (predictionCoeff L * w) := by
  obtain ⟨a, b, ha, hb, hw, h⟩ := h
  have hr := resample_mem hL' L ha hb h
  have hρ := predictionCoeff_nonneg L
  set m := (∑ i ∈ Icc 1 L, resample L' L d i) / L with hm
  have hm' : m ∈ Set.Icc a b := mean_mem_Icc hL fun i _ => hr i
  have e (l : ℕ) : predict L' L d l = predictionCoeff L * (resample L' L d l - m) := by
    rw [predict, hm]
    ring
  refine ⟨predictionCoeff L * (a - m), predictionCoeff L * (b - m),
    mul_nonpos_of_nonneg_of_nonpos hρ (by linarith [hm'.1]),
    mul_nonneg hρ (by linarith [hm'.2]), ?_, fun l _ => ?_⟩
  · rw [← mul_sub]
    exact mul_le_mul_of_nonneg_left (by linarith) hρ
  · rw [e]
    exact ⟨mul_le_mul_of_nonneg_left (by linarith [(hr l).1]) hρ,
      mul_le_mul_of_nonneg_left (by linarith [(hr l).2]) hρ⟩

/-- An interval of length `w` that contains zero bounds the absolute values by `w`. -/
theorem SpreadLE.abs_le {L : ℕ} {d : ℕ → ℝ} {w : ℝ} (h : SpreadLE L d w) {l : ℕ}
    (hl : l ∈ Icc 1 L) : |d l| ≤ w := by
  obtain ⟨a, b, ha, hb, hw, h⟩ := h
  have := h l hl
  rw [_root_.abs_le]
  constructor <;> linarith [this.1, this.2]

/-- The lengths of the intervals of two sequences add up for their sum. -/
theorem SpreadLE.add {L : ℕ} {d d' : ℕ → ℝ} {w w' : ℝ} (h : SpreadLE L d w)
    (h' : SpreadLE L d' w') : SpreadLE L (d + d') (w + w') := by
  obtain ⟨a, b, ha, hb, hw, h⟩ := h
  obtain ⟨a', b', ha', hb', hw', h'⟩ := h'
  exact ⟨a + a', b + b', by linarith, by linarith, by linarith, fun l hl =>
    ⟨add_le_add (h l hl).1 (h' l hl).1, add_le_add (h l hl).2 (h' l hl).2⟩⟩

/-- The lengths of the intervals of two sequences add up for their difference. -/
theorem SpreadLE.sub {L : ℕ} {d d' : ℕ → ℝ} {w w' : ℝ} (h : SpreadLE L d w)
    (h' : SpreadLE L d' w') : SpreadLE L (d - d') (w + w') := by
  obtain ⟨a, b, ha, hb, hw, h⟩ := h
  obtain ⟨a', b', ha', hb', hw', h'⟩ := h'
  exact ⟨a - b', b - a', by linarith, by linarith, by linarith, fun l hl =>
    ⟨sub_le_sub (h l hl).1 (h' l hl).2, sub_le_sub (h l hl).2 (h' l hl).1⟩⟩

/-- Values of at most `e` in absolute value lie in an interval of length `2 e`. -/
theorem SpreadLE.of_abs_le {L : ℕ} {d : ℕ → ℝ} {e : ℝ} (he : 0 ≤ e)
    (h : ∀ l ∈ Icc 1 L, |d l| ≤ e) : SpreadLE L d (2 * e) :=
  ⟨-e, e, by linarith, he, by linarith, fun l hl => _root_.abs_le.1 (h l hl)⟩

/-- The logarithms of the amplitudes of consecutive frames in the decoder, equation (77). Frame `t`
has `L t` harmonics and the residuals `T t`, and `x₀` are the logarithms for frame zero. -/
@[expose] noncomputable def logAmplitudes (L : ℕ → ℕ) (x₀ : ℕ → ℝ) (T : ℕ → ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0 => x₀
  | t + 1 => fun l => T (t + 1) l + predict (L t) (L (t + 1)) (logAmplitudes L x₀ T t) l

/-- The residuals cancel in the difference of two decoders. -/
private theorem logAmplitudes_succ_sub (L : ℕ → ℕ) (x₀ y₀ : ℕ → ℝ) (T : ℕ → ℕ → ℝ) (t : ℕ) :
    logAmplitudes L x₀ T (t + 1) - logAmplitudes L y₀ T (t + 1) =
      predict (L t) (L (t + 1)) (logAmplitudes L x₀ T t - logAmplitudes L y₀ T t) := by
  ext l
  rw [← predict_sub]
  exact add_sub_add_left_eq_sub _ _ _

variable {L : ℕ → ℕ} (hL : ∀ t, 1 ≤ L t) {x₀ y₀ : ℕ → ℝ} {e : ℝ}
  (h : ∀ l ∈ Icc 1 (L 0), |x₀ l - y₀ l| ≤ e)

include hL h

private theorem nonneg_of_abs_sub_le : 0 ≤ e :=
  (abs_nonneg _).trans (h 1 (mem_Icc.2 ⟨le_rfl, hL 0⟩))

/-- **The decoder recovers from errors.** If the logarithms for frame zero differ by at most `e` and
the residuals after it are the same, then the logarithms for frame `t` differ by at most `2 e` times
the product of the prediction coefficients of the frames up to `t`. The number of harmonics may
change in every frame. The factor 2 is there because the prediction subtracts the mean: an error of
one sign in one harmonic and of the other sign in the rest can grow in the first frame. -/
theorem abs_logAmplitudes_sub_le (T : ℕ → ℕ → ℝ) (t : ℕ) {l : ℕ} (hl : l ∈ Icc 1 (L t)) :
    |logAmplitudes L x₀ T t l - logAmplitudes L y₀ T t l| ≤
      (∏ s ∈ range t, predictionCoeff (L (s + 1))) * (2 * e) := by
  have he := nonneg_of_abs_sub_le hL h
  have key (t : ℕ) : SpreadLE (L t) (logAmplitudes L x₀ T t - logAmplitudes L y₀ T t)
      ((∏ s ∈ range t, predictionCoeff (L (s + 1))) * (2 * e)) := by
    induction t with
    | zero =>
      rw [range_zero, prod_empty, one_mul]
      exact .of_abs_le he h
    | succ t ih =>
      rw [logAmplitudes_succ_sub, prod_range_succ, mul_comm (∏ _ ∈ _, _), mul_assoc]
      exact ih.predict_mul (hL t) (hL (t + 1))
  exact (key t).abs_le hl

/-- The coefficients are at most 0.7, so the difference is at most `2 e` times `0.7 ^ t`. -/
theorem abs_logAmplitudes_sub_le_pow (T : ℕ → ℕ → ℝ) (t : ℕ) {l : ℕ} (hl : l ∈ Icc 1 (L t)) :
    |logAmplitudes L x₀ T t l - logAmplitudes L y₀ T t l| ≤ 0.7 ^ t * (2 * e) := by
  have he := nonneg_of_abs_sub_le hL h
  refine (abs_logAmplitudes_sub_le hL h T t hl).trans
    (mul_le_mul_of_nonneg_right ?_ (by positivity))
  simpa using prod_le_prod₀ (s := range t) (fun s _ => predictionCoeff_nonneg (L (s + 1)))
    fun s _ => predictionCoeff_le (L (s + 1))

end Cslib.IMBE
