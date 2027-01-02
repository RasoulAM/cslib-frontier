/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/
module
-- upstream: candidate

public import CslibFrontier.Algorithms.Lean.SpeechCoding.HalfRate.Decoder
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The spectral amplitudes of the half-rate vocoder, from the encoder to the decoder

The half-rate vocoder of Project 25 digital radio codes binary logarithms of the spectral
amplitudes. The encoder adds a term for the number of harmonics and, for an unvoiced harmonic, one
for the fundamental frequency. The decoder takes them away again. For the change to amplitudes and
the term of an unvoiced harmonic it uses the decimal constants `0.693` and `0.2046`, which stand for
`log 2` and `2 ^ (-2.289)`.

This file has both conversions and the prediction residuals of the encoder, and proves facts that
the standard does not state. The error of a decoded amplitude comes from the quantization of the
same frame and from the decimal constants. The frames before it have no influence, as long as the
encoder and the decoder predict from the same logarithms. If two decoders differ because of earlier
channel errors and then receive the same valid voice frames, with few errors, the ratio of their
amplitudes tends to one.

## Main definitions

* `Cslib.HalfRate.logAmplitude`: the logarithm that the encoder codes for an amplitude.
* `Cslib.HalfRate.predictionResidual`: the prediction residuals of the encoder.
* `Cslib.HalfRate.amplitude`: the decoded amplitude for a logarithm.

## Main results

* `Cslib.HalfRate.decodeLog_sub_eq`: the error of the decoded logarithms, for any quantized
  residuals and gain.
* `Cslib.HalfRate.abs_log_amplitude_sub_le`: the effect of the decimal constants.
* `Cslib.HalfRate.log_amplitude_sub_log_amplitude`: the logarithm of the ratio of two
  decoded amplitudes.
* `Cslib.HalfRate.abs_log_amplitude_decodeLog_sub_le`: the error of a decoded amplitude.
* `Cslib.HalfRate.abs_log_amplitude_run_sub_le`: the amplitudes of two decoders converge.

## Implementation notes

* Errors of amplitudes are differences of natural logarithms. A difference of `0.1` is about
  `0.87` decibels.
* The amplitudes of the encoder should be positive. The statements do not need this condition,
  because Mathlib defines the logarithm of zero as zero and that of `-M` as that of `M`, but they
  only have a meaning with it.
* The encoder quantizes the differential gain, equation (10), and both sides add half the previous
  decoded gain. So the error of the gain is that of the differential gain.
* The encoder and the decoder are assumed to use the same voicing decisions, fundamental frequency
  and number of harmonics. The standard uses the decoded decisions and frequency in both, and
  requires the numbers of harmonics to be equal.

## References

* [TIA, *Project 25 Half-Rate Vocoder Annex*][TIA102BABA1], Section 4.3, pp. 6-7; Section 4.4.3,
  pp. 11-12
-/

@[expose] public section

open Finset

namespace Cslib.HalfRate

/-- The logarithm that the encoder codes for the amplitude `M` of a harmonic, equation (8), in a
frame with `L` harmonics and the fundamental frequency `ω`. -/
noncomputable def logAmplitude (ω : ℝ) (L : ℕ) (voiced : Bool) (M : ℝ) : ℝ :=
  if voiced then Real.logb 2 M + 0.5 * Real.logb 2 L
  else Real.logb 2 M + 0.5 * Real.logb 2 (ω * L) + 2.289

/-- The prediction residuals of the encoder, equations (11) to (15), for the logarithms `Λ` of a
frame with `L` harmonics. The decoded logarithms `x` of the previous frame have `L'` harmonics. -/
noncomputable def predictionResidual (L' L : ℕ) (Λ x : ℕ → ℝ) (l : ℕ) : ℝ :=
  let y (i : ℕ) : ℝ := interpolate (extendAmplitudes L' x) (L' / L * i)
  Λ l - 0.65 * y l + 0.65 / L * ∑ i ∈ Icc 1 L, y i

/-- The decoded amplitude of a harmonic with the decoded logarithm `x`, equation (46), in a frame
with the fundamental frequency `ω`. -/
noncomputable def amplitude (ω : ℝ) (voiced : Bool) (x : ℝ) : ℝ :=
  (if voiced then 1 else 0.2046 / √ω) * Real.exp (0.693 * x)

/-- **The error of the decoded logarithms** is the error of the residuals without its mean, plus the
error of the gain. It does not depend on the logarithms `x` of the previous frame. The gain is the
mean of the logarithms `Λ` of the encoder, equation (9). The decoded logarithms are without the term
for the number of harmonics. The quantized residuals `T` and the quantized gain `γ` are
arbitrary. -/
theorem decodeLog_sub_eq (L' : ℕ) {L : ℕ} (hL : 1 ≤ L) (Λ x T : ℕ → ℝ) (γ : ℝ) (l : ℕ) :
    decodeLog L' L T γ x l - (Λ l - 0.5 * Real.logb 2 L) =
      (T l - predictionResidual L' L Λ x l) -
        (∑ i ∈ Icc 1 L, (T i - predictionResidual L' L Λ x i)) / L +
        (γ - (∑ i ∈ Icc 1 L, Λ i) / L) := by
  have hL₀ : (L : ℝ) ≠ 0 := by exact_mod_cast (Nat.one_le_iff_ne_zero.1 hL)
  simp only [decodeLog, predictionResidual, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const,
    Nat.card_Icc, add_tsub_cancel_right, nsmul_eq_mul]
  field_simp
  ring

/-- The constants of the unvoiced amplitudes fit: `0.2046` is close to `2 ^ (-2.289)`. -/
private theorem abs_log_const_le : |Real.log 0.2046 + 2.289 * Real.log 2| ≤ 1e-4 := by
  have h : 45 * (Real.log 0.2046 + 2.289 * Real.log 2) =
      Real.log (0.2046 ^ 45 * 2 ^ 103) + 0.005 * Real.log 2 := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    push_cast
    ring
  have h1 : Real.log (0.2046 ^ 45 * 2 ^ 103) ≤ 0 := Real.log_nonpos (by positivity) (by norm_num)
  have h2 : 1 - ((0.2046 : ℝ) ^ 45 * 2 ^ 103)⁻¹ ≤ Real.log (0.2046 ^ 45 * 2 ^ 103) :=
    Real.one_sub_inv_le_log_of_pos (by positivity)
  have h3 : ((0.2046 : ℝ) ^ 45 * 2 ^ 103)⁻¹ ≤ 1.0075 := by
    rw [inv_le_comm₀ (by positivity) (by norm_num)]
    norm_num
  rw [abs_le]
  constructor <;> linarith [Real.log_two_gt_d9, Real.log_two_lt_d9]

/-- **The effect of the decimal constants.** Without an error of the logarithm, the natural
logarithm of the amplitude changes by at most `1.5e-4` for each unit of the coded logarithm, plus
`1e-4`. -/
theorem abs_log_amplitude_sub_le {ω : ℝ} (hω : 0 < ω) {L : ℕ} (hL : 1 ≤ L) (voiced : Bool) (M : ℝ) :
    let x := logAmplitude ω L voiced M - 0.5 * Real.logb 2 L
    |Real.log (amplitude ω voiced x) - Real.log M| ≤ 1.5e-4 * |x| + 1e-4 := by
  intro x
  have hL₀ : (L : ℝ) ≠ 0 := by exact_mod_cast (Nat.one_le_iff_ne_zero.1 hL)
  have h2 : Real.log 2 ≠ 0 := by positivity
  have hd : |0.693 - Real.log 2| ≤ 1.5e-4 := by
    rw [abs_le]
    constructor <;> linarith [Real.log_two_gt_d9, Real.log_two_lt_d9]
  have hx : |(0.693 - Real.log 2) * x| ≤ 1.5e-4 * |x| := by
    rw [abs_mul]
    gcongr
  cases voiced with
  | true =>
    have e : Real.log (amplitude ω true x) - Real.log M = (0.693 - Real.log 2) * x := by
      have : x * Real.log 2 = Real.log M := by simp [x, logAmplitude, Real.logb, h2]
      simp only [amplitude, ite_true, one_mul, Real.log_exp]
      linarith
    rw [e]
    linarith
  | false =>
    have e : Real.log (amplitude ω false x) - Real.log M =
        (0.693 - Real.log 2) * x + (Real.log 0.2046 + 2.289 * Real.log 2) := by
      have : x * Real.log 2 = Real.log M + 0.5 * Real.log ω + 2.289 * Real.log 2 := by
        simp only [x, logAmplitude, Real.logb, Bool.false_eq_true, ite_false,
          Real.log_mul hω.ne' hL₀]
        field_simp
        ring
      simp only [amplitude, Bool.false_eq_true, ite_false]
      rw [Real.log_mul (by positivity) (by positivity), Real.log_exp,
        Real.log_div (by norm_num) (by positivity), Real.log_sqrt hω.le]
      linarith
    rw [e]
    exact (abs_add_le _ _).trans (add_le_add hx abs_log_const_le)

/-- The logarithm of the ratio of two amplitudes with the same voicing decision and frequency. -/
theorem log_amplitude_sub_log_amplitude {ω : ℝ} (hω : 0 < ω) (voiced : Bool) (x y : ℝ) :
    Real.log (amplitude ω voiced x) - Real.log (amplitude ω voiced y) = 0.693 * (x - y) := by
  have h : (if voiced then 1 else 0.2046 / √ω) ≠ 0 := by
    split_ifs <;> positivity
  rw [amplitude, amplitude, Real.log_mul h (Real.exp_ne_zero _),
    Real.log_mul h (Real.exp_ne_zero _), Real.log_exp, Real.log_exp]
  ring

/-- **The error of a decoded amplitude comes from its own frame.** The encoder has the amplitudes
`M` and predicts from the logarithms `x`, as the decoder does. If the quantization changes the
residuals of the harmonics, up to a constant `c`, by at most `τ`, and the gain by at most `δ`, the
natural logarithm of each amplitude changes by at most `0.693 * (2 * τ + δ)`, plus the effect of the
decimal constants. The constant is there because the encoder does not send that of the residuals,
and the decoder removes it. There is no condition on the previous frames. -/
theorem abs_log_amplitude_decodeLog_sub_le {ω : ℝ} (hω : 0 < ω) (L' : ℕ) {L : ℕ}
    (voiced : ℕ → Bool) {M : ℕ → ℝ} (x : ℕ → ℝ) {T : ℕ → ℝ} {c γ τ δ : ℝ} {l : ℕ}
    (hl : l ∈ Icc 1 L) :
    let Λ (i : ℕ) := logAmplitude ω L (voiced i) (M i)
    (∀ i ∈ Icc 1 L, |T i + c - predictionResidual L' L Λ x i| ≤ τ) →
    |γ - (∑ i ∈ Icc 1 L, Λ i) / L| ≤ δ →
    |Real.log (amplitude ω (voiced l) (decodeLog L' L T γ x l)) - Real.log (M l)| ≤
      0.693 * (2 * τ + δ) + (1.5e-4 * |Λ l - 0.5 * Real.logb 2 L| + 1e-4) := by
  intro Λ hT hγ
  have hL : 1 ≤ L := (mem_Icc.1 hl).1.trans (mem_Icc.1 hl).2
  rw [← decodeLog_add_const L' hL T c γ x]
  have h1 := abs_log_amplitude_sub_le hω hL (voiced l) (M l)
  have h2 := log_amplitude_sub_log_amplitude hω (voiced l) (decodeLog L' L (fun i => T i + c) γ x l)
    (Λ l - 0.5 * Real.logb 2 L)
  have h3 := decodeLog_sub_eq L' hL Λ x (fun i => T i + c) γ l
  have h4 := mean_mem_Icc hL fun i hi => abs_le.1 (hT i hi)
  have h5 := abs_le.1 (hT l hl)
  have h6 := abs_le.1 hγ
  have h7 := abs_le.1 h1
  rw [abs_le]
  constructor <;> linarith [h4.1, h4.2, h5.1, h5.2, h6.1, h6.2, h7.1, h7.2]

/-- **The amplitudes of two decoders converge, whatever they received before.** This is
`abs_logs_run_sub_le` for the decoded amplitudes: under its conditions, the natural logarithms of
the amplitudes differ by at most `233 * 0.65 ^ n` after `n` more frames. The voicing decision and
the frequency are those of the last frame, so they are the same in both decoders. -/
theorem abs_log_amplitude_run_sub_le {s s' : DecoderState VoiceState} (hs : s.params = .init)
    (hs' : s'.params = .init) (qs qs' : List (List Bool))
    (hq : (s.run VoiceState.next qs).errorRate ≤ 0.096)
    (hq' : (s'.run VoiceState.next qs').errorRate ≤ 0.096) (r : List Bool) (rs : List (List Bool))
    (h : ∀ r' ∈ r :: rs, decodeFrame r' 0 < 120 ∧ ¬ IsInvalid (deinterleave r') ∧
      errors₀ (deinterleave r') + errors₁ (deinterleave r') ≤ 4) {ω : ℝ} (hω : 0 < ω)
    (voiced : Bool) :
    let p := (s.run VoiceState.next (qs ++ r :: rs)).params
    let p' := (s'.run VoiceState.next (qs' ++ r :: rs)).params
    ∀ k ∈ Icc 1 p.harmonics,
      |Real.log (amplitude ω voiced (p.logs k)) - Real.log (amplitude ω voiced (p'.logs k))| ≤
        233 * 0.65 ^ rs.length := by
  intro p p' k hk
  have h1 := (abs_logs_run_sub_le hs hs' qs qs' hq hq' r rs h).2 k hk
  have h2 : (0 : ℝ) < 0.65 ^ rs.length := by positivity
  rw [log_amplitude_sub_log_amplitude hω, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 0.693)]
  linarith

end Cslib.HalfRate
