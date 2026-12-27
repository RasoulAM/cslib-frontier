/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.Lean.SpeechCoding.IMBE.FrameRepeat
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Adaptive smoothing in the IMBE decoder

The last step of the Project 25 decoder before the synthesis of the speech changes the voicing
decisions and the amplitudes of a frame when the channel is bad. A harmonic whose amplitude is above
a threshold `V_M` is declared voiced, equations (112) and (113). If the sum of the amplitudes is not
below a limit `τ_M`, the amplitudes are scaled so that their sum is the limit, equations (114) to
(116). The threshold depends on a running mean of the energy, equation (111), and both depend on the
number `ε_T` of corrected errors and on the estimate `ε_R` of the error rate.

This file proves facts about these rules that the standard does not state. If the limit is not
negative, the sum of the smoothed amplitudes is the smaller of the sum and the limit. The limit is
`20480` for a good frame, and otherwise it is that of the previous frame plus `6000 - 300 ε_T`. The
decoder corrects at most 15 errors in a frame, so this increment is at least `1500`: the limit never
falls below `20480` once it has reached it, and it grows during a run of bad frames. So a frame with
a sum below `20480` is not scaled if the limit of the previous frame is at least `20480`. The local
energy (111) is at least `10000`, so the threshold `V_M` is always above `44.7`, and the voicing of
weaker harmonics never changes.

## Main definitions

* `Cslib.IMBE.localEnergy`: the running mean of the energy, equation (111).
* `Cslib.IMBE.voicingThreshold`: the threshold `V_M`, equation (112).
* `Cslib.IMBE.smoothVoicing`: the smoothed voicing decision, equation (113).
* `Cslib.IMBE.amplitudeLimit`: the limit `τ_M`, equation (115).
* `Cslib.IMBE.smoothAmplitude`: the smoothed amplitudes, with the scale factor (116).

## Main results

* `Cslib.IMBE.sum_smoothAmplitude`: the sum of the smoothed amplitudes is the smaller of the sum
  and the limit, for a limit that is not negative.
* `Cslib.IMBE.amplitudeLimit_eq_or_le`: the limit is `20480`, or it grows by at least `1500`.
* `Cslib.IMBE.smoothAmplitude_eq_self`: a frame with a sum below `20480` is not scaled, if the
  limit of the previous frame is at least `20480`.
* `Cslib.IMBE.smoothVoicing_eq_self`: the voicing of a harmonic with an amplitude of at most `44.7`
  does not change.

## Implementation notes

Annex A of the standard has no initial value for the limit `τ_M`. The initial estimate of the error
rate is `0`, so the first frame needs one if it has more than six corrected errors and is not
repeated. The results `le_amplitudeLimit` and `smoothAmplitude_eq_self` assume that the limit of the
previous frame is at least `20480`, which holds after any good frame. They are about one frame, so
they do not depend on whether the limit is updated in a repeated or muted frame. The text does not
say this, and Flow Chart 9 computes the limit only in the other frames.

The threshold is infinite for a good frame, so it is a value of `WithTop ℝ`.

## References

* [Telecommunications Industry Association, *Project 25 Vocoder Description*][TIA102BABA],
  Section 8, p. 48 (equation (111)); Section 9, pp. 48-50 (equations (112) to (116)); Annex A,
  p. 64; Flow Chart 9, p. 112.
-/

public section

namespace Cslib.IMBE

open Finset Real

/-- The local energy `S_E`, equation (111), from that of the previous frame and the energy `r` of
the amplitudes of the current frame, which is `Cslib.IMBE.amplitudeEnergy`. -/
@[expose] noncomputable def localEnergy (s r : ℝ) : ℝ :=
  max (0.95 * s + 0.05 * r) 10000

/-- The threshold `V_M` for the voicing decisions, equation (112), for the estimate `r` of the error
rate, the total `εT` of corrected errors, the number `ε4` of errors corrected in the vector `c 4`
and the local energy `s`. -/
@[expose] noncomputable def voicingThreshold (r : ℝ) (εT ε4 : ℕ) (s : ℝ) : WithTop ℝ :=
  if r ≤ 0.005 ∧ εT ≤ 4 then ⊤
  else if r ≤ 0.0125 ∧ ε4 = 0 then ↑(45.255 * s ^ (0.375 : ℝ) / exp (277.26 * r))
  else ↑(1.414 * s ^ (0.375 : ℝ))

open Classical in
/-- The smoothed voicing decision (113) for a harmonic with the decision `v` and the amplitude `m`,
where `V` is the threshold. -/
@[expose] noncomputable def smoothVoicing (V : WithTop ℝ) (v : Bool) (m : ℝ) : Bool :=
  if V < m then true else v

/-- The limit `τ_M` for the sum of the amplitudes, equation (115), from the limit `τ` of the
previous frame. -/
@[expose] noncomputable def amplitudeLimit (r : ℝ) (εT : ℕ) (τ : ℝ) : ℝ :=
  if r ≤ 0.005 ∧ εT ≤ 6 then 20480 else 6000 - 300 * εT + τ

/-- The amplitudes `M 1, …, M L` after the smoothing with the limit `τ`: the product with the scale
factor `γ_M` of equation (116), for the sum (114). If the sum is zero and not below the limit, the
factor is zero by convention. -/
@[expose] noncomputable def smoothAmplitude (τ : ℝ) (L : ℕ) (M : ℕ → ℝ) (l : ℕ) : ℝ :=
  (if ∑ k ∈ Icc 1 L, M k < τ then 1 else τ / ∑ k ∈ Icc 1 L, M k) * M l

variable {r s τ : ℝ} {L : ℕ} {M : ℕ → ℝ}

/-- **The smoothed amplitudes keep the limit.** If the limit is not negative, their sum is the
smaller of the sum of the amplitudes and the limit. -/
theorem sum_smoothAmplitude (hτ : 0 ≤ τ) (L : ℕ) (M : ℕ → ℝ) :
    ∑ l ∈ Icc 1 L, smoothAmplitude τ L M l = min (∑ l ∈ Icc 1 L, M l) τ := by
  simp only [smoothAmplitude, ← mul_sum]
  split_ifs with h
  · rw [one_mul, min_eq_left h.le]
  · rw [min_eq_right (not_lt.1 h)]
    exact div_mul_cancel_of_imp fun h0 => le_antisymm (h0 ▸ not_lt.1 h) hτ

/-- **The limit does not fall during bad frames.** It is `20480`, or it is at least `1500` above the
limit of the previous frame, since the decoder corrects at most 15 errors in a frame. By
`exists_totalErrors_eq_fifteen` there are frames with 15. -/
theorem amplitudeLimit_eq_or_le (r : ℝ) (c : CodeVectors) (τ : ℝ) :
    amplitudeLimit r (totalErrors c) τ = 20480 ∨
      τ + 1500 ≤ amplitudeLimit r (totalErrors c) τ := by
  have : (totalErrors c : ℝ) ≤ 15 := by exact_mod_cast totalErrors_le c
  unfold amplitudeLimit
  split_ifs
  · exact .inl rfl
  · right
    linarith

/-- If the limit of the previous frame is at least `20480`, then so is that of this frame. -/
theorem le_amplitudeLimit (r : ℝ) (c : CodeVectors) (hτ : 20480 ≤ τ) :
    20480 ≤ amplitudeLimit r (totalErrors c) τ := by
  rcases amplitudeLimit_eq_or_le r c τ with h | h <;> linarith

/-- **Frames that are not loud are not scaled.** If the limit `τ` of the previous frame is at least
`20480` and the sum of the amplitudes is below `20480`, the smoothing does not change them, whatever
the number of errors. -/
theorem smoothAmplitude_eq_self (r : ℝ) (c : CodeVectors) (hτ : 20480 ≤ τ)
    (hM : ∑ l ∈ Icc 1 L, M l < 20480) :
    smoothAmplitude (amplitudeLimit r (totalErrors c) τ) L M = M := by
  ext l
  rw [smoothAmplitude, ite_eq_left (hM.trans_le (le_amplitudeLimit r c hτ)), one_mul]

/-- If the local energy is at least `10000`, as in (111), the threshold for the voicing decisions is
above `44.7`. -/
theorem lt_voicingThreshold (r : ℝ) (εT ε4 : ℕ) (hs : 10000 ≤ s) :
    ((44.7 : ℝ) : WithTop ℝ) < voicingThreshold r εT ε4 s := by
  have h1 : (31.62 : ℝ) ≤ s ^ (0.375 : ℝ) := by
    refine le_trans ?_ (rpow_le_rpow (by norm_num) hs (by norm_num))
    refine le_of_pow_le_pow_left₀ (n := 8) (by norm_num) (by positivity) ?_
    rw [← rpow_mul_natCast (by norm_num)]
    norm_num
  unfold voicingThreshold
  split_ifs with _ h
  · exact WithTop.coe_lt_top _
  · rw [WithTop.coe_lt_coe, lt_div_iff₀ (exp_pos _)]
    have h2 : exp (277.26 * r) ≤ 32.004 := by
      rw [← le_log_iff_exp_le (by norm_num)]
      have h3 : log 32.004 = 5 * log 2 + log 1.000125 := by
        rw [← log_rpow (by norm_num), ← log_mul (by norm_num) (by norm_num)]
        norm_num
      have h4 := one_sub_inv_le_log_of_pos (show (0 : ℝ) < 1.000125 by norm_num)
      norm_num at h4 h3 ⊢
      linarith [log_two_gt_d9, h.1]
    nlinarith
  · rw [WithTop.coe_lt_coe]
    linarith

/-- **The voicing of weak harmonics does not change.** For an amplitude of at most `44.7` the
smoothed decision is the decoded one, whatever the errors and the energy. -/
theorem smoothVoicing_eq_self (r : ℝ) (εT ε4 : ℕ) (s e : ℝ) (v : Bool) {m : ℝ} (hm : m ≤ 44.7) :
    smoothVoicing (voicingThreshold r εT ε4 (localEnergy s e)) v m = v :=
  ite_eq_right (((WithTop.coe_le_coe.2 hm).trans_lt
    (lt_voicingThreshold r εT ε4 (le_max_right _ _))).not_gt)

end Cslib.IMBE
