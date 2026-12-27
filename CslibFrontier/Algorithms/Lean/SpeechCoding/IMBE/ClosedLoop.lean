/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.Lean.SpeechCoding.IMBE.Coder
public import CslibFrontier.Algorithms.Lean.SpeechCoding.IMBE.Prediction
public import CslibFrontier.Algorithms.Lean.SpeechCoding.PredictiveQuantization

/-!
# The amplitude coder of the IMBE vocoder over all frames

The IMBE vocoder of Project 25 codes the logarithms of the spectral amplitudes of a frame by a
prediction from the decoded frame before it. The file `Coder.lean` has the coder of the prediction
residuals of one frame, and `Prediction.lean` the prediction and the decoder of all frames. This
file joins them to a predictive coder, and proves that its errors do not build up: the error of a
frame is the error of the coder for the residuals of this frame, whatever the frames before it.

The decoder may also start with other amplitudes than the encoder, for example after a loss of
signal. This adds an error that dies out.

Frame zero is the state before the first coded frame. It has the known logarithms `x₀`. In the
standard its amplitudes are one, so that `x₀ = 0`, and it has 30 harmonics. The frame `t + 1` has
the number `t` in the input and the output of the coder. The logarithms are real numbers, and
harmonics are numbered from one. The number of harmonics may change in every frame. It is given; how
it is sent is not included, and neither are channel errors and the repetition of frames.

## Main definitions

* `Cslib.IMBE.amplitudeCoder`: the predictive coder.

## Main results

* `Cslib.IMBE.decode_amplitudeCoder`: its decoder is `logAmplitudes`.
* `Cslib.IMBE.decode_encode_amplitudeCoder_sub`: the error of a frame.
* `Cslib.IMBE.sum_sq_decode_encode_amplitudeCoder_sub_le`: the bound on its energy.
* `Cslib.IMBE.abs_decode_amplitudeCoder_sub_le`: the error if the decoder starts with other
  amplitudes.

## References

* [TIA, *Project 25 Vocoder Description*][TIA102BABA], §§6.3 and 6.4
* [A. Gersho and R. M. Gray, *Vector Quantization and Signal Compression*][GershoGray1992], §7.3
-/

public section

namespace Cslib.IMBE

open Finset

/-- The values of a frame with `L` harmonics, numbered from one, and zero elsewhere. -/
@[expose] def extendByZero {L : ℕ} (T : Fin L → ℝ) (l : ℕ) : ℝ :=
  if h : l - 1 < L ∧ l ≠ 0 then T ⟨l - 1, h.1⟩ else 0

/-- The value at the harmonic `l + 1` is the entry number `l`. -/
@[simp]
theorem extendByZero_succ {L : ℕ} (T : Fin L → ℝ) (l : Fin L) : extendByZero T (l + 1) = T l := by
  simp [extendByZero]

/-- The coder of the logarithms of the amplitudes. The code number `t` is that of the frame `t + 1`,
and `x₀` are the logarithms for frame zero. -/
@[expose] noncomputable def amplitudeCoder {L : ℕ → ℕ} (hL : ∀ t, 6 ≤ L t) (x₀ : ℕ → ℝ) :
    PredictiveCoder (ℕ → ℝ) fun t => Code (L (t + 1)) where
  predict
    | 0, _ => predict (L 0) (L 1) x₀
    | t + 1, y => predict (L (t + 1)) (L (t + 2)) (y (Fin.last t))
  quantize t T := encode (hL (t + 1)) fun l => T (l + 1)
  dequantize _ c := extendByZero (decode c)

variable {L : ℕ → ℕ} (hL : ∀ t, 6 ≤ L t)

/-- The decoder is `logAmplitudes` for the decoded residuals. -/
theorem decode_amplitudeCoder (x₀ : ℕ → ℝ) (c : ∀ t, Code (L (t + 1))) (t : ℕ) :
    (amplitudeCoder hL x₀).decode c t = logAmplitudes L x₀
      (fun | 0 => 0 | s + 1 => extendByZero (decode (c s))) (t + 1) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [logAmplitudes, ← ih, PredictiveCoder.decode]
    funext l
    simp [amplitudeCoder, PredictiveCoder.decodeUpTo_apply]

/-- **Errors do not build up**: the error of a decoded frame is the error of the coder for the
residuals `T` of this frame. -/
theorem decode_encode_amplitudeCoder_sub (x₀ : ℕ → ℝ) (x : ℕ → ℕ → ℝ) (t : ℕ)
    {T : Fin (L (t + 1)) → ℝ} (hT : ∀ l, T l = (amplitudeCoder hL x₀).difference x t (l + 1))
    (l : Fin (L (t + 1))) :
    (amplitudeCoder hL x₀).decode ((amplitudeCoder hL x₀).encode x) t (l + 1) - x t (l + 1) =
      decode (encode (hL (t + 1)) T) l - T l := by
  obtain rfl : T = fun l : Fin _ => (amplitudeCoder hL x₀).difference x t (l + 1) := funext hT
  refine (congrFun ((amplitudeCoder hL x₀).decode_encode_sub x t) (l + 1)).trans ?_
  exact congrArg (· - _) (extendByZero_succ _ l)

/-- **The error bound for every frame.** If the residuals `T` of a frame are within the ranges of
the quantizers, the error of its decoded logarithms has the bound of `sum_sq_decode_encode_sub_le`.
There is no condition on the other frames. -/
theorem sum_sq_decode_encode_amplitudeCoder_sub_le (x₀ : ℕ → ℝ) (x : ℕ → ℕ → ℝ) (t : ℕ)
    {T : Fin (L (t + 1)) → ℝ} (hT : ∀ l, T l = (amplitudeCoder hL x₀).difference x t (l + 1))
    (h0 : gainLevel 0 ≤ gain (hL _) T 0 ∧ gain (hL _) T 0 ≤ gainLevel 63)
    (hg : ∀ m ≠ 0, InRange (gainBit (L (t + 1)) m) (gainStep (L (t + 1)) m) (gain (hL _) T m))
    (hC : ∀ i, ∀ k ∈ higherIndices (L (t + 1)) i,
      InRange (higherBit (L (t + 1)) i k) (higherStep (L (t + 1)) i k) (blockCoeff T i k)) :
    ∑ l ∈ Icc 1 (L (t + 1)),
        ((amplitudeCoder hL x₀).decode ((amplitudeCoder hL x₀).encode x) t l - x t l) ^ 2 ≤
      ((L (t + 1) + 5) / 6 : ℕ) * (6 * (0.285482 ^ 2 + 2 * ∑ m with m ≠ 0,
        coeffError (gainBit (L (t + 1)) m) (gainStep (L (t + 1)) m) (gain (hL _) T m) ^ 2)) +
      ∑ i, blockLength (L (t + 1)) i * (2 * ∑ k ∈ higherIndices (L (t + 1)) i,
        coeffError (higherBit (L (t + 1)) i k) (higherStep (L (t + 1)) i k)
          (blockCoeff T i k) ^ 2) := by
  refine Eq.trans_le ?_ (sum_sq_decode_encode_sub_le (hL (t + 1)) _ h0 hg hC)
  rw [← Finset.Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range, Nat.add_sub_cancel,
    ← Fin.sum_univ_eq_sum_range fun l => ((amplitudeCoder hL x₀).decode
      ((amplitudeCoder hL x₀).encode x) t (1 + l) - x t (1 + l)) ^ 2]
  refine sum_congr rfl fun l _ => ?_
  rw [add_comm 1, decode_encode_amplitudeCoder_sub hL x₀ x t hT]

/-- **A decoder that starts with other amplitudes.** If they differ from those of the encoder by at
most `e`, the error of each harmonic is at most the error without this difference, plus a term that
shrinks with every frame. -/
theorem abs_decode_amplitudeCoder_sub_le (x₀ y₀ : ℕ → ℝ) (x : ℕ → ℕ → ℝ) {e : ℝ}
    (h : ∀ l ∈ Icc 1 (L 0), |y₀ l - x₀ l| ≤ e) (t : ℕ) {l : ℕ} (hl : l ∈ Icc 1 (L (t + 1))) :
    |(amplitudeCoder hL y₀).decode ((amplitudeCoder hL x₀).encode x) t l - x t l| ≤
      0.7 ^ (t + 1) * (2 * e) +
        |(amplitudeCoder hL x₀).decode ((amplitudeCoder hL x₀).encode x) t l - x t l| := by
  refine (abs_sub_le _
    ((amplitudeCoder hL x₀).decode ((amplitudeCoder hL x₀).encode x) t l) _).trans ?_
  gcongr
  rw [decode_amplitudeCoder, decode_amplitudeCoder]
  exact abs_logAmplitudes_sub_le_pow (fun t => (by have := hL t; omega)) h _ (t + 1) hl

end Cslib.IMBE
