/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Predictive quantization

A predictive coder does not quantize a value itself. It predicts the value and quantizes the
difference. The prediction is made from the values that the decoder has already reproduced, not from
the true values, so the decoder can make the same prediction. This is called closed-loop prediction,
or differential pulse code modulation.

This file proves that the error of a reproduced value is the error made in quantizing the difference
at that time. The errors of earlier values are not added to it.

The coder starts at time zero. The predictor is any function of the reproduced values, and it may
change with time, like the quantizer. Channel errors are not included.

The example is the delta modulator, which has one bit for every value.

## Main definitions

* `Cslib.PredictiveCoder`: a predictor and a quantizer for every time.
* `Cslib.PredictiveCoder.encode`, `Cslib.PredictiveCoder.decode`: the encoder and the decoder.
* `Cslib.deltaModulator`: the delta modulator.

## Main results

* `Cslib.PredictiveCoder.decode_encode_sub`: the fundamental theorem of predictive quantization.
* `Cslib.abs_decode_deltaModulator_sub_le`: a delta modulator without slope overload has an error of
  at most one step.

## References

* [A. Gersho and R. M. Gray, *Vector Quantization and Signal Compression*][GershoGray1992], §§7.2
  to 7.4
-/

public section

namespace Cslib

/-- A predictor and a quantizer for every time `n`. The quantizer is given by its two parts, from
values to codes and from codes to values. -/
structure PredictiveCoder (E : Type*) (C : ℕ → Type*) where
  /-- The prediction from the values reproduced before the time `n`, the oldest one first. -/
  predict (n : ℕ) : (Fin n → E) → E
  /-- The code of a difference. -/
  quantize (n : ℕ) : E → C n
  /-- The difference that a code stands for. -/
  dequantize (n : ℕ) : C n → E

namespace PredictiveCoder

variable {E : Type*} {C : ℕ → Type*} [AddGroup E] (S : PredictiveCoder E C)

/-- The values that the decoder reproduces before the time `n`. -/
@[expose] def decodeUpTo (c : ∀ n, C n) : (n : ℕ) → Fin n → E
  | 0 => Fin.elim0
  | n + 1 => Fin.snoc (decodeUpTo c n) (S.dequantize n (c n) + S.predict n (decodeUpTo c n))

/-- The decoder: it adds the prediction to the received difference. -/
@[expose] def decode (c : ∀ n, C n) (n : ℕ) : E :=
  S.dequantize n (c n) + S.predict n (S.decodeUpTo c n)

/-- The values that the encoder reproduces before the time `n`, for its own predictions. -/
@[expose] def encodeUpTo (x : ℕ → E) : (n : ℕ) → Fin n → E
  | 0 => Fin.elim0
  | n + 1 => Fin.snoc (encodeUpTo x n)
      (S.dequantize n (S.quantize n (x n - S.predict n (encodeUpTo x n))) +
        S.predict n (encodeUpTo x n))

/-- The closed-loop prediction error, which is the input of the quantizer. -/
@[expose] def difference (x : ℕ → E) (n : ℕ) : E := x n - S.predict n (S.encodeUpTo x n)

/-- The encoder: it sends the code of the difference. -/
@[expose] def encode (x : ℕ → E) (n : ℕ) : C n := S.quantize n (S.difference x n)

variable {S} in
/-- The values reproduced before the time `n` are the first `n` outputs of the decoder. -/
theorem decodeUpTo_apply (c : ∀ n, C n) {n : ℕ} (i : Fin n) :
    S.decodeUpTo c n i = S.decode c i := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    induction i using Fin.lastCases with
    | last => simp [decodeUpTo, decode]
    | cast i => simp [decodeUpTo, ih]

/-- The decoder reproduces the same values as the encoder. -/
theorem decodeUpTo_encode (x : ℕ → E) (n : ℕ) :
    S.decodeUpTo (S.encode x) n = S.encodeUpTo x n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [decodeUpTo, encodeUpTo, ih]; rfl

/-- The input of the quantizer is the error of the prediction from the decoded values. -/
theorem difference_eq (x : ℕ → E) (n : ℕ) :
    S.difference x n = x n - S.predict n fun i => S.decode (S.encode x) i := by
  rw [difference, ← decodeUpTo_encode]
  exact congrArg _ (congrArg _ (funext (decodeUpTo_apply _)))

/-- **The fundamental theorem of predictive quantization**: the error of a reproduced value is the
error of the quantizer for the difference at the same time. The source states that the mean squared
errors are equal, which follows. -/
theorem decode_encode_sub (x : ℕ → E) (n : ℕ) :
    S.decode (S.encode x) n - x n =
      S.dequantize n (S.quantize n (S.difference x n)) - S.difference x n := by
  rw [decode, decodeUpTo_encode, encode, ← sub_sub_eq_add_sub]
  rfl

end PredictiveCoder

/-! ### Delta modulation -/

/-- The delta modulator: the prediction is `α` times the last reproduced value, or zero at the
start, and the quantizer has the two values `Δ` and `-Δ`. -/
@[expose] noncomputable def deltaModulator (α Δ : ℝ) : PredictiveCoder ℝ fun _ => Bool where
  predict
    | 0, _ => 0
    | _ + 1, y => α * y (Fin.last _)
  quantize _ e := decide (0 ≤ e)
  dequantize _ b := if b then Δ else -Δ

variable {α Δ : ℝ} {x : ℕ → ℝ}

/-- The recursion of the delta modulator, equation (7.4.3). -/
theorem decode_deltaModulator_succ {y : ℕ → ℝ}
    (hy : y = (deltaModulator α Δ).decode ((deltaModulator α Δ).encode x)) (n : ℕ) :
    y (n + 1) = α * y n + if 0 ≤ x (n + 1) - α * y n then Δ else -Δ := by
  have h := (deltaModulator α Δ).decode_encode_sub x (n + 1)
  rw [PredictiveCoder.difference_eq, ← hy] at h
  simp only [deltaModulator, Fin.val_last, decide_eq_true_eq] at h
  change _ = (if 0 ≤ x (n + 1) - α * y n then Δ else -Δ) - (x (n + 1) - α * y n) at h
  linarith

/-- **Delta modulation without slope overload.** If the input does not start above two steps, and
always moves by at most `2 - |α|` steps from `α` times its last value, then the error is at most one
step at all times. For `α = 1` the input may move by one step. -/
theorem abs_decode_deltaModulator_sub_le (h0 : |x 0| ≤ 2 * Δ)
    (h : ∀ n, |x (n + 1) - α * x n| ≤ (2 - |α|) * Δ) (n : ℕ) :
    |(deltaModulator α Δ).decode ((deltaModulator α Δ).encode x) n - x n| ≤ Δ := by
  have key (n : ℕ) (he : |(deltaModulator α Δ).difference x n| ≤ 2 * Δ) :
      |(deltaModulator α Δ).decode ((deltaModulator α Δ).encode x) n - x n| ≤ Δ := by
    rw [PredictiveCoder.decode_encode_sub]
    set e := (deltaModulator α Δ).difference x n
    simp only [deltaModulator, decide_eq_true_eq]
    rw [abs_le] at he ⊢
    split_ifs <;> constructor <;> linarith
  induction n with
  | zero => exact key 0 (by simpa [PredictiveCoder.difference, deltaModulator] using h0)
  | succ n ih =>
    refine key _ ?_
    rw [PredictiveCoder.difference_eq]
    set y := (deltaModulator α Δ).decode ((deltaModulator α Δ).encode x)
    change |x (n + 1) - α * y n| ≤ 2 * Δ
    calc |x (n + 1) - α * y n| = |(x (n + 1) - α * x n) - α * (y n - x n)| := by ring_nf
      _ ≤ |x (n + 1) - α * x n| + |α| * |y n - x n| := by rw [← abs_mul]; exact abs_sub _ _
      _ ≤ (2 - |α|) * Δ + |α| * Δ :=
        add_le_add (h n) (mul_le_mul_of_nonneg_left ih (abs_nonneg _))
      _ = 2 * Δ := by ring

/-- An input that rises by one step at each time has no slope overload. -/
private example (n : ℕ) :
    |(deltaModulator 1 1).decode ((deltaModulator 1 1).encode (↑)) n - n| ≤ 1 :=
  abs_decode_deltaModulator_sub_le (by simp) (fun n => by norm_num) n

end Cslib
