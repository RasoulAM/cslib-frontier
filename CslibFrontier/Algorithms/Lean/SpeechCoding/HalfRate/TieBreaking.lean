/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/
module
-- upstream: candidate

public import CslibFrontier.Algorithms.Lean.SpeechCoding.HalfRate.FrameRepeat
public import CslibFrontier.Foundations.Data.Code.NearestDecoding
import CslibFrontier.Algorithms.Lean.SpeechCoding.ErrorRate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Ties in the error correction of the Project 25 half-rate vocoder

The decoder of the half-rate vocoder corrects the first word of a frame, and the result is the seed
for the modulation of the second word. A word with four errors is as near to several codewords, and
the standard does not fix a method for the decoding, so decoders can choose different ones. Each of
them finds the frame invalid, because it has four errors. But the choice also decides how many
errors the decoder counts in the second word, and this number enters the estimate of the error rate,
which can mute the decoder.

This file compares the decoders that take any nearest codeword for the first word. They agree on
every frame with fewer than four errors in it. Their estimates of the error rate differ by less than
`0.06384`, after any frames. This bound holds for any choice of the first vector, also if it is not
that of a nearest codeword. They can disagree about muting: there are 42 frames after which one
decoder mutes and another one does not. The standard does not state these results.

## Main definitions

* `Cslib.HalfRate.IsFirstDecoder`: a choice of a nearest message for each first word.
* `Cslib.HalfRate.errors₁Of`: the number of errors in the second word for such a choice.
* `Cslib.HalfRate.errorRateOf`: the estimate of the error rate after a list of frames.

## Main results

* `Cslib.HalfRate.IsFirstDecoder.eq_of_errors₀_lt`: with fewer than four errors in the first word,
  all choices agree.
* `Cslib.HalfRate.abs_errorRateOf_sub_lt`: the estimates for any two choices are close.
* `Cslib.HalfRate.exists_muted_and_not_muted`: two choices for which one decoder mutes and the other
  one does not.

## Implementation notes

* `Cslib.HalfRate.decodeVectors` is the decoder that takes the smallest of the nearest messages. Its
  number `errors₁` and its estimate are those for this choice.
* The number of errors in the second word does not depend on a choice there, because it is the
  distance to the code.
* The number of errors in the first word and the test for an invalid frame do not depend on the
  choice either, because a frame with four errors in the first word is invalid.
* The full-rate vocoder has no such ties. Its codes, the [23,12] Golay code and the [15,11] Hamming
  code, are perfect, so every word has one nearest codeword.
* A decoder may also only detect the four errors, and go on with a first vector that is not that of
  a nearest codeword. The standard allows this, and `IsFirstDecoder` does not include it. The bound
  on the estimates does.
* Decoders that use soft decisions, which the standard recommends, are not included.

## References

* [TIA, *Project 25 Half-Rate Vocoder Annex*][TIA102BABA1], Section 5 (p. 13) and Sections
  5.2 to 5.7 (pp. 15-18).
-/

public section

namespace Cslib.HalfRate

open BitString Code Code.XorLinear
open IMBE (golayEncode golayEncode_xor seven_le_weight_golayEncode nearestErrors_golayEncode_le)

/-- `D` finds a nearest message for each first word: it is a nearest-codeword decoder of the [24,12]
Golay code. -/
@[expose] def IsFirstDecoder (D : BitVec 24 → BitVec 12) : Prop :=
  IsNearestDecoder (fun m => equivBitVec.symm (extGolayEncode m)) fun y => D (equivBitVec y)

private theorem isFirstDecoder_iff {D : BitVec 24 → BitVec 12} : IsFirstDecoder D ↔
    ∀ w m, weight (equivBitVec.symm (w ^^^ extGolayEncode (D w))) ≤
      weight (equivBitVec.symm (w ^^^ extGolayEncode m)) := by
  rw [IsFirstDecoder, IsNearestDecoder, equivBitVec.symm.surjective.forall]
  simp only [Equiv.apply_symm_apply, hammingDist_equivBitVec_symm, BitVec.xor_comm]

/-- The number of errors that the decoder corrects in `c 1` if it finds the first vector with `D`.
-/
@[expose] def errors₁Of (D : BitVec 24 → BitVec 12) (c : FrameVectors 24 23) : ℕ :=
  nearestErrors golayEncode (c.v1 ^^^ modulation (D c.v0))

/-- The estimate of the error rate after the frames `rs`, equations (55) and (56), from the estimate
`x`, if the decoder finds the first vector with `D`. -/
@[expose] noncomputable def errorRateOf (D : BitVec 24 → BitVec 12) (x : ℝ)
    (rs : List (List Bool)) : ℝ :=
  rs.foldl (fun x r => 0.95 * x + 0.001064 *
    (errors₀ (deinterleave r) + errors₁Of D (deinterleave r) : ℕ)) x

/-- The search for the smallest nearest message is one choice. -/
theorem isFirstDecoder_nearestMessage : IsFirstDecoder (nearestMessage extGolayEncode) :=
  isFirstDecoder_iff.2 fun w m => nearestErrors_le extGolayEncode w m

/-- With this choice, the estimate is that of `DecoderState.run`. -/
theorem errorRateOf_nearestMessage {P : Type*} (decode : P → List Bool → P) (s : DecoderState P)
    (rs : List (List Bool)) :
    errorRateOf (nearestMessage extGolayEncode) s.errorRate rs = (s.run decode rs).errorRate := by
  induction rs generalizing s with
  | nil => rfl
  | cons r rs ih => exact ih (s.next decode r)

/-- **All choices agree on a frame with fewer than four errors in the first word.** -/
theorem IsFirstDecoder.eq_of_errors₀_lt {D D' : BitVec 24 → BitVec 12} (hD : IsFirstDecoder D)
    (hD' : IsFirstDecoder D') {c : FrameVectors 24 23} (h : errors₀ c < 4) :
    D c.v0 = D' c.v0 := by
  have key {D : BitVec 24 → BitVec 12} (hD : IsFirstDecoder D) :
      D c.v0 = nearestMessage extGolayEncode c.v0 := by
    have := hD.eq_of_hammingDist_le (m := nearestMessage extGolayEncode c.v0) (t := 3)
      (y := equivBitVec.symm c.v0) (fun a ha => (by decide : 2 * 3 < 8).trans_le ?_) ?_
    · rwa [Equiv.apply_symm_apply] at this
    · exact le_hammingDist_of_weight
        (fun a b => by simp only [extGolayEncode, golayEncode_xor, extendParity_xor])
        (fun _ => eight_le_weight_extGolayEncode) ha.symm
    · rw [hammingDist_equivBitVec_symm, BitVec.xor_comm]
      exact Nat.le_of_lt_succ h
  rw [key hD, key hD']

/-- **The estimates of two decoders are close**, whatever the frames are and however the decoders
choose the first vector, which need not be that of a nearest codeword. They start from the same
estimate. -/
theorem abs_errorRateOf_sub_lt (D D' : BitVec 24 → BitVec 12) (x : ℝ) (rs : List (List Bool)) :
    |errorRateOf D x rs - errorRateOf D' x rs| < 0.06384 := by
  have key : ∀ y y' : ℝ, |y - y'| < 0.06384 →
      |errorRateOf D y rs - errorRateOf D' y' rs| < 0.06384 := by
    induction rs with
    | nil => exact fun y y' h => h
    | cons r rs ih =>
      intro y y' h
      refine ih _ _ ?_
      have h1 : (errors₁Of D (deinterleave r) : ℝ) ≤ 3 := by
        exact_mod_cast nearestErrors_golayEncode_le _
      have h2 : (errors₁Of D' (deinterleave r) : ℝ) ≤ 3 := by
        exact_mod_cast nearestErrors_golayEncode_le _
      have h3 : (0 : ℝ) ≤ errors₁Of D (deinterleave r) := by positivity
      have h4 : (0 : ℝ) ≤ errors₁Of D' (deinterleave r) := by positivity
      rw [abs_lt] at h ⊢
      push_cast
      constructor <;> linarith [h.1, h.2]
  exact key x x (by norm_num)

/-! ### Two decoders that disagree about muting -/

/-- A voice frame with two errors in the first word and three in the second. -/
private def noisyFrame : FrameVectors 24 23 := ⟨0x3, modulation 0 ^^^ 0x7, 0, 0⟩

/-- A frame whose first word has the distance four from the codewords of 0 and of 1. -/
private def tiedFrame : FrameVectors 24 23 := ⟨0x1803, modulation 0, 0, 0⟩

/-- The decoder that takes the message 1 for the first word of `tiedFrame`. -/
private def otherDecoder (w : BitVec 24) : BitVec 12 :=
  if w = 0x1803 then 1 else nearestMessage extGolayEncode w

private theorem golay_count (u : BitVec 12) (e : BitVec 23) (he : weight (equivBitVec.symm e) ≤ 3) :
    nearestErrors golayEncode (golayEncode u ^^^ e) = weight (equivBitVec.symm e) :=
  nearestErrors_encode_xor golayEncode_xor
    (fun _ h => (by decide : 2 * 3 ≤ 7).trans (seven_le_weight_golayEncode h)) u he

private theorem noisyFrame_spec : (decodeVectors noisyFrame).v0 = 0 ∧
    (decodeVectors noisyFrame).v1 = 0 ∧ errors₀ noisyFrame = 2 ∧ errors₁ noisyFrame = 3 := by
  have h := decodeVectors_of_weight_le (u := ⟨0, 0, 0, 0⟩) (c := noisyFrame) (by decide +kernel)
  have h1 := h.2 (by decide +kernel)
  refine ⟨h.1, h1, ?_, ?_⟩
  · have := nearestErrors_extGolayEncode 0 (e := 0x3) (by decide +kernel)
    rw [show extGolayEncode 0 ^^^ 0x3 = 0x3 by decide +kernel] at this
    exact this.trans (by decide +kernel)
  · have := golay_count 0 0x7 (by decide +kernel)
    rw [errors₁, show nearestMessage extGolayEncode noisyFrame.v0 = 0 from h.1,
      show noisyFrame.v1 ^^^ modulation 0 = golayEncode 0 ^^^ 0x7 by decide +kernel, this]
    decide +kernel

private theorem tiedFrame_spec : nearestMessage extGolayEncode tiedFrame.v0 = 0 ∧
    errors₀ tiedFrame = 4 ∧ errors₁ tiedFrame = 0 ∧ errors₁Of otherDecoder tiedFrame = 3 := by
  have h4 : errors₀ tiedFrame = 4 := by
    have := nearestErrors_extGolayEncode 0 (e := 0x1803) (by decide +kernel)
    rw [show extGolayEncode 0 ^^^ 0x1803 = 0x1803 by decide +kernel] at this
    exact this.trans (by decide +kernel)
  have h0 : nearestMessage extGolayEncode tiedFrame.v0 = 0 :=
    BitVec.le_zero_iff.1 (nearestMessage_le _ _ 0
      ((by decide +kernel : _ ≤ 4).trans_eq h4.symm))
  refine ⟨h0, h4, ?_, ?_⟩
  · have := golay_count 0 0 (by decide +kernel)
    rw [errors₁, h0, show tiedFrame.v1 ^^^ modulation 0 = golayEncode 0 ^^^ 0 by decide +kernel,
      this]
    decide +kernel
  · have := golay_count 0x5b8 0x4840 (by decide +kernel)
    rw [errors₁Of, show otherDecoder tiedFrame.v0 = 1 from ite_eq_left rfl,
      show tiedFrame.v1 ^^^ modulation 1 = golayEncode 0x5b8 ^^^ 0x4840 by decide +kernel, this]
    decide +kernel

private theorem isFirstDecoder_otherDecoder : IsFirstDecoder otherDecoder := by
  refine isFirstDecoder_iff.2 fun w m => ?_
  by_cases h : w = 0x1803
  · subst h
    refine Eq.trans_le ?_ (nearestErrors_le extGolayEncode 0x1803 m)
    rw [show otherDecoder 0x1803 = 1 from ite_eq_left rfl]
    exact (by decide +kernel : _ = 4).trans tiedFrame_spec.2.1.symm
  · rw [otherDecoder, ite_eq_right h]
    exact nearestErrors_le extGolayEncode w m

private theorem noisyFrame_valid :
    ¬ IsInvalid noisyFrame ∧ unpack (decodeVectors noisyFrame) 0 = 0 := by
  obtain ⟨h0, h1, e0, e1⟩ := noisyFrame_spec
  have h : decodeVectors noisyFrame = ⟨0, 0, 0, 0⟩ := FrameVectors.ext h0 h1 rfl rfl
  have hu : unpack ⟨0, 0, 0, 0⟩ 0 = 0 := by decide +kernel
  refine ⟨?_, h ▸ hu⟩
  rw [IsInvalid, IsErasure, h, hu, e0, e1]
  have ht : ¬ IsTone ⟨0, 0, 0, 0⟩ := by unfold IsTone; decide
  simp only [ht, false_and, or_false]
  norm_num

/-- The estimate after 41 noisy frames and the tied frame, with `e` errors counted in the second
word of the last one. -/
private theorem errorRateOf_frames {D : BitVec 24 → BitVec 12} (hD : D noisyFrame.v0 = 0) {e : ℕ}
    (he : errors₁Of D tiedFrame = e) :
    errorRateOf D 0 (List.replicate 41 (interleave noisyFrame) ++ [interleave tiedFrame]) =
      0.95 * (0.1064 - 0.95 ^ 41 * 0.1064) + 0.001064 * (4 + e) := by
  have h5 : errors₁Of D noisyFrame = 3 := by
    rw [errors₁Of, hD, ← noisyFrame_spec.1]
    exact noisyFrame_spec.2.2.2
  rw [errorRateOf, List.foldl_append, List.foldl_cons, List.foldl_nil,
    foldl_affine_eq (L := 0.1064) _ fun r hr => ?_]
  · simp only [deinterleave_interleave, he, tiedFrame_spec.2.1,
      List.length_replicate]
    push_cast
    ring
  · rw [List.eq_of_mem_replicate hr, deinterleave_interleave, noisyFrame_spec.2.2.1, h5]
    norm_num

/-- **Decoders can disagree about muting.** There are 41 valid voice frames `rs` and a frame `r`
after which, from the start, the decoder of this library, which takes the smallest of the nearest
messages, is not muted, while the estimate of the error rate of another decoder, which also takes a
nearest message for every first word, is above the threshold `0.096` of Section 5.7. -/
theorem exists_muted_and_not_muted : ∃ (D : BitVec 24 → BitVec 12) (rs : List (List Bool))
    (r : List Bool), IsFirstDecoder D ∧ rs.length = 41 ∧
      (∀ r' ∈ rs, ¬ IsInvalid (deinterleave r') ∧ decodeFrame r' 0 < 120) ∧
      0.096 < errorRateOf D 0 (rs ++ [r]) ∧
      ∀ {P : Type*} (decode : P → List Bool → P) (p : P),
        ¬ (DecoderState.run decode ⟨p, 0, 0⟩ (rs ++ [r])).IsMuted := by
  refine ⟨otherDecoder, .replicate 41 (interleave noisyFrame), interleave tiedFrame,
    isFirstDecoder_otherDecoder, by simp, fun r hr => ?_, ?_, fun decode p => ?_⟩
  · rw [List.eq_of_mem_replicate hr, decodeFrame, deinterleave_interleave, noisyFrame_valid.2]
    exact ⟨noisyFrame_valid.1, by decide⟩
  · rw [errorRateOf_frames ((ite_eq_right (by decide)).trans noisyFrame_spec.1)
      tiedFrame_spec.2.2.2]
    norm_num
  · have count (n : ℕ) : (DecoderState.run decode ⟨p, 0, 0⟩
        (.replicate n (interleave noisyFrame))).invalidCount = 0 := by
      cases n with
      | zero => rfl
      | succ n =>
        rw [List.replicate_succ', DecoderState.run, List.foldl_append]
        simp [DecoderState.next, deinterleave_interleave, noisyFrame_valid.1]
    refine not_or.2 ⟨?_, ?_⟩
    · rw [← errorRateOf_nearestMessage decode, errorRateOf_frames noisyFrame_spec.1
        (e := 0) tiedFrame_spec.2.2.1]
      norm_num
    · have h := count 41
      rw [DecoderState.run] at h ⊢
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil, DecoderState.next]
      dsimp only
      rw [h]
      split_ifs <;> decide

end Cslib.HalfRate
