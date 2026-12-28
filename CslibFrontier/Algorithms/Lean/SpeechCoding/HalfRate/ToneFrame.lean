/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/
module
-- upstream: candidate

public import CslibFrontier.Algorithms.Lean.SpeechCoding.HalfRate.Frame
import Mathlib.Tactic.IntervalCases

/-!
# Tone frames of the Project 25 half-rate vocoder

The half-rate vocoder sends a tone, such as a DTMF digit, in a frame with its own format. The first
six bits are ones, and the index of the tone is sent four times.

Section 7 of the standard gives two tests for a tone frame and says that they are equivalent: the
first six bits are ones, or the value `b 0` is 126 or 127. They are not equivalent for the frames of
Table 10. There the three low bits of `b 0` are bits of the index, and `b 0` is 120 for each DTMF
tone, which is a value of an erasure frame in Table 4. This file uses the first test.

## Main definitions

* `Cslib.HalfRate.toneVectors`: the vectors of a tone frame, Table 10.
* `Cslib.HalfRate.IsTone`: the first test.
* `Cslib.HalfRate.toneIndex`, `Cslib.HalfRate.toneAmplitude`: the index and the amplitude of a
  received frame.
* `Cslib.HalfRate.IsToneIndex`: the indices of Table 9 that are not invalid.

## Main results

* `Cslib.HalfRate.unpack_toneVectors_zero`: the value `b 0` of a tone frame.
* `Cslib.HalfRate.unpack_toneVectors_zero_mem_iff`: when a tone frame passes the second test.
* `Cslib.HalfRate.unpack_toneVectors_zero_of_dtmf`: the value `b 0` of a DTMF tone is 120.
* `Cslib.HalfRate.IsTone.le_unpack`: a frame that passes the first test is not a voice frame.
* `Cslib.HalfRate.tone_of_burst`: a burst of errors in two consecutive symbols does not change the
  test and the index, and it changes at most the least significant bit of the amplitude.

## Implementation notes

The standard does not say how the decoder uses the four copies of the index. Here it takes the
first, which is in a word of the Golay code. The text of Section 7.2 puts the least significant bit
of the amplitude in bit 5 of the vector 3, and Table 10 in bit 4. This file follows the table, in
which bit 5 is a bit of the index.

## References

* [TIA, *Project 25 Half-Rate Vocoder Annex*][TIA102BABA1], Section 4.1 (p. 5, Table 4) and Section
  7 (pp. 19-21, Tables 9 and 10).
-/

@[expose] public section

namespace Cslib.HalfRate

/-- The vectors of the tone frame with the index `I` and the log amplitude `A`, Table 10. The index
is sent four times. -/
def toneVectors (I : BitVec 8) (A : BitVec 7) : FrameVectors 12 12 where
  v0 := 63#6 ++ A.extractLsb' 1 6
  v1 := I ++ I.extractLsb' 4 4
  v2 := I.extractLsb' 0 4 ++ I.extractLsb' 1 7
  v3 := I.extractLsb' 0 1 ++ I ++ A.extractLsb' 0 1 ++ 0#4

/-- The first test of Section 7: the six most significant bits of `u 0` are ones. -/
def IsTone (u : FrameVectors 12 12) : Prop := u.v0.toNat / 64 = 63

/-- The index of a tone frame, from its first copy, which the Golay code protects. -/
def toneIndex (u : FrameVectors 12 12) : BitVec 8 := u.v1.extractLsb' 4 8

/-- The log amplitude of a tone frame. Its least significant bit has no protection. -/
def toneAmplitude (u : FrameVectors 12 12) : BitVec 7 :=
  u.v0.extractLsb' 0 6 ++ u.v3.extractLsb' 4 1

/-- The tone indices of Table 9 that are not invalid. The index 255 has the amplitude zero. -/
def IsToneIndex (I : BitVec 8) : Prop :=
  5 ≤ I.toNat ∧ I.toNat ≤ 122 ∨ 128 ≤ I.toNat ∧ I.toNat ≤ 163 ∨ I.toNat = 255

/-- A tone frame passes the first test. -/
theorem isTone_toneVectors (I : BitVec 8) (A : BitVec 7) : IsTone (toneVectors I A) := by
  have h := (A.extractLsb' 1 6).isLt
  rw [IsTone, toneVectors, BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt h,
    Nat.shiftLeft_eq]
  change (63 * 2 ^ 6 + _) / 64 = 63
  omega

/-- The decoder finds the index. -/
theorem toneIndex_toneVectors (I : BitVec 8) (A : BitVec 7) :
    toneIndex (toneVectors I A) = I :=
  BitVec.extractLsb'_append_eq_left

/-- The decoder finds the amplitude. -/
theorem toneAmplitude_toneVectors (I : BitVec 8) (A : BitVec 7) :
    toneAmplitude (toneVectors I A) = A := by
  have h0 : (toneVectors I A).v0.extractLsb' 0 6 = A.extractLsb' 1 6 :=
    BitVec.extractLsb'_append_eq_right
  have h3 : (toneVectors I A).v3.extractLsb' 4 1 = A.extractLsb' 0 1 := by
    refine BitVec.eq_of_getLsbD_eq fun i hi => ?_
    obtain rfl : i = 0 := by omega
    have h : (toneVectors I A).v3.getLsbD 4 = A.getLsbD 0 := by
      refine BitVec.getLsbD_append.trans ?_
      rw [ite_eq_right (by decide)]
      refine BitVec.getLsbD_append.trans ?_
      simp
    simpa using h
  rw [toneAmplitude, h0, h3]
  clear h0 h3
  revert A
  decide +kernel

/-- If the first six bits are ones, the value `b 0` is at least 120, so the frame is not a voice
frame. -/
theorem IsTone.le_unpack {u : FrameVectors 12 12} (h : IsTone u) : 120 ≤ unpack u 0 := by
  have key (i : ℕ) (hi : i < 4) : (unpack u 0).testBit (i + 3) = u.v0.toNat.testBit (i + 8) := by
    refine (testBit_unpackValue (show i + 3 < 7 by omega)).trans ?_
    interval_cases i <;> rfl
  have h0 := key 0 (by decide)
  have h1 := key 1 (by decide)
  have h2 := key 2 (by decide)
  have h3 := key 3 (by decide)
  rw [IsTone] at h
  simp only [Nat.testBit_eq_decide_div_mod_eq, decide_eq_decide] at h0 h1 h2 h3
  omega

/-- The value `b 0` of a tone frame does not depend on the amplitude. -/
private theorem unpack_toneVectors_congr (I : BitVec 8) (A : BitVec 7) :
    unpack (toneVectors I A) 0 = unpack (toneVectors I 0) 0 := by
  have h0 (i : ℕ) (hi : 6 ≤ i) :
      (toneVectors I A).v0.getLsbD i = (toneVectors I 0).v0.getLsbD i := by
    refine BitVec.getLsbD_append.trans (.trans ?_ BitVec.getLsbD_append.symm)
    simp [Nat.not_lt.2 hi]
  have h3 (i : ℕ) (hi : 5 ≤ i) :
      (toneVectors I A).v3.getLsbD i = (toneVectors I 0).v3.getLsbD i := by
    refine BitVec.getLsbD_append.trans (.trans ?_ BitVec.getLsbD_append.symm)
    have h4 : ¬ i < 4 := by omega
    have h5 : ¬ i - 4 < 1 := by omega
    simp only [BitVec.getLsbD_append, h4, h5, ite_false]
  refine congrArg BitVec.toNat (BitVec.eq_of_getLsbD_eq fun i hi => ?_)
  change i < 7 at hi
  refine (getLsbD_readVector hi).trans (.trans ?_ (getLsbD_readVector hi).symm)
  interval_cases i
  exacts [h3 9 (by decide), h3 10 (by decide), h3 11 (by decide), h0 8 (by decide),
    h0 9 (by decide), h0 10 (by decide), h0 11 (by decide)]

/-- **The value `b 0` of a tone frame** is 120 plus the bits 4 to 6 of the index. -/
theorem unpack_toneVectors_zero (I : BitVec 8) (A : BitVec 7) :
    unpack (toneVectors I A) 0 = 120 + I.toNat / 16 % 8 := by
  rw [unpack_toneVectors_congr]
  revert I
  decide +kernel

/-- **The second test of Section 7** holds only for the tone frames whose index has the bits 5 and
6. Every tone frame passes the first test, `isTone_toneVectors`. -/
theorem unpack_toneVectors_zero_mem_iff (I : BitVec 8) (A : BitVec 7) :
    unpack (toneVectors I A) 0 ∈ Set.Icc 126 127 ↔ 6 ≤ I.toNat / 16 % 8 := by
  rw [unpack_toneVectors_zero, Set.mem_Icc]
  omega

/-- **The value `b 0` of a DTMF tone is 120.** The indices are 128 to 143, Table 9. In Table 4 this
is a value of an erasure frame. -/
theorem unpack_toneVectors_zero_of_dtmf {I : BitVec 8} (h : 128 ≤ I.toNat) (h' : I.toNat ≤ 143)
    (A : BitVec 7) : unpack (toneVectors I A) 0 = 120 := by
  rw [unpack_toneVectors_zero]
  omega

/-- **A burst of two symbols does not change a tone.** If all the wrong bits among the 72 places are
in two consecutive symbols, from the symbol `s`, the decoder finds that the frame is a tone frame,
its index, and the amplitude up to its least significant bit. -/
theorem tone_of_burst (I : BitVec 8) (A : BitVec 7) (r : List Bool) (s : ℕ)
    (hr : ∀ p < 72, r.getD p false ≠ (interleave (encodeVectors (toneVectors I A))).getD p false →
      s ≤ p / 2 ∧ p / 2 < s + 2) :
    IsTone (decodeVectors (deinterleave r)) ∧ toneIndex (decodeVectors (deinterleave r)) = I ∧
      (toneAmplitude (decodeVectors (deinterleave r))).toNat / 2 = A.toNat / 2 := by
  obtain ⟨h0, h1⟩ := decode_of_burst _ r s hr
  have hA (u : FrameVectors 12 12) :
      (toneAmplitude u).toNat / 2 = (u.v0.extractLsb' 0 6).toNat := by
    have h := (u.v3.extractLsb' 4 1).isLt
    rw [toneAmplitude, BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt h, Nat.shiftLeft_eq]
    omega
  refine ⟨?_, ?_, ?_⟩
  · rw [IsTone, h0]
    exact isTone_toneVectors I A
  · rw [toneIndex, h1]
    exact toneIndex_toneVectors I A
  · rw [hA, h0, ← hA, toneAmplitude_toneVectors]

end Cslib.HalfRate
