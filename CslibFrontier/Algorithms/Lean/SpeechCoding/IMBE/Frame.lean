/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/
module
-- upstream: candidate

public import CslibFrontier.Algorithms.Lean.SpeechCoding.IMBE.BitOrder
public import CslibFrontier.Algorithms.Lean.SpeechCoding.IMBE.ErrorCorrection
public import CslibFrontier.Algorithms.Lean.SpeechCoding.IMBE.Pitch

/-!
# The transmitted frame of the IMBE vocoder

The encoder of the Project 25 vocoder sends the quantizer values of a frame as 144 bits: it puts
the 88 bits of the values in the order of their importance, protects them with the Golay and
Hamming codes, adds the bit modulation and interleaves the result. The decoder reverses these steps.
It does not know the number of harmonics `L` of the frame, which determines the order of the bits.
It finds `L` from the first six bits, the most significant bits of the pitch code, after the
correction of the errors.

This file proves that the decoder finds all the values of a frame without errors. If the wrong bits
are in three consecutive symbols, the decoder still finds `L` and all the bits of the values except
those in the last vector `u 7`, which has no protection. The standard says that the decoder reverses
the steps of the encoder, without a proof. It does not state the result on bursts.

The encoder and decoder enforce the 208 valid pitch codes `0..207` of the standard (`L ∈ [9, 56]`):
`encodeFrame` rejects out-of-range pitch codes and mismatched `L`, while `receivedCount` and
`decodeFrame` reject received vectors whose decoded `u 0` pitch bits fall in the reserved range
`208..255`. The estimate of the number of errors and the repetition of frames are in
`CslibFrontier.Algorithms.Lean.SpeechCoding.IMBE.FrameRepeat`. The encryption is not included.

## Main definitions

* `Cslib.IMBE.encodeFrame`, `Cslib.IMBE.decodeFrame`: the validated encoder and decoder of a frame.
* `Cslib.IMBE.receivedCount`: the validated number of harmonics `L ∈ [9, 56]` that the decoder
  finds (or `none` on reserved pitch codes `208..255`).

## Main results

* `Cslib.IMBE.decodeFrame_encodeFrame`: without errors, the decoder finds the values.
* `Cslib.IMBE.receivedCount_mem_Icc`: every accepted `receivedCount` lies in `9..56`.
* `Cslib.IMBE.receivedCount_of_burst`: the decoder finds the number of harmonics after a burst of
  three symbols.
* `Cslib.IMBE.testBit_decodeFrame_of_burst`: after such a burst, the decoder finds each bit of the
  values that is not in `u 7`.
* `Cslib.IMBE.toNat_ofList_packBits`: the six most significant bits of `u 0` are those of the
  pitch code, for `9 ≤ L ≤ 56`.

## References

* [TIA, *Project 25 Vocoder Description*, ANSI/TIA-102.BABA][TIA102BABA], Section 6.1 (p. 24, the
  number of harmonics), Section 7 (pp. 37-45, the steps of the encoder and the decoder) and Annex H
  (p. 94, the interleaving).
-/

@[expose] public section

namespace Cslib.IMBE

/-- The order of the 88 uncoded bits in the vectors `u 0, …, u 7`: one vector after the other, each
from its most significant bit. -/
abbrev payloadOrder : List (ℕ × ℕ) := FrameVectors.bitList 12 11

/-- The encoder of a frame with `L` harmonics and the values `b 0, …, b (L + 2)`. Returns `some`
144-bit channel codeword when `b 0 ≤ 207` (the 208 valid pitch codes of Section 6.1) and `L`
matches the harmonic count `9254 * (b 0 / 4 + 10) / 10000` (`harmonicCount (decodePitch (b 0))`),
and `none` on reserved/out-of-range pitch codes or mismatched `L`. -/
def encodeFrame (L : ℕ) (b : ℕ → ℕ) : Option (List Bool) :=
  if b 0 ≤ 207 ∧ L = 9254 * (b 0 / 4 + 10) / 10000 then
    some (interleave (encodeVectors (.ofList payloadOrder (packBits L b))))
  else
    none

/-- The number of harmonics `L ∈ [9, 56]` that the decoder finds from the six most significant bits
of the pitch code (the first six bits of `u 0`), or `none` if those bits lie in the reserved range
`52..63` corresponding to pitch codes `208..255`. -/
def receivedCount (r : List Bool) : Option ℕ :=
  let pitchMsb := ((decodeVectors (deinterleave r)).golay 0).toNat / 64
  if pitchMsb ≤ 51 then
    some (9254 * (pitchMsb + 10) / 10000)
  else
    none

/-- The decoder of a received frame. It corrects the errors, validates and finds the number of
harmonics, and reads the values, returning `none` if the decoded pitch code lies in the reserved
range `208..255`. -/
def decodeFrame (r : List Bool) : Option (ℕ → ℕ) :=
  (receivedCount r).map fun L =>
    unpackBits L ((decodeVectors (deinterleave r)).toList payloadOrder)

/-- `encodeFrame L b` succeeds iff `b 0 ≤ 207` and `L = harmonicCount (decodePitch (b 0))`. -/
theorem encodeFrame_eq_some_iff {L : ℕ} {b : ℕ → ℕ} {f : List Bool} :
    encodeFrame L b = some f ↔
      b 0 ≤ 207 ∧ L = harmonicCount (decodePitch (b 0)) ∧
        f = interleave (encodeVectors (.ofList payloadOrder (packBits L b))) := by
  rw [encodeFrame, harmonicCount_decodePitch]
  split_ifs with h
  · simp only [Option.some.injEq, h.1, h.2, true_and, eq_comm]
  · refine ⟨fun hc => (by cases hc), fun ⟨h1, h2, _⟩ => (h ⟨h1, h2⟩).elim⟩

/-- Every encoded frame has 144 bits. -/
theorem length_encodeFrame {L : ℕ} {b : ℕ → ℕ} {f : List Bool}
    (hf : encodeFrame L b = some f) : f.length = 144 := by
  obtain ⟨_, _, rfl⟩ := encodeFrame_eq_some_iff.1 hf
  simp only [interleave, FrameVectors.toList, List.length_map, length_channelOrder]

/-- Every accepted `receivedCount` lies in the standard range `9 ≤ L ≤ 56`. -/
theorem receivedCount_mem_Icc {r : List Bool} {L : ℕ} (h : receivedCount r = some L) :
    L ∈ Set.Icc 9 56 := by
  rw [receivedCount] at h
  dsimp only at h
  split_ifs at h with hmsb
  rw [Option.some.injEq] at h
  rw [Set.mem_Icc]
  omega

private theorem toList_ofList_packBits {L : ℕ} (h9 : 9 ≤ L) (h56 : L ≤ 56) (b : ℕ → ℕ) :
    (FrameVectors.ofList payloadOrder (packBits L b) : Payload).toList payloadOrder =
      packBits L b :=
  FrameVectors.toList_ofList .rfl (by
    rw [packBits, packValues, List.length_map, length_bitOrder h9 h56]
    decide +kernel)

/-- The bits 6 to 11 of `u 0` are the places 5 down to 0 of the uncoded payload. -/
theorem idxOf_payloadOrder_zero {j : ℕ} (hj : j < 6) : payloadOrder.idxOf (0, 6 + j) = 5 - j := by
  interval_cases j <;> decide +kernel

/-- The six most significant bits of `u 0` are those of the pitch code `b 0`, for `9 ≤ L ≤ 56`. -/
theorem toNat_ofList_packBits {L : ℕ} (h9 : 9 ≤ L) (h56 : L ≤ 56) {b : ℕ → ℕ} (hb : b 0 < 256) :
    ((.ofList payloadOrder (packBits L b) : Payload).golay 0).toNat / 64 = b 0 / 4 := by
  refine Nat.eq_of_testBit_eq fun j => ?_
  change (_ / 2 ^ 6).testBit j = (b 0 / 2 ^ 2).testBit j
  rw [Nat.testBit_div_two_pow, Nat.testBit_div_two_pow]
  rcases lt_or_ge j 6 with hj | hj
  · have hm : (0, 6 + j) ∈ payloadOrder := FrameVectors.mem_bitList.2 (by omega)
    have h := FrameVectors.bit_ofList (l := payloadOrder) (r := packBits L b) hm
    rw [idxOf_payloadOrder_zero hj] at h
    have hL : 9 ≤ L ∧ L ≤ 56 := ⟨h9, h56⟩
    have h' : (packBits L b).getD (5 - j) false = (b 0).testBit (2 + j) := by
      interval_cases j <;> simp [packBits, packValues, bitOrder, hL]
    rw [h'] at h
    simpa [FrameVectors.bit, BitVec.getLsbD, add_comm] using h
  · rw [Nat.testBit_lt_two_pow, Nat.testBit_lt_two_pow]
    · exact hb.trans_le (Nat.pow_le_pow_right (i := 8) Nat.two_pos (by omega))
    · exact (BitVec.isLt _).trans_le (Nat.pow_le_pow_right Nat.two_pos (by omega))

/-- **The decoder finds the number of harmonics after a burst.** For any valid encoded frame
`encodeFrame L b = some f`, if all wrong bits among the 144 places lie in three consecutive
symbols starting from `s`, the decoder finds `some L` (`some (harmonicCount (decodePitch (b 0)))`).
The received list `r` can have any length: a missing bit is read as zero. -/
theorem receivedCount_of_burst {L : ℕ} {b : ℕ → ℕ} {f : List Bool}
    (hf : encodeFrame L b = some f) {r : List Bool} {s : ℕ}
    (hr : ∀ p < 144, r.getD p false ≠ f.getD p false →
      s ≤ p / 2 ∧ p / 2 < s + 3) :
    receivedCount r = some L := by
  obtain ⟨hb0, hL, rfl⟩ := encodeFrame_eq_some_iff.1 hf
  obtain ⟨h9, h56⟩ := hL ▸ harmonicCount_decodePitch_mem_Icc hb0
  have hmsb : ((decodeVectors (deinterleave r)).golay 0).toNat / 64 = b 0 / 4 := by
    rw [(decode_of_burst _ r s hr).1, toNat_ofList_packBits h9 h56 (by omega)]
  have hle : b 0 / 4 ≤ 51 := by omega
  rw [receivedCount]
  dsimp only
  rw [hmsb, ite_eq_left hle, Option.some.injEq, hL, harmonicCount_decodePitch]

/-- **Without errors, the decoder finds each value that fits in its number of bits.** -/
theorem decodeFrame_encodeFrame {L : ℕ} {b : ℕ → ℕ} {f : List Bool}
    (hf : encodeFrame L b = some f) {i : ℕ} (hb : b i < 2 ^ valueBits L i) :
    (decodeFrame f).map (· i) = some (b i) := by
  have hrc : receivedCount f = some L :=
    receivedCount_of_burst hf (s := 0) fun _ _ h => absurd rfl h
  obtain ⟨hb0, hL, rfl⟩ := encodeFrame_eq_some_iff.1 hf
  obtain ⟨h9, h56⟩ := hL ▸ harmonicCount_decodePitch_mem_Icc hb0
  rw [decodeFrame, hrc, Option.map_some, Option.map_some, decodeVectors_deinterleave_interleave,
    toList_ofList_packBits h9 h56, unpackBits_packBits hb]

/-- **A burst of three symbols changes only bits of `u 7`.** For any valid encoded frame
`encodeFrame L b = some f`, if all wrong bits among the 144 places are in three consecutive symbols
starting from `s`, the decoder finds bit `j` of `b i` whenever its place in `bitOrder L` is before
`u 7` (place 81). The received list `r` can have any length: a missing bit is read as zero. -/
theorem testBit_decodeFrame_of_burst {L : ℕ} {b : ℕ → ℕ} {f : List Bool}
    (hf : encodeFrame L b = some f) {r : List Bool} {s : ℕ}
    (hr : ∀ p < 144, r.getD p false ≠ f.getD p false → s ≤ p / 2 ∧ p / 2 < s + 3)
    {i j : ℕ} (hp : (bitOrder L).idxOf (i, j) < 81) :
    (decodeFrame r).map (fun d => (d i).testBit j) = some ((b i).testBit j) := by
  have hrc : receivedCount r = some L := receivedCount_of_burst hf hr
  obtain ⟨hb0, hL, rfl⟩ := encodeFrame_eq_some_iff.1 hf
  obtain ⟨h9, h56⟩ := hL ▸ harmonicCount_decodePitch_mem_Icc hb0
  have hm : (i, j) ∈ bitOrder L :=
    List.idxOf_lt_length_iff.1 (hp.trans (by rw [length_bitOrder h9 h56]; decide))
  obtain ⟨hg, hh⟩ := decode_of_burst _ r s hr
  have key (p : ℕ) (hp : p < 81) : ((decodeVectors (deinterleave r)).toList payloadOrder).getD p
      false = (packBits L b).getD p false := by
    have h7 : ∀ p < 81, ∃ h : p < payloadOrder.length, payloadOrder[p].1 < 7 := by decide +kernel
    obtain ⟨hp', h7⟩ := h7 p hp
    rw [← toList_ofList_packBits h9 h56 b]
    simpa [FrameVectors.toList, List.getD_eq_getElem?_getD, hp'] using
      FrameVectors.bit_congr hg hh h7
  rw [decodeFrame, hrc, Option.map_some, Option.map_some, unpackBits,
    testBit_unpackValue (mem_bitOrder.1 hm), key _ hp]
  exact congrArg some (getD_packValues hm)

end Cslib.IMBE
