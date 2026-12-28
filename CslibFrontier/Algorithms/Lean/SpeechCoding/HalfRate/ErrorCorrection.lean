/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/
module
-- upstream: candidate

public import CslibFrontier.Algorithms.Lean.SpeechCoding.IMBE.ErrorCorrection
public import CslibFrontier.Foundations.Data.BitString.DoublyEven


/-!
# The error correction of the Project 25 half-rate vocoder

The half-rate vocoder sends the 49 bits of a voice frame as 72 bits. The most important 12 bits are
in a word of the [24,12] Golay code, the next 12 bits in a word of the [23,12] Golay code, and the
other 25 bits have no protection. A pseudo-random sequence, whose seed is the first vector `u 0`, is
added to the second word. The 72 bits are then interleaved in 36 symbols of two bits.

The [23,12] code and the sequence are those of the full-rate vocoder, in the module
`CslibFrontier.Algorithms.Lean.SpeechCoding.IMBE.ErrorCorrection`.

This file defines the encoder and a decoder, and proves which bursts of errors the decoder corrects.
The standard does not state these results. If all the wrong bits are in two consecutive symbols, the
decoder finds both protected vectors. This is not true for three symbols: a burst at the start of a
frame can change four bits of the first word, and there is a frame for which this decoder then finds
a wrong first vector. The decoder of the full-rate vocoder corrects every burst of three symbols in
its protected vectors.

## Main definitions

* `Cslib.HalfRate.extGolayEncode`: the encoder of the [24,12] Golay code.
* `Cslib.HalfRate.FrameVectors`: the four vectors of a frame.
* `Cslib.HalfRate.encodeVectors`, `Cslib.HalfRate.decodeVectors`: the encoder and the decoder of the
  vectors.
* `Cslib.HalfRate.channelOrder`: the order of the bits in the channel.

## Main results

* `Cslib.HalfRate.eight_le_weight_extGolayEncode`: the minimum distance of the [24,12] code is at
  least 8.
* `Cslib.HalfRate.nearestErrors_extGolayEncode`: the decoder counts up to four errors in the first
  word exactly.
* `Cslib.HalfRate.decodeVectors_of_weight_le`: the decoder corrects three errors in the first word,
  and then three in the second.
* `Cslib.HalfRate.decode_of_burst`: the decoder corrects a burst of two symbols in the protected
  vectors.
* `Cslib.HalfRate.exists_burst_three`: it does not correct every burst of three symbols.

## Implementation notes

The decoder of each code is a search for the nearest codeword; the standard does not fix a method.
If several codewords are as near, the decoder takes the smallest message. The frame in
`exists_burst_three` depends on this choice.

## References

* [TIA, *Project 25 Half-Rate Vocoder Annex*][TIA102BABA1], Sections 5.2 to 5.4 (pp. 15-17) and
  Annex H (p. 41). -/

@[expose] public section

namespace Cslib.HalfRate

open BitString Code Code.XorLinear
open IMBE (golayEncode golayEncode_xor seven_le_weight_golayEncode)

/-- The encoder of the [24,12] Golay code: the [23,12] code with a parity bit in the least
significant place, equation (47). -/
def extGolayEncode (u : BitVec 12) : BitVec 24 := extendParity (golayEncode u)

/-- The rows of the generator matrix, from the most significant bit of the message. -/
private example : (List.range 12).map (fun i => extGolayEncode (1#12 <<< (11 - i))) = [
    0b100000000000110001110101, 0b010000000000011000111011, 0b001000000000111101101000,
    0b000100000000011110110100, 0b000010000000001111011010, 0b000001000000110110011001,
    0b000000100000011011001101, 0b000000010000001101100111, 0b000000001000110111000110,
    0b000000000100101010010111, 0b000000000010100100111110, 0b000000000001100011101011] := by
  decide +kernel

/-- The encoder is linear. -/
private theorem extGolayEncode_xor (a b : BitVec 12) :
    extGolayEncode (a ^^^ b) = extGolayEncode a ^^^ extGolayEncode b := by
  simp only [extGolayEncode, golayEncode_xor, extendParity_xor]

/-- The minimum distance of the [24,12] Golay code is at least 8. -/
theorem eight_le_weight_extGolayEncode {u : BitVec 12} (hu : u ≠ 0) :
    8 ≤ weight (equivBitVec.symm (extGolayEncode u)) := by
  have := seven_le_weight_golayEncode hu
  rw [extGolayEncode, weight_extendParity]
  omega

/-- The four vectors of a frame, the first two with `a` and `b` bits. -/
@[ext] structure FrameVectors (a b : ℕ) where
  /-- The vector 0. -/
  v0 : BitVec a
  /-- The vector 1. -/
  v1 : BitVec b
  /-- The vector 2, which has no protection. -/
  v2 : BitVec 11
  /-- The vector 3, which has no protection. -/
  v3 : BitVec 14

/-- The modulation vector `m 1`, equations (52) to (54). It is that of the full-rate vocoder. -/
def modulation (u₀ : BitVec 12) : BitVec 23 := (IMBE.modulation u₀).golay 1

/-- The first element, from the term 1 of the sequence, is the most significant bit. -/
private example (u₀ : BitVec 12) : modulation u₀ =
    equivBitVec fun n : Fin 23 => decide (32768 ≤ IMBE.modulationSeq u₀ (23 - n)) := by
  simp [modulation, IMBE.modulation]

/-- The encoder of the code vectors, equations (47) to (50). -/
def encodeVectors (u : FrameVectors 12 12) : FrameVectors 24 23 where
  v0 := extGolayEncode u.v0
  v1 := golayEncode u.v1 ^^^ modulation u.v0
  v2 := u.v2
  v3 := u.v3

/-- The decoder of the code vectors, Section 5.3. It decodes `c 0` first and finds the modulation of
`c 1` from the result. -/
def decodeVectors (c : FrameVectors 24 23) : FrameVectors 12 12 :=
  let u₀ := nearestMessage extGolayEncode c.v0
  { v0 := u₀, v1 := nearestMessage golayEncode (c.v1 ^^^ modulation u₀), v2 := c.v2, v3 := c.v3 }

/-- If `c 0` has at most three errors, the decoder finds `u 0`, and also `u 1` if `c 1` has at most
three errors. -/
theorem decodeVectors_of_weight_le {u : FrameVectors 12 12} {c : FrameVectors 24 23}
    (h0 : weight (equivBitVec.symm (c.v0 ^^^ (encodeVectors u).v0)) ≤ 3) :
    (decodeVectors c).v0 = u.v0 ∧
      (weight (equivBitVec.symm (c.v1 ^^^ (encodeVectors u).v1)) ≤ 3 →
        (decodeVectors c).v1 = u.v1) := by
  have g0 : nearestMessage extGolayEncode c.v0 = u.v0 := by
    have := nearestMessage_encode_xor extGolayEncode_xor (t := 3)
      (fun _ h => (by decide : 2 * 3 + 1 ≤ 8).trans (eight_le_weight_extGolayEncode h)) u.v0 h0
    rwa [encodeVectors, BitVec.xor_comm c.v0, ← BitVec.xor_assoc, BitVec.xor_self,
      BitVec.zero_xor] at this
  refine ⟨g0, fun h => ?_⟩
  have := nearestMessage_encode_xor golayEncode_xor (t := 3)
    (fun _ => seven_le_weight_golayEncode) u.v1 h
  rw [encodeVectors, xor_xor_xor_cancel_left] at this
  simpa only [decodeVectors, g0] using this

/-- The order of the 72 bits in the channel, Annex H. The pair `(j, n)` is bit `n` of the vector
`c j`. The symbol `s` has the places `2 * s` (bit 1) and `2 * s + 1` (bit 0). -/
def channelOrder : List (ℕ × ℕ) :=
  [(0, 23), (0, 5), (1, 10), (2, 3), (0, 22), (0, 4), (1, 9), (2, 2), (0, 21), (0, 3), (1, 8),
    (2, 1), (0, 20), (0, 2), (1, 7), (2, 0), (0, 19), (0, 1), (1, 6), (3, 13), (0, 18), (0, 0),
    (1, 5), (3, 12), (0, 17), (1, 22), (1, 4), (3, 11), (0, 16), (1, 21), (1, 3), (3, 10),
    (0, 15), (1, 20), (1, 2), (3, 9), (0, 14), (1, 19), (1, 1), (3, 8), (0, 13), (1, 18), (1, 0),
    (3, 7), (0, 12), (1, 17), (2, 10), (3, 6), (0, 11), (1, 16), (2, 9), (3, 5), (0, 10), (1, 15),
    (2, 8), (3, 4), (0, 9), (1, 14), (2, 7), (3, 3), (0, 8), (1, 13), (2, 6), (3, 2), (0, 7),
    (1, 12), (2, 5), (3, 1), (0, 6), (1, 11), (2, 4), (3, 0)]

/-- In two consecutive symbols, each protected vector has at most two bits. In three, the vector 0
has at most four and the vector 1 at most three. -/
private theorem card_window_le {k : ℕ} (hk : k = 2 ∨ k = 3) (s : ℕ) :
    (Finset.univ.filter fun i : Fin 24 => s ≤ channelOrder.idxOf (0, i.val) / 2 ∧
      channelOrder.idxOf (0, i.val) / 2 < s + k).card ≤ 2 * k - 2 ∧
    (Finset.univ.filter fun i : Fin 23 => s ≤ channelOrder.idxOf (1, i.val) / 2 ∧
      channelOrder.idxOf (1, i.val) / 2 < s + k).card ≤ k := by
  rcases lt_or_ge s 36 with hs | hs
  · rcases hk with rfl | rfl <;> revert s <;> decide +kernel
  · have h0 : ∀ i : Fin 24, channelOrder.idxOf (0, i.val) / 2 < 36 := by decide +kernel
    have h1 : ∀ i : Fin 23, channelOrder.idxOf (1, i.val) / 2 < 36 := by decide +kernel
    constructor
    · rw [Finset.filter_false_of_mem fun i _ => by have := h0 i; omega]
      exact Nat.zero_le _
    · rw [Finset.filter_false_of_mem fun i _ => by have := h1 i; omega]
      exact Nat.zero_le _

/-- The bit `(j, n)` of the vectors is bit `n` of the vector `j`, for `j` up to 3. For a larger `j`
it is that of the vector 3. -/
def FrameVectors.bit {a b : ℕ} (c : FrameVectors a b) (p : ℕ × ℕ) : Bool :=
  match p.1 with
  | 0 => c.v0.getLsbD p.2
  | 1 => c.v1.getLsbD p.2
  | 2 => c.v2.getLsbD p.2
  | _ => c.v3.getLsbD p.2

/-- The 72 bits of the vectors in the order of the channel. -/
def interleave (c : FrameVectors 24 23) : List Bool := channelOrder.map c.bit

/-- The vectors from the received bits. A missing bit is read as zero. -/
def deinterleave (r : List Bool) : FrameVectors 24 23 where
  v0 := readVector channelOrder r 0 24
  v1 := readVector channelOrder r 1 23
  v2 := readVector channelOrder r 2 11
  v3 := readVector channelOrder r 3 14

/-- The vectors come back from the channel. -/
theorem deinterleave_interleave (c : FrameVectors 24 23) : deinterleave (interleave c) = c := by
  ext1
  · exact readVector_map _ (by decide +kernel) fun _ _ => rfl
  · exact readVector_map _ (by decide +kernel) fun _ _ => rfl
  · exact readVector_map _ (by decide +kernel) fun _ _ => rfl
  · exact readVector_map _ (by decide +kernel) fun _ _ => rfl

/-- If all the wrong bits among the 72 places of the received frame are in `k` consecutive symbols,
from the symbol `s`, where `k` is 2 or 3, then `c 0` has at most `2 * k - 2` errors and `c 1` at
most `k`. -/
theorem weight_xor_le_of_burst {k : ℕ} (hk : k = 2 ∨ k = 3) (u : FrameVectors 12 12) (r : List Bool)
    (s : ℕ) (hr : ∀ p < 72, r.getD p false ≠ (interleave (encodeVectors u)).getD p false →
      s ≤ p / 2 ∧ p / 2 < s + k) :
    weight (equivBitVec.symm ((deinterleave r).v0 ^^^ (encodeVectors u).v0)) ≤ 2 * k - 2 ∧
      weight (equivBitVec.symm ((deinterleave r).v1 ^^^ (encodeVectors u).v1)) ≤ k := by
  have hl : channelOrder.length = 72 := by decide +kernel
  have key {j n : ℕ} (hm : ∀ i < n, (j, i) ∈ channelOrder) :=
    weight_readVector_xor_le (fun p => s ≤ p / 2 ∧ p / 2 < s + k) hm (hl ▸ hr)
  have hd := deinterleave_interleave (encodeVectors u)
  have h0 := key (j := 0) (n := 24) (by decide +kernel) |>.trans (card_window_le hk s).1
  have h1 := key (j := 1) (n := 23) (by decide +kernel) |>.trans (card_window_le hk s).2
  rw [show readVector channelOrder (interleave (encodeVectors u)) 0 24 = _ from
    congrArg FrameVectors.v0 hd] at h0
  rw [show readVector channelOrder (interleave (encodeVectors u)) 1 23 = _ from
    congrArg FrameVectors.v1 hd] at h1
  exact ⟨h0, h1⟩

/-- **The decoder corrects a burst of two symbols.** If all the wrong bits among the 72 places of
the received frame are in two consecutive symbols, from the symbol `s`, the decoder finds the
vectors `u 0` and `u 1`. The other vectors have no protection. The received list `r` can have any
length: a missing bit is read as zero, and it is wrong if the sent bit is one. -/
theorem decode_of_burst (u : FrameVectors 12 12) (r : List Bool) (s : ℕ)
    (hr : ∀ p < 72, r.getD p false ≠ (interleave (encodeVectors u)).getD p false →
      s ≤ p / 2 ∧ p / 2 < s + 2) :
    (decodeVectors (deinterleave r)).v0 = u.v0 ∧ (decodeVectors (deinterleave r)).v1 = u.v1 := by
  obtain ⟨h0, h1⟩ := weight_xor_le_of_burst (.inl rfl) u r s hr
  have := decodeVectors_of_weight_le (u := u) (c := deinterleave r) (h0.trans (by decide))
  exact ⟨this.1, this.2 (h1.trans (by decide))⟩

/-- The decoder counts up to four errors in the word `c 0` exactly. It corrects only three. -/
theorem nearestErrors_extGolayEncode (u : BitVec 12) {e : BitVec 24}
    (he : weight (equivBitVec.symm e) ≤ 4) :
    nearestErrors extGolayEncode (extGolayEncode u ^^^ e) = weight (equivBitVec.symm e) :=
  nearestErrors_encode_xor extGolayEncode_xor (fun _ => eight_le_weight_extGolayEncode) u he

/-- The bits 23, 22, 5 and 4 of `c 0` are wrong. The received word has the distance four from two
codewords, and the decoder takes the smaller message. -/
private theorem nearestMessage_burst_three :
    nearestMessage extGolayEncode (extGolayEncode 0xC02 ^^^ 0xC00030) ≠ 0xC02 := by
  intro h
  have he : weight (equivBitVec.symm (0xC00030 : BitVec 24)) = 4 := by decide +kernel
  have := nearestMessage_le extGolayEncode (extGolayEncode 0xC02 ^^^ 0xC00030) 0 (by
    rw [nearestErrors_extGolayEncode _ he.le, he]
    decide +kernel)
  rw [h] at this
  exact absurd this (by decide)

/-- **The decoder does not correct every burst of three symbols.** There are a frame and a received
list with wrong bits only in the symbols 0 to 2 for which the decoder finds a wrong vector `u 0`. -/
theorem exists_burst_three : ∃ (u : FrameVectors 12 12) (r : List Bool),
    (∀ p < 72, r.getD p false ≠ (interleave (encodeVectors u)).getD p false → p / 2 < 3) ∧
      (decodeVectors (deinterleave r)).v0 ≠ u.v0 := by
  let u : FrameVectors 12 12 := ⟨0xC02, 0, 0, 0⟩
  let c := encodeVectors u
  refine ⟨u, interleave { c with v0 := c.v0 ^^^ 0xC00030 }, by decide +kernel, ?_⟩
  rw [deinterleave_interleave]
  exact nearestMessage_burst_three

end Cslib.HalfRate
