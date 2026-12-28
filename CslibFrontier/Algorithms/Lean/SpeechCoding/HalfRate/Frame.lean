/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/
module
-- upstream: candidate

public import CslibFrontier.Algorithms.Lean.SpeechCoding.HalfRate.ErrorCorrection

import CslibFrontier.Foundations.Data.List.IdxOf

/-!
# The frames of the Project 25 half-rate vocoder

The encoder of the half-rate vocoder gives nine quantizer values `b 0, …, b 8` for a voice frame,
with 49 bits in all. It puts these bits in four vectors, the most important bits first, protects
the first two vectors with Golay codes and interleaves the 72 bits of the result.

This file connects the values to the transmitted bits. Without errors, the decoder finds each value
that fits in its number of bits.
If all the wrong bits are in two consecutive symbols, only the 25 bits without protection can be
wrong. The standard describes the decoder but does not state these results.

## Main definitions

* `Cslib.HalfRate.valueBits`: the number of bits of a value.
* `Cslib.HalfRate.bitOrder`: the order of the 49 bits.
* `Cslib.HalfRate.encodeFrame`, `Cslib.HalfRate.decodeFrame`: the encoder and the decoder.

## Main results

* `Cslib.HalfRate.perm_bitOrder`: the order has each bit of the values exactly once.
* `Cslib.HalfRate.decodeFrame_encodeFrame`: without errors, the decoder finds each value that fits
  in its number of bits.
* `Cslib.HalfRate.testBit_decodeFrame_of_burst`: after a burst of two symbols, the decoder finds
  each of the 24 protected bits.

## Implementation notes

The meaning of the values, the frames that are not voice frames, and the repetition of frames are
not included.

## References

* [TIA, *Project 25 Half-Rate Vocoder Annex*][TIA102BABA1], Section 5 (p. 13) and Section 5.1 (pp.
  14-15, Tables 5 to 8). -/

@[expose] public section

namespace Cslib.HalfRate

/-- The number of bits of the quantizer value `b i`. There are no bits for `i ≥ 9`. -/
def valueBits (i : ℕ) : ℕ := [7, 5, 5, 9, 7, 5, 4, 4, 3].getD i 0

/-- The bits of the values in the order of Section 5.1, Tables 5 to 8. The pair `(i, j)` is bit `j`
of `b i`. The list is the vectors `u 0, …, u 3` one after the other, each from its most significant
bit. The first 24 places are `u 0` and `u 1`. -/
def bitOrder : List (ℕ × ℕ) :=
  [(0, 6), (0, 5), (0, 4), (0, 3), (1, 4), (1, 3), (1, 2), (1, 1), (2, 4), (2, 3), (2, 2), (2, 1),
    (3, 8), (3, 7), (3, 6), (3, 5), (3, 4), (3, 3), (3, 2), (3, 1), (4, 6), (4, 5), (4, 4), (4, 3),
    (5, 4), (5, 3), (5, 2), (5, 1), (6, 3), (6, 2), (6, 1), (7, 3), (7, 2), (7, 1), (8, 2),
    (1, 0), (2, 0), (0, 2), (0, 1), (0, 0), (3, 0), (4, 2), (4, 1), (4, 0), (5, 0), (6, 0), (7, 0),
    (8, 1), (8, 0)]

/-- The order has each bit of the values exactly once. -/
theorem perm_bitOrder : bitOrder.Perm
    ((List.range 9).flatMap fun i => (List.range (valueBits i)).map (i, ·)) :=
  List.isPerm_iff.1 (by decide +kernel)

/-- The bits of the vectors `u 0, …, u 3`, one vector after the other, each from its most
significant bit. The pair `(j, n)` is bit `n` of the vector `j`. -/
def payloadOrder : List (ℕ × ℕ) :=
  [12, 12, 11, 14].zipIdx.flatMap fun p => (List.range p.1).reverse.map (p.2, ·)

/-- The vectors from the values, Section 5.1. -/
def pack (b : ℕ → ℕ) : FrameVectors 12 12 :=
  let r := packValues bitOrder b
  { v0 := readVector payloadOrder r 0 12
    v1 := readVector payloadOrder r 1 12
    v2 := readVector payloadOrder r 2 11
    v3 := readVector payloadOrder r 3 14 }

/-- The value `b i` from the vectors. -/
def unpack (u : FrameVectors 12 12) (i : ℕ) : ℕ :=
  unpackValue bitOrder (payloadOrder.map u.bit) i (valueBits i)

private theorem mem_bitOrder {i j : ℕ} (hj : j < valueBits i) : (i, j) ∈ bitOrder := by
  have hi : i < 9 := by
    by_contra h
    have h0 : valueBits i = 0 := by
      rw [valueBits, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simpa using h)]
      rfl
    omega
  exact perm_bitOrder.mem_iff.2 (by simp [hi, hj])

/-- The bits of the packed vectors are the bits of the values. -/
private theorem map_bit_pack (b : ℕ → ℕ) :
    payloadOrder.map (pack b).bit = packValues bitOrder b := by
  refine (List.map_congr_left fun p hp => ?_).trans
    (ForMathlib.List.map_getD_idxOf (l := payloadOrder) (by decide +kernel)
      (by simp only [packValues, List.length_map, payloadOrder]; decide +kernel) false)
  have h : ∀ p ∈ payloadOrder, p.1 = 0 ∧ p.2 < 12 ∨ p.1 = 1 ∧ p.2 < 12 ∨ p.1 = 2 ∧ p.2 < 11 ∨
      p.1 = 3 ∧ p.2 < 14 := by decide +kernel
  obtain ⟨j, n⟩ := p
  rcases h _ hp with ⟨rfl, hn⟩ | ⟨rfl, hn⟩ | ⟨rfl, hn⟩ | ⟨rfl, hn⟩ <;> exact getLsbD_readVector hn

/-- The decoder finds each value that fits in its number of bits. -/
private theorem unpack_pack {b : ℕ → ℕ} {i : ℕ} (hb : b i < 2 ^ valueBits i) :
    unpack (pack b) i = b i := by
  rw [unpack, map_bit_pack, unpackValue_packValues (fun _ => mem_bitOrder) hb]

/-- The encoder of a frame. -/
def encodeFrame (b : ℕ → ℕ) : List Bool := interleave (encodeVectors (pack b))

/-- The decoder of a received frame. -/
def decodeFrame (r : List Bool) : ℕ → ℕ := unpack (decodeVectors (deinterleave r))

/-- **Without errors, the decoder finds the values**, if they fit in their numbers of bits. -/
theorem decodeFrame_encodeFrame {b : ℕ → ℕ} {i : ℕ} (hb : b i < 2 ^ valueBits i) :
    decodeFrame (encodeFrame b) i = b i := by
  have h := decode_of_burst (pack b) (encodeFrame b) 0 fun _ _ h => absurd rfl h
  have e : decodeVectors (deinterleave (encodeFrame b)) = pack b := by
    refine FrameVectors.ext h.1 h.2 ?_ ?_ <;>
      simp only [encodeFrame, deinterleave_interleave, decodeVectors, encodeVectors]
  rw [decodeFrame, e, unpack_pack hb]

/-- **A burst of two symbols changes only bits without protection.** If all the wrong bits among the
72 places are in two consecutive symbols, from the symbol `s`, the decoder finds bit `j` of `b i` if
its place in the order of the 49 bits is before `u 2`, which starts at the place 24. The received
list `r` can have any length: a missing bit is read as zero. -/
theorem testBit_decodeFrame_of_burst {b : ℕ → ℕ} {r : List Bool} {s : ℕ}
    (hr : ∀ p < 72, r.getD p false ≠ (encodeFrame b).getD p false → s ≤ p / 2 ∧ p / 2 < s + 2)
    {i j : ℕ} (hp : bitOrder.idxOf (i, j) < 24) :
    (decodeFrame r i).testBit j = (b i).testBit j := by
  obtain ⟨h0, h1⟩ := decode_of_burst (pack b) r s hr
  have hm : (i, j) ∈ bitOrder := List.idxOf_lt_length_iff.1 (hp.trans (by decide))
  have hv : i < 9 ∧ j < valueBits i := by simpa using perm_bitOrder.mem_iff.1 hm
  have key (p : ℕ) (hp : p < 24) :
      (payloadOrder.map (decodeVectors (deinterleave r)).bit).getD p false =
        (payloadOrder.map (pack b).bit).getD p false := by
    have h : ∀ p < 24, ∃ h : p < payloadOrder.length, payloadOrder[p].1 = 0 ∨
        payloadOrder[p].1 = 1 := by decide +kernel
    obtain ⟨hl, h⟩ := h p hp
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD]
    rcases h with h | h <;> simp [hl, FrameVectors.bit, h, h0, h1]
  rw [decodeFrame, unpack, testBit_unpackValue hv.2, key _ hp, map_bit_pack]
  exact getD_packValues hm

end Cslib.HalfRate
