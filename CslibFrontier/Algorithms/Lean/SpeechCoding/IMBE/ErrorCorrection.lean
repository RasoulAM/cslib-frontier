/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/
module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.Code.BinaryCyclic
public import CslibFrontier.Foundations.Data.Code.XorLinearDecoding

import CslibFrontier.Foundations.Data.BitString.DoublyEven
import CslibFrontier.Foundations.Data.Code.BinaryBCH
import CslibFrontier.Foundations.Data.List.IdxOf

/-!
# The error correction of the IMBE vocoder

The Project 25 vocoder sends the 88 uncoded bits of a frame as 144 bits. The most important 48 bits
are in four words of a [23,12] Golay code, the next 33 bits in three words of a [15,11] Hamming
code, and the last 7 bits have no protection. A pseudo-random sequence, whose seed is the first
vector `u 0`, is added to the words, except the first and the last. The 144 bits are then
interleaved in 72 symbols of two bits.

This file defines the encoder and a decoder. It proves that the decoder corrects three errors in
each Golay word and one error in each Hamming word, if the first word has at most three errors. Two
bits of the same word are at least three symbols apart in the channel. The decoder thus corrects
every burst of errors within three consecutive symbols, except in the last 7 bits. The standard does
not state this result on bursts.

The module `CslibFrontier.Algorithms.Lean.SpeechCoding.IMBE.Frame` connects the vectors to the
values of a frame, and `CslibFrontier.Algorithms.Lean.SpeechCoding.IMBE.FrameRepeat` counts the
corrected errors and decides the repetition of frames. The encryption is not included.

## Main definitions

* `Cslib.IMBE.golayEncode`, `Cslib.IMBE.hammingEncode`: the encoders of the two codes.
* `Cslib.IMBE.modulation`: the vectors of the bit modulation.
* `Cslib.IMBE.encodeVectors`, `Cslib.IMBE.decodeVectors`: the encoder and the decoder of the
  vectors.
* `Cslib.IMBE.FrameVectors`: the eight vectors of a frame, with their lists of bits.
* `Cslib.IMBE.channelOrder`: the order of the bits in the channel.

## Main results

* `Cslib.IMBE.seven_le_weight_golayEncode`, `Cslib.IMBE.three_le_weight_hammingEncode`: the minimum
  distances of the two codes are at least 7 and 3.
* `Cslib.IMBE.decodeVectors_of_weight_le`: the errors that the decoder corrects in each word, if the
  first word has at most three errors.
* `Cslib.IMBE.three_le_symbol_dist`: two bits of the same word are at least three symbols apart.
* `Cslib.IMBE.decode_of_burst`: the decoder corrects a burst of three symbols, except in `u 7`.
* `Cslib.IMBE.decodeVectors_deinterleave_interleave`: without errors, the decoder finds all vectors.

## References

* [TIA, *Project 25 Vocoder Description*, ANSI/TIA-102.BABA][TIA102BABA], the introduction of
  Section 7 (p. 37, the errors that the decoder must correct), Sections 7.3 to 7.5 (pp. 41-45) and
  Annex H (p. 94).
-/

@[expose] public section

namespace Cslib.IMBE

open BitString Code Code.XorLinear

/-! ### The two codes -/

/-- The encoder of the [23,12] Golay code, equation (81). The generator matrix `g_G` of the standard
is that of the systematic cyclic encoder with the generator polynomial
`x ^ 11 + x ^ 10 + x ^ 6 + x ^ 5 + x ^ 4 + x ^ 2 + 1`. -/
def golayEncode (u : BitVec 12) : BitVec 23 :=
  BinaryCyclic.encode (p := 0xC75) (by decide) u

/-- The rows of the matrix `g_G`, from the most significant bit of the message. -/
private example : (List.range 12).map (fun i => golayEncode (1#12 <<< (11 - i))) = [
    0b10000000000011000111010, 0b01000000000001100011101, 0b00100000000011110110100,
    0b00010000000001111011010, 0b00001000000000111101101, 0b00000100000011011001100,
    0b00000010000001101100110, 0b00000001000000110110011, 0b00000000100011011100011,
    0b00000000010010101001011, 0b00000000001010010011111, 0b00000000000110001110101] := by
  decide +kernel

/-- The Golay encoder is linear. -/
theorem golayEncode_xor (a b : BitVec 12) :
    golayEncode (a ^^^ b) = golayEncode a ^^^ golayEncode b :=
  BinaryCyclic.encode_xor _ a b

/-- The minimum distance of the Golay code is at least 7. The proof uses the BCH bound 5, and that
the weights with a parity bit are multiples of 4. -/
theorem seven_le_weight_golayEncode {u : BitVec 12} (hu : u ≠ 0) :
    7 ≤ weight (equivBitVec.symm (golayEncode u)) := by
  have h5 : 4 * 1 < weight (equivBitVec.symm (golayEncode u)) :=
    BinaryCyclic.bch_bound_of_coset_cover (k := 12) (p := 0xC75) (q := 0xC75)
      (factors := [23]) (by decide)
      1 1 5 (by decide) (by decide +kernel) (by decide) (by decide +kernel)
      [1, 3] 3 (by decide +kernel) (by decide +kernel) hu
  have h4 : 4 ∣ weight (equivBitVec.symm (extendParity (golayEncode u))) :=
    four_dvd_weight_of_xor (fun u => extendParity (golayEncode u))
      (fun a b => by simp only [golayEncode_xor, extendParity_xor])
      (by decide +kernel) (by decide +kernel) u
  exact le_weight_of_le_weight_extendParity _ (le_weight_extendParity_of_four_dvd _ h5 h4)

/-- The four check bits of the [15,11] Hamming code: the sum of the rows of the right part of the
generator matrix `g_H`. -/
def hammingCheck (u : BitVec 11) : BitVec 4 :=
  let row (b : Bool) (v : BitVec 4) := bif b then v else 0
  row u[10] 0b1111 ^^^ row u[9] 0b1110 ^^^ row u[8] 0b1101 ^^^ row u[7] 0b1100 ^^^
    row u[6] 0b1011 ^^^ row u[5] 0b1010 ^^^ row u[4] 0b1001 ^^^ row u[3] 0b0111 ^^^
    row u[2] 0b0110 ^^^ row u[1] 0b0101 ^^^ row u[0] 0b0011

/-- The encoder of the [15,11] Hamming code, equation (82): the message, then the check bits. -/
def hammingEncode (u : BitVec 11) : BitVec 15 := u ++ hammingCheck u

/-- The minimum distance of the Hamming code is at least 3. -/
theorem three_le_weight_hammingEncode {u : BitVec 11} (hu : u ≠ 0) :
    3 ≤ weight (equivBitVec.symm (hammingEncode u)) := by
  rw [← toNat_cpop_eq_weight]
  have h : ∀ a : BitVec 5, ∀ b : BitVec 6, (a ++ b : BitVec 11) ≠ 0 →
      3 ≤ (hammingEncode (a ++ b)).cpop.toNat := by decide +kernel
  have e : u.extractLsb' 6 5 ++ u.extractLsb' 0 6 = u := BitVec.extractLsb'_append_extractLsb'
  exact e ▸ h _ _ (e.symm ▸ hu)

/-- The Hamming encoder is linear. -/
theorem hammingEncode_xor (a b : BitVec 11) :
    hammingEncode (a ^^^ b) = hammingEncode a ^^^ hammingEncode b := by
  have row (x y : Bool) (v : BitVec 4) :
      (bif x ^^ y then v else 0) = (bif x then v else 0) ^^^ (bif y then v else 0) := by
    cases x <;> cases y <;> simp
  have h : hammingCheck (a ^^^ b) = hammingCheck a ^^^ hammingCheck b := by
    simp only [hammingCheck, BitVec.getElem_xor, row]
    ac_rfl
  rw [hammingEncode, h]
  exact BitVec.xor_append.symm

/-! ### Interleaving -/

/-- The order of the 144 bits in the channel, Annex H. The pair `(j, n)` is bit `n` of the
modulated code vector `c j`. The symbol `s` has the places `2 * s` (bit 1) and `2 * s + 1`
(bit 0). -/
def channelOrder : List (ℕ × ℕ) :=
  [(0, 22), (1, 21), (2, 20), (3, 19), (4, 10), (5, 1), (1, 20), (0, 21), (3, 18), (2, 19),
    (5, 0), (4, 9), (0, 20), (1, 19), (2, 18), (3, 17), (4, 8), (6, 14), (1, 18), (0, 19),
    (3, 16), (2, 17), (6, 13), (4, 7), (0, 18), (1, 17), (2, 16), (3, 15), (4, 6), (6, 12),
    (1, 16), (0, 17), (3, 14), (2, 15), (6, 11), (4, 5), (0, 16), (1, 15), (2, 14), (3, 13),
    (4, 4), (6, 10), (1, 14), (0, 15), (3, 12), (2, 13), (6, 9), (4, 3), (0, 14), (1, 13),
    (2, 12), (3, 11), (4, 2), (6, 8), (1, 12), (0, 13), (3, 10), (2, 11), (6, 7), (4, 1),
    (0, 12), (1, 11), (2, 10), (3, 9), (4, 0), (6, 6), (1, 10), (0, 11), (3, 8), (2, 9), (6, 5),
    (5, 14), (0, 10), (1, 9), (2, 8), (3, 7), (5, 13), (6, 4), (1, 8), (0, 9), (3, 6), (2, 7),
    (6, 3), (5, 12), (0, 8), (1, 7), (2, 6), (3, 5), (5, 11), (6, 2), (1, 6), (0, 7), (3, 4),
    (2, 5), (6, 1), (5, 10), (0, 6), (1, 5), (2, 4), (3, 3), (5, 9), (6, 0), (1, 4), (0, 5),
    (3, 2), (2, 3), (7, 6), (5, 8), (0, 4), (1, 3), (2, 2), (3, 1), (5, 7), (7, 5), (1, 2),
    (0, 3), (3, 0), (2, 1), (7, 4), (5, 6), (0, 2), (1, 1), (2, 0), (4, 14), (5, 5), (7, 3),
    (1, 0), (0, 1), (4, 13), (3, 22), (7, 2), (5, 4), (0, 0), (2, 22), (3, 21), (4, 12), (5, 3),
    (7, 1), (2, 21), (1, 22), (4, 11), (3, 20), (7, 0), (5, 2)]

/-- A frame has 144 bits. -/
theorem length_channelOrder : channelOrder.length = 144 := by decide +kernel

/-- Two different bits `n` and `m` of the same vector are at least three symbols apart, as
Section 7.5 says. -/
theorem three_le_symbol_dist {j n m : ℕ} (hn : (j, n) ∈ channelOrder)
    (hm : (j, m) ∈ channelOrder) (hne : n ≠ m) :
    channelOrder.idxOf (j, n) / 2 + 3 ≤ channelOrder.idxOf (j, m) / 2 ∨
      channelOrder.idxOf (j, m) / 2 + 3 ≤ channelOrder.idxOf (j, n) / 2 := by
  have : ∀ p ∈ channelOrder, ∀ q ∈ channelOrder, p.1 = q.1 → p.2 ≠ q.2 →
      channelOrder.idxOf p / 2 + 3 ≤ channelOrder.idxOf q / 2 ∨
        channelOrder.idxOf q / 2 + 3 ≤ channelOrder.idxOf p / 2 := by decide +kernel
  exact this _ hn _ hm rfl hne

/-! ### The vectors of a frame and the bit modulation -/

/-- The eight vectors of a frame: four of `g` bits, three of `h` bits and one of 7 bits. -/
@[ext] structure FrameVectors (g h : ℕ) where
  /-- The vectors 0 to 3, which the Golay code protects. -/
  golay : Fin 4 → BitVec g
  /-- The vectors 4 to 6, which the Hamming code protects. -/
  hamming : Fin 3 → BitVec h
  /-- The vector 7, which has no protection. -/
  rest : BitVec 7

/-- The vectors `u 0, …, u 7` of the 88 uncoded bits of a frame. -/
abbrev Payload := FrameVectors 12 11

/-- Eight vectors with the lengths of the modulated code vectors `c 0, …, c 7`: 144 bits. -/
abbrev CodeVectors := FrameVectors 23 15

/-- The pseudo-random sequence of the bit modulation, equations (84) and (85): a linear
congruential generator. Its seed is `u 0`. -/
def modulationSeq (u₀ : BitVec 12) : ℕ → ℕ
  | 0 => 16 * u₀.toNat
  | n + 1 => (173 * modulationSeq u₀ n + 13849) % 65536

/-- The modulation vectors, equations (86) to (93). The first element of a vector is its most
significant bit. The vectors `m 0` and `m 7` are zero. -/
def modulation (u₀ : BitVec 12) : CodeVectors where
  golay j := if j = 0 then 0 else
    equivBitVec fun n : Fin 23 => decide (32768 ≤ modulationSeq u₀ (23 * j - n))
  hamming j := equivBitVec fun n : Fin 15 => decide (32768 ≤ modulationSeq u₀ (84 + 15 * j - n))
  rest := 0

/-- The modulation vectors for one seed. Their bits come from the terms 1 to 114 of the sequence. -/
private example : (modulation 0xABC).golay 1 = 0x1A6361 ∧ (modulation 0xABC).golay 2 = 0x2058FC ∧
    (modulation 0xABC).golay 3 = 0x10F8EA ∧ (modulation 0xABC).hamming 0 = 0x14CE ∧
    (modulation 0xABC).hamming 1 = 0x6BCC ∧ (modulation 0xABC).hamming 2 = 0x6E9D := by
  decide +kernel

/-- The encoder of the modulated code vectors, equations (81) to (83) and (94). -/
def encodeVectors (u : Payload) : CodeVectors where
  golay j := golayEncode (u.golay j) ^^^ (modulation (u.golay 0)).golay j
  hamming j := hammingEncode (u.hamming j) ^^^ (modulation (u.golay 0)).hamming j
  rest := u.rest

/-- The decoder of the modulated code vectors, Section 7.4. It decodes `c 0` first, which is not
modulated, and finds the modulation of the other vectors from the result. The decoder of each code
is a search for the nearest codeword; the standard does not fix a method. -/
def decodeVectors (c : CodeVectors) : Payload :=
  let u₀ := nearestMessage golayEncode (c.golay 0)
  { golay := fun j => nearestMessage golayEncode (c.golay j ^^^ (modulation u₀).golay j)
    hamming := fun j => nearestMessage hammingEncode (c.hamming j ^^^ (modulation u₀).hamming j)
    rest := c.rest }

/-- If `c 0` has at most three errors, the decoder finds each `u j` whose vector `c j` has at most
three errors in the Golay code, or at most one in the Hamming code. -/
theorem decodeVectors_of_weight_le {u : Payload} {c : CodeVectors}
    (h0 : weight (equivBitVec.symm (c.golay 0 ^^^ (encodeVectors u).golay 0)) ≤ 3) :
    (∀ j, weight (equivBitVec.symm (c.golay j ^^^ (encodeVectors u).golay j)) ≤ 3 →
      (decodeVectors c).golay j = u.golay j) ∧
    ∀ j, weight (equivBitVec.symm (c.hamming j ^^^ (encodeVectors u).hamming j)) ≤ 1 →
      (decodeVectors c).hamming j = u.hamming j := by
  have g (j) (h : weight (equivBitVec.symm (c.golay j ^^^ (encodeVectors u).golay j)) ≤ 3) :
      nearestMessage golayEncode (c.golay j ^^^ (modulation (u.golay 0)).golay j) = u.golay j := by
    have := nearestMessage_encode_xor golayEncode_xor (t := 3)
      (fun _ => seven_le_weight_golayEncode) (u.golay j) h
    rwa [encodeVectors, xor_xor_xor_cancel_left] at this
  have g0 : nearestMessage golayEncode (c.golay 0) = u.golay 0 := by
    simpa [modulation] using g 0 h0
  refine ⟨fun j h => ?_, fun j h => ?_⟩
  · simpa only [decodeVectors, g0] using g j h
  · have := nearestMessage_encode_xor hammingEncode_xor (t := 1)
      (fun _ => three_le_weight_hammingEncode) (u.hamming j) h
    rw [encodeVectors, xor_xor_xor_cancel_left] at this
    simpa only [decodeVectors, g0] using this

/-! ### The bits in the channel -/

namespace FrameVectors

variable {g h : ℕ} {c d : FrameVectors g h} {l : List (ℕ × ℕ)} {r : List Bool} {j n : ℕ}

/-- Bit `n` of the vector `j`, for `j` up to 7. -/
def bit (c : FrameVectors g h) (j n : ℕ) : Bool :=
  if hj : j < 4 then (c.golay ⟨j, hj⟩).getLsbD n
  else if hj : j - 4 < 3 then (c.hamming ⟨j - 4, hj⟩).getLsbD n
  else c.rest.getLsbD n

/-- The bits of the eight vectors, one vector after the other, each from its most significant bit.
The pair `(j, n)` is bit `n` of the vector `j`. -/
def bitList (g h : ℕ) : List (ℕ × ℕ) :=
  (List.range 8).flatMap fun j =>
    (List.range (if j < 4 then g else if j < 7 then h else 7)).reverse.map (j, ·)

/-- The bits of the eight vectors. -/
theorem mem_bitList :
    (j, n) ∈ bitList g h ↔ j < 4 ∧ n < g ∨ 4 ≤ j ∧ j < 7 ∧ n < h ∨ j = 7 ∧ n < 7 := by
  simp only [bitList, List.mem_flatMap, List.mem_range, List.mem_map, List.mem_reverse,
    Prod.mk.injEq]
  constructor
  · rintro ⟨j, hj, n, hn, rfl, rfl⟩
    split_ifs at hn <;> omega
  · intro hm
    refine ⟨j, by omega, n, ?_, rfl, rfl⟩
    split_ifs <;> omega

/-- No bit occurs twice. -/
theorem nodup_bitList : (bitList g h).Nodup := by
  refine List.nodup_flatMap.2 ⟨fun j _ => ?_, List.nodup_range.imp fun {i j} hij => ?_⟩
  · exact (List.nodup_reverse.2 List.nodup_range).map fun a b hab => (Prod.mk.inj hab).2
  · simp only [Function.onFun, List.disjoint_left, List.mem_map]
    rintro _ ⟨x, _, rfl⟩ ⟨y, _, hy⟩
    exact hij (Prod.mk.inj hy).1.symm

/-- The bits of the vectors in the order `l`. -/
def toList (l : List (ℕ × ℕ)) (c : FrameVectors g h) : List Bool := l.map fun p => c.bit p.1 p.2

/-- The vectors from their bits in the order `l`. A missing bit is read as zero. -/
def ofList (l : List (ℕ × ℕ)) (r : List Bool) : FrameVectors g h where
  golay j := equivBitVec fun n => r.getD (l.idxOf (j.val, n.val)) false
  hamming j := equivBitVec fun n => r.getD (l.idxOf (j.val + 4, n.val)) false
  rest := equivBitVec fun n => r.getD (l.idxOf (7, n.val)) false

/-- The list has bit `n` of the vector `j` at the place of `(j, n)`. -/
theorem getD_toList (hm : (j, n) ∈ l) : (c.toList l).getD (l.idxOf (j, n)) false = c.bit j n :=
  ForMathlib.List.getD_map_idxOf _ hm _

/-- Bit `n` of the vector `j` is read at the first index of `(j, n)`. -/
theorem bit_ofList (hm : (j, n) ∈ bitList g h) :
    (ofList l r : FrameVectors g h).bit j n = r.getD (l.idxOf (j, n)) false := by
  rcases mem_bitList.1 hm with ⟨hj, hn⟩ | ⟨hj, hj', hn⟩ | ⟨rfl, hn⟩
  · simp [bit, ofList, hj, hn]
  · have h4 : ¬j < 4 := by omega
    have h3 : j - 4 < 3 := by omega
    simp [bit, ofList, h4, h3, hn, Nat.sub_add_cancel hj]
  · simp [bit, ofList, hn]

/-- Eight vectors are equal if they have the same bits. -/
private theorem ext_bit (hb : ∀ j n, (j, n) ∈ bitList g h → c.bit j n = d.bit j n) : c = d := by
  replace hb j n hm : c.bit j n = d.bit j n := hb j n (mem_bitList.2 hm)
  ext1
  · funext j
    ext n hn
    simpa [bit, hn] using hb j n (.inl ⟨j.isLt, hn⟩)
  · funext j
    ext n hn
    simpa [bit, hn] using hb (j + 4) n (.inr (.inl ⟨by omega, by omega, hn⟩))
  · ext n hn
    simpa [bit, hn] using hb 7 n (.inr (.inr ⟨rfl, hn⟩))

/-- The bits of the vectors 0 to 6 do not depend on the vector 7. -/
theorem bit_congr (hg : c.golay = d.golay) (hh : c.hamming = d.hamming) (hj : j < 7) :
    c.bit j n = d.bit j n := by
  have h3 : j - 4 < 3 := by omega
  simp [bit, hg, hh, h3]

/-- The vectors come back from the list of their bits. -/
theorem ofList_toList (hl : l.Perm (bitList g h)) (c : FrameVectors g h) :
    ofList l (c.toList l) = c :=
  ext_bit fun _ _ hm => (bit_ofList hm).trans (getD_toList (hl.mem_iff.2 hm))

/-- The list of bits comes back from the vectors. -/
theorem toList_ofList (hl : l.Perm (bitList g h)) (hr : r.length = l.length) :
    (ofList l r : FrameVectors g h).toList l = r :=
  (List.map_congr_left fun _ hp => bit_ofList (hl.mem_iff.1 hp)).trans
    (ForMathlib.List.map_getD_idxOf (hl.nodup_iff.2 nodup_bitList) hr _)

end FrameVectors

/-- The 144 bits of the vectors in the order of the channel. -/
def interleave (c : CodeVectors) : List Bool := c.toList channelOrder

/-- The vectors from the received bits. A missing bit is read as zero. -/
def deinterleave (r : List Bool) : CodeVectors := .ofList channelOrder r

/-- The channel has each bit of the eight vectors exactly once. -/
theorem perm_channelOrder : channelOrder.Perm (FrameVectors.bitList 23 15) :=
  List.isPerm_iff.1 (by decide +kernel)

/-- Each bit of the eight vectors is in the channel. -/
theorem mem_channelOrder {j n : ℕ} :
    (j, n) ∈ channelOrder ↔ j < 4 ∧ n < 23 ∨ 4 ≤ j ∧ j < 7 ∧ n < 15 ∨ j = 7 ∧ n < 7 :=
  perm_channelOrder.mem_iff.trans FrameVectors.mem_bitList

/-- The vectors come back from the channel. -/
theorem deinterleave_interleave (c : CodeVectors) : deinterleave (interleave c) = c :=
  FrameVectors.ofList_toList perm_channelOrder c

/-- Without errors, the decoder finds all the vectors, also `u 7`. -/
theorem decodeVectors_deinterleave_interleave (u : Payload) :
    decodeVectors (deinterleave (interleave (encodeVectors u))) = u := by
  rw [deinterleave_interleave]
  have w {n t : ℕ} (v : BitVec n) : weight (equivBitVec.symm (v ^^^ v)) ≤ t := by
    rw [← toNat_cpop_eq_weight]
    simp
  have h := decodeVectors_of_weight_le (u := u) (c := encodeVectors u) (w _)
  ext1
  · exact funext fun j => h.1 j (w _)
  · exact funext fun j => h.2 j (w _)
  · simp only [decodeVectors, encodeVectors]

/-- If all the wrong bits of the received frame are in three consecutive symbols, each vector has at
most one error. The words `v` and `w` are the vector `j`, received and sent. -/
private theorem weight_le_one_of_burst {r : List Bool} {c : CodeVectors} {s j n : ℕ}
    (hr : ∀ p < 144, r.getD p false ≠ (interleave c).getD p false → s ≤ p / 2 ∧ p / 2 < s + 3)
    (hj : ∀ i < n, (j, i) ∈ channelOrder) {v w : BitVec n}
    (hv : ∀ i, v.getLsbD i = (deinterleave r).bit j i) (hw : ∀ i, w.getLsbD i = c.bit j i) :
    weight (equivBitVec.symm (v ^^^ w)) ≤ 1 := by
  rw [weight_eq_hammingNorm, hammingNorm, Finset.card_le_one]
  have hb (i : Fin n) (h : equivBitVec.symm (v ^^^ w) i ≠ 0) :=
    hr (channelOrder.idxOf (j, i.val))
      (length_channelOrder ▸ List.idxOf_lt_length_of_mem (hj i i.isLt)) (by
        rw [interleave, FrameVectors.getD_toList (hj i i.isLt),
          ← FrameVectors.bit_ofList (perm_channelOrder.mem_iff.1 (hj i i.isLt)), ← deinterleave,
          ← hv, ← hw]
        intro he
        have he : v[i.val] = w[i.val] := by simpa using he
        exact h (.trans (b := v[i.val] ^^ w[i.val]) (by simp) (by rw [he, Bool.xor_self]; rfl)))
  intro a ha b hb'
  by_contra hne
  have h₁ := hb a (Finset.mem_filter.1 ha).2
  have h₂ := hb b (Finset.mem_filter.1 hb').2
  have := three_le_symbol_dist (hj a a.isLt) (hj b b.isLt) (Fin.val_ne_of_ne hne)
  omega

/-- **A burst of three symbols changes at most one bit of each protected vector.** If all the wrong
bits among the 144 places of the received frame are in three consecutive symbols, from the symbol
`s`, each of the vectors `c 0` to `c 6` differs from the sent one in at most one bit. -/
theorem weight_xor_le_one_of_burst (c : CodeVectors) (r : List Bool) (s : ℕ)
    (hr : ∀ p < 144, r.getD p false ≠ (interleave c).getD p false → s ≤ p / 2 ∧ p / 2 < s + 3) :
    (∀ j, weight (equivBitVec.symm ((deinterleave r).golay j ^^^ c.golay j)) ≤ 1) ∧
      ∀ j, weight (equivBitVec.symm ((deinterleave r).hamming j ^^^ c.hamming j)) ≤ 1 :=
  ⟨fun j => weight_le_one_of_burst hr (fun i hi => mem_channelOrder.2 (.inl ⟨j.isLt, hi⟩))
      (fun i => by simp [FrameVectors.bit]) (fun i => by simp [FrameVectors.bit]),
    fun j => weight_le_one_of_burst (j := j + 4) hr
      (fun i hi => mem_channelOrder.2 (.inr (.inl ⟨by omega, by omega, hi⟩)))
      (fun i => by simp [FrameVectors.bit]) (fun i => by simp [FrameVectors.bit])⟩

/-- **The decoder corrects a burst of three symbols.** If all the wrong bits among the 144 places of
the received frame are in three consecutive symbols, from the symbol `s`, the decoder finds the
vectors `u 0` to `u 6`. The vector `u 7` has no protection. The received list `r` can have any
length: a missing bit is read as zero, and it is wrong if the sent bit is one. -/
theorem decode_of_burst (u : Payload) (r : List Bool) (s : ℕ)
    (hr : ∀ p < 144, r.getD p false ≠ (interleave (encodeVectors u)).getD p false →
      s ≤ p / 2 ∧ p / 2 < s + 3) :
    (decodeVectors (deinterleave r)).golay = u.golay ∧
      (decodeVectors (deinterleave r)).hamming = u.hamming := by
  obtain ⟨hg, hh⟩ := weight_xor_le_one_of_burst _ r s hr
  have := decodeVectors_of_weight_le (u := u) (c := deinterleave r) ((hg 0).trans (by decide))
  exact ⟨funext fun j => this.1 j ((hg j).trans (by decide)), funext fun j => this.2 j (hh j)⟩

end Cslib.IMBE
