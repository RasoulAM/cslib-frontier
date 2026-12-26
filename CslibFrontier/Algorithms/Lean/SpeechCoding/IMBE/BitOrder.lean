/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/
module
-- upstream: candidate

public import CslibFrontier.Algorithms.Lean.SpeechCoding.IMBE.Tables

import Batteries.Data.Nat.Lemmas

/-!
# The order of the uncoded bits in a frame of the IMBE vocoder

The encoder of the Project 25 vocoder has `L + 3` quantizer values for a frame with `L` amplitudes.
They have 88 bits, the uncoded payload of the frame. The error correction adds 56 bits later, so
that the transmitted frame has 144 bits. The encoder puts the 88 bits in the order of their
importance, so that the error correction protects the first bits best. This order depends on `L`,
by the bit allocation. This file defines the order and proves that it contains each bit of the
values exactly once, for the frames of the standard, `9 ≤ L ≤ 56`. The decoder then finds the
values. The standard says without a proof that the values have 88 bits and that the decoder
rearranges them into the values.

The decoder must know `L`. It finds this number from the first six bits of the payload, which are
the most significant bits of the pitch code. That result is not in this file. The encryption, the
error correction, the bit modulation and the interleaving are not included.

## Main definitions

* `Cslib.IMBE.valueBits`: the number of bits of a value.
* `Cslib.IMBE.bitOrder`: the order of the uncoded bits.
* `Cslib.IMBE.packBits`, `Cslib.IMBE.unpackBits`: the encoder and the decoder.

## Main results

For a fixed `L` with `9 ≤ L ≤ 56`:

* `Cslib.IMBE.perm_bitOrder`: the order contains each bit of the values exactly once.
* `Cslib.IMBE.length_bitOrder`: the uncoded payload has 88 bits.
* `Cslib.IMBE.unpackBits_packBits`: the decoder finds each value that fits in its number of bits.
* `Cslib.IMBE.packBits_unpackBits`: the encoder gives any payload of 88 bits back from the
  decoded values.

## References

* [TIA, *Project 25 Vocoder Description*, ANSI/TIA-102.BABA][TIA102BABA], Section 6 (p. 23, the 88
  bits), Section 7 (p. 38, the decoder) and Section 7.1 (pp. 38-40, the order).
-/

@[expose] public section

namespace Cslib.IMBE

/-! ### The order of the bits -/

/-- The number of bits of the quantizer value `b i` of a frame with `L` amplitudes. In order, the
values are the pitch, the voicing decisions, the first gain, the other gains, the higher order
coefficients and, for `i = L + 2`, the synchronization bit. There are no bits for larger `i`. This
is meant for the frames of the standard, `9 ≤ L ≤ 56`. -/
def valueBits (L i : ℕ) : ℕ :=
  (8 :: bandCount L :: 6 :: (gainBits L ++ higherBits L ++ [1])).getD i 0

/-- The uncoded bits of a frame in the order of Section 7.1. The pair `(i, j)` is bit `j` of `b i`.
The list is the vectors `u 0, …, u 7` one after the other, each from its most significant bit. The
first 48 places are `u 0` to `u 3`.

The scan is that of Figure 22: the bits of `b 3, …, b (L + 1)`, row by row from bit 10 down to
bit 0, and from left to right in a row. -/
def bitOrder (L : ℕ) : List (ℕ × ℕ) :=
  let scan := (List.range 11).reverse.flatMap fun j =>
    ((List.range' 3 (L - 1)).filter fun i => j < valueBits L i).map (·, j)
  [(0, 7), (0, 6), (0, 5), (0, 4), (0, 3), (0, 2), (2, 5), (2, 4), (2, 3)] ++
    scan.take 39 ++ (List.range (bandCount L)).reverse.map (1, ·) ++
    [(2, 2), (2, 1)] ++ scan.drop 39 ++ [(2, 0), (0, 1), (0, 0), (L + 2, 0)]

/-- The heights of the columns of Figure 22, `L = 16`, are the values at 3 to 17. -/
private example : (List.range 19).map (valueBits 16) =
    [8, 6, 6, 6, 6, 6, 5, 5, 6, 6, 5, 4, 4, 3, 3, 3, 3, 2, 1] := by decide +kernel

/-- Labels of Figure 22: the first and last bits of `u 1` to `u 3`, bit 2 of `u 4`, bit 1 of `u 5`
and bit 4 of `u 7`. The vectors start at the places 0, 12, 24, 36, 48, 59, 70 and 81. -/
private example : [12, 23, 24, 35, 36, 47, 56, 68, 83].map (fun n => (bitOrder 16)[n]?) =
    [(8, 5), (4, 3), (5, 3), (6, 2), (7, 2), (4, 1), (5, 1), (17, 1), (17, 0)].map some := by
  decide +kernel

/-- For the frames of the standard, `9 ≤ L ≤ 56`, the order contains exactly the bits of the values,
each of them once. -/
theorem perm_bitOrder {L : ℕ} (h9 : 9 ≤ L) (h56 : L ≤ 56) :
    (bitOrder L).Perm ((List.range (L + 3)).flatMap fun i =>
      (List.range (valueBits L i)).map (i, ·)) := by
  have : ∀ L ∈ List.range' 9 48, (bitOrder L).isPerm ((List.range (L + 3)).flatMap fun i =>
      (List.range (valueBits L i)).map (i, ·)) = true := by decide +kernel
  exact List.isPerm_iff.1 (this L (by simp; omega))

/-- The uncoded payload of a frame of the standard, `9 ≤ L ≤ 56`, has 88 bits. -/
theorem length_bitOrder {L : ℕ} (h9 : 9 ≤ L) (h56 : L ≤ 56) : (bitOrder L).length = 88 := by
  have : ∀ L ∈ List.range' 9 48, (bitOrder L).length = 88 := by decide +kernel
  exact this L (by simp; omega)

private theorem valueBits_eq_zero {L i : ℕ} (h9 : 9 ≤ L) (h56 : L ≤ 56) (hi : L + 3 ≤ i) :
    valueBits L i = 0 := by
  have : ∀ L ∈ List.range' 9 48, (gainBits L).length + (higherBits L).length + 1 = L := by
    decide +kernel
  have := this L (by simp; omega)
  rw [valueBits, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega),
    Option.getD_none]

/-- The pairs in the order are the bits of the values, for `9 ≤ L ≤ 56`. -/
theorem mem_bitOrder {L : ℕ} (h9 : 9 ≤ L) (h56 : L ≤ 56) {i j : ℕ} :
    (i, j) ∈ bitOrder L ↔ j < valueBits L i := by
  have h : j < valueBits L i → i < L + 3 := fun hj => by
    by_contra hi
    simp [valueBits_eq_zero h9 h56 (not_lt.1 hi)] at hj
  simpa [(perm_bitOrder h9 h56).mem_iff] using h

/-- No bit occurs twice in the order, for `9 ≤ L ≤ 56`. -/
theorem nodup_bitOrder {L : ℕ} (h9 : 9 ≤ L) (h56 : L ≤ 56) : (bitOrder L).Nodup := by
  rw [(perm_bitOrder h9 h56).nodup_iff, List.nodup_flatMap]
  refine ⟨fun i _ => List.nodup_range.map fun a b h => by simpa using h, ?_⟩
  refine List.nodup_range.imp fun {a b} hab => ?_
  simp only [Function.onFun, List.disjoint_left, List.mem_map]
  rintro _ ⟨x, _, rfl⟩ ⟨y, _, h⟩
  exact hab (Prod.ext_iff.1 h).1.symm

/-! ### The encoder and the decoder -/

/-- The encoder of the uncoded payload: the bits of the values `b 0, …, b (L + 2)` in the order of
Section 7.1. -/
def packBits (L : ℕ) (b : ℕ → ℕ) : List Bool := (bitOrder L).map fun p => (b p.1).testBit p.2

/-- The decoder of the uncoded payload: bit `j` of `b i` is read at its place in the order. A
missing bit is read as zero. -/
def unpackBits (L : ℕ) (u : List Bool) (i : ℕ) : ℕ :=
  Nat.ofBits fun j : Fin (valueBits L i) => u.getD ((bitOrder L).idxOf (i, j.val)) false

/-- The decoder reads a value that fits in its number of bits. -/
theorem unpackBits_lt (L : ℕ) (u : List Bool) (i : ℕ) : unpackBits L u i < 2 ^ valueBits L i :=
  Nat.ofBits_lt_two_pow _

/-- **The decoder finds the values.** For `9 ≤ L ≤ 56`, if a value fits in its number of bits, the
decoder reads it from the uncoded payload. -/
theorem unpackBits_packBits {L : ℕ} (h9 : 9 ≤ L) (h56 : L ≤ 56) {b : ℕ → ℕ} {i : ℕ}
    (hb : b i < 2 ^ valueBits L i) :
    unpackBits L (packBits L b) i = b i := by
  refine Nat.eq_of_testBit_eq fun j => ?_
  rcases lt_or_ge j (valueBits L i) with hj | hj
  · have hm := List.idxOf_lt_length_of_mem ((mem_bitOrder h9 h56).2 hj)
    rw [unpackBits, Nat.testBit_ofBits_lt _ _ hj]
    simp [packBits, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hm]
  · rw [unpackBits, Nat.testBit_ofBits_ge _ _ hj,
      Nat.testBit_lt_two_pow (hb.trans_le (Nat.pow_le_pow_right Nat.two_pos hj))]

/-- **Every payload is a payload of values.** For a fixed `L` with `9 ≤ L ≤ 56`, the encoder gives
any uncoded payload of 88 bits back from the values that the decoder reads for this `L`. With
`unpackBits_packBits` and `unpackBits_lt`, these payloads are in bijection with the values that fit.
The pitch value of such a payload need not agree with `L`. -/
theorem packBits_unpackBits {L : ℕ} (h9 : 9 ≤ L) (h56 : L ≤ 56) {u : List Bool}
    (hu : u.length = 88) : packBits L (unpackBits L u) = u := by
  have hl := length_bitOrder h9 h56
  refine List.ext_getElem (by simp [packBits, hl, hu]) fun n h₁ h₂ => ?_
  have hn : n < (bitOrder L).length := by omega
  have hm : (bitOrder L)[n].2 < valueBits L (bitOrder L)[n].1 :=
    (mem_bitOrder h9 h56).1 (List.getElem_mem hn)
  have h : (packBits L (unpackBits L u))[n] =
      (unpackBits L u (bitOrder L)[n].1).testBit (bitOrder L)[n].2 := by simp [packBits]
  rw [h, unpackBits, Nat.testBit_ofBits_lt _ _ hm]
  simp [(nodup_bitOrder h9 h56).idxOf_getElem, List.getD_eq_getElem?_getD, h₂]

end Cslib.IMBE
