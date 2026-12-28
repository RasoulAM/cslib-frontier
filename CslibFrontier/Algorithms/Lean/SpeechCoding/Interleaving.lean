/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/
module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.BitString.BitVec
public import CslibFrontier.Foundations.Data.BitString.Weight

import CslibFrontier.Foundations.Data.List.IdxOf

/-!
# Vectors of bits from an interleaved frame

A speech codec sends the bits of several vectors in one list. The order of the bits is a list `l` of
pairs: the pair `(j, i)` is bit `i` of the vector `j`. This file defines how the receiver reads a
vector, and bounds the number of its wrong bits after a burst of errors. The quantizer values of a
frame are packed in the same way: the pair `(i, j)` is then bit `j` of the value `i`.

## Main definitions

* `Cslib.readVector`: a vector from the received list.
* `Cslib.packValues`, `Cslib.unpackValue`: the list of the bits of the values, and a value from it.

## Main results

* `Cslib.readVector_map`: the receiver reads the vector that was sent, if the order has all bits of
  the vector.
* `Cslib.getD_ne_getD_of_readVector_xor`: a wrong bit of a vector is a wrong bit of the list.
* `Cslib.weight_readVector_xor_le`: if the order has all bits of a vector, the number of its wrong
  bits is at most the number of its bits at the places where errors can occur.
* `Cslib.unpackValue_packValues`: a value that fits in its number of bits comes back, if the order
  has all these bits.
-/

@[expose] public section

namespace Cslib

open BitString

variable {l : List (ℕ × ℕ)} {r r' : List Bool} {j n : ℕ}

/-- The vector `j` with `n` bits from the list `r` of received bits in the order `l`. A missing bit
is read as zero. -/
def readVector (l : List (ℕ × ℕ)) (r : List Bool) (j n : ℕ) : BitVec n :=
  equivBitVec fun i => r.getD (l.idxOf (j, i.val)) false

/-- Bit `i` of the vector `j` is read at the first index of `(j, i)`. -/
theorem getLsbD_readVector {i : ℕ} (hi : i < n) :
    (readVector l r j n).getLsbD i = r.getD (l.idxOf (j, i)) false := by
  simp [readVector, hi]

/-- If the list `r` has the bits `f` in the order `l`, and `l` has all bits of the vector `j`, the
receiver reads the vector with the bits `f (j, i)`. -/
theorem readVector_map (f : ℕ × ℕ → Bool) {v : BitVec n} (hm : ∀ i < n, (j, i) ∈ l)
    (hv : ∀ i < n, f (j, i) = v.getLsbD i) : readVector l (l.map f) j n = v := by
  ext i hi
  rw [← BitVec.getLsbD_eq_getElem, ← BitVec.getLsbD_eq_getElem, getLsbD_readVector hi,
    ForMathlib.List.getD_map_idxOf f (hm i hi), hv i hi]

/-- If the vectors that are read from two lists differ in the bit `i`, the lists differ at the place
of this bit. -/
theorem getD_ne_getD_of_readVector_xor {i : Fin n}
    (h : equivBitVec.symm (readVector l r j n ^^^ readVector l r' j n) i) :
    r.getD (l.idxOf (j, i.val)) false ≠ r'.getD (l.idxOf (j, i.val)) false := by
  simpa [readVector] using h

/-- Let `l` have all bits of the vector `j`, and let two lists differ, among the first `l.length`
places, only at places with the property `P`. The vectors that are read from the two lists then
differ in at most as many bits as the vector has at these places. -/
theorem weight_readVector_xor_le (P : ℕ → Prop) [DecidablePred P] (hm : ∀ i < n, (j, i) ∈ l)
    (hr : ∀ p < l.length, r.getD p false ≠ r'.getD p false → P p) :
    weight (equivBitVec.symm (readVector l r j n ^^^ readVector l r' j n)) ≤
      (Finset.univ.filter fun i : Fin n => P (l.idxOf (j, i.val))).card := by
  rw [weight_eq_hammingNorm, hammingNorm]
  refine Finset.card_le_card fun i hi => Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
  exact hr _ (List.idxOf_lt_length_of_mem (hm i i.isLt))
    (getD_ne_getD_of_readVector_xor (Bool.eq_true_of_not_eq_false (Finset.mem_filter.1 hi).2))

/-- The bits of the values `b` in the order `l`. The pair `(i, j)` is bit `j` of `b i`. -/
def packValues (l : List (ℕ × ℕ)) (b : ℕ → ℕ) : List Bool := l.map fun p => (b p.1).testBit p.2

/-- If `(i, j)` is in the order, the packed list has bit `j` of `b i` at its first index. -/
theorem getD_packValues {b : ℕ → ℕ} {i j : ℕ} (hm : (i, j) ∈ l) :
    (packValues l b).getD (l.idxOf (i, j)) false = (b i).testBit j :=
  ForMathlib.List.getD_map_idxOf (fun p : ℕ × ℕ => (b p.1).testBit p.2) hm _

/-- The value `i` with `n` bits from a list of bits in the order `l`. A missing bit is read as
zero. -/
def unpackValue (l : List (ℕ × ℕ)) (r : List Bool) (i n : ℕ) : ℕ := (readVector l r i n).toNat

/-- Bit `j` of the value `i` is read at the first index of `(i, j)`. -/
theorem testBit_unpackValue {i : ℕ} (hj : j < n) :
    (unpackValue l r i n).testBit j = r.getD (l.idxOf (i, j)) false :=
  (BitVec.testBit_toNat _).trans (getLsbD_readVector hj)

/-- A value that fits in `n` bits comes back, if the order `l` has its bits `0, …, n - 1`. -/
theorem unpackValue_packValues {b : ℕ → ℕ} {i : ℕ} (hm : ∀ j < n, (i, j) ∈ l) (hb : b i < 2 ^ n) :
    unpackValue l (packValues l b) i n = b i := by
  rw [unpackValue, packValues, readVector_map (v := BitVec.ofNat n (b i)) _ hm]
  · exact Nat.mod_eq_of_lt hb
  · intro j hj
    rw [BitVec.getLsbD_ofNat]
    simp [hj]

end Cslib
