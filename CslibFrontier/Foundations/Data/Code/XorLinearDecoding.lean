/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.BitString.WordOps

import CslibFrontier.Foundations.Data.Code.NearestDecoding
import Mathlib.Data.LawfulXor.Basic

/-!
# Decoding of linear encoders of bit vectors

An encoder `f : BitVec k → BitVec n` is linear if `f (a ^^^ b) = f a ^^^ f b`. A lower bound on the
weights of its nonzero codewords is then a lower bound on the distances between its codewords. If
the bound is `2 * t + 1`, a nearest-codeword decoder corrects `t` errors.

## Main definitions

* `Cslib.Code.XorLinear.nearestMessage`: the nearest-codeword decoder of an encoder of bit vectors.

## Main results

* `Cslib.Code.XorLinear.le_hammingDist_of_weight`: from weights to distances.
* `Cslib.Code.XorLinear.decoded_iff_of_weight`: the message and the number of errors are unique
  within the correction radius.
* `Cslib.Code.XorLinear.nearestMessage_encode_xor`: the decoder corrects `t` errors.

## References

* [F. J. MacWilliams, N. J. A. Sloane, *The Theory of Error-Correcting Codes*]
  [MacWilliamsSloane1977], third printing 1981, Ch. 1, §3, p. 10 (weight and correction radius).
-/

public section

namespace Cslib.Code.XorLinear

open BitString

variable {k n t : ℕ} {f : BitVec k → BitVec n}

/-- For a linear encoder, a lower bound on nonzero weights controls all pairwise distances. -/
theorem le_hammingDist_of_weight (hadd : ∀ a b, f (a ^^^ b) = f a ^^^ f b) {δ : ℕ}
    (hw : ∀ m, m ≠ 0#k → δ ≤ weight (equivBitVec.symm (f m))) {a b : BitVec k} (h : a ≠ b) :
    δ ≤ hammingDist (equivBitVec.symm (f a)) (equivBitVec.symm (f b)) := by
  rw [hammingDist_equivBitVec_symm, ← hadd]
  exact hw _ (mt BitVec.xor_eq_zero_iff.mp h)

/-- For a linear encoder, the message and the number of changed bits are uniquely determined below
half the guaranteed distance. -/
theorem decoded_iff_of_weight (hadd : ∀ a b, f (a ^^^ b) = f a ^^^ f b)
    (hw : ∀ m, m ≠ 0#k → 2 * t + 1 ≤ weight (equivBitVec.symm (f m)))
    (m : BitVec k) {e : BitVec n} (he : weight (equivBitVec.symm e) ≤ t) {a : BitVec k} {j : ℕ} :
    (weight (equivBitVec.symm (f m ^^^ e ^^^ f a)) = j ∧ j ≤ t) ↔
      a = m ∧ j = weight (equivBitVec.symm e) := by
  have self : f m ^^^ e ^^^ f m = e := xor_xor_cancel_comm _ _
  constructor
  · rintro ⟨rfl, hj⟩
    have ha : a = m := by
      by_contra hne
      have hd := le_hammingDist_of_weight hadd hw hne
      have := hammingDist_triangle_left (equivBitVec.symm (f a)) (equivBitVec.symm (f m))
        (equivBitVec.symm (f m ^^^ e))
      rw [hammingDist_equivBitVec_symm (f m ^^^ e), hammingDist_equivBitVec_symm (f m ^^^ e),
        self] at this
      omega
    rw [ha, self]
    exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨by rw [self], he⟩

/-- A nearest-codeword decoder of an encoder of bit vectors, by a search through all messages. Of
several nearest messages it takes the least. -/
def nearestMessage (f : BitVec k → BitVec n) (v : BitVec n) : BitVec k :=
  .ofFin (leastNearest (fun m : Fin (2 ^ k) => equivBitVec.symm (f (.ofFin m)))
    (equivBitVec.symm v))

/-- For a linear encoder whose nonzero codewords have weight at least `2 * t + 1`, the decoder
corrects every error of weight at most `t`. -/
theorem nearestMessage_encode_xor (hadd : ∀ a b, f (a ^^^ b) = f a ^^^ f b)
    (hw : ∀ m, m ≠ 0#k → 2 * t + 1 ≤ weight (equivBitVec.symm (f m)))
    (m : BitVec k) {e : BitVec n} (he : weight (equivBitVec.symm e) ≤ t) :
    nearestMessage f (f m ^^^ e) = m := by
  refine congrArg BitVec.ofFin ((isNearestDecoder_leastNearest _).eq_of_hammingDist_le
    (m := m.toFin) (t := t) (fun a ha => ?_) ?_)
  · exact le_hammingDist_of_weight hadd hw fun h => ha (congrArg BitVec.toFin h).symm
  · rw [hammingDist_equivBitVec_symm, xor_cancel_left]
    exact he

end Cslib.Code.XorLinear
