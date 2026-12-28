/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.BitString.WordOps

import CslibFrontier.Foundations.Data.Code.NearestDecoding
import CslibFrontier.Foundations.Data.Code.TietavainenPerfectCodesAndGolay.Basic
import Mathlib.Data.LawfulXor.Basic

/-!
# Decoding of linear encoders of bit vectors

An encoder `f : BitVec k → BitVec n` is linear if `f (a ^^^ b) = f a ^^^ f b`. A lower bound on the
weights of its nonzero codewords is then a lower bound on the distances between its codewords. If
the bound is `2 * t + 1`, a nearest-codeword decoder corrects `t` errors. If moreover the balls of
radius `t` around the `2 ^ k` codewords fill all `2 ^ n` words, the code is perfect and the decoder
never changes more than `t` bits.

## Main definitions

* `Cslib.Code.XorLinear.nearestMessage`: the nearest-codeword decoder of an encoder of bit vectors.
* `Cslib.Code.XorLinear.nearestErrors`: the number of bits that the decoder changes.

## Main results

* `Cslib.Code.XorLinear.le_hammingDist_of_weight`: from weights to distances.
* `Cslib.Code.XorLinear.xor_xor_xor_cancel_left`: removing a known offset from a received word.
* `Cslib.Code.XorLinear.weight_le_one_of_burst`: a burst changes at most one bit of a word whose
  bits are far enough apart in the channel.
* `Cslib.Code.XorLinear.decoded_iff_of_weight`: the message and the number of errors are unique
  within the correction radius.
* `Cslib.Code.XorLinear.nearestMessage_encode_xor`: the decoder corrects `t` errors.
* `Cslib.Code.XorLinear.nearestErrors_encode_xor`: it then counts them exactly.
* `Cslib.Code.XorLinear.nearestErrors_le_of_card`: for a perfect code it changes at most `t` bits.

## References

* [F. J. MacWilliams, N. J. A. Sloane, *The Theory of Error-Correcting Codes*]
  [MacWilliamsSloane1977], third printing 1981, Ch. 1, §3, p. 10 (weight and correction radius).
-/

public section

namespace Cslib.Code.XorLinear

open BitString

variable {k n t : ℕ} {f : BitVec k → BitVec n}

/-- Xoring with `x` cancels the `x` inside: `x ^^^ (c ^^^ (x ^^^ m)) = c ^^^ m`. Removing a known
offset `x` from a received word `c ^^^ (x ^^^ m)` leaves the error `c` on the codeword `m`. -/
theorem xor_xor_xor_cancel_left (x c m : BitVec n) : x ^^^ (c ^^^ (x ^^^ m)) = c ^^^ m := by
  rw [← BitVec.xor_assoc c, BitVec.xor_comm c, BitVec.xor_assoc x, ← BitVec.xor_assoc x x,
    BitVec.xor_self, BitVec.zero_xor]

/-- If the bits of a word are at least `d` places apart in the channel, a burst of `d` places
changes at most one of them. Bit `i` of the error `w` has the place `p i`. -/
theorem weight_le_one_of_burst {w : BitString n} {p : Fin n → ℕ} {s d : ℕ}
    (hw : ∀ i, w i → s ≤ p i ∧ p i < s + d)
    (hp : ∀ i j, i ≠ j → p i + d ≤ p j ∨ p j + d ≤ p i) : weight w ≤ 1 := by
  refine Finset.card_le_one.2 fun i hi j hj => ?_
  by_contra hne
  have := hw i (by simpa using hi)
  have := hw j (by simpa using hj)
  have := hp i j hne
  omega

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

/-- The number of bits that the nearest-codeword decoder changes in `v`: the distance from `v` to
the codeword of the decoded message. -/
@[expose] def nearestErrors (f : BitVec k → BitVec n) (v : BitVec n) : ℕ :=
  weight (equivBitVec.symm (v ^^^ f (nearestMessage f v)))

/-- The decoder changes no more bits than the distance to any codeword. -/
theorem nearestErrors_le (f : BitVec k → BitVec n) (v : BitVec n) (m : BitVec k) :
    nearestErrors f v ≤ weight (equivBitVec.symm (v ^^^ f m)) := by
  have h := isNearestDecoder_leastNearest
    (fun m : Fin (2 ^ k) => equivBitVec.symm (f (.ofFin m))) (equivBitVec.symm v) m.toFin
  simp only [hammingDist_equivBitVec_symm, BitVec.ofFin_toFin] at h
  rwa [nearestErrors, nearestMessage, BitVec.xor_comm, BitVec.xor_comm v]

/-- The decoder takes the smallest of the nearest messages: its result is at most each message whose
codeword is as near. -/
theorem nearestMessage_le (f : BitVec k → BitVec n) (v : BitVec n) (m : BitVec k)
    (h : weight (equivBitVec.symm (v ^^^ f m)) ≤ nearestErrors f v) : nearestMessage f v ≤ m := by
  have hr := (isLeastNearestResult_leastNearest
    (fun m : Fin (2 ^ k) => equivBitVec.symm (f (.ofFin m))) (equivBitVec.symm v)).2 m.toFin
  simp only [hammingDist_equivBitVec_symm, BitVec.ofFin_toFin] at hr
  exact hr.2 (by rwa [nearestErrors, nearestMessage] at h)

/-- For a linear encoder whose nonzero codewords have weight at least `2 * t`, the decoder counts
every error of weight at most `t` exactly, also if it does not correct the error. -/
theorem nearestErrors_encode_xor (hadd : ∀ a b, f (a ^^^ b) = f a ^^^ f b)
    (hw : ∀ m, m ≠ 0#k → 2 * t ≤ weight (equivBitVec.symm (f m)))
    (m : BitVec k) {e : BitVec n} (he : weight (equivBitVec.symm e) ≤ t) :
    nearestErrors f (f m ^^^ e) = weight (equivBitVec.symm e) := by
  have hle : nearestErrors f (f m ^^^ e) ≤ weight (equivBitVec.symm e) := by
    simpa only [xor_xor_cancel_comm] using nearestErrors_le f (f m ^^^ e) m
  refine hle.antisymm ?_
  by_cases h : nearestMessage f (f m ^^^ e) = m
  · rw [nearestErrors, h, xor_xor_cancel_comm]
  · have h₁ := le_hammingDist_of_weight hadd hw h
    have h₂ := hammingDist_triangle_left (equivBitVec.symm (f (nearestMessage f (f m ^^^ e))))
      (equivBitVec.symm (f m)) (equivBitVec.symm (f m ^^^ e))
    simp only [hammingDist_equivBitVec_symm, xor_xor_cancel_comm, nearestErrors] at h₁ h₂ hle ⊢
    omega

/-- **A perfect code.** If the nonzero codewords of a linear encoder have weight at least
`2 * t + 1` and the balls of radius `t` around the `2 ^ k` codewords have `2 ^ n` words in all, the
decoder changes at most `t` bits of every word. -/
theorem nearestErrors_le_of_card (hadd : ∀ a b, f (a ^^^ b) = f a ^^^ f b)
    (hw : ∀ m, m ≠ 0#k → 2 * t + 1 ≤ weight (equivBitVec.symm (f m)))
    (hcard : 2 ^ k * ∑ j ∈ Finset.range (t + 1), n.choose j = 2 ^ n) (v : BitVec n) :
    nearestErrors f v ≤ t := by
  open Cslib.Code.TietavainenGolay in
  let E : Fin (2 ^ k) → BitString n := fun m => equivBitVec.symm (f (.ofFin m))
  have hne {a b : Fin (2 ^ k)} (h : a ≠ b) : 2 * t + 1 ≤ hammingDist (E a) (E b) :=
    le_hammingDist_of_weight hadd hw fun h' => h (by simpa using congrArg BitVec.toFin h')
  have hinj : Function.Injective E := fun a b hab => by
    by_contra h
    have := hne h
    rw [hab, hammingDist_self] at this
    omega
  have hC : IsPerfectCode t (Finset.univ.image E) := by
    refine isPerfectCode_of_minDist_of_card (fun c₁ h₁ c₂ h₂ h => ?_) ?_
    · obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 h₁
      obtain ⟨b, -, rfl⟩ := Finset.mem_image.1 h₂
      exact hne fun hab => h (by rw [hab])
    · simpa [Finset.card_image_of_injective _ hinj] using hcard
  obtain ⟨c, ⟨hc, hd⟩, -⟩ := hC (equivBitVec.symm v)
  obtain ⟨m, -, rfl⟩ := Finset.mem_image.1 hc
  refine (nearestErrors_le f v (.ofFin m)).trans ?_
  rw [← hammingDist_equivBitVec_symm]
  exact hd

end Cslib.Code.XorLinear
