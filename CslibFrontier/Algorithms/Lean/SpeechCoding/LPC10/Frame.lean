/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.Lean.SpeechCoding.LPC10.Parameters
public import CslibFrontier.Foundations.Data.Code.XorLinearDecoding

/-!
# The frames of the speech codec LPC-10

A frame of LPC-10 has 54 bits. A voiced frame uses them for the pitch, the amplitude, ten reflection
coefficients and a synchronization bit. A nonvoiced frame, which is unvoiced or in voicing
transition, has only four reflection coefficients. It uses 20 of the other bits to protect the four
most significant bits of the amplitude and of each coefficient.

The standard gives the order of the bits and the check bits as tables. It says that the check bits
are for error detection and correction, but not how many errors they handle. Here they are shown to
form a linear code with minimum distance 4, and the order to spread each protected word so far that
a burst of four wrong bits does no harm to it.

## Main definitions

* `Cslib.LPC10.voicedOrder`, `Cslib.LPC10.nonvoicedOrder`: the order of the bits.
* `Cslib.LPC10.protect`: the error control code.
* `Cslib.LPC10.Nonvoiced.encode`: the transmitted nonvoiced frame.
* `Cslib.LPC10.receivedVoicing`, `Cslib.LPC10.receivedData`: the receiver.

## Main results

* `Cslib.LPC10.voicedOrder_perm`, `Cslib.LPC10.nonvoicedOrder_perm`: the order has each bit of the
  allocation exactly once.
* `Cslib.LPC10.four_le_weight_protect`: the minimum distance of the code is at least 4.
* `Cslib.LPC10.receive_encode_of_burst`: if the wrong bits of a nonvoiced frame are among four
  consecutive ones, the receiver finds the voicing decision and all protected bits.

## Implementation notes

The decoder of the error control code is a search for the nearest codeword; the standard does not
fix a method. The least significant bits of the codes have no protection, and a burst can change
them. Frames are functions on the natural numbers, of which the first 54 values are transmitted.

## References

* [General Services Administration, *Federal Standard 1015*][FEDSTD1015], Section 3.3 (pp. 2–3) for
  the allocation and the order of the bits, and Section 3.7 (p. 8) for the error control.
-/

public section

namespace Cslib.LPC10

open BitString Cslib.Code.XorLinear

/-- The order of the 54 bits of a voiced frame, Section 3.3.3. The pair `(f, b)` is bit `b` of the
field `f`: the pitch is field 0, the amplitude is field 1, `RC(j)` is field `j + 1`, and the
synchronization bit is `(12, 0)`. -/
@[expose] def voicedOrder : List (ℕ × ℕ) :=
  [(2, 0), (3, 0), (4, 0), (0, 0), (1, 0), (2, 1), (3, 1), (4, 1), (0, 1), (1, 1), (2, 2), (5,
   0), (4, 2), (1, 2), (0, 2), (5, 1), (2, 3), (3, 2), (4, 3), (5, 2), (1, 3), (2, 4), (3, 3),
   (4, 4), (5, 3), (1, 4), (0, 3), (3, 4), (8, 0), (9, 0), (0, 4), (5, 4), (6, 0), (7, 0), (8,
   1), (11, 0), (9, 1), (6, 1), (7, 1), (8, 2), (10, 0), (0, 5), (6, 2), (7, 2), (11, 1), (9,
   2), (0, 6), (10, 1), (6, 3), (7, 3), (8, 3), (10, 2), (9, 3), (12, 0)]

/-- The order of the 54 bits of a nonvoiced frame, Section 3.3.3. The fields 1 to 5, the amplitude
and `RC(1)` to `RC(4)`, have four check bits, with the numbers 5 to 8. The synchronization bit is
`(6, 0)`, and `(6, 1)` is unused. -/
@[expose] def nonvoicedOrder : List (ℕ × ℕ) :=
  [(2, 0), (3, 0), (4, 0), (0, 0), (1, 0), (2, 1), (3, 1), (4, 1), (0, 1), (1, 1), (2, 2), (5,
   0), (4, 2), (1, 2), (0, 2), (5, 1), (2, 3), (3, 2), (4, 3), (5, 2), (1, 3), (2, 4), (3, 3),
   (4, 4), (5, 3), (1, 4), (0, 3), (3, 4), (4, 5), (1, 5), (0, 4), (5, 4), (2, 5), (3, 5), (4,
   6), (5, 5), (1, 6), (2, 6), (3, 6), (4, 7), (5, 6), (0, 5), (2, 7), (3, 7), (6, 1), (1, 7),
   (0, 6), (5, 7), (2, 8), (3, 8), (4, 8), (5, 8), (1, 8), (6, 0)]

/-- A voiced frame has each bit of the allocation of Section 3.3.2 exactly once. -/
theorem voicedOrder_perm : voicedOrder.Perm
    ([7, 5, 5, 5, 5, 5, 4, 4, 4, 4, 3, 2, 1].zipIdx.flatMap fun p =>
      (List.range p.1).map (p.2, ·)) := by
  decide +kernel

/-- A nonvoiced frame has each bit of the allocation of Section 3.3.2 exactly once. -/
theorem nonvoicedOrder_perm : nonvoicedOrder.Perm
    ([7, 9, 9, 9, 9, 9, 2].zipIdx.flatMap fun p => (List.range p.1).map (p.2, ·)) := by
  decide +kernel

/-- The transmitted bits, in the order `l`, of a frame with the bits `w`. -/
@[expose] def transmit (l : List (ℕ × ℕ)) (w : ℕ × ℕ → Bool) (n : ℕ) : Bool := w (l.getD n (0, 0))

/-- Bit `p` of a received frame. -/
@[expose] def receive (l : List (ℕ × ℕ)) (r : ℕ → Bool) (p : ℕ × ℕ) : Bool := r (l.idxOf p)

/-- A received bit is the bit that was sent, changed by the error at its place. -/
private theorem receive_transmit_xor {l : List (ℕ × ℕ)} {p : ℕ × ℕ} (hp : p ∈ l) (w : ℕ × ℕ → Bool)
    (e : ℕ → Bool) :
    receive l (fun n => transmit l w n ^^ e n) p = (w p ^^ e (l.idxOf p)) := by
  simp [receive, transmit, List.getD_eq_getElem?_getD, List.getElem?_idxOf hp]

/-! ### Error control -/

/-- The error control code of Section 3.7: the check bits of four data bits. -/
@[expose] def checkBits (d : BitVec 4) : BitVec 4 :=
  #v[0x0#4, 0x7#4, 0xB#4, 0xC#4, 0xD#4, 0xA#4, 0x6#4, 0x1#4,
    0xE#4, 0x9#4, 0x5#4, 0x2#4, 0x3#4, 0x4#4, 0x8#4, 0xF#4][d.toFin]

/-- The data bits with their check bits, which are the more significant ones. -/
@[expose] def protect (d : BitVec 4) : BitVec 8 := checkBits d ++ d

/-- The code is linear, which the table does not say. -/
theorem protect_xor (a b : BitVec 4) : protect (a ^^^ b) = protect a ^^^ protect b := by
  revert a b; decide +kernel

/-- The minimum distance of the code is at least 4, so it can correct one error and detect two. -/
theorem four_le_weight_protect {d : BitVec 4} (hd : d ≠ 0) :
    4 ≤ weight (equivBitVec.symm (protect d)) := by
  rw [← toNat_cpop_eq_weight]
  revert d; decide +kernel

/-- The minimum distance is not more than 4. -/
private example : weight (equivBitVec.symm (protect 1)) = 4 := by decide +kernel

/-- The parameters of a nonvoiced frame. -/
structure Nonvoiced where
  /-- Whether the frame is in voicing transition. Otherwise it is unvoiced. -/
  transition : Bool
  /-- The codes of the amplitude and of `RC(1)` to `RC(4)`. -/
  codes : Fin 5 → BitVec 5

namespace Nonvoiced

/-- The four most significant bits of a code. Only these are protected. -/
@[expose] def data (x : Nonvoiced) (j : Fin 5) : BitVec 4 := (x.codes j).extractLsb' 1 4

/-- The bits of a nonvoiced frame with the synchronization bit `sync`. The unused bit is zero. -/
@[expose] def bits (x : Nonvoiced) (sync : Bool) : ℕ × ℕ → Bool
  | (0, _) => x.transition
  | (j + 1, b) =>
    if hj : j < 5 then
      if b = 0 then (x.codes ⟨j, hj⟩).getLsbD 0 else (protect (x.data ⟨j, hj⟩)).getLsbD (b - 1)
    else b == 0 && sync

/-- The transmitted frame. -/
@[expose] def encode (x : Nonvoiced) (sync : Bool) : ℕ → Bool :=
  transmit nonvoicedOrder (x.bits sync)

end Nonvoiced

/-- The received pitch and voicing field. It has the same places in both kinds of frames. -/
@[expose] def receivedVoicing (r : ℕ → Bool) : Voicing :=
  decodeVoicing (equivBitVec fun b : Fin 7 => receive nonvoicedOrder r (0, b))

/-- The places of the pitch and voicing field do not depend on the kind of the frame, so the
receiver can read it first. -/
theorem idxOf_voicedOrder_eq (b : Fin 7) :
    voicedOrder.idxOf (0, b.val) = nonvoicedOrder.idxOf (0, b.val) := by
  revert b; decide +kernel

/-- The protected bits of a received nonvoiced frame after error correction. -/
@[expose] def receivedData (r : ℕ → Bool) (j : Fin 5) : BitVec 4 :=
  nearestMessage protect (equivBitVec fun b : Fin 8 => receive nonvoicedOrder r (j + 1, b + 1))

/-- The places of two bits of a protected word, or of the pitch field, are at least four apart. -/
private theorem four_le_dist : ∀ p ∈ nonvoicedOrder, ∀ q ∈ nonvoicedOrder, p.1 = q.1 → p.1 < 6 →
    p.2 ≠ q.2 → (p.1 = 0 ∨ p.2 ≠ 0 ∧ q.2 ≠ 0) →
    nonvoicedOrder.idxOf p + 4 ≤ nonvoicedOrder.idxOf q ∨
      nonvoicedOrder.idxOf q + 4 ≤ nonvoicedOrder.idxOf p := by
  decide +kernel

/-- **A burst of errors in a nonvoiced frame.** If all wrong bits of the 54 are among four
consecutive ones, the receiver finds the voicing decision and the four most significant bits of
every code. -/
theorem receive_encode_of_burst (x : Nonvoiced) (sync : Bool) {e : ℕ → Bool} {s : ℕ}
    (he : ∀ n < 54, e n → s ≤ n ∧ n < s + 4) :
    receivedVoicing (fun n => x.encode sync n ^^ e n) =
        (if x.transition then .transition else .unvoiced) ∧
      ∀ j, receivedData (fun n => x.encode sync n ^^ e n) j = x.data j := by
  have hl : nonvoicedOrder.length = 54 := by decide +kernel
  constructor
  · have hm : ∀ b : Fin 7, (0, b.val) ∈ nonvoicedOrder := by decide +kernel
    have h1 := weight_le_one_of_burst (w := fun b : Fin 7 => e (nonvoicedOrder.idxOf (0, b.val)))
      (fun b => he _ (hl ▸ List.idxOf_lt_length_of_mem (hm b)))
      fun a b hne => four_le_dist _ (hm a) _ (hm b) rfl (by simp) (Fin.val_ne_of_ne hne) (.inl rfl)
    rw [← equivBitVec.symm_apply_apply (fun b : Fin 7 => _), ← toNat_cpop_eq_weight] at h1
    obtain ⟨hu, ht⟩ := decodeVoicing_of_cpop_le_one h1
    simp only [receivedVoicing, Nonvoiced.encode, receive_transmit_xor (hm _), Nonvoiced.bits]
    cases x.transition
    · simpa using hu
    · rw [ite_eq_left rfl, ← ht]
      congr 1
      ext b hb
      simp
  · intro j
    have hm : ∀ (j : Fin 5) (b : Fin 8), (j.val + 1, b.val + 1) ∈ nonvoicedOrder := by
      decide +kernel
    have h1 := weight_le_one_of_burst
      (w := fun b : Fin 8 => e (nonvoicedOrder.idxOf (j.val + 1, b.val + 1)))
      (fun b => he _ (hl ▸ List.idxOf_lt_length_of_mem (hm j b)))
      fun a b hne => four_le_dist _ (hm j a) _ (hm j b) rfl (by dsimp only; omega)
        (by simpa using Fin.val_ne_of_ne hne) (.inr (by simp))
    have := nearestMessage_encode_xor protect_xor (t := 1)
      (fun _ hd => (by decide : 2 * 1 + 1 ≤ 4).trans (four_le_weight_protect hd)) (x.data j)
      (e := equivBitVec fun b : Fin 8 => e (nonvoicedOrder.idxOf (j.val + 1, b.val + 1)))
      (by simpa using h1)
    rw [← this, receivedData]
    congr 1
    ext b hb
    simp [Nonvoiced.encode, receive_transmit_xor (hm j ⟨b, hb⟩), Nonvoiced.bits, hb]

end Cslib.LPC10
