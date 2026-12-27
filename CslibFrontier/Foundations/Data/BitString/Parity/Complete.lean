/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.BitString.Parity
public import Mathlib.InformationTheory.Hamming
import Mathlib.Algebra.BigOperators.Fin

/-!
# Completing a word to a prescribed parity

The final bit uniquely completes a word to a chosen parity. These declarations are extracted
unchanged from the XOR sampling application for reuse by parity-constrained distributions.

Two words get the same completing bit exactly when they are at even Hamming distance, so completion
rounds every distance up to an even number (`Cslib.BitString.hammingDist_parityComplete`). Applied
to a binary code, completion to even parity raises an odd minimum distance by one.

## Main definitions

* `Cslib.BitString.parityComplete`: append the unique parity-completing bit.
* `Cslib.BitString.parityCompleteEquiv`: the bijection onto a prescribed parity fiber.

## Main results

* `Cslib.BitString.parity_parityComplete`: the completed word has the chosen parity.
* `Cslib.BitString.hammingDist_parityComplete`: completion rounds Hamming distances up to even.
-/

@[expose] public section

namespace Cslib.BitString

open Finset

/-- The completion of `j` bits `r` to the `j + 1` bits of parity `c` extending them: the last bit
is `c ⊕ parity r`. -/
def parityComplete (c : Bool) {j : ℕ} (r : BitString j) : BitString (j + 1) :=
  Fin.snoc r (c ^^ parity j r)

/-- A fixed-parity completion preserves all message bits, so it is injective. -/
theorem parityComplete_injective (c : Bool) (n : ℕ) :
    Function.Injective (@parityComplete c n) := by
  intro x y h
  simpa only [parityComplete, Fin.init_snoc] using congrArg Fin.init h

/-- The completion of `r` to parity `c` has parity `c`. -/
theorem parity_parityComplete (c : Bool) {j : ℕ} (r : BitString j) :
    parity (j + 1) (parityComplete c r) = c := by
  rw [parityComplete, parity_snoc]
  cases c <;> cases parity j r <;> rfl

/-- Two words have different parities exactly when their Hamming distance is odd. -/
theorem xor_parity_eq_decide_odd_hammingDist {n : ℕ} (x y : BitString n) :
    (parity n x ^^ parity n y) = decide (hammingDist x y % 2 = 1) := by
  change (parityOn univ x ^^ parityOn univ y) = _
  rw [← parityOn_add, parityOn, hammingDist]
  congr 3

/-- Completing two words to the same parity rounds their Hamming distance up to an even number. -/
theorem hammingDist_parityComplete (c : Bool) {j : ℕ} (x y : BitString j) :
    hammingDist (parityComplete c x) (parityComplete c y) =
      hammingDist x y + hammingDist x y % 2 := by
  have hsnoc : hammingDist (parityComplete c x) (parityComplete c y) =
      hammingDist x y + if (c ^^ parity j x) = (c ^^ parity j y) then 0 else 1 := by
    change hammingDist (Fin.snoc x (c ^^ parity j x) : Fin (j + 1) → Bool)
      (Fin.snoc y (c ^^ parity j y)) = _
    simp only [hammingDist, card_filter, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last,
      ne_eq, ite_not]
  rw [hsnoc]
  congr 1
  have hpar := xor_parity_eq_decide_odd_hammingDist x y
  revert hpar
  rcases Nat.mod_two_eq_zero_or_one (hammingDist x y) with h | h <;> rw [h] <;>
    cases c <;> cases parity j x <;> cases parity j y <;> decide

/-- Completion to parity `c` is an equivalence onto the bit strings of parity `c`; the inverse
drops the last bit. -/
def parityCompleteEquiv (c : Bool) (j : ℕ) :
    BitString j ≃ {b : BitString (j + 1) // b ∈ ({b | parity (j + 1) b = c} : Finset _)} where
  toFun r := ⟨parityComplete c r, by simp [parity_parityComplete]⟩
  invFun b := Fin.init b.val
  left_inv r := by simp [parityComplete]
  right_inv b := by
    obtain ⟨b, hb⟩ := b
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
    apply Subtype.ext
    simp only [parityComplete]
    conv_rhs => rw [← Fin.snoc_init_self b]
    congr 1
    rw [← Fin.snoc_init_self b, parity_snoc] at hb
    rw [← hb]
    cases parity j (Fin.init b) <;> cases b (Fin.last j) <;> rfl

/-- A prescribed parity fiber is nonempty in positive dimension. -/
theorem parity_fiber_nonempty {n : ℕ} (hn : 0 < n) (b : Bool) :
    ({x : BitString n | parity n x = b} : Finset _).Nonempty := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  exact ⟨parityComplete b (fun _ => false), by simp [parity_parityComplete]⟩

end Cslib.BitString
