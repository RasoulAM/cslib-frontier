/-
Copyright (c) 2026 Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Olivia Daniels
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.BitString.List.Binary
import CslibFrontier.Foundations.Data.BitString.List.BinaryOrder
import Mathlib.Data.Nat.Find

/-!
# Least binary words under `binaryValue`

Shared predicate and order-theoretic facts for bit strings minimizing the most-significant-first
numeric value `Cslib.BitString.binaryValue`.

Keeping the comparison numeric (`binaryValue x ≤ binaryValue y`) rather than using a fixed-length
`List Bool` order supports predicates whose witnesses may have mixed lengths (where a least element
always exists for any nonempty predicate, though uniqueness requires a uniform length since leading
zeros do not change `binaryValue`). On equal-length words, `binaryValue x ≤ binaryValue y` agrees
with lexicographic order (`Cslib.BitString.binaryValue_le_iff_le`) and is equivalent to
prefix-by-prefix comparison (`Cslib.BitString.forall_binaryValue_take_le_iff`).

## Main definitions

* `Cslib.BitString.IsLeastBinary`: `x` satisfies `P` and minimizes `binaryValue` among all
  witnesses of `P`.

## Main results

* `Cslib.BitString.binaryValue_take`: taking the first `m` bits divides the value by
  `2 ^ (r.length - m)`.
* `Cslib.BitString.IsLeastBinary.unique`: uniqueness of a `binaryValue`-least witness for a
  fixed-length predicate.
* `Cslib.BitString.exists_isLeastBinary`: every inhabited predicate on `List Bool` has a
  `binaryValue`-least witness.
* `Cslib.BitString.forall_binaryValue_take_le_iff`: for equal-length words, `binaryValue` is
  monotone on all prefixes if and only if it holds on the full words.
* `Cslib.BitString.IsLeastBinary.binaryValue_take_le`: every prefix of a least witness is
  numerically at most the equal-length prefix of any witness of the same length.
-/

namespace Cslib.BitString

public section

/-- The value of the first `m` bits of `r` is the Euclidean quotient of `binaryValue r` by
`2 ^ (r.length - m)`. For `m ≥ r.length`, `r.length - m = 0` and both sides equal
`binaryValue r`. -/
theorem binaryValue_take (r : List Bool) (m : ℕ) :
    binaryValue (r.take m) = binaryValue r / 2 ^ (r.length - m) := by
  have hlt : binaryValue (r.drop m) < 2 ^ (r.length - m) :=
    List.length_drop ▸ binaryValue_lt_two_pow (r.drop m)
  conv_rhs => arg 1; rw [← List.take_append_drop m r]
  rw [binaryValue_append, List.length_drop, Nat.add_comm,
    Nat.add_mul_div_right _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hlt, Nat.zero_add]

/-- `x` satisfies `P` and has minimum most-significant-first numeric value `binaryValue` among all
words satisfying `P`. When `P` restricts to a single length, this coincides with being
lexicographically least (`false < true`). -/
@[expose] def IsLeastBinary (P : List Bool → Prop) (x : List Bool) : Prop :=
  P x ∧ ∀ y, P y → binaryValue x ≤ binaryValue y

/-- Uniqueness of the `binaryValue`-least witness of a fixed-length predicate. -/
theorem IsLeastBinary.unique {P : List Bool → Prop} {N : ℕ}
    (hlen : ∀ x, P x → x.length = N) {x y : List Bool}
    (hx : IsLeastBinary P x) (hy : IsLeastBinary P y) : x = y :=
  binaryValue_injective_of_length_eq ((hlen x hx.1).trans (hlen y hy.1).symm)
    (Nat.le_antisymm (hx.2 y hy.1) (hy.2 x hx.1))

/-- Every inhabited predicate on binary words has a `binaryValue`-least witness. -/
theorem exists_isLeastBinary {P : List Bool → Prop} (h : ∃ x, P x) :
    ∃ x, IsLeastBinary P x := by
  classical
  have hex : ∃ n, ∃ x, P x ∧ binaryValue x = n :=
    let ⟨x, hx⟩ := h; ⟨binaryValue x, x, hx, rfl⟩
  obtain ⟨x, hx, hval⟩ := Nat.find_spec hex
  exact ⟨x, hx, fun y hy => hval ▸ Nat.find_min' hex ⟨y, hy, rfl⟩⟩

/-- On words of equal length, prefix-by-prefix comparison of `binaryValue` is equivalent to
comparing the full words. -/
theorem forall_binaryValue_take_le_iff {x y : List Bool} (h : x.length = y.length) :
    (∀ m, binaryValue (x.take m) ≤ binaryValue (y.take m)) ↔
      binaryValue x ≤ binaryValue y := by
  refine ⟨fun hm => ?_, fun hxy m => ?_⟩
  · have := hm x.length
    rwa [List.take_length, h, List.take_length] at this
  · simpa only [binaryValue_take, h] using Nat.div_le_div_right hxy

/-- Every `m`-bit prefix of a `binaryValue`-least witness has value at most that of the `m`-bit
prefix of any other witness of the same length. -/
theorem IsLeastBinary.binaryValue_take_le {P : List Bool → Prop} {x y : List Bool}
    (hx : IsLeastBinary P x) (hy : P y) (hlen : x.length = y.length) (m : ℕ) :
    binaryValue (x.take m) ≤ binaryValue (y.take m) :=
  (forall_binaryValue_take_le_iff hlen).2 (hx.2 y hy) m

end

-- Non-vacuity witness: `[false, true]` is least among 2-bit words with positive value.
private example : IsLeastBinary (fun x => x.length = 2 ∧ 0 < binaryValue x) [false, true] :=
  ⟨⟨rfl, by decide⟩, fun _ h => by have := h.2; simpa [binaryValue]⟩

-- Boundary witness: on mixed-length predicates, leading zeros break uniqueness (justifying `hlen`
-- in `IsLeastBinary.unique`).
private example :
    IsLeastBinary (fun x => x = [] ∨ x = [false]) [] ∧
      IsLeastBinary (fun x => x = [] ∨ x = [false]) [false] ∧
      ([] : List Bool) ≠ [false] :=
  ⟨⟨Or.inl rfl, fun _ h => by rcases h with rfl | rfl <;> decide⟩,
    ⟨Or.inr rfl, fun _ h => by rcases h with rfl | rfl <;> decide⟩,
    by decide⟩

-- Boundary witness: `m > r.length` in `binaryValue_take` (`Nat` truncating subtraction yields `0`).
private example :
    binaryValue ([true, false].take 5) =
      binaryValue [true, false] / 2 ^ ([true, false].length - 5) := by decide

-- Boundary witness: `forall_binaryValue_take_le_iff` fails without equal lengths (`1 ≤ 2`, while
-- their 1-bit prefixes satisfy `1 > 0`).
private example :
    binaryValue [true] ≤ binaryValue [false, true, false] ∧
      ¬ ∀ m, binaryValue ([true].take m) ≤ binaryValue ([false, true, false].take m) :=
  ⟨by decide, fun h => by have := h 1; revert this; decide⟩

end Cslib.BitString
