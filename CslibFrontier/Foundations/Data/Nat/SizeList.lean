/-
Copyright (c) 2026 Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Olivia Daniels
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Group.List.Defs
public import Mathlib.Data.Nat.Size
import CslibFrontier.Foundations.Data.Nat.BinarySize
import Mathlib.Tactic.Linarith

/-!
# Binary lengths of list sums and products

Iterating `Nat.size_mul_le`, the binary length of the product of a list of natural numbers is at
most the sum of the binary lengths of its entries, plus one for the empty product. The binary
length of one plus a sum of natural numbers obeys the same bound.

## Main results

* `Cslib.ForMathlib.Nat.size_list_prod_le`: `l.prod.size ≤ (l.map Nat.size).sum + 1`.
* `Cslib.ForMathlib.Nat.size_one_add_sum_le`:
  `(1 + (L.map f).sum).size ≤ (L.map fun a => (f a).size).sum + 1`.
-/

public section

namespace Cslib.ForMathlib.Nat

/-- The binary length of the product of a list is at most the sum of the binary lengths of its
entries, plus one for the empty product. -/
theorem size_list_prod_le (l : List ℕ) : l.prod.size ≤ (l.map Nat.size).sum + 1 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.prod_cons, List.map_cons, List.sum_cons]
    have := _root_.Nat.size_mul_le a l.prod
    omega

private theorem one_add_sum_le_two_pow {α : Type*} (L : List α) (f : α → ℕ) :
    1 + (L.map f).sum ≤ 2 ^ (L.map fun a => Nat.size (f a)).sum := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.map_cons, List.sum_cons, pow_add]
    have h1 : 1 + f a ≤ 2 ^ Nat.size (f a) := by
      have := _root_.Nat.lt_size_self (f a)
      omega
    have := Nat.mul_le_mul h1 ih
    nlinarith [Nat.zero_le (f a * (L.map f).sum)]

/-- The binary length of one plus a sum is at most one plus the sum of the binary lengths of the
summands. -/
theorem size_one_add_sum_le {α : Type*} (L : List α) (f : α → ℕ) :
    Nat.size (1 + (L.map f).sum) ≤ (L.map fun a => Nat.size (f a)).sum + 1 := by
  rw [_root_.Nat.size_le]
  exact lt_of_le_of_lt (one_add_sum_le_two_pow L f)
    (Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self _))

end Cslib.ForMathlib.Nat
