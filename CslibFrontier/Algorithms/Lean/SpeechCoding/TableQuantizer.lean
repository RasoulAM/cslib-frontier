/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/
module
-- upstream: candidate

public import Cslib.Init
public import Mathlib.Data.Nat.Notation
public import Mathlib.Order.Defs.LinearOrder

/-!
# Quantizers given by a table of levels

The speech codecs of Project 25 have quantizers whose levels are a table. To bound the error of the
nearest level, one looks for two neighboring levels around the value.

## Main results

* `Cslib.exists_le_le_succ`: a value between the first and the last level is between two neighboring
  levels. The levels need not be monotone.
-/

public section

namespace Cslib

/-- If `x` is between `f 0` and `f (n + 1)`, it is between `f i` and `f (i + 1)` for some `i ≤ n`.
For a decreasing table, use the order dual. -/
theorem exists_le_le_succ {α : Type*} [LinearOrder α] {f : ℕ → α} {x : α} {n : ℕ} (h0 : f 0 ≤ x)
    (hn : x ≤ f (n + 1)) : ∃ i ≤ n, f i ≤ x ∧ x ≤ f (i + 1) := by
  induction n with
  | zero => exact ⟨0, Nat.le_refl 0, h0, hn⟩
  | succ n ih =>
    rcases le_total x (f (n + 1)) with h | h
    · obtain ⟨i, hi, h⟩ := ih h
      exact ⟨i, Nat.le_succ_of_le hi, h⟩
    · exact ⟨n + 1, Nat.le_refl _, h, hn⟩

end Cslib
