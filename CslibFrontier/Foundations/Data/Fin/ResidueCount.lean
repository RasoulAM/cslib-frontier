/-
Copyright (c) 2027 David Golland. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Golland
-/

module
-- upstream: candidate (Mathlib, Mathlib.Data.Int.CardIntervalMod)

public import CslibFrontier.Init
public import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Int.CardIntervalMod

/-!
# Counting residue classes in `Fin n`

Translate Mathlib's count of a residue class in a natural-number interval to a filter on `Fin n`.
-/

public section

namespace Cslib.ForMathlib.Fin

open Finset

/-- Every residue below `m` occurs `n / m` times in `Fin n`, plus once if it is below `n % m`. -/
theorem card_filter_mod_eq {n m i : ℕ} (hi : i < m) :
    #{x : Fin n | x.val % m = i} = n / m + if i < n % m then 1 else 0 := by
  have h := Nat.count_modEq_card (b := n) ((Nat.zero_le i).trans_lt hi) i
  rw [Nat.count_eq_card_filter_range, Nat.mod_eq_of_lt hi] at h
  rw [← h, card_filter, card_filter, Fin.sum_univ_eq_sum_range
    (fun j => if j % m = i then 1 else 0)]
  simp only [Nat.ModEq, Nat.mod_eq_of_lt hi]

end Cslib.ForMathlib.Fin
