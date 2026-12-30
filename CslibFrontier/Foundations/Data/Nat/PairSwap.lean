/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init

/-!
# Exchanging the numbers `2 k` and `2 k + 1`

If the two directions of an edge, or the two children of a node, have the numbers `2 k` and
`2 k + 1`, then `pairSwap` takes each to the other. It flips the last binary digit.
-/

public section

namespace Cslib.ForMathlib.Nat

/-- The other number of the pair `2 k`, `2 k + 1`. -/
@[expose] def pairSwap (n : ℕ) : ℕ := if n % 2 = 0 then n + 1 else n - 1

@[simp] theorem pairSwap_pairSwap (n : ℕ) : pairSwap (pairSwap n) = n := by
  unfold pairSwap
  split_ifs <;> omega

theorem pairSwap_ne (n : ℕ) : pairSwap n ≠ n := by
  unfold pairSwap
  split_ifs <;> omega

theorem pairSwap_lt_two_mul {n m : ℕ} (h : n < 2 * m) : pairSwap n < 2 * m := by
  unfold pairSwap
  split_ifs <;> omega

/-- Both numbers of a pair have the same half. -/
theorem pairSwap_div_two (n : ℕ) : pairSwap n / 2 = n / 2 := by
  unfold pairSwap
  split_ifs <;> omega

/-- Halving preserves strict order unless the two numbers form a pair. -/
theorem lt_iff_div_two_lt_div_two_of_ne_pairSwap {i j : ℕ} (h : i ≠ pairSwap j) :
    i < j ↔ i / 2 < j / 2 := by
  unfold pairSwap at h
  split at h <;> omega

/-- The other number of a pair has the other parity. -/
theorem pairSwap_mod_two_eq_zero_iff (n : ℕ) : pairSwap n % 2 = 0 ↔ ¬n % 2 = 0 := by
  unfold pairSwap
  split_ifs <;> omega

/-- The other number of the pair, among the numbers below `2 * m`. -/
@[expose] def pairSwapFin {m : ℕ} (j : Fin (2 * m)) : Fin (2 * m) :=
  ⟨pairSwap j, pairSwap_lt_two_mul j.isLt⟩

@[simp] theorem pairSwapFin_pairSwapFin {m : ℕ} (j : Fin (2 * m)) :
    pairSwapFin (pairSwapFin j) = j :=
  Fin.ext (pairSwap_pairSwap _)

theorem pairSwapFin_ne {m : ℕ} (j : Fin (2 * m)) : pairSwapFin j ≠ j :=
  fun h => pairSwap_ne _ (congrArg Fin.val h)

end Cslib.ForMathlib.Nat
