/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate (Mathlib, `Mathlib/Algebra/BigOperators/Fin.lean`)

public import CslibFrontier.Init
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals

/-!
# Triangular-number sum over `Fin n`

Evaluates `∑ i : Fin n, i.val` as `Nat.choose n 2` via `Fin.sum_univ_eq_sum_range`,
`Finset.sum_range_id`, and `Nat.choose_two_right`, without importing `ℝ`.

## Main results

* `Cslib.ForMathlib.Fin.sum_val_eq_choose_two`: `(∑ i : Fin n, i.val) = Nat.choose n 2`.
* `Cslib.ForMathlib.Fin.sum_lt_eq_choose_two`:
  `(∑ i : Fin n, ∑ j : Fin n, if i < j then 1 else 0) = Nat.choose n 2`.
-/

public section

namespace Cslib.ForMathlib.Fin

/-- The sum of the values of `Fin n` is `Nat.choose n 2`. -/
theorem sum_val_eq_choose_two (n : ℕ) : (∑ i : Fin n, i.val) = Nat.choose n 2 := by
  rw [Fin.sum_univ_eq_sum_range (fun k => k) n, Finset.sum_range_id, Nat.choose_two_right]

/-- The number of strictly ordered pairs `(i, j)` in `Fin n × Fin n` is `Nat.choose n 2`. -/
theorem sum_lt_eq_choose_two :
    ∀ n : ℕ, (∑ i : Fin n, ∑ j : Fin n, if i < j then (1 : ℕ) else 0) = n.choose 2
  | 0 => by simp
  | n + 1 => by
    rw [Fin.sum_univ_succ]
    have h0 : (∑ j : Fin (n + 1), if (0 : Fin (n + 1)) < j then (1 : ℕ) else 0) = n := by
      rw [Fin.sum_univ_succ]
      simp [Fin.succ_pos]
    have hrest : (∑ i : Fin n, ∑ j : Fin (n + 1), if i.succ < j then (1 : ℕ) else 0) =
        ∑ i : Fin n, ∑ j : Fin n, if i < j then (1 : ℕ) else 0 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Fin.sum_univ_succ]
      simp [Fin.succ_lt_succ_iff]
    rw [h0, hrest, sum_lt_eq_choose_two n, Nat.choose_succ_succ n 1, Nat.choose_one_right]

end Cslib.ForMathlib.Fin
