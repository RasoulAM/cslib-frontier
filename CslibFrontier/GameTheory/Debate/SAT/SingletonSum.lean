/-
Copyright (c) 2026 Richard Dodson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Richard Dodson
-/

module
-- upstream: candidate

public import CslibFrontier.GameTheory.Debate.SAT.KernelRatio
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Summing the singleton-boundary majorant

For N ≥ 2000 up to the size cutoff, the ratio of consecutive majorants is at most
four fifths. Retaining the first three ratios separately gives
the budget in (E2) of [HeckettCostaWaldchen2026, p. 31].

One recurrence covers the whole range for this estimate.

## Main results

* `singletonMajorant_sum`

## References

* [HeckettCostaWaldchen2026, A.4, pp. 33 to 34]
-/

public section
namespace Cslib.GameTheory.Debate.SAT

open Finset
noncomputable section

variable {N : ℕ}

private theorem ratio (a b t d : ℚ) (hd : 1000 ≤ d) (ht : 0 ≤ t)
    (ha : a = 3 * d + 6) (hb : 2 ≤ b) (hu : b ≤ d + 2) :
    36 * (6 * t + 5) * (6 * t + 7) * b * (b - 1) * (b - 2) /
      ((t + 1) * (a - 1) * (a - 2) * (a - 4) * (a - 5)) ≤
        161 / 10 * (t + 1) / d := by
  have hp : 0 < d := by linarith
  have h₁ : 36 * (6 * t + 5) * (6 * t + 7) ≤ 1296 * (t + 1)^2 := by linarith
  have h₂ : b ≤ 501 / 500 * d := by linarith
  have h₃ : 0 ≤ b - 2 := by linarith
  have h₄ : 0 ≤ b - 1 := by linarith
  have h₅ : 0 ≤ b := by linarith
  calc
    _ ≤ 1296 * (t + 1)^2 * (501 / 500 * d) * (501 / 500 * d) * (501 / 500 * d) /
        ((t + 1) * (3 * d) * (3 * d) * (3 * d) * (3 * d)) := by
      have ha₁ : 0 < a - 1 := by linarith
      have ha₂ : 0 < a - 2 := by linarith
      have ha₄ : 0 < a - 4 := by linarith
      gcongr <;> linarith
    _ ≤ _ := by
      field_simp
      linarith

private def term (N t : ℕ) : ℚ :=
  if 2 * t + 1 ≤ 7 * N / 80 then singletonMajorant N t else 0

private theorem term_nonneg (N t : ℕ) : 0 ≤ term N t := by
  unfold term
  split_ifs
  · exact singletonMajorant_nonneg _ _
  · exact le_rfl

private theorem step (hn : 2000 ≤ N) (t : ℕ) (q : ℚ) (hq : 0 ≤ q)
    (hh : 2 * (t + 1) + 1 ≤ 7 * N / 80 →
      161 / 10 * ((t : ℚ) + 1) ≤ q * (N - (2 * t + 3))) :
    term N (t + 1) ≤ q * term N t := by
  by_cases h : 2 * (t + 1) + 1 ≤ 7 * N / 80
  · have hd : (1000 : ℚ) ≤ N - (2 * t + 3) := by
      rw [le_sub_iff_add_le]
      exact_mod_cast (show 1000 + (2 * t + 3) ≤ N by omega)
    have hb : (2 : ℚ) ≤ N - (3 * t + 1) := by
      rw [le_sub_iff_add_le]
      exact_mod_cast (show 2 + (3 * t + 1) ≤ N by omega)
    unfold term
    rw [ite_eq_left h, ite_eq_left (by omega), singletonMajorant_succ N t, mul_comm q]
    refine mul_le_mul_of_nonneg_left ?_ (singletonMajorant_nonneg _ _)
    exact (ratio _ _ _ _ hd (Nat.cast_nonneg _) (by ring) hb (by linarith)).trans
      ((div_le_iff₀ (by linarith)).mpr (hh h))
  · rw [term, ite_eq_right h]
    exact mul_nonneg hq (term_nonneg _ _)

private theorem initial (hn : 2000 ≤ N) : term N 0 ≤ 201 / 100 := by
  rw [term, ite_eq_left (by omega), singletonMajorant_zero N]
  have h : (2000 : ℚ) ≤ N := by exact_mod_cast hn
  have h₁ : (0 : ℚ) < 3 * N - 1 := by linarith
  have h₂ : (0 : ℚ) < 3 * N - 2 := by linarith
  rw [div_le_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α := ℚ) N)]

private theorem tail_sum (hn : 2000 ≤ N) (n l : ℕ) :
    (∑ i ∈ range n, term N (l + i)) ≤ 5 * term N l := by
  induction n generalizing l with
  | zero =>
    rw [range_zero, sum_empty]
    exact mul_nonneg (by norm_num) (term_nonneg _ _)
  | succ n ih =>
    have h := step hn l (4 / 5) (by norm_num) fun hl => by
      have hw : (80 : ℚ) * (2 * ((l : ℚ) + 1) + 1) ≤ 7 * N := by
        exact_mod_cast (show 80 * (2 * (l + 1) + 1) ≤ 7 * N by omega)
      linarith
    rw [sum_range_succ', Nat.add_zero]
    conv_lhs => lhs; arg 2; ext i; rw [show l + (i + 1) = l + 1 + i by omega]
    linarith only [ih (l + 1), h]

/-- A uniform budget for all odd sizes between 3 and the cutoff.
Only the ratios at indices zero, one and two need sharper bounds. -/
theorem singletonMajorant_sum (hn : 2000 ≤ N) :
    (∑ t ∈ Ico 1 ((7 * N / 80 + 1) / 2), singletonMajorant N t) < 21 / 1250 := by
  let n := (7 * N / 80 + 1) / 2 - 3
  have he : (7 * N / 80 + 1) / 2 - 1 = n + 2 := by unfold n; omega
  rw [sum_Ico_eq_sum_range, he]
  have hsum : (∑ i ∈ range (n + 2), singletonMajorant N (1 + i)) =
      ∑ i ∈ range (n + 2), term N (1 + i) := by
    refine sum_congr rfl fun i hi => ?_
    have := mem_range.mp hi
    rw [term, ite_eq_left (by omega)]
  rw [hsum]
  have h : (2000 : ℚ) ≤ N := by exact_mod_cast hn
  have h₁ := step hn 0 (81 / 10000) (by norm_num) fun _ => by push_cast; linarith
  have h₂ := step hn 1 (17 / 1000) (by norm_num) fun _ => by push_cast; linarith
  have h₃ := step hn 2 (25 / 1000) (by norm_num) fun _ => by push_cast; linarith
  rw [sum_range_succ', sum_range_succ']
  simp_rw [show ∀ i, 1 + (i + 1 + 1) = 3 + i from fun i => by omega]
  linarith only [initial hn, h₁, h₂, h₃, tail_sum hn n 3]

end

end Cslib.GameTheory.Debate.SAT
