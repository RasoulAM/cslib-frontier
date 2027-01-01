/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate (Mathlib)

public import CslibFrontier.Init
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Ceiling Square-Root Balancing Bound

Low-fan-out balancing inequality for optimizing a natural-number parameter `P = ⌈√(b / a)⌉₊` in
`a * P + b / P` without touching the high-fan-in `Sqrt` hub.

## Main results

* `Cslib.ForMathlib.Real.balance_ceil_sqrt`: for `a > 0` and `b > 0`, `P = ⌈√(b / a)⌉₊` satisfies
  `1 ≤ P` and `a * P + b / P ≤ 2 * √(a * b) + a`.
-/

public section

namespace Cslib.ForMathlib.Real

/-- Ceiling square-root balancing bound: for positive reals `a` and `b`, setting
`P = ⌈√(b / a)⌉₊` gives `1 ≤ P` and `a * P + b / P ≤ 2 * √(a * b) + a`. -/
theorem balance_ceil_sqrt {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    let P : ℕ := ⌈Real.sqrt (b / a)⌉₊
    1 ≤ P ∧ a * (P : ℝ) + b / (P : ℝ) ≤ 2 * Real.sqrt (a * b) + a := by
  intro P
  set x : ℝ := Real.sqrt (b / a)
  have hx_pos : 0 < x := Real.sqrt_pos.mpr (div_pos hb ha)
  have hx_le : x ≤ (P : ℝ) := Nat.le_ceil x
  have hP_le : (P : ℝ) ≤ x + 1 := (Nat.ceil_lt_add_one hx_pos.le).le
  refine ⟨Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hx_pos).ne', ?_⟩
  have h1 : a * (P : ℝ) ≤ Real.sqrt (a * b) + a := by
    have heq : a * x = Real.sqrt (a * b) := calc
      a * x = Real.sqrt (a ^ 2) * Real.sqrt (b / a) := by rw [Real.sqrt_sq ha.le]
      _ = Real.sqrt (a ^ 2 * (b / a)) := (Real.sqrt_mul (sq_nonneg a) _).symm
      _ = Real.sqrt (a * b) := by
        congr 1
        field_simp [ha.ne']
    nlinarith
  have h2 : b / (P : ℝ) ≤ Real.sqrt (a * b) := by
    have heq : b / x = Real.sqrt (a * b) := calc
      b / x = Real.sqrt (b ^ 2) / Real.sqrt (b / a) := by rw [Real.sqrt_sq hb.le]
      _ = Real.sqrt (b ^ 2 / (b / a)) := (Real.sqrt_div (sq_nonneg b) _).symm
      _ = Real.sqrt (a * b) := by
        congr 1
        field_simp [ha.ne', hb.ne']
    exact (div_le_div_of_nonneg_left hb.le hx_pos hx_le).trans_eq heq
  linarith

end Cslib.ForMathlib.Real
