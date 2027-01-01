/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Basic.ENNReal.Operations

/-!
# Absorption by addition in the extended nonnegative reals

Equality in an additive information bound can arise from an infinite first term.
-/

public section

open scoped ENNReal

namespace Cslib.ForMathlib.ENNReal

/-- Adding a term leaves the first term unchanged exactly at infinity or for a zero increment. -/
theorem add_eq_self_iff (a b : ℝ≥0∞) : a + b = a ↔ a = ⊤ ∨ b = 0 := by
  by_cases h : a = ⊤
  · simp [h]
  simpa only [add_zero, h, false_or] using (_root_.ENNReal.add_right_inj h (b := b) (c := 0))

end Cslib.ForMathlib.ENNReal
