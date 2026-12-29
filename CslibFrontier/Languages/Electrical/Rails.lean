/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.Normed.Module.Basic

/-!
# Supply rails

`Cslib.Electrical.Rails` describes a clamp by two voltages and a conductance, and `Rails.current` is
its law: no current between the rails, then a finite conductance. The law is Lipschitz, and it is
nondecreasing for rails that `Rails.check` accepts. Other clamp laws with the same rails are
possible; the statements that use `Rails` say which laws they cover.
-/

public section

open scoped NNReal

namespace Cslib.Electrical

/-- Supply rails: a clamp that carries no current between the voltages `lo` and `hi` and has the
conductance `conductance` beyond them. -/
structure Rails where
  /-- The lower rail, in volts. -/
  lo : ℚ
  /-- The upper rail, in volts. -/
  hi : ℚ
  /-- The conductance beyond the rails, in siemens. -/
  conductance : ℚ
  deriving DecidableEq, Repr

namespace Rails

variable (R : Rails)

/-- The rails are in order and conduct. -/
@[expose] def check : Bool := R.lo < R.hi && 0 < R.conductance

/-- The current of the clamp at the voltage `v`, over the rationals or the reals. -/
@[expose] def current {K : Type*} [Field K] [LinearOrder K] (v : K) : K :=
  R.conductance * (max (v - R.hi) 0 + min (v - R.lo) 0)

variable {R}

/-- The two readings of `current` agree. -/
theorem current_ratCast (v : ℚ) : R.current (v : ℝ) = (R.current v : ℚ) := by
  simp [current]

/-- Accepted rails have a positive conductance. -/
theorem conductance_pos (h : R.check = true) : (0 : ℝ) < R.conductance := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
  exact_mod_cast h.2

/-- The law of the rails is nondecreasing. -/
theorem monotone_current (h : R.check = true) : Monotone (R.current (K := ℝ)) := fun a b hab =>
  mul_le_mul_of_nonneg_left (add_le_add (max_le_max_right _ (by linarith))
    (min_le_min_right _ (by linarith))) (conductance_pos h).le

/-- No current between the rails. -/
theorem current_eq_zero {v : ℝ} (hl : R.lo ≤ v) (hh : v ≤ R.hi) : R.current v = 0 := by
  rw [current, max_eq_right (by linarith), min_eq_right (by linarith), add_zero, mul_zero]

variable (R) in
/-- The law of the rails is Lipschitz. -/
theorem lipschitzWith_current :
    LipschitzWith (‖(R.conductance : ℝ)‖₊ * 2) (R.current (K := ℝ)) := by
  have h (a : ℝ) : LipschitzWith 1 fun v : ℝ => v - a :=
    LipschitzWith.of_dist_le_mul fun x y => by simp
  rw [← one_add_one_eq_two]
  exact (lipschitzWith_smul (R.conductance : ℝ)).comp
    (((h _).max_const 0).add ((h _).min_const 0))

end Rails

end Cslib.Electrical
