/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate (Mathlib, `Mathlib/Data/Nat/Log.lean`)

public import CslibFrontier.Init
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Log

import CslibFrontier.Tactic.LinarithCast
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Real dyadic bounds from `Nat.clog 2`

Real-valued upper bounds converting `Nat.clog 2` bit-width choices into inverse-power error
budgets without adding `ℝ` dependencies to pure-`ℕ` logarithm modules.

## Main results

* `Cslib.ForMathlib.Real.div_two_pow_clog_le`: `a / 2 ^ ⌈log₂ (c * a * p + 1)⌉ ≤ 1 / (c * p)`.
* `Cslib.ForMathlib.Real.half_pow_add_mul_clog_le`:
  `(1 / 2) ^ (a + b * ⌈log₂ U⌉) ≤ 1 / (2 ^ a * U ^ b)` for `1 ≤ U`.
-/

public section

namespace Cslib.ForMathlib.Real

/-- Setting bit-width `Nat.clog 2 (c * a * p + 1)` (for `0 < c`, `0 < p`) bounds
`a / 2 ^ width ≤ 1 / (c * p)`. -/
theorem div_two_pow_clog_le (c a : ℕ) {p : ℕ} (hc : 0 < c) (hp : 0 < p) :
    (a : ℝ) / (2 : ℝ) ^ Nat.clog 2 (c * a * p + 1) ≤ 1 / ((c : ℝ) * (p : ℝ)) := by
  have hle : a * (c * p) ≤ 2 ^ Nat.clog 2 (c * a * p + 1) := by
    rw [show a * (c * p) = c * a * p by ring]
    exact (Nat.le_succ _).trans (Nat.le_pow_clog Nat.one_lt_two _)
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  cast_linarith [hle]

/-- Power-of-two ceiling bound `(1 / 2) ^ (a + b * ⌈log₂ U⌉) ≤ 1 / (2 ^ a * U ^ b)` for
`1 ≤ U`. -/
theorem half_pow_add_mul_clog_le {U : ℕ} (hU : 1 ≤ U) (a b : ℕ) :
    (1 / 2 : ℝ) ^ (a + b * Nat.clog 2 U) ≤ 1 / ((2 : ℝ) ^ a * (U : ℝ) ^ b) := by
  have hpow : 2 ^ a * U ^ b ≤ 2 ^ (a + b * Nat.clog 2 U) := by
    rw [pow_add, mul_comm b, pow_mul]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_pow_clog Nat.one_lt_two U) b)
  rw [one_div_pow]
  exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hpow)

end Cslib.ForMathlib.Real
