/-
Copyright (c) 2026 Karn Seth, Olivia Daniels, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Olivia Daniels, Phillipp Schoppmann
-/

module
-- upstream: candidate (Mathlib, `Mathlib/Data/Nat/Basic.lean`)

public import CslibFrontier.Init

/-!
# Power bound on sums of natural numbers

Provides the elementary binomial-splitting bound `(x + y) ^ m ≤ 2 ^ m * (x ^ m + y ^ m)` on `ℕ`
in a standalone `Foundations` leaf module so both complexity and cryptographic padding bounds can
share it without cross-topic coupling.

## Main results

* `Cslib.ForMathlib.Nat.add_pow_le_two_pow_mul`: `(x + y) ^ m ≤ 2 ^ m * (x ^ m + y ^ m)`.
-/

public section

namespace Cslib.ForMathlib.Nat

/-- `(x + y) ^ m ≤ 2 ^ m * (x ^ m + y ^ m)`. -/
theorem add_pow_le_two_pow_mul (x y m : ℕ) : (x + y) ^ m ≤ 2 ^ m * (x ^ m + y ^ m) := by
  rcases le_total x y with hxy | hyx
  · exact ((Nat.pow_le_pow_left (by omega : x + y ≤ 2 * y) m).trans_eq
      (Nat.mul_pow 2 y m)).trans (Nat.mul_le_mul_left _ (Nat.le_add_left _ _))
  · exact ((Nat.pow_le_pow_left (by omega : x + y ≤ 2 * x) m).trans_eq
      (Nat.mul_pow 2 x m)).trans (Nat.mul_le_mul_left _ (Nat.le_add_right _ _))

end Cslib.ForMathlib.Nat

end
