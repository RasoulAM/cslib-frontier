/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Data.ZMod.Defs
public import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Data.ZMod.Basic

/-!
# Divisors of `q ^ l - 1` and the order of `q`

A number `N` divides `q ^ l - 1` exactly when the multiplicative order of `q` modulo `N` divides
`l`. Subtraction is truncated, which is harmless since `q` is positive.

## Main results

* `Cslib.ForMathlib.ZMod.dvd_pow_sub_one_iff`: `N ∣ q ^ l - 1 ↔ orderOf (q : ZMod N) ∣ l`.
-/

public section

namespace Cslib.ForMathlib.ZMod

/-- The exponents `l` with `N ∣ q ^ l - 1` are the multiples of the order of `q` modulo `N`. -/
theorem dvd_pow_sub_one_iff {q N l : ℕ} (hq : 0 < q) :
    N ∣ q ^ l - 1 ↔ orderOf (q : ZMod N) ∣ l := by
  rw [orderOf_dvd_iff_pow_eq_one, ← ZMod.natCast_eq_zero_iff, Nat.cast_sub (Nat.one_le_pow l q hq),
    Nat.cast_pow, Nat.cast_one, sub_eq_zero]

end Cslib.ForMathlib.ZMod
