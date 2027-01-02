/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate (Mathlib, `Mathlib/Data/ENat/Basic.lean`)

public import CslibFrontier.Init
public import Mathlib.Data.ENat.Basic
import Mathlib.Order.SuccPred.ENat

/-!
# The greatest natural number below an extended natural number

This turns a family of lower-bound tests `d ≤ m` for `m : ℕ∞` into the description of `m` as the
largest natural number that passes the test.

## Main results

* `Cslib.ForMathlib.ENat.isGreatest_setOf_natCast_le_iff`: `d` is the greatest natural number
  with `d ≤ m` iff `m = d`.
-/

public section

namespace Cslib.ForMathlib.ENat

/-- A natural number is the greatest one below `m : ℕ∞` iff it equals `m`. -/
theorem isGreatest_setOf_natCast_le_iff {m : ℕ∞} {d : ℕ} :
    IsGreatest {e : ℕ | (e : ℕ∞) ≤ m} d ↔ m = d := by
  refine ⟨fun h => le_antisymm ?_ h.1, ?_⟩
  · by_contra! hlt
    have hd : ((d + 1 : ℕ) : ℕ∞) ≤ m := by
      exact_mod_cast ENat.natCast_add_one_le_iff.mpr hlt
    exact (h.2 hd).not_gt d.lt_succ_self
  · rintro rfl
    exact ⟨le_refl (d : ℕ∞), fun e (he : (e : ℕ∞) ≤ d) => ENat.natCast_le_natCast.mp he⟩

end Cslib.ForMathlib.ENat
