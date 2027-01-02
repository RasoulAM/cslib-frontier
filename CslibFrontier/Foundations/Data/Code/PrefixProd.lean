/-
Copyright (c) 2026 Brandon Weeks, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Intervals

/-!
# Prefix products of locator differences

Shared prefix-product scan `Cslib.Code.fillPrefix` used by systematic Reed-Solomon encoding
and direct erasure-and-error recovery to compute all `(|U| - 1)`-factor locator products in
linear time per evaluation point.

## Main definitions

* `Cslib.Code.fillPrefix`: tail-recursive prefix scan writing `cur * ∏ s ∈ Ico r i, (y - u[s])`
  into each output slot `r ≤ i < outPar`.

## Main results

* `Cslib.Code.fillPrefix_getElem`: exact coordinate invariant for `Cslib.Code.fillPrefix`.
-/

public section

namespace Cslib.Code

/-- Write prefix products `cur * ∏ s ∈ Ico r i, (y - u[s])` into `pref[i]` for `r ≤ i < outPar`,
leaving entries below `r` untouched. -/
def fillPrefix {F : Type*} [Sub F] [Mul F] {par outPar : ℕ} (hle : outPar ≤ par)
    (u : Vector F par) (y : F) (r : ℕ) (cur : F) (pref : Vector F outPar) :
    Vector F outPar :=
  if h : r < outPar then
    fillPrefix hle u y (r + 1) (cur * (y - u[r]'(Nat.lt_of_lt_of_le h hle))) (pref.set r cur)
  else pref
termination_by outPar - r

/-- Entry `i < outPar` after `fillPrefix` holds `cur * ∏ s ∈ Ico r i, (y - u[s]?.getD 0)` when
`r ≤ i`, and remains `pref[i]` when `i < r`. -/
theorem fillPrefix_getElem {F : Type*} [CommMonoid F] [Zero F] [Sub F] {par outPar : ℕ}
    (hle : outPar ≤ par) (u : Vector F par) (y : F) (r : ℕ) (cur : F)
    (pref : Vector F outPar) (i : ℕ) (hi : i < outPar) :
    (fillPrefix hle u y r cur pref)[i] =
      if r ≤ i then cur * ∏ s ∈ Finset.Ico r i, (y - u[s]?.getD 0) else pref[i] := by
  fun_induction fillPrefix with
  | case1 r cur pref h ih =>
    rw [ih, Vector.getElem_set]
    rcases lt_trichotomy r i with hlt | rfl | hgt
    · rw [ite_eq_left (Nat.succ_le_of_lt hlt), ite_eq_left hlt.le,
        Finset.prod_eq_prod_Ico_succ_bot hlt,
        Vector.getElem?_eq_getElem (Nat.lt_of_lt_of_le h hle), Option.getD_some, mul_assoc]
    · simp
    · simp [hgt.ne', hgt.not_ge, Nat.not_le.mpr (Nat.lt_succ_of_lt hgt)]
  | case2 r cur pref h => rw [ite_eq_right (by omega)]

end Cslib.Code
