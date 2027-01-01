/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.BigOperators.Group.List.Defs
public import Mathlib.Algebra.Module.Defs
public import Mathlib.Data.Fintype.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-!
# Regrouping weighted list sums by finite index

A weighted list `(w, j) : R × ι` over a finite index type `ι` can be summed term-by-term as
`(terms.map fun t => t.1 • f t.2).sum`, or regrouped by summing the weights matching each index
`j : ι` first (`Cslib.ForMathlib.List.sum_map_smul_eq_sum_filter`).

## Main results

* `Cslib.ForMathlib.List.sum_map_smul_eq_sum_filter`: regroups a weighted list sum
  `(terms.map fun t => t.1 • f t.2).sum` into a finite sum over `j : ι` weighted by the filtered
  list sums of matching coefficients.
-/

public section

namespace Cslib.ForMathlib.List

open scoped BigOperators

/-- Regroup a weighted list sum `(terms.map fun t => t.1 • f t.2).sum` by index `j : ι`. -/
theorem sum_map_smul_eq_sum_filter {R M ι : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    [Fintype ι] [DecidableEq ι] (terms : List (R × ι)) (f : ι → M) :
    (terms.map fun t => t.1 • f t.2).sum =
      ∑ j : ι, (((terms.filter fun t => decide (t.2 = j)).map Prod.fst).sum) • f j := by
  induction terms with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.map_cons, List.sum_cons, List.filter_cons, ih]
    have hterm (j : ι) :
        (((if decide (hd.2 = j) = true then
          hd :: tl.filter fun t => decide (t.2 = j)
          else tl.filter fun t => decide (t.2 = j)).map Prod.fst).sum) • f j =
        (if hd.2 = j then hd.1 • f j else 0) +
          (((tl.filter fun t => decide (t.2 = j)).map Prod.fst).sum) • f j := by
      by_cases h : hd.2 = j <;> simp [h, add_smul]
    simp_rw [hterm, Finset.sum_add_distrib]
    simp

end Cslib.ForMathlib.List
