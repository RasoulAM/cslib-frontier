/-
Copyright (c) 2026 Edward Lockhart, Samuel Schlesinger, Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart, Samuel Schlesinger, Brandon Weeks
-/

module
-- upstream: candidate (Mathlib)

public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Module.BigOperators

/-!
# Weighted sums from matrix margins

An additive weight split between the row and column indices can be summed using only the
row and column sums of the coefficient matrix.

## Main results

* `Cslib.ForMathlib.Matrix.sum_smul_add_of_row_col_sums`: the finite-sum identity for
  prescribed row and column sums.
-/

public section

namespace Cslib.ForMathlib.Matrix

open Finset

/-- Summing a row weight plus a column weight against a coefficient matrix is the sum of
the weights against the corresponding margins. -/
theorem sum_smul_add_of_row_col_sums {ι κ R V : Type*} [Fintype ι] [Fintype κ]
    [Semiring R] [AddCommMonoid V] [Module R V] {M : ι → κ → R} {r : ι → R} {c : κ → R}
    (hrow : ∀ i, ∑ j, M i j = r i) (hcol : ∀ j, ∑ i, M i j = c j)
    (x : ι → V) (y : κ → V) :
    ∑ i, ∑ j, M i j • (x i + y j) = (∑ i, r i • x i) + ∑ j, c j • y j := by
  simp only [smul_add, sum_add_distrib]
  congr 1
  · exact sum_congr rfl fun i _ => by rw [← sum_smul, hrow]
  · rw [sum_comm]
    exact sum_congr rfl fun j _ => by rw [← sum_smul, hcol]

end Cslib.ForMathlib.Matrix
