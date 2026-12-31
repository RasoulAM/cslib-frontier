/-
Copyright (c) 2026 Samuel Schlesinger, Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Brandon Weeks
-/

module
-- upstream: candidate (Mathlib, `Mathlib/Algebra/Ring/GeomSum.lean`)

public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Geometric sums of composite length

`Cslib.ForMathlib.Finset.sum_range_mul_pow` factors a geometric sum with `a * b` terms into one
with `a` terms and one with `b` terms, over any semiring.
-/

public section

open Finset

namespace Cslib.ForMathlib.Finset

/-- A geometric sum with `a * b` terms is the product of the sum of the first `a` powers of `x`
and the sum of the first `b` powers of `x ^ a`. -/
theorem sum_range_mul_pow {R : Type*} [Semiring R] (x : R) (a b : ℕ) :
    ∑ j ∈ range (a * b), x ^ j = (∑ j ∈ range a, x ^ j) * ∑ j ∈ range b, (x ^ a) ^ j := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Nat.mul_succ, sum_range_add, ih, sum_range_succ _ b, mul_add, sum_mul _ _ (_ ^ b)]
    simp only [← pow_mul, ← pow_add, add_comm]

end Cslib.ForMathlib.Finset
