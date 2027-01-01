/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate (Mathlib)

public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Defs
public import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Scalar-Weighted Finite-Sum Commutation and `Fin` Averaging Bounds

General finite-sum utilities for pulling a scalar factor out of a weighted double sum
(`Cslib.ForMathlib.Finset.sum_mul_scalar_sum_comm`) and bounding the uniform average of a
`Fin (m + 1)`-indexed family by a uniform pointwise bound
(`Cslib.ForMathlib.Finset.inv_mul_sum_fin_le`).

## Main results

* `Cslib.ForMathlib.Finset.sum_mul_scalar_sum_comm`: swap a weighted outer sum with a scaled
  inner sum.
* `Cslib.ForMathlib.Finset.inv_mul_sum_fin_le`: average of `m + 1` real values bounded by `B`
  is at most `B`.
-/

public section

namespace Cslib.ForMathlib.Finset

open _root_.Finset

/-- Swap a weighted outer sum with a scaled inner sum. -/
theorem sum_mul_scalar_sum_comm {ι κ : Type*} [Fintype ι] [Fintype κ]
    (a : ι → ℝ) (c : ℝ) (f : ι → κ → ℝ) :
    (∑ i : ι, a i * (c * ∑ j : κ, f i j)) = c * ∑ j : κ, ∑ i : ι, a i * f i j := by
  calc (∑ i : ι, a i * (c * ∑ j : κ, f i j))
      = ∑ i : ι, ∑ j : κ, c * (a i * f i j) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring
    _ = ∑ j : κ, ∑ i : ι, c * (a i * f i j) := Finset.sum_comm
    _ = c * ∑ j : κ, ∑ i : ι, a i * f i j := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => (Finset.mul_sum _ _ _).symm

/-- Average of `m + 1` real values bounded by `B` is at most `B`. -/
theorem inv_mul_sum_fin_le (m : ℕ) (f : Fin (m + 1) → ℝ) {B : ℝ} (h : ∀ a, f a ≤ B) :
    ((m + 1 : ℕ) : ℝ)⁻¹ * ∑ a : Fin (m + 1), f a ≤ B :=
  calc ((m + 1 : ℕ) : ℝ)⁻¹ * ∑ a : Fin (m + 1), f a
      ≤ ((m + 1 : ℕ) : ℝ)⁻¹ * ∑ _a : Fin (m + 1), B := by
        gcongr with a
        exact h a
    _ = B := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
          inv_mul_cancel₀ (by positivity), one_mul]

end Cslib.ForMathlib.Finset
