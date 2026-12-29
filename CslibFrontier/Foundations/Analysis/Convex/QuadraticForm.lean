/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.Convex.Function
public import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Quadratic forms of positive semidefinite matrices are convex

`Cslib.ForMathlib.convexOn_dotProduct_mulVec`: for `P ⪰ 0` the function `x ↦ xᵀ P x` is convex. Its
sublevel sets are convex by `ConvexOn.convex_le`.
-/

public section

open Matrix

namespace Cslib.ForMathlib

/-- The quadratic form of a positive semidefinite matrix is convex. -/
theorem convexOn_dotProduct_mulVec {n : Type*} [Fintype n] {P : Matrix n n ℝ}
    (hP : P.PosSemidef) : ConvexOn ℝ Set.univ fun x : n → ℝ => x ⬝ᵥ P *ᵥ x := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  have h := hP.dotProduct_mulVec_nonneg (x - y)
  obtain rfl : b = 1 - a := by linarith
  simp only [star_trivial, mulVec_sub, dotProduct_sub, sub_dotProduct] at h
  simp only [mulVec_add, mulVec_smul, dotProduct_add, add_dotProduct, dotProduct_smul,
    smul_dotProduct, smul_eq_mul]
  nlinarith [mul_nonneg (mul_nonneg ha hb) h]

end Cslib.ForMathlib
