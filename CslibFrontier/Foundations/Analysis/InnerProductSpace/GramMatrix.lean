/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate (Mathlib, Mathlib/Analysis/InnerProductSpace/GramMatrix.lean)

public import CslibFrontier.Init
public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# The rank of a Gram matrix

The rank of the Gram matrix of finitely many vectors is the dimension of their span.
-/

public section

open Submodule
open scoped InnerProductSpace Matrix

namespace Cslib.ForMathlib.Matrix

variable {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- The rank of a Gram matrix is the dimension of the span of the vectors. -/
theorem rank_gram [Finite ι] (v : ι → E) :
    (Matrix.gram 𝕜 v).rank = Module.finrank 𝕜 (span 𝕜 (Set.range v)) := by
  have := Fintype.ofFinite ι
  -- the matrix and the map to the linear combinations of the vectors have the same kernel
  have hk : LinearMap.ker (Matrix.gram 𝕜 v).mulVecLin =
      LinearMap.ker (Fintype.linearCombination 𝕜 v) := by
    ext c
    rw [LinearMap.mem_ker, LinearMap.mem_ker, Matrix.mulVecLin_apply,
      Fintype.linearCombination_apply]
    have hi (i : ι) : (Matrix.gram 𝕜 v *ᵥ c) i = ⟪v i, ∑ j, c j • v j⟫_𝕜 := by
      simp [Matrix.mulVec, dotProduct, Matrix.gram_apply, inner_sum, inner_smul_right, mul_comm]
    constructor
    · intro h
      rw [← inner_self_eq_zero (𝕜 := 𝕜), sum_inner]
      exact Finset.sum_eq_zero fun i _ => by rw [inner_smul_left, ← hi, h]; simp
    · intro h; funext i; rw [hi, h, inner_zero_right]; rfl
  have h1 := (Matrix.gram 𝕜 v).mulVecLin.finrank_range_add_finrank_ker
  have h2 := (Fintype.linearCombination 𝕜 v).finrank_range_add_finrank_ker
  rw [hk] at h1
  rw [Fintype.range_linearCombination] at h2
  rw [← Matrix.finrank_range_mulVecLin]
  lia

end Cslib.ForMathlib.Matrix
