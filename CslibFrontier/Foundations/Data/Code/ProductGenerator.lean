/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.Code.ProductCode
public import Mathlib.LinearAlgebra.Matrix.Kronecker
import CslibFrontier.Foundations.LinearAlgebra.Matrix.KroneckerRank

/-!
# Generator matrices for product codes

Exercise 2.20 of [GuruswamiRudraSudan2025]. Each entry is a single product of
generator entries. The row-space identity also works for redundant generators.
-/

public section

namespace Cslib.Code

open Matrix Kronecker LinearMap

/-- Taking Kronecker products of generator matrices generates the full product code. -/
theorem range_vecMulLinear_kronecker {ι κ σ τ F : Type*} [Field F] [Fintype ι] [Fintype κ]
    [Finite σ] [Finite τ] (G : Matrix ι σ F) (H : Matrix κ τ F) :
    range (G ⊗ₖ H).vecMulLinear = productCode (range G.vecMulLinear) (range H.vecMulLinear) := by
  apply Submodule.eq_of_le_of_finrank_eq
  · rw [range_vecMulLinear, Submodule.span_le]
    rintro _ ⟨⟨i, j⟩, rfl⟩
    classical
    exact mul_mem_productCode (u := G i) (v := H j)
      ⟨Pi.single i 1, single_one_vecMul i G⟩ ⟨Pi.single j 1, single_one_vecMul j H⟩
  · rw [finrank_productCode]
    rw [range_vecMulLinear, finrank_span_range_row, rank_kronecker, range_vecMulLinear,
      finrank_span_range_row, range_vecMulLinear, finrank_span_range_row]

end Cslib.Code
