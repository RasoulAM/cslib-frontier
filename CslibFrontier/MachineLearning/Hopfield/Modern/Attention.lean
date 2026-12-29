/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Will Oursler
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.MachineLearning.Hopfield.Modern.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.Mul

/-!
# Modern continuous Hopfield update as Transformer attention

Identifies the batched modern continuous Hopfield update, right-multiplied by a value projection
`W_V`, with scaled dot-product attention for factored values `V = Y * W_K * W_V`
([Ramsauer2021, Section 2, Eq. (10) and Appendix A.4]), stated over arbitrary index types with
`[Fintype]` on the four summed dimensions `ιN`, `ιY`, `ιR`, and `ιK`.

## Main results

* `Cslib.MachineLearning.Hopfield.Modern.batchedUpdate_eq_attention`: matrix identity equating
  the stacked-row Hopfield update right-multiplied by `W_V`, at any inverse temperature `β` (in
  particular `β = 1 / √|ιK|` for nonempty `ιK`), with `rowSoftmax (β • (Q * Kᵀ)) * V` and
  `rowSoftmax (β • (R * W_Q * W_Kᵀ * Yᵀ)) * (Y * W_K * W_V)`, where `rowSoftmax` applies `softmax`
  to each row.

## References

* [H. Ramsauer et al., *Hopfield Networks is All You Need*][Ramsauer2021], Section 2 (Eq. (10)) and
  Appendix A.4.
-/

public section

namespace Cslib.MachineLearning.Hopfield.Modern

open Cslib.ForMathlib (softmax)
open scoped Matrix RealInnerProductSpace

/-- **Transformer attention identity** ([Ramsauer2021, Section 2, Eq. (10); Appendix A.4]): for
stored row-patterns `Y`, query row-patterns `R`, projections `W_K`, `W_Q`, `W_V`, and
`K = Y * W_K`, `Q = R * W_Q`, `V = Y * W_K * W_V`, stacking the Hopfield updates `update β X (ξ s)`
as rows and right-multiplying by `W_V` at any inverse temperature `β` (in particular
`β = 1 / √|ιK|` for nonempty `ιK`) equals both `rowSoftmax (β • (Q * Kᵀ)) * V` and
`rowSoftmax (β • (R * W_Q * W_Kᵀ * Yᵀ)) * (Y * W_K * W_V)`, where `rowSoftmax` applies `softmax`
to each row. -/
theorem batchedUpdate_eq_attention {ιS ιN ιY ιR ιK ιV : Type*}
    [Fintype ιN] [Fintype ιY] [Fintype ιR] [Fintype ιK]
    (β : ℝ) (Y : Matrix ιN ιY ℝ) (R : Matrix ιS ιR ℝ)
    (W_K : Matrix ιY ιK ℝ) (W_Q : Matrix ιR ιK ℝ) (W_V : Matrix ιK ιV ℝ) :
    let K : Matrix ιN ιK ℝ := Y * W_K
    let Q : Matrix ιS ιK ℝ := R * W_Q
    let V : Matrix ιN ιV ℝ := Y * W_K * W_V
    let X : ιN → EuclideanSpace ℝ ιK := fun i => WithLp.toLp 2 (K i)
    let ξ : ιS → EuclideanSpace ℝ ιK := fun s => WithLp.toLp 2 (Q s)
    let rowSoftmax : Matrix ιS ιN ℝ → Matrix ιS ιN ℝ :=
      fun A => Matrix.of fun s i => softmax (A s) i
    (Matrix.of fun s k => (update β X (ξ s)).ofLp k) * W_V = rowSoftmax (β • (Q * Kᵀ)) * V ∧
      rowSoftmax (β • (Q * Kᵀ)) * V =
        rowSoftmax (β • (R * W_Q * W_Kᵀ * Yᵀ)) * (Y * W_K * W_V) := by
  intro K Q V X ξ rowSoftmax
  refine ⟨?_, ?_⟩
  · have hrow : (Matrix.of fun s k => (update β X (ξ s)).ofLp k) =
        rowSoftmax (β • (Q * Kᵀ)) * K := by
      ext s k
      have hinner : (β • fun j : ιN => ⟪X j, ξ s⟫) = (β • (Q * Kᵀ)) s := by
        ext j
        simp only [Pi.smul_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
          Matrix.transpose_apply, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, X, ξ]
      simp only [Matrix.of_apply, update_def, WithLp.ofLp_sum, WithLp.ofLp_smul,
        Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.mul_apply, rowSoftmax,
        hinner, X]
    rw [hrow, Matrix.mul_assoc]
  · have hQK : Q * Kᵀ = R * W_Q * W_Kᵀ * Yᵀ := by
      dsimp only [Q, K]
      rw [Matrix.transpose_mul, Matrix.mul_assoc (R * W_Q)]
    rw [hQK]

end Cslib.MachineLearning.Hopfield.Modern
