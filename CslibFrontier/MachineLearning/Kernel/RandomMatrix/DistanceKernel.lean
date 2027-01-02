/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Will Oursler
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.MachineLearning.Kernel.RandomMatrix.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Matrix.Spectrum
import CslibFrontier.Foundations.LinearAlgebra.Matrix.CauchyInterlacing
import CslibFrontier.Foundations.LinearAlgebra.Matrix.EuclideanOpNorm
import CslibFrontier.Foundations.LinearAlgebra.Matrix.HadamardRank
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Nonlinear Kernel Random Matrices: Deterministic Euclidean-Distance Kernel Linearization

Deterministic algebraic linearization, low-rank bulk decomposition, centering reduction, Taylor
remainder `L²` operator-norm bound, and Weyl eigenvalue perturbation for high-dimensional
Euclidean-distance kernel matrices `M_{ij} = f(‖x_i - x_j‖₂² / p)`, following [ElKaroui2010]
(background framing only; no specific theorem number or locator claimed).

## Scope

Deterministic finite-`(n, p)` core layer on top of
`CslibFrontier.MachineLearning.Kernel.RandomMatrix.Basic` (probabilistic concentration tails and
limiting empirical spectral distribution convergence are out of scope):

1. **Definitions and symmetry**: `scaledGramMat`, `scaledGramOffDiag`, `distKernelMat`,
   `normFluctVec`, `distLinVec`, `distBulkMat`, `distLinMat`, and `distTaylorRem`.
2. **Low-rank bulk decomposition, centering reduction, and spike norm**:
   `distLinMat_eq_compact`, `rank_distLinMat_sub_bulk_le_three` (rank `≤ 3`),
   `centeredMat_distLinMat_eq`, `rank_centeredMat_distLinMat_sub_bulk_le_one` (double centering
   annihilates all `1`-coupled terms, reducing rank `≤ 3` to `≤ 1`), and
   `l2_opNorm_quad_ones_term`.
3. **Error decomposition, `L²` operator-norm bound, and Weyl perturbation**:
   `distKernelMat_sub_distLinMat_eq`, `l2_opNorm_distTaylorRem_le`,
   `l2_opNorm_distKernelMat_sub_distLinMat_le`, and
   `abs_eigenvalues_distKernelMat_sub_distLinMat_le`.

## References

* [N. El Karoui, *The spectrum of kernel random matrices*][ElKaroui2010]
-/

public noncomputable section

namespace Cslib.MachineLearning.Kernel.RandomMatrix

open Matrix Finset
open scoped BigOperators Matrix.Norms.L2Operator RealInnerProductSpace

/-! ### Part 1: Scaled Gram, distance kernel, and linearized matrix definitions -/

section Definitions

/-- Scaled `n × n` Gram matrix `G_{ij} = (x_i ⬝ᵥ x_j) / p`. Intended for `0 < p`; at `p = 0`
returns the zero matrix. -/
def scaledGramMat {n p : ℕ} (x : Fin n → Fin p → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => (x i ⬝ᵥ x j) / (p : ℝ)

/-- Off-diagonal part of `scaledGramMat`: `(x_i ⬝ᵥ x_j) / p` for `i ≠ j` and `0` on the diagonal.
Intended for `0 < p`; at `p = 0` returns the zero matrix. -/
def scaledGramOffDiag {n p : ℕ} (x : Fin n → Fin p → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  kernelMatZeroDiag (fun u v => (u ⬝ᵥ v) / (p : ℝ)) x

/-- Full-diagonal `n × n` Euclidean-distance kernel matrix
`M_{ij} = f ((∑ a, (x i a - x j a) ^ 2) / p)`. Intended for `0 < p`; at `p = 0`, every entry
equals `f 0`. -/
def distKernelMat {n p : ℕ} (f : ℝ → ℝ) (x : Fin n → Fin p → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => f ((∑ a : Fin p, (x i a - x j a) ^ 2) / (p : ℝ))

/-- Centered squared-norm fluctuation vector `ψ_i = (x_i ⬝ᵥ x_i) / p - normTrace Γ`. Intended for
`0 < p` and PSD `Γ`; at `p = 0` returns `0`. -/
def normFluctVec {n p : ℕ} (Γ : Matrix (Fin p) (Fin p) ℝ)
    (x : Fin n → Fin p → ℝ) : Fin n → ℝ :=
  fun i => (x i ⬝ᵥ x i) / (p : ℝ) - normTrace Γ

/-- Combined rank-two fluctuation vector
`v_i = f'(2 τ_p) ψ_i + (f''(2 τ_p) / 2) ψ_i²`, where `τ_p = normTrace Γ` and
`ψ = normFluctVec Γ x`. -/
def distLinVec {n p : ℕ} (f : ℝ → ℝ) (Γ : Matrix (Fin p) (Fin p) ℝ)
    (x : Fin n → Fin p → ℝ) : Fin n → ℝ :=
  let τ := normTrace Γ
  let ψ := normFluctVec Γ x
  fun i => deriv f (2 * τ) * ψ i + iteratedDeriv 2 f (2 * τ) / 2 * ψ i ^ 2

/-- Bulk (affine-in-Gram) part of the Euclidean-distance kernel linearization at trace parameter
`τ`: `(f 0 - f (2 τ) + 2 τ f'(2 τ)) I_n + (-2 f'(2 τ)) G`. -/
def distBulkMat {n p : ℕ} (f : ℝ → ℝ) (τ : ℝ)
    (x : Fin n → Fin p → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  (f 0 - f (2 * τ) + 2 * τ * deriv f (2 * τ)) • (1 : Matrix (Fin n) (Fin n) ℝ) +
    (-2 * deriv f (2 * τ)) • scaledGramMat x

/-- Linearized `n × n` Euclidean-distance kernel matrix
`M̃ = (f(2 τ_p) + 2 f''(2 τ_p) s_p) 11ᵀ + f'(2 τ_p) (ψ 1ᵀ + 1 ψᵀ)`
`    + (f''(2 τ_p) / 2) (ψ² 1ᵀ + 1 (ψ²)ᵀ + 2 ψ ψᵀ) + (-2 f'(2 τ_p)) G`
`    + (f(0) - f(2 τ_p) + 2 τ_p f'(2 τ_p)) I_n`,
where `τ_p = normTrace Γ`, `s_p = normTraceSq Γ`, `ψ = normFluctVec Γ x`, and
`G = scaledGramMat x`, following [ElKaroui2010]. -/
def distLinMat {n p : ℕ} (f : ℝ → ℝ) (Γ : Matrix (Fin p) (Fin p) ℝ)
    (x : Fin n → Fin p → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  let τ := normTrace Γ
  let s := normTraceSq Γ
  let ψ := normFluctVec Γ x
  let ψ2 : Fin n → ℝ := fun i => ψ i ^ 2
  let one : Fin n → ℝ := fun _ => 1
  (f (2 * τ) + 2 * iteratedDeriv 2 f (2 * τ) * s) • onesMat n +
    deriv f (2 * τ) • (Matrix.vecMulVec ψ one + Matrix.vecMulVec one ψ) +
    (iteratedDeriv 2 f (2 * τ) / 2) •
      (Matrix.vecMulVec ψ2 one + Matrix.vecMulVec one ψ2 + (2 : ℝ) • Matrix.vecMulVec ψ ψ) +
    (-2 * deriv f (2 * τ)) • scaledGramMat x +
    (f 0 - f (2 * τ) + 2 * τ * deriv f (2 * τ)) • (1 : Matrix (Fin n) (Fin n) ℝ)

/-- Off-diagonal third-order Taylor remainder matrix of `distKernelMat f x` around
`2 * normTrace Γ`: `0` on the diagonal and
`f (‖x_i - x_j‖₂² / p) - (f (2 τ_p) + f'(2 τ_p) u_{ij} + (f''(2 τ_p) / 2) u_{ij}²)` off the
diagonal, where `u_{ij} = ‖x_i - x_j‖₂² / p - 2 τ_p`. -/
def distTaylorRem {n p : ℕ} (f : ℝ → ℝ) (Γ : Matrix (Fin p) (Fin p) ℝ)
    (x : Fin n → Fin p → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  let τ := normTrace Γ
  Matrix.of fun i j =>
    if i = j then 0
    else
      let u := (∑ a : Fin p, (x i a - x j a) ^ 2) / (p : ℝ) - 2 * τ
      f ((∑ a : Fin p, (x i a - x j a) ^ 2) / (p : ℝ)) -
        (f (2 * τ) + deriv f (2 * τ) * u + iteratedDeriv 2 f (2 * τ) / 2 * u ^ 2)

@[simp]
theorem scaledGramMat_apply {n p : ℕ} (x : Fin n → Fin p → ℝ) (i j : Fin n) :
    scaledGramMat x i j = (x i ⬝ᵥ x j) / (p : ℝ) := by
  rw [scaledGramMat, Matrix.of_apply]

@[simp]
theorem scaledGramOffDiag_apply {n p : ℕ} (x : Fin n → Fin p → ℝ) (i j : Fin n) :
    scaledGramOffDiag x i j = if i = j then 0 else (x i ⬝ᵥ x j) / (p : ℝ) := by
  rw [scaledGramOffDiag, kernelMatZeroDiag_apply]

@[simp]
theorem distKernelMat_apply {n p : ℕ} (f : ℝ → ℝ) (x : Fin n → Fin p → ℝ) (i j : Fin n) :
    distKernelMat f x i j = f ((∑ a : Fin p, (x i a - x j a) ^ 2) / (p : ℝ)) := by
  rw [distKernelMat, Matrix.of_apply]

@[simp]
theorem normFluctVec_apply {n p : ℕ} (Γ : Matrix (Fin p) (Fin p) ℝ)
    (x : Fin n → Fin p → ℝ) (i : Fin n) :
    normFluctVec Γ x i = (x i ⬝ᵥ x i) / (p : ℝ) - normTrace Γ := by
  rw [normFluctVec]

@[simp]
theorem distLinVec_apply {n p : ℕ} (f : ℝ → ℝ) (Γ : Matrix (Fin p) (Fin p) ℝ)
    (x : Fin n → Fin p → ℝ) (i : Fin n) :
    distLinVec f Γ x i =
      deriv f (2 * normTrace Γ) * normFluctVec Γ x i +
        iteratedDeriv 2 f (2 * normTrace Γ) / 2 * normFluctVec Γ x i ^ 2 := by
  rw [distLinVec]

theorem distBulkMat_def {n p : ℕ} (f : ℝ → ℝ) (τ : ℝ) (x : Fin n → Fin p → ℝ) :
    distBulkMat f τ x =
      (f 0 - f (2 * τ) + 2 * τ * deriv f (2 * τ)) • (1 : Matrix (Fin n) (Fin n) ℝ) +
        (-2 * deriv f (2 * τ)) • scaledGramMat x := by
  rw [distBulkMat]

theorem distLinMat_def {n p : ℕ} (f : ℝ → ℝ) (Γ : Matrix (Fin p) (Fin p) ℝ)
    (x : Fin n → Fin p → ℝ) :
    let τ := normTrace Γ
    let s := normTraceSq Γ
    let ψ := normFluctVec Γ x
    let ψ2 : Fin n → ℝ := fun i => ψ i ^ 2
    let one : Fin n → ℝ := fun _ => 1
    distLinMat f Γ x =
      (f (2 * τ) + 2 * iteratedDeriv 2 f (2 * τ) * s) • onesMat n +
        deriv f (2 * τ) • (Matrix.vecMulVec ψ one + Matrix.vecMulVec one ψ) +
        (iteratedDeriv 2 f (2 * τ) / 2) •
          (Matrix.vecMulVec ψ2 one + Matrix.vecMulVec one ψ2 + (2 : ℝ) • Matrix.vecMulVec ψ ψ) +
        (-2 * deriv f (2 * τ)) • scaledGramMat x +
        (f 0 - f (2 * τ) + 2 * τ * deriv f (2 * τ)) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
  rw [distLinMat]

@[simp]
theorem distTaylorRem_apply {n p : ℕ} (f : ℝ → ℝ) (Γ : Matrix (Fin p) (Fin p) ℝ)
    (x : Fin n → Fin p → ℝ) (i j : Fin n) :
    distTaylorRem f Γ x i j =
      if i = j then 0
      else
        let τ := normTrace Γ
        let u := (∑ a : Fin p, (x i a - x j a) ^ 2) / (p : ℝ) - 2 * τ
        f ((∑ a : Fin p, (x i a - x j a) ^ 2) / (p : ℝ)) -
          (f (2 * τ) + deriv f (2 * τ) * u + iteratedDeriv 2 f (2 * τ) / 2 * u ^ 2) := by
  rw [distTaylorRem, Matrix.of_apply]

theorem isHermitian_scaledGramMat {n p : ℕ} (x : Fin n → Fin p → ℝ) :
    (scaledGramMat x).IsHermitian := by
  ext i j
  simp [Matrix.conjTranspose_apply, dotProduct_comm]

theorem isHermitian_distKernelMat {n p : ℕ} (f : ℝ → ℝ) (x : Fin n → Fin p → ℝ) :
    (distKernelMat f x).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, distKernelMat_apply, star_trivial]
  congr 2
  refine Finset.sum_congr rfl fun a _ => ?_
  ring

theorem isHermitian_distBulkMat {n p : ℕ} (f : ℝ → ℝ) (τ : ℝ) (x : Fin n → Fin p → ℝ) :
    (distBulkMat f τ x).IsHermitian := by
  rw [distBulkMat_def]
  exact (Matrix.isHermitian_one.smul (IsSelfAdjoint.all _)).add
    ((isHermitian_scaledGramMat x).smul (IsSelfAdjoint.all _))

theorem isHermitian_distLinMat {n p : ℕ} (f : ℝ → ℝ) (Γ : Matrix (Fin p) (Fin p) ℝ)
    (x : Fin n → Fin p → ℝ) : (distLinMat f Γ x).IsHermitian := by
  ext i j
  have hG : scaledGramMat x j i = scaledGramMat x i j := by
    simp [dotProduct_comm]
  have h1 : (1 : Matrix (Fin n) (Fin n) ℝ) j i = (1 : Matrix (Fin n) (Fin n) ℝ) i j := by
    by_cases hij : i = j
    · subst hij
      rfl
    · rw [Matrix.one_apply_ne hij, Matrix.one_apply_ne (Ne.symm hij)]
  simp only [Matrix.conjTranspose_apply, star_trivial, distLinMat_def, Matrix.add_apply,
    Matrix.smul_apply, Matrix.vecMulVec_apply, onesMat_apply, smul_eq_mul, mul_one, one_mul,
    hG, h1]
  ring

end Definitions

/-! ### Part 2: Low-rank bulk decomposition, centering reduction, and spike norm -/

section LowRankAndCentering

/-- Compact form of `distLinMat` separating the bulk matrix and three rank-at-most-one outer
products. -/
theorem distLinMat_eq_compact {n p : ℕ} (f : ℝ → ℝ) (Γ : Matrix (Fin p) (Fin p) ℝ)
    (x : Fin n → Fin p → ℝ) :
    let τ := normTrace Γ
    let c₀ := f (2 * τ) + 2 * iteratedDeriv 2 f (2 * τ) * normTraceSq Γ
    let v := distLinVec f Γ x
    let ψ := normFluctVec Γ x
    let one : Fin n → ℝ := fun _ => 1
    distLinMat f Γ x =
      distBulkMat f τ x +
        (Matrix.vecMulVec (fun i => c₀ + v i) one + Matrix.vecMulVec one v +
          iteratedDeriv 2 f (2 * τ) • Matrix.vecMulVec ψ ψ) := by
  ext i j
  simp only [distLinMat_def, distBulkMat_def, distLinVec_apply, Matrix.add_apply,
    Matrix.smul_apply, Matrix.vecMulVec_apply, onesMat_apply, smul_eq_mul, mul_one, one_mul]
  ring

/-- `distLinMat f Γ x` differs from `distBulkMat f (normTrace Γ) x` by a perturbation of rank at
most `3`. -/
theorem rank_distLinMat_sub_bulk_le_three {n p : ℕ} (f : ℝ → ℝ)
    (Γ : Matrix (Fin p) (Fin p) ℝ) (x : Fin n → Fin p → ℝ) :
    (distLinMat f Γ x - distBulkMat f (normTrace Γ) x).rank ≤ 3 := by
  set τ := normTrace Γ
  set c₀ := f (2 * τ) + 2 * iteratedDeriv 2 f (2 * τ) * normTraceSq Γ
  set v := distLinVec f Γ x
  set ψ := normFluctVec Γ x
  set one : Fin n → ℝ := fun _ => 1
  rw [distLinMat_eq_compact f Γ x, add_sub_cancel_left]
  have h1 := Cslib.ForMathlib.Matrix.rank_add_le
    (Matrix.vecMulVec (fun i => c₀ + v i) one + Matrix.vecMulVec one v)
    (iteratedDeriv 2 f (2 * τ) • Matrix.vecMulVec ψ ψ)
  have h2 := Cslib.ForMathlib.Matrix.rank_add_le
    (Matrix.vecMulVec (fun i => c₀ + v i) one) (Matrix.vecMulVec one v)
  have hr1 : (Matrix.vecMulVec (fun i => c₀ + v i) one).rank ≤ 1 := by
    simpa [Matrix.vecMulVec] using Matrix.rank_outer_le_one (fun i => c₀ + v i) one
  have hr2 : (Matrix.vecMulVec one v).rank ≤ 1 := by
    simpa [Matrix.vecMulVec] using Matrix.rank_outer_le_one one v
  have hr3 : (iteratedDeriv 2 f (2 * τ) • Matrix.vecMulVec ψ ψ).rank ≤ 1 :=
    (Matrix.rank_smul_le _ _).trans (by simpa [Matrix.vecMulVec] using Matrix.rank_outer_le_one ψ ψ)
  exact (h1.trans (Nat.add_le_add_right h2 _)).trans (by omega)

private theorem centeringMat_mul_vecMulVec_one {n : ℕ} (v : Fin n → ℝ) :
    centeringMat n * Matrix.vecMulVec (fun _ => (1 : ℝ)) v = 0 := by
  have h1 : centeringMat n *ᵥ (fun _ : Fin n => (1 : ℝ)) = 0 := by
    simpa [centeredMat_def] using
      centeredMat_mulVec_one (a := 0) (b := 1) le_rfl (1 : Matrix (Fin n) (Fin n) ℝ)
  ext i j
  have hi : ∑ k : Fin n, centeringMat n i k = 0 := by
    simpa [Matrix.mulVec, dotProduct] using congrFun h1 i
  simp [Matrix.mul_apply, Matrix.vecMulVec_apply, ← Finset.sum_mul, hi]

private theorem vecMulVec_one_mul_centeringMat {n : ℕ} (u : Fin n → ℝ) :
    Matrix.vecMulVec u (fun _ => (1 : ℝ)) * centeringMat n = 0 := by
  have h1 : (fun _ : Fin n => (1 : ℝ)) ᵥ* centeringMat n = 0 := by
    simpa [centeredMat_def] using
      centeredMat_vecMul_one (a := 1) (b := 0) le_rfl (1 : Matrix (Fin n) (Fin n) ℝ)
  ext i j
  have hj : ∑ k : Fin n, centeringMat n k j = 0 := by
    simpa [Matrix.vecMul, dotProduct] using congrFun h1 j
  simp [Matrix.mul_apply, Matrix.vecMulVec_apply, ← Finset.mul_sum, hj]

/-- Double-centering (`1 ≤ a`, `1 ≤ b`) annihilates the constant, `ψ`, and `ψ²` rank-one terms of
`distLinMat`, leaving only the centered bulk plus a single rank-one quadratic fluctuation term
`f''(2 τ_p) · H^a (ψ ψᵀ) H^b`. -/
theorem centeredMat_distLinMat_eq {n p a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (f : ℝ → ℝ) (Γ : Matrix (Fin p) (Fin p) ℝ) (x : Fin n → Fin p → ℝ) :
    centeredMat a b (distLinMat f Γ x) =
      centeredMat a b (distBulkMat f (normTrace Γ) x) +
        iteratedDeriv 2 f (2 * normTrace Γ) •
          centeredMat a b (Matrix.vecMulVec (normFluctVec Γ x) (normFluctVec Γ x)) := by
  rw [distLinMat_eq_compact f Γ x]
  simp only [centeredMat_def, centeringMat_pow_eq n ha, centeringMat_pow_eq n hb,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
  rw [Matrix.mul_assoc (centeringMat n) (Matrix.vecMulVec _ (fun _ => (1 : ℝ))) (centeringMat n),
    vecMulVec_one_mul_centeringMat, Matrix.mul_zero, centeringMat_mul_vecMulVec_one,
    Matrix.zero_mul, add_zero, zero_add]

/-- After double-centering (`1 ≤ a`, `1 ≤ b`), `distLinMat f Γ x` differs from the centered bulk
matrix `centeredMat a b (distBulkMat f (normTrace Γ) x)` by a matrix of rank at most `1`. -/
theorem rank_centeredMat_distLinMat_sub_bulk_le_one {n p a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (f : ℝ → ℝ) (Γ : Matrix (Fin p) (Fin p) ℝ) (x : Fin n → Fin p → ℝ) :
    (centeredMat a b (distLinMat f Γ x) -
      centeredMat a b (distBulkMat f (normTrace Γ) x)).rank ≤ 1 := by
  rw [centeredMat_distLinMat_eq ha hb, add_sub_cancel_left]
  refine (Matrix.rank_smul_le _ _).trans ?_
  rw [centeredMat_def]
  exact (Matrix.rank_mul_le_left _ _).trans
    ((Matrix.rank_mul_le_right _ _).trans
      (by simpa [Matrix.vecMulVec] using
        Matrix.rank_outer_le_one (normFluctVec Γ x) (normFluctVec Γ x)))

/-- Exact `L²` operator norm of the `2 f''(2 τ_p) s_p 11ᵀ` term in `distLinMat`, valid for all
`n, p : ℕ` and real symmetric `Γ`. -/
theorem l2_opNorm_quad_ones_term {n p : ℕ} (f : ℝ → ℝ)
    {Γ : Matrix (Fin p) (Fin p) ℝ} (hΓ : Γ.IsHermitian) :
    ‖(2 * iteratedDeriv 2 f (2 * normTrace Γ) * normTraceSq Γ) • onesMat n‖ =
      2 * |iteratedDeriv 2 f (2 * normTrace Γ)| * ((n : ℝ) / (p : ℝ)) *
        ((Γ * Γ).trace / (p : ℝ)) := by
  have hs : 0 ≤ normTraceSq Γ := (normTraceSq_bounds hΓ).1
  rw [norm_smul, l2_opNorm_onesMat, Real.norm_eq_abs, abs_mul, abs_mul,
    abs_of_pos (two_pos : (0 : ℝ) < 2), abs_of_nonneg hs, normTraceSq_def, sq,
    div_eq_mul_inv, mul_inv, div_eq_mul_inv, div_eq_mul_inv]
  ring

end LowRankAndCentering

/-! ### Part 3: Error decomposition, operator-norm bound, and Weyl eigenvalue perturbation -/

section ErrorBoundAndWeyl

private theorem sum_sub_sq_eq_dotProduct {p : ℕ} (u v : Fin p → ℝ) :
    ∑ a : Fin p, (u a - v a) ^ 2 = u ⬝ᵥ u + v ⬝ᵥ v - 2 * (u ⬝ᵥ v) := by
  have hexp : ∀ a : Fin p, (u a - v a) ^ 2 = u a * u a + v a * v a - 2 * (u a * v a) :=
    fun a => by ring
  simp_rw [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, dotProduct]

/-- Exact entrywise algebraic decomposition of the Euclidean-distance kernel linearization error:
`M - M̃ = 2 f''(2 τ_p) H - 2 f''(2 τ_p) (diag(ψ) G₀ + G₀ diag(ψ)) + R + diag(d)`,
where `H = hadamardSqCentered Γ x`, `G₀ = scaledGramOffDiag x`, `R = distTaylorRem f Γ x`, and
`d_i = -2 f''(2 τ_p) (s_p + ψ_i²)`. -/
theorem distKernelMat_sub_distLinMat_eq {n p : ℕ} (f : ℝ → ℝ)
    (Γ : Matrix (Fin p) (Fin p) ℝ) (x : Fin n → Fin p → ℝ) :
    let τ := normTrace Γ
    let c₂ := iteratedDeriv 2 f (2 * τ)
    let ψ := normFluctVec Γ x
    let G₀ := scaledGramOffDiag x
    distKernelMat f x - distLinMat f Γ x =
      (2 * c₂) • hadamardSqCentered Γ x +
        (-2 * c₂) • (Matrix.diagonal ψ * G₀ + G₀ * Matrix.diagonal ψ) +
        distTaylorRem f Γ x +
        Matrix.diagonal (fun i => -2 * c₂ * (normTraceSq Γ + ψ i ^ 2)) := by
  intro τ c₂ ψ G₀
  ext i j
  by_cases hij : i = j
  · subst hij
    have hdist0 : ∑ a : Fin p, (x i a - x i a) ^ 2 = 0 := by simp
    have hGii : scaledGramMat x i i = ψ i + τ := by
      dsimp only [ψ, τ]
      rw [scaledGramMat_apply, normFluctVec_apply]
      ring
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, distKernelMat_apply,
      distLinMat_def, hadamardSqCentered_apply, distTaylorRem_apply, Matrix.vecMulVec_apply,
      onesMat_apply, Matrix.one_apply_eq, Matrix.diagonal_apply_eq, Matrix.diagonal_mul,
      Matrix.mul_diagonal, scaledGramOffDiag_apply, ↓reduceIte, smul_eq_mul, mul_one, one_mul,
      mul_zero, zero_mul, add_zero, zero_add, hdist0, zero_div, hGii, τ, c₂, ψ, G₀]
    ring
  · have hu : (∑ a : Fin p, (x i a - x j a) ^ 2) / (p : ℝ) - 2 * τ =
        ψ i + ψ j - 2 * scaledGramMat x i j := by
      dsimp only [ψ, τ]
      rw [sum_sub_sq_eq_dotProduct, normFluctVec_apply, normFluctVec_apply, scaledGramMat_apply]
      ring
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, distKernelMat_apply,
      distLinMat_def, hadamardSqCentered_apply, distTaylorRem_apply, Matrix.vecMulVec_apply,
      onesMat_apply, Matrix.one_apply_ne hij, Matrix.diagonal_apply_ne _ hij, Matrix.diagonal_mul,
      Matrix.mul_diagonal, scaledGramOffDiag_apply, ite_eq_right hij, smul_eq_mul, mul_one,
      one_mul, mul_zero, add_zero, hu, scaledGramMat_apply, τ, c₂, ψ, G₀]
    ring

/-- Deterministic `L²` operator-norm bound on the off-diagonal third-order Taylor remainder
`distTaylorRem f Γ x`. -/
theorem l2_opNorm_distTaylorRem_le {n p : ℕ} {f : ℝ → ℝ} {Γ : Matrix (Fin p) (Fin p) ℝ}
    {x : Fin n → Fin p → ℝ} {δ M₃ : ℝ}
    (htay : ∀ t : ℝ, |t - 2 * normTrace Γ| ≤ 4 * δ →
      |f t - (f (2 * normTrace Γ) + deriv f (2 * normTrace Γ) * (t - 2 * normTrace Γ) +
        iteratedDeriv 2 f (2 * normTrace Γ) / 2 * (t - 2 * normTrace Γ) ^ 2)| ≤
        M₃ / 6 * |t - 2 * normTrace Γ| ^ 3)
    (hG : ∀ i j : Fin n,
      |scaledGramMat x i j - if i = j then normTrace Γ else 0| ≤ δ) :
    ‖distTaylorRem f Γ x‖ ≤ (n : ℝ) * (M₃ / 6 * (4 * δ) ^ 3) := by
  by_cases hn : n = 0
  · subst hn
    have h0 : distTaylorRem f Γ x = 0 := Subsingleton.elim _ _
    simp [h0]
  · have hδ : 0 ≤ δ :=
      (abs_nonneg _).trans (hG ⟨0, Nat.pos_of_ne_zero hn⟩ ⟨0, Nat.pos_of_ne_zero hn⟩)
    have hM₃_mul : ∀ u : ℝ, |u| ≤ 4 * δ → M₃ / 6 * |u| ^ 3 ≤ M₃ / 6 * (4 * δ) ^ 3 := by
      intro u hu
      rcases hδ.eq_or_lt with rfl | hδpos
      · have hu0 : |u| = 0 := le_antisymm (by linarith) (abs_nonneg u)
        simp [hu0]
      · have h0 := (abs_nonneg _).trans (htay (2 * normTrace Γ + 4 * δ) (by
          rw [add_sub_cancel_left, abs_of_pos (by positivity)]))
        rw [add_sub_cancel_left, abs_of_pos (by positivity)] at h0
        have hM₃ : 0 ≤ M₃ := by nlinarith [pow_pos (show 0 < 4 * δ by positivity) 3]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hu 3) (by positivity)
    rw [← Matrix.l2_opNorm_toEuclideanCLM]
    simpa only [Fintype.card_fin] using
      Matrix.opNorm_toEuclideanCLM_le_of_abs_entry (E := distTaylorRem f Γ x)
        (b := M₃ / 6 * (4 * δ) ^ 3) fun i j => by
          by_cases hij : i = j
          · simp only [distTaylorRem_apply, hij, ↓reduceIte, abs_zero]
            have h0 := (abs_nonneg _).trans (htay (2 * normTrace Γ) (by
              rw [sub_self, abs_zero]
              linarith))
            rw [sub_self, abs_zero] at h0
            have h1 := hM₃_mul 0 (by
              rw [abs_zero]
              linarith)
            rw [abs_zero] at h1
            exact h0.trans h1
          · simp only [distTaylorRem_apply, ite_eq_right hij]
            have hψ : ∀ k : Fin n, |normFluctVec Γ x k| ≤ δ := fun k => by
              simpa [normFluctVec_apply, scaledGramMat_apply] using hG k k
            have hGij : |scaledGramMat x i j| ≤ δ := by
              simpa [ite_eq_right hij] using hG i j
            have hu_eq : (∑ a : Fin p, (x i a - x j a) ^ 2) / (p : ℝ) - 2 * normTrace Γ =
                normFluctVec Γ x i + normFluctVec Γ x j - 2 * scaledGramMat x i j := by
              rw [sum_sub_sq_eq_dotProduct, normFluctVec_apply, normFluctVec_apply,
                scaledGramMat_apply]
              ring
            have hu_le : |(∑ a : Fin p, (x i a - x j a) ^ 2) / (p : ℝ) - 2 * normTrace Γ| ≤
                4 * δ := by
              rw [hu_eq]
              calc |normFluctVec Γ x i + normFluctVec Γ x j - 2 * scaledGramMat x i j|
                  ≤ |normFluctVec Γ x i + normFluctVec Γ x j| + |2 * scaledGramMat x i j| :=
                    abs_sub _ _
                _ ≤ |normFluctVec Γ x i| + |normFluctVec Γ x j| + 2 * |scaledGramMat x i j| := by
                    rw [abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2)]
                    linarith [abs_add_le (normFluctVec Γ x i) (normFluctVec Γ x j)]
                _ ≤ 4 * δ := by linarith [hψ i, hψ j]
            exact (htay ((∑ a : Fin p, (x i a - x j a) ^ 2) / (p : ℝ)) hu_le).trans
              (hM₃_mul _ hu_le)

/-- Deterministic `L²` operator-norm bound for Euclidean-distance kernel linearization: under
uniform Gram entry concentration `|G_{ij} - δ_{ij} τ_p| ≤ δ` and a local third-order Taylor bound
on `[2 τ_p - 4 δ, 2 τ_p + 4 δ]`,
`‖M - M̃‖ ≤ 2 |f''(2 τ_p)| ‖H‖ + 4 |f''(2 τ_p)| δ ‖G₀‖ + n (M₃ / 6) (4 δ)³ +
2 |f''(2 τ_p)| (s_p + δ²)`. -/
theorem l2_opNorm_distKernelMat_sub_distLinMat_le {n p : ℕ} {f : ℝ → ℝ}
    {Γ : Matrix (Fin p) (Fin p) ℝ} (hΓ : Γ.IsHermitian) {x : Fin n → Fin p → ℝ} {δ M₃ : ℝ}
    (htay : ∀ t : ℝ, |t - 2 * normTrace Γ| ≤ 4 * δ →
      |f t - (f (2 * normTrace Γ) + deriv f (2 * normTrace Γ) * (t - 2 * normTrace Γ) +
        iteratedDeriv 2 f (2 * normTrace Γ) / 2 * (t - 2 * normTrace Γ) ^ 2)| ≤
        M₃ / 6 * |t - 2 * normTrace Γ| ^ 3)
    (hG : ∀ i j : Fin n,
      |scaledGramMat x i j - if i = j then normTrace Γ else 0| ≤ δ) :
    ‖distKernelMat f x - distLinMat f Γ x‖ ≤
      2 * |iteratedDeriv 2 f (2 * normTrace Γ)| * ‖hadamardSqCentered Γ x‖ +
        4 * |iteratedDeriv 2 f (2 * normTrace Γ)| * δ * ‖scaledGramOffDiag x‖ +
        (n : ℝ) * (M₃ / 6 * (4 * δ) ^ 3) +
        2 * |iteratedDeriv 2 f (2 * normTrace Γ)| * (normTraceSq Γ + δ ^ 2) := by
  have hs_nn : 0 ≤ normTraceSq Γ := (normTraceSq_bounds hΓ).1
  by_cases hn : n = 0
  · subst hn
    have h0 : distKernelMat f x - distLinMat f Γ x = 0 := Subsingleton.elim _ _
    have hH0 : hadamardSqCentered Γ x = 0 := Subsingleton.elim _ _
    have hG0 : scaledGramOffDiag x = 0 := Subsingleton.elim _ _
    rw [h0, hH0, hG0]
    simp only [norm_zero, mul_zero, Nat.cast_zero, zero_mul, add_zero, zero_add]
    positivity
  · set c₂ := iteratedDeriv 2 f (2 * normTrace Γ)
    set ψ := normFluctVec Γ x
    set G₀ := scaledGramOffDiag x
    have hδ : 0 ≤ δ :=
      (abs_nonneg _).trans (hG ⟨0, Nat.pos_of_ne_zero hn⟩ ⟨0, Nat.pos_of_ne_zero hn⟩)
    have hψ_le : ∀ i : Fin n, |ψ i| ≤ δ := fun i => by
      simpa [ψ, normFluctVec_apply, scaledGramMat_apply] using hG i i
    have hdiagψ : ‖Matrix.diagonal ψ‖ ≤ δ := by
      rw [Matrix.l2_opNorm_diagonal]
      exact (pi_norm_le_iff_of_nonneg hδ).2 fun i => by simpa [Real.norm_eq_abs] using hψ_le i
    have hcross : ‖(-2 * c₂) • (Matrix.diagonal ψ * G₀ + G₀ * Matrix.diagonal ψ)‖ ≤
        4 * |c₂| * δ * ‖G₀‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos (two_pos : (0 : ℝ) < 2)]
      have h1 : ‖Matrix.diagonal ψ * G₀‖ ≤ δ * ‖G₀‖ :=
        (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right hdiagψ (norm_nonneg _))
      have h2 : ‖G₀ * Matrix.diagonal ψ‖ ≤ δ * ‖G₀‖ :=
        (norm_mul_le _ _).trans
          ((mul_le_mul_of_nonneg_left hdiagψ (norm_nonneg _)).trans_eq (mul_comm _ _))
      nlinarith [abs_nonneg c₂, norm_add_le (Matrix.diagonal ψ * G₀) (G₀ * Matrix.diagonal ψ)]
    have hd_le : ‖Matrix.diagonal (fun i => -2 * c₂ * (normTraceSq Γ + ψ i ^ 2))‖ ≤
        2 * |c₂| * (normTraceSq Γ + δ ^ 2) := by
      rw [Matrix.l2_opNorm_diagonal]
      refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
      have hψ2 : ψ i ^ 2 ≤ δ ^ 2 := by
        rw [← sq_abs (ψ i)]
        exact pow_le_pow_left₀ (abs_nonneg _) (hψ_le i) 2
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_neg, abs_of_pos (two_pos : (0 : ℝ) < 2),
        abs_of_nonneg (add_nonneg hs_nn (sq_nonneg _))]
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have hH_eq : ‖(2 * c₂) • hadamardSqCentered Γ x‖ = 2 * |c₂| * ‖hadamardSqCentered Γ x‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2)]
    set T₁ := (2 * c₂) • hadamardSqCentered Γ x
    set T₂ := (-2 * c₂) • (Matrix.diagonal ψ * G₀ + G₀ * Matrix.diagonal ψ)
    set T₃ := distTaylorRem f Γ x
    set T₄ := Matrix.diagonal (fun i => -2 * c₂ * (normTraceSq Γ + ψ i ^ 2))
    rw [distKernelMat_sub_distLinMat_eq f Γ x]
    have htri : ‖T₁ + T₂ + T₃ + T₄‖ ≤ ‖T₁‖ + ‖T₂‖ + ‖T₃‖ + ‖T₄‖ := by
      linarith [norm_add_le (T₁ + T₂ + T₃) T₄, norm_add_le (T₁ + T₂) T₃, norm_add_le T₁ T₂]
    linarith [l2_opNorm_distTaylorRem_le htay hG]

/-- Combined Weyl eigenvalue perturbation bound for Euclidean-distance kernel linearization: under
uniform Gram entry concentration `|G_{ij} - δ_{ij} τ_p| ≤ δ` and a local third-order Taylor bound
on `[2 τ_p - 4 δ, 2 τ_p + 4 δ]`, every eigenvalue of `distKernelMat f x` is within the explicit
four-term linearization error bound of the corresponding eigenvalue of `distLinMat f Γ x`. -/
theorem abs_eigenvalues_distKernelMat_sub_distLinMat_le {n p : ℕ} {f : ℝ → ℝ}
    {Γ : Matrix (Fin p) (Fin p) ℝ} (hΓ : Γ.IsHermitian) {x : Fin n → Fin p → ℝ} {δ M₃ : ℝ}
    (htay : ∀ t : ℝ, |t - 2 * normTrace Γ| ≤ 4 * δ →
      |f t - (f (2 * normTrace Γ) + deriv f (2 * normTrace Γ) * (t - 2 * normTrace Γ) +
        iteratedDeriv 2 f (2 * normTrace Γ) / 2 * (t - 2 * normTrace Γ) ^ 2)| ≤
        M₃ / 6 * |t - 2 * normTrace Γ| ^ 3)
    (hG : ∀ i j : Fin n,
      |scaledGramMat x i j - if i = j then normTrace Γ else 0| ≤ δ) (k : Fin n) :
    let τ := normTrace Γ
    let c₂ := iteratedDeriv 2 f (2 * τ)
    |(isHermitian_distKernelMat f x).eigenvalues k -
      (isHermitian_distLinMat f Γ x).eigenvalues k| ≤
      2 * |c₂| * ‖hadamardSqCentered Γ x‖ +
        4 * |c₂| * δ * ‖scaledGramOffDiag x‖ +
        (n : ℝ) * (M₃ / 6 * (4 * δ) ^ 3) +
        2 * |c₂| * (normTraceSq Γ + δ ^ 2) :=
  (Cslib.ForMathlib.Matrix.IsHermitian.weyl_abs_sub_le_l2_opNorm
    (isHermitian_distKernelMat f x) (isHermitian_distLinMat f Γ x) k).trans
    (l2_opNorm_distKernelMat_sub_distLinMat_le hΓ htay hG)

end ErrorBoundAndWeyl

/-! ### Non-vacuity witness -/

private example :
    let f : ℝ → ℝ := fun t => t
    let Γ : Matrix (Fin 2) (Fin 2) ℝ := 1
    let x : Fin 2 → Fin 2 → ℝ := fun i => Pi.single i 1
    (distLinMat f Γ x - distBulkMat f (normTrace Γ) x).rank ≤ 3 ∧
      (centeredMat 1 1 (distLinMat f Γ x) -
        centeredMat 1 1 (distBulkMat f (normTrace Γ) x)).rank ≤ 1 ∧
      ∀ k : Fin 2,
        |(isHermitian_distKernelMat f x).eigenvalues k -
          (isHermitian_distLinMat f Γ x).eigenvalues k| ≤ 0 := by
  intro f Γ x
  refine ⟨rank_distLinMat_sub_bulk_le_three f Γ x,
    rank_centeredMat_distLinMat_sub_bulk_le_one le_rfl le_rfl f Γ x, fun k => ?_⟩
  have hd1 : ∀ t : ℝ, deriv f t = 1 := fun t => congrFun deriv_id'' t
  have hd2 : ∀ t : ℝ, iteratedDeriv 2 f t = 0 := fun t => by
    rw [iteratedDeriv_succ, iteratedDeriv_one, show deriv f = fun _ => (1 : ℝ) from funext hd1]
    exact deriv_const t (1 : ℝ)
  have hG : ∀ i j : Fin 2,
      |scaledGramMat x i j - if i = j then normTrace Γ else 0| ≤ (1 : ℝ) := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [scaledGramMat_apply, normTrace_def, x, Γ, dotProduct, Matrix.trace,
        Pi.single_apply, abs_le] <;>
      linarith
  simpa [hd2] using abs_eigenvalues_distKernelMat_sub_distLinMat_le
    (f := f) (x := x) (δ := 1) (M₃ := 0) Matrix.isHermitian_one (fun t _ => by simp [f, hd1, hd2])
    hG k

end Cslib.MachineLearning.Kernel.RandomMatrix
