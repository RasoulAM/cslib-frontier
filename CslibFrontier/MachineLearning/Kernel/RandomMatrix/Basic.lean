/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Will Oursler
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
import CslibFrontier.Foundations.LinearAlgebra.Matrix.EuclideanOpNorm
import CslibFrontier.Foundations.LinearAlgebra.Matrix.HadamardRank
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Rank
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Spectral
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Nonlinear Kernel Random Matrices: Algebraic, Centering, and Hadamard Foundations

Deterministic algebraic, rank, centering, and Euclidean (`L²`) operator-norm foundations for
high-dimensional nonlinear kernel matrices, following [ElKaroui2010] (background framing only; no
specific theorem number or locator claimed):

1. **Zero-diagonal kernel matrices, all-ones norms, and normalized traces**: zero-diagonal
   kernel matrices (`kernelMatZeroDiag`), the all-ones matrix (`onesMat`) with exact `L²` operator
   norm `n` and rank at most `1`, and normalized trace bounds (`normTrace`, `normTraceSq`).
2. **Centering projections and centered matrices**: the orthogonal projection
   `centeringMat n = I_n - n⁻¹ 11ᵀ` (symmetric, idempotent, positive semidefinite, with
   `‖centeringMat n‖ = 1 ↔ 2 ≤ n`) and one- and two-sided centered matrices
   `centeredMat a b M = H^a M H^b`, including operator-norm contractivity, rank-at-most-2
   double-centering perturbation, and characteristic-polynomial invariance across one- and
   two-sided centering (so even non-symmetric `H M` and `M H` split completely over `ℝ` when `M`
   is symmetric).
3. **Centered Hadamard-square decomposition**: exact algebraic decomposition
   `H = H₀ + q 1ᵀ + 1 qᵀ - 2 diag(q)` of the off-diagonal centered Hadamard-square matrix
   `hadamardSqCentered Γ x` and its deterministic `L²` operator-norm bound.

## Main definitions

* `Cslib.MachineLearning.Kernel.RandomMatrix.kernelMatZeroDiag`: zero-diagonal `n × n` kernel
  matrix.
* `Cslib.MachineLearning.Kernel.RandomMatrix.onesMat`,
  `Cslib.MachineLearning.Kernel.RandomMatrix.centeringMat`,
  `Cslib.MachineLearning.Kernel.RandomMatrix.centeredMat`: all-ones matrix `11ᵀ`, centering
  projection `H = I_n - n⁻¹ 11ᵀ`, and centered matrix `H^a M H^b`.
* `Cslib.MachineLearning.Kernel.RandomMatrix.normTrace`,
  `Cslib.MachineLearning.Kernel.RandomMatrix.normTraceSq`: normalized traces `Tr(Γ) / p` and
  `Tr(Γ²) / p²`.
* `Cslib.MachineLearning.Kernel.RandomMatrix.centeredOuterVec`,
  `Cslib.MachineLearning.Kernel.RandomMatrix.hadamardSqCentered`,
  `Cslib.MachineLearning.Kernel.RandomMatrix.hadamardSqCore`,
  `Cslib.MachineLearning.Kernel.RandomMatrix.hadamardFluctVec`: centered Hadamard-square matrix
  and its decomposition terms.

## Main results

* `Cslib.MachineLearning.Kernel.RandomMatrix.l2_opNorm_onesMat`,
  `Cslib.MachineLearning.Kernel.RandomMatrix.rank_onesMat_le_one`: exact operator norm and rank
  bound for `onesMat`.
* `Cslib.MachineLearning.Kernel.RandomMatrix.normTrace_bounds`,
  `Cslib.MachineLearning.Kernel.RandomMatrix.normTraceSq_bounds`: operator-norm bounds on
  normalized traces.
* `Cslib.MachineLearning.Kernel.RandomMatrix.l2_opNorm_centeringMat_eq_one_iff`,
  `Cslib.MachineLearning.Kernel.RandomMatrix.l2_opNorm_centeredMat_sub_le`,
  `Cslib.MachineLearning.Kernel.RandomMatrix.rank_doubleCentered_sub_le_two`,
  `Cslib.MachineLearning.Kernel.RandomMatrix.charpoly_centeredMat_eq`,
  `Cslib.MachineLearning.Kernel.RandomMatrix.splits_charpoly_centeredMat`: centering operator-norm
  contractivity, rank-2 perturbation, and characteristic-polynomial invariance.
* `Cslib.MachineLearning.Kernel.RandomMatrix.hadamardSqCentered_eq_decomp`,
  `Cslib.MachineLearning.Kernel.RandomMatrix.l2_opNorm_hadamardSqCentered_le`: exact decomposition
  and operator-norm bound for the centered Hadamard-square matrix.

## References

* [N. El Karoui, *The spectrum of kernel random matrices*][ElKaroui2010]
-/

public noncomputable section

namespace Cslib.MachineLearning.Kernel.RandomMatrix

open Matrix Finset
open scoped BigOperators Matrix.Norms.L2Operator RealInnerProductSpace

/-! ### Part 1: Zero-diagonal kernel matrices, all-ones norms, and normalized traces -/

section Constructors

/-- Zero-diagonal `n × n` kernel matrix `A_{ij} = F (x i) (x j)` for `i ≠ j` and `0` on the
diagonal. -/
def kernelMatZeroDiag {α : Type*} {n : ℕ} (F : α → α → ℝ) (x : Fin n → α) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => if i = j then 0 else F (x i) (x j)

/-- The `n × n` all-ones matrix `1 1ᵀ`. -/
def onesMat (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.vecMulVec (fun _ => (1 : ℝ)) (fun _ => (1 : ℝ))

/-- Normalized trace `τ_p = Tr(Γ) / p` of a `p × p` matrix. Intended for `0 < p` and PSD `Γ`; at
`p = 0` returns `0`. -/
def normTrace {p : ℕ} (Γ : Matrix (Fin p) (Fin p) ℝ) : ℝ :=
  Γ.trace / (p : ℝ)

/-- Squared-covariance trace scaling `s_p = Tr(Γ²) / p²` of a `p × p` matrix. Intended for `0 < p`
and symmetric `Γ`; at `p = 0` returns `0`. -/
def normTraceSq {p : ℕ} (Γ : Matrix (Fin p) (Fin p) ℝ) : ℝ :=
  (Γ * Γ).trace / (p : ℝ) ^ 2

@[simp]
theorem kernelMatZeroDiag_apply {α : Type*} {n : ℕ} (F : α → α → ℝ) (x : Fin n → α)
    (i j : Fin n) :
    kernelMatZeroDiag F x i j = if i = j then 0 else F (x i) (x j) := by
  rw [kernelMatZeroDiag, Matrix.of_apply]

@[simp]
theorem onesMat_apply (n : ℕ) (i j : Fin n) : onesMat n i j = 1 := by
  simp [onesMat, Matrix.vecMulVec_apply]

theorem normTrace_def {p : ℕ} (Γ : Matrix (Fin p) (Fin p) ℝ) :
    normTrace Γ = Γ.trace / (p : ℝ) := by
  rw [normTrace]

theorem normTraceSq_def {p : ℕ} (Γ : Matrix (Fin p) (Fin p) ℝ) :
    normTraceSq Γ = (Γ * Γ).trace / (p : ℝ) ^ 2 := by
  rw [normTraceSq]

/-- `kernelMatZeroDiag` is real symmetric whenever `F` is symmetric. -/
theorem isHermitian_kernelMatZeroDiag {α : Type*} {n : ℕ} {F : α → α → ℝ}
    (hF : ∀ u v, F u v = F v u) (x : Fin n → α) :
    (kernelMatZeroDiag F x).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, kernelMatZeroDiag_apply, star_trivial]
  by_cases hij : i = j
  · subst hij
    simp
  · simp [hij, Ne.symm hij, hF]

theorem isHermitian_onesMat (n : ℕ) : (onesMat n).IsHermitian := by
  ext i j
  simp [Matrix.conjTranspose_apply]

theorem onesMat_mul_onesMat (n : ℕ) : onesMat n * onesMat n = (n : ℝ) • onesMat n := by
  ext i j
  simp [Matrix.mul_apply]

theorem rank_onesMat_le_one (n : ℕ) : (onesMat n).rank ≤ 1 := by
  simpa [onesMat, Matrix.vecMulVec] using
    Matrix.rank_outer_le_one (fun _ : Fin n => (1 : ℝ)) (fun _ : Fin n => (1 : ℝ))

/-- Exact `L²` operator norm of the `n × n` all-ones matrix: `‖onesMat n‖ = n`. -/
theorem l2_opNorm_onesMat (n : ℕ) : ‖onesMat n‖ = (n : ℝ) := by
  rw [onesMat, Cslib.ForMathlib.Matrix.l2_opNorm_vecMulVec]
  have h1 : ‖(WithLp.toLp 2 (fun _ : Fin n => (1 : ℝ)) : EuclideanSpace ℝ (Fin n))‖ = √(n : ℝ) := by
    rw [EuclideanSpace.norm_eq]
    simp
  rw [h1, Real.mul_self_sqrt (Nat.cast_nonneg n)]

/-- For PSD `Γ`, `0 ≤ normTrace Γ ≤ ‖Γ‖`. -/
theorem normTrace_bounds {p : ℕ} {Γ : Matrix (Fin p) (Fin p) ℝ} (hΓ : Γ.PosSemidef) :
    0 ≤ normTrace Γ ∧ normTrace Γ ≤ ‖Γ‖ := by
  by_cases hp : p = 0
  · subst hp
    simp [normTrace_def]
  · have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hp)
    rw [normTrace_def]
    refine ⟨div_nonneg (Finset.sum_nonneg fun i _ => hΓ.diag_nonneg) hp_pos.le, ?_⟩
    rw [div_le_iff₀ hp_pos, hΓ.isHermitian.trace_eq_sum_eigenvalues]
    calc ∑ i : Fin p, hΓ.isHermitian.eigenvalues i
        ≤ ∑ i : Fin p, |hΓ.isHermitian.eigenvalues i| :=
          Finset.sum_le_sum fun i _ => le_abs_self _
      _ ≤ ∑ _i : Fin p, ‖Γ‖ := Finset.sum_le_sum fun i _ => by
          rw [← Matrix.l2_opNorm_toEuclideanCLM]
          exact Cslib.ForMathlib.Matrix.IsHermitian.abs_eigenvalues_le_opNorm hΓ.isHermitian i
      _ = ‖Γ‖ * (p : ℝ) := by simp [mul_comm]

/-- For real symmetric `Γ`, `0 ≤ normTraceSq Γ ≤ ‖Γ‖ ^ 2 / p`. -/
theorem normTraceSq_bounds {p : ℕ} {Γ : Matrix (Fin p) (Fin p) ℝ} (hΓ : Γ.IsHermitian) :
    0 ≤ normTraceSq Γ ∧ normTraceSq Γ ≤ ‖Γ‖ ^ 2 / (p : ℝ) := by
  by_cases hp : p = 0
  · subst hp
    simp [normTraceSq_def]
  · have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hp)
    have htr : (Γ * Γ).trace = ∑ i : Fin p, hΓ.eigenvalues i ^ 2 := by
      simpa using hΓ.re_trace_mul_self_eq_sum_eigenvalues_sq
    rw [normTraceSq_def, htr]
    refine ⟨div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _), ?_⟩
    have hsum : ∑ i : Fin p, hΓ.eigenvalues i ^ 2 ≤ (p : ℝ) * ‖Γ‖ ^ 2 := by
      calc ∑ i : Fin p, hΓ.eigenvalues i ^ 2
          ≤ ∑ _i : Fin p, ‖Γ‖ ^ 2 := Finset.sum_le_sum fun i _ => by
            rw [← sq_abs (hΓ.eigenvalues i), ← Matrix.l2_opNorm_toEuclideanCLM]
            exact pow_le_pow_left₀ (abs_nonneg _)
              (Cslib.ForMathlib.Matrix.IsHermitian.abs_eigenvalues_le_opNorm hΓ i) 2
        _ = (p : ℝ) * ‖Γ‖ ^ 2 := by simp
    rw [div_le_div_iff₀ (sq_pos_of_pos hp_pos) hp_pos]
    nlinarith

end Constructors

/-! ### Part 2: Centering projections and centered matrices -/

section Centering

/-- The `n × n` centering projection matrix `H = I_n - n⁻¹ 11ᵀ`, following [ElKaroui2010].
Intended for `0 < n` (and `2 ≤ n` for `‖centeringMat n‖ = 1`); at `n = 0` it is the empty matrix,
and at `n = 1` it is the zero matrix. -/
def centeringMat (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  1 - (n : ℝ)⁻¹ • onesMat n

/-- Left- and/or right-centered matrix `H^a M H^b`, following [ElKaroui2010]. -/
def centeredMat {n : ℕ} (a b : ℕ) (M : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  centeringMat n ^ a * M * centeringMat n ^ b

theorem centeringMat_def (n : ℕ) :
    centeringMat n = 1 - (n : ℝ)⁻¹ • onesMat n := by
  rw [centeringMat]

theorem centeredMat_def {n : ℕ} (a b : ℕ) (M : Matrix (Fin n) (Fin n) ℝ) :
    centeredMat a b M = centeringMat n ^ a * M * centeringMat n ^ b := by
  rw [centeredMat]

theorem isHermitian_centeringMat (n : ℕ) : (centeringMat n).IsHermitian := by
  rw [centeringMat_def]
  exact Matrix.isHermitian_one.sub ((isHermitian_onesMat n).smul (IsSelfAdjoint.all _))

theorem centeringMat_mul_onesMat (n : ℕ) : centeringMat n * onesMat n = 0 := by
  by_cases hn : n = 0
  · subst hn
    ext i
    exact i.elim0
  · have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    rw [centeringMat_def, Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul, onesMat_mul_onesMat,
      smul_smul, inv_mul_cancel₀ hn0, one_smul, sub_self]

theorem onesMat_mul_centeringMat (n : ℕ) : onesMat n * centeringMat n = 0 := by
  by_cases hn : n = 0
  · subst hn
    ext i
    exact i.elim0
  · have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    rw [centeringMat_def, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul, onesMat_mul_onesMat,
      smul_smul, inv_mul_cancel₀ hn0, one_smul, sub_self]

theorem centeringMat_mul_self (n : ℕ) : centeringMat n * centeringMat n = centeringMat n := by
  conv_lhs =>
    rhs
    rw [centeringMat_def]
  rw [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul, centeringMat_mul_onesMat, smul_zero,
    sub_zero]

theorem centeringMat_pow_eq (n : ℕ) {a : ℕ} (ha : 1 ≤ a) :
    centeringMat n ^ a = centeringMat n := by
  induction a with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => exact pow_one _
    | succ m => rw [pow_succ, ih (Nat.succ_pos m), centeringMat_mul_self]

theorem posSemidef_centeringMat (n : ℕ) : (centeringMat n).PosSemidef := by
  have h := Matrix.posSemidef_conjTranspose_mul_self (centeringMat n)
  rwa [(isHermitian_centeringMat n).eq, centeringMat_mul_self] at h

theorem centeringMat_one_eq_zero : centeringMat 1 = 0 := by
  ext i j
  fin_cases i
  fin_cases j
  simp [centeringMat_def]

private theorem isStarProjection_centeringMat (n : ℕ) : IsStarProjection (centeringMat n) :=
  ⟨centeringMat_mul_self n, (isHermitian_centeringMat n).eq⟩

theorem l2_opNorm_centeringMat_le_one (n : ℕ) : ‖centeringMat n‖ ≤ 1 :=
  (isStarProjection_centeringMat n).norm_le

/-- `‖centeringMat n‖ = 1` if and only if `2 ≤ n` (at `n = 0` and `n = 1`, `centeringMat n = 0`). -/
theorem l2_opNorm_centeringMat_eq_one_iff (n : ℕ) : ‖centeringMat n‖ = 1 ↔ 2 ≤ n := by
  rw [(isStarProjection_centeringMat n).norm_eq_one_iff]
  constructor
  · intro hne
    by_contra hlt
    have hcases : n = 0 ∨ n = 1 := by omega
    rcases hcases with rfl | rfl
    · exact hne (Subsingleton.elim _ _)
    · exact hne centeringMat_one_eq_zero
  · intro hn h0
    have h01 := congrFun (congrFun h0 ⟨0, by omega⟩) ⟨1, by omega⟩
    have hij : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by simp
    simp only [centeringMat_def, Matrix.sub_apply, Matrix.one_apply_ne hij, Matrix.smul_apply,
      onesMat_apply, smul_eq_mul, mul_one, zero_sub, Matrix.zero_apply, neg_eq_zero,
      inv_eq_zero, Nat.cast_eq_zero] at h01
    omega

private theorem l2_opNorm_centeringMat_pow_le_one (n a : ℕ) : ‖centeringMat n ^ a‖ ≤ 1 := by
  cases a with
  | zero =>
    rw [pow_zero, ← Matrix.diagonal_one, Matrix.l2_opNorm_diagonal]
    exact (pi_norm_le_iff_of_nonneg zero_le_one).2 fun _ => by simp
  | succ k =>
    rw [centeringMat_pow_eq n (Nat.succ_pos k)]
    exact l2_opNorm_centeringMat_le_one n

@[simp]
theorem centeredMat_zero_zero {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    centeredMat 0 0 M = M := by
  simp [centeredMat_def]

private theorem centeringMat_mulVec_one (n : ℕ) :
    centeringMat n *ᵥ (fun _ : Fin n => (1 : ℝ)) = 0 := by
  by_cases hn : n = 0
  · subst hn
    ext i
    exact i.elim0
  · ext i
    simp [centeringMat_def, Matrix.sub_mulVec, Matrix.smul_mulVec, onesMat,
      Matrix.vecMulVec_mulVec, dotProduct, Nat.cast_ne_zero.mpr hn]

theorem centeredMat_mulVec_one {n a b : ℕ} (hb : 1 ≤ b) (M : Matrix (Fin n) (Fin n) ℝ) :
    centeredMat a b M *ᵥ (fun _ => (1 : ℝ)) = 0 := by
  rw [centeredMat_def, centeringMat_pow_eq n hb, ← Matrix.mulVec_mulVec, centeringMat_mulVec_one,
    Matrix.mulVec_zero]

theorem centeredMat_vecMul_one {n a b : ℕ} (ha : 1 ≤ a) (M : Matrix (Fin n) (Fin n) ℝ) :
    (fun _ => (1 : ℝ)) ᵥ* centeredMat a b M = 0 := by
  have h1 : (fun _ : Fin n => (1 : ℝ)) ᵥ* centeringMat n = 0 := by
    rw [← Matrix.mulVec_transpose]
    have ht : (centeringMat n)ᵀ = centeringMat n := by
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using (isHermitian_centeringMat n).eq
    rw [ht, centeringMat_mulVec_one]
  rw [centeredMat_def, centeringMat_pow_eq n ha, Matrix.mul_assoc, ← Matrix.vecMul_vecMul, h1,
    Matrix.zero_vecMul]

theorem isHermitian_centeredMat {n : ℕ} (a : ℕ) {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.IsHermitian) : (centeredMat a a M).IsHermitian := by
  rw [Matrix.IsHermitian, centeredMat_def, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_pow, (isHermitian_centeringMat n).eq, hM.eq, Matrix.mul_assoc]

/-- Operator-norm contractivity of centering: `‖H^a M H^b - H^a K H^b‖ ≤ ‖M - K‖` for all
`n, a, b : ℕ`. -/
theorem l2_opNorm_centeredMat_sub_le {n : ℕ} (a b : ℕ) (M K : Matrix (Fin n) (Fin n) ℝ) :
    ‖centeredMat a b M - centeredMat a b K‖ ≤ ‖M - K‖ := by
  have hsub : centeredMat a b M - centeredMat a b K =
      centeringMat n ^ a * (M - K) * centeringMat n ^ b := by
    simp only [centeredMat_def, Matrix.mul_sub, Matrix.sub_mul]
  rw [hsub]
  have ha := l2_opNorm_centeringMat_pow_le_one n a
  have hb := l2_opNorm_centeringMat_pow_le_one n b
  calc ‖centeringMat n ^ a * (M - K) * centeringMat n ^ b‖
      ≤ ‖centeringMat n ^ a * (M - K)‖ * ‖centeringMat n ^ b‖ := norm_mul_le _ _
    _ ≤ (‖centeringMat n ^ a‖ * ‖M - K‖) * ‖centeringMat n ^ b‖ :=
        mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
    _ ≤ (1 * ‖M - K‖) * 1 :=
        mul_le_mul (mul_le_mul_of_nonneg_right ha (norm_nonneg _)) hb (norm_nonneg _)
          (by linarith [norm_nonneg (M - K)])
    _ = ‖M - K‖ := by ring

/-- Double-centering alters any `n × n` real matrix by a perturbation of rank at most `2`. -/
theorem rank_doubleCentered_sub_le_two {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    (centeredMat 1 1 M - M).rank ≤ 2 := by
  let c : ℝ := (n : ℝ)⁻¹
  let one : Fin n → ℝ := fun _ => 1
  let u : Fin n → ℝ := fun j => -c * ∑ k : Fin n, M k j + c ^ 2 * ∑ l : Fin n, ∑ k : Fin n, M k l
  let v : Fin n → ℝ := fun i => -c * ∑ l : Fin n, M i l
  have heq : centeredMat 1 1 M - M = Matrix.vecMulVec one u + Matrix.vecMulVec v one := by
    have hexp : centeredMat 1 1 M - M =
        -(c • (onesMat n * M)) - c • (M * onesMat n) + (c * c) • (onesMat n * M * onesMat n) := by
      simp only [centeredMat_def, pow_one, centeringMat_def, c, Matrix.sub_mul, Matrix.mul_sub,
        Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul, smul_sub, smul_smul]
      abel
    rw [hexp]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply,
      Matrix.mul_apply, Matrix.vecMulVec_apply, onesMat_apply, smul_eq_mul, one_mul, mul_one,
      one, u, v, sq]
    ring
  rw [heq]
  exact (Cslib.ForMathlib.Matrix.rank_add_le _ _).trans
    (add_le_add (by simpa [Matrix.vecMulVec] using Matrix.rank_outer_le_one one u)
      (by simpa [Matrix.vecMulVec] using Matrix.rank_outer_le_one v one))

/-- Characteristic-polynomial invariance of one- and two-sided centering: whenever `1 ≤ a ∨ 1 ≤ b`,
`H^a M H^b` and `H M H` share the same characteristic polynomial. -/
theorem charpoly_centeredMat_eq {n a b : ℕ} (hab : 1 ≤ a ∨ 1 ≤ b)
    (M : Matrix (Fin n) (Fin n) ℝ) :
    (centeredMat a b M).charpoly = (centeredMat 1 1 M).charpoly := by
  cases a with
  | zero =>
    have hb : 1 ≤ b := hab.resolve_left (by omega)
    simp only [centeredMat_def, pow_zero, pow_one, Matrix.one_mul, centeringMat_pow_eq n hb]
    calc (M * centeringMat n).charpoly
        = (M * (centeringMat n * centeringMat n)).charpoly := by rw [centeringMat_mul_self]
      _ = ((M * centeringMat n) * centeringMat n).charpoly := by rw [Matrix.mul_assoc]
      _ = (centeringMat n * (M * centeringMat n)).charpoly := Matrix.charpoly_mul_comm _ _
      _ = (centeringMat n * M * centeringMat n).charpoly := by rw [Matrix.mul_assoc]
  | succ a' =>
    have ha : 1 ≤ a' + 1 := Nat.succ_pos a'
    cases b with
    | zero =>
      simp only [centeredMat_def, pow_zero, pow_one, Matrix.mul_one, centeringMat_pow_eq n ha]
      calc (centeringMat n * M).charpoly
          = ((centeringMat n * centeringMat n) * M).charpoly := by rw [centeringMat_mul_self]
        _ = (centeringMat n * (centeringMat n * M)).charpoly := by rw [Matrix.mul_assoc]
        _ = (centeringMat n * M * centeringMat n).charpoly := Matrix.charpoly_mul_comm _ _
    | succ b' =>
      simp only [centeredMat_def, pow_one, centeringMat_pow_eq n ha,
        centeringMat_pow_eq n (Nat.succ_pos b')]

/-- For any real symmetric `M` and all `a, b : ℕ` (including non-symmetric one-sided centering),
`(centeredMat a b M).charpoly` splits completely over `ℝ` with `n` real roots counted with
algebraic multiplicity. -/
theorem splits_charpoly_centeredMat {n : ℕ} (a b : ℕ)
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsHermitian) :
    (centeredMat a b M).charpoly.Splits ∧ (centeredMat a b M).charpoly.roots.card = n := by
  by_cases hab : 1 ≤ a ∨ 1 ≤ b
  · rw [charpoly_centeredMat_eq hab M]
    have h := isHermitian_centeredMat 1 hM
    exact ⟨h.splits_charpoly, by simp [h.roots_charpoly_eq_eigenvalues]⟩
  · have ha : a = 0 := by omega
    have hb : b = 0 := by omega
    subst ha hb
    rw [centeredMat_zero_zero]
    exact ⟨hM.splits_charpoly, by simp [hM.roots_charpoly_eq_eigenvalues]⟩

end Centering

/-! ### Part 3: Centered Hadamard-square decomposition -/

section HadamardSquare

/-- Vectorized centered outer product `y(u) = vec(u uᵀ - Γ) : Fin p × Fin p → ℝ`. -/
def centeredOuterVec {p : ℕ} (Γ : Matrix (Fin p) (Fin p) ℝ) (u : Fin p → ℝ) :
    Fin p × Fin p → ℝ :=
  fun e => u e.1 * u e.2 - Γ e.1 e.2

/-- Centered off-diagonal Hadamard-square matrix
`H_{ij} = ((x_i ⬝ᵥ x_j) / p)² - Tr(Γ²) / p²` for `i ≠ j` and `0` on the diagonal. -/
def hadamardSqCentered {n p : ℕ} (Γ : Matrix (Fin p) (Fin p) ℝ)
    (x : Fin n → Fin p → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  kernelMatZeroDiag (fun u v => ((u ⬝ᵥ v) / (p : ℝ)) ^ 2 - normTraceSq Γ) x

/-- Core off-diagonal matrix `H₀_{ij} = ⟨y_i, y_j⟩_F / p²` (`i ≠ j`), `0` (`i = j`), where
`y_i = centeredOuterVec Γ (x i)`. -/
def hadamardSqCore {n p : ℕ} (Γ : Matrix (Fin p) (Fin p) ℝ)
    (x : Fin n → Fin p → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  ((p : ℝ) ^ 2)⁻¹ • kernelMatZeroDiag (fun u v => u ⬝ᵥ v) (fun i => centeredOuterVec Γ (x i))

/-- Fluctuation vector `q_i = (x_i ⬝ᵥ (Γ *ᵥ x_i) - Tr(Γ²)) / p²` in the Hadamard-square
decomposition. -/
def hadamardFluctVec {n p : ℕ} (Γ : Matrix (Fin p) (Fin p) ℝ)
    (x : Fin n → Fin p → ℝ) : Fin n → ℝ :=
  fun i => (x i ⬝ᵥ (Γ *ᵥ x i) - (Γ * Γ).trace) / (p : ℝ) ^ 2

@[simp]
theorem centeredOuterVec_apply {p : ℕ} (Γ : Matrix (Fin p) (Fin p) ℝ) (u : Fin p → ℝ)
    (e : Fin p × Fin p) :
    centeredOuterVec Γ u e = u e.1 * u e.2 - Γ e.1 e.2 := by
  rw [centeredOuterVec]

@[simp]
theorem hadamardSqCentered_apply {n p : ℕ} (Γ : Matrix (Fin p) (Fin p) ℝ)
    (x : Fin n → Fin p → ℝ) (i j : Fin n) :
    hadamardSqCentered Γ x i j =
      if i = j then 0 else ((x i ⬝ᵥ x j) / (p : ℝ)) ^ 2 - normTraceSq Γ := by
  rw [hadamardSqCentered, kernelMatZeroDiag_apply]

@[simp]
theorem hadamardSqCore_apply {n p : ℕ} (Γ : Matrix (Fin p) (Fin p) ℝ)
    (x : Fin n → Fin p → ℝ) (i j : Fin n) :
    hadamardSqCore Γ x i j =
      ((p : ℝ) ^ 2)⁻¹ *
        if i = j then 0 else centeredOuterVec Γ (x i) ⬝ᵥ centeredOuterVec Γ (x j) := by
  simp [hadamardSqCore]

@[simp]
theorem hadamardFluctVec_apply {n p : ℕ} (Γ : Matrix (Fin p) (Fin p) ℝ)
    (x : Fin n → Fin p → ℝ) (i : Fin n) :
    hadamardFluctVec Γ x i = (x i ⬝ᵥ (Γ *ᵥ x i) - (Γ * Γ).trace) / (p : ℝ) ^ 2 := by
  rw [hadamardFluctVec]

theorem isHermitian_hadamardSqCentered {n p : ℕ} (Γ : Matrix (Fin p) (Fin p) ℝ)
    (x : Fin n → Fin p → ℝ) : (hadamardSqCentered Γ x).IsHermitian :=
  isHermitian_kernelMatZeroDiag (fun u v => by rw [dotProduct_comm]) x

/-- Exact Frobenius inner product of two `centeredOuterVec`s for real symmetric `Γ`. -/
theorem centeredOuterVec_dotProduct {p : ℕ} {Γ : Matrix (Fin p) (Fin p) ℝ}
    (hΓ : Γ.IsHermitian) (u w : Fin p → ℝ) :
    centeredOuterVec Γ u ⬝ᵥ centeredOuterVec Γ w =
      (u ⬝ᵥ w) ^ 2 - u ⬝ᵥ (Γ *ᵥ u) - w ⬝ᵥ (Γ *ᵥ w) + (Γ * Γ).trace := by
  have h1 : ∑ a : Fin p, ∑ b : Fin p, (u a * u b) * (w a * w b) = (u ⬝ᵥ w) ^ 2 := by
    simp only [dotProduct, sq, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  have h2 : ∀ z : Fin p → ℝ, ∑ a : Fin p, ∑ b : Fin p, z a * z b * Γ a b = z ⬝ᵥ (Γ *ᵥ z) := by
    intro z
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  have h3 : ∑ a : Fin p, ∑ b : Fin p, Γ a b * Γ a b = (Γ * Γ).trace := by
    have ht : ∀ a b : Fin p, Γ a b = Γ b a := fun a b => by
      simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hΓ.eq b) a
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by rw [ht b a]
  have hprod : centeredOuterVec Γ u ⬝ᵥ centeredOuterVec Γ w =
      ∑ a : Fin p, ∑ b : Fin p, (u a * u b - Γ a b) * (w a * w b - Γ a b) := by
    simp only [dotProduct, centeredOuterVec_apply, Fintype.sum_prod_type]
  rw [hprod]
  have hexp : ∀ a b : Fin p, (u a * u b - Γ a b) * (w a * w b - Γ a b) =
      (u a * u b) * (w a * w b) - u a * u b * Γ a b - w a * w b * Γ a b + Γ a b * Γ a b :=
    fun a b => by ring
  simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [h1, h2 u, h2 w, h3]

/-- Exact decomposition `H = H₀ + q 1ᵀ + 1 qᵀ - 2 diag(q)` for real symmetric `Γ`. -/
theorem hadamardSqCentered_eq_decomp {n p : ℕ} {Γ : Matrix (Fin p) (Fin p) ℝ}
    (hΓ : Γ.IsHermitian) (x : Fin n → Fin p → ℝ) :
    let q := hadamardFluctVec Γ x
    let one : Fin n → ℝ := fun _ => 1
    hadamardSqCentered Γ x =
      hadamardSqCore Γ x + Matrix.vecMulVec q one + Matrix.vecMulVec one q -
        (2 : ℝ) • Matrix.diagonal q := by
  intro q one
  ext i j
  by_cases hij : i = j
  · subst hij
    simp only [hadamardSqCentered_apply, hadamardSqCore_apply, Matrix.add_apply, Matrix.sub_apply,
      Matrix.smul_apply, ↓reduceIte, smul_eq_mul, mul_zero, Matrix.vecMulVec_apply, one, mul_one,
      one_mul, Matrix.diagonal_apply_eq]
    ring
  · simp only [hadamardSqCentered_apply, hadamardSqCore_apply, Matrix.add_apply, Matrix.sub_apply,
      Matrix.smul_apply, ite_eq_right hij, smul_eq_mul, Matrix.vecMulVec_apply, one, mul_one,
      one_mul, Matrix.diagonal_apply_ne _ hij, mul_zero, sub_zero, centeredOuterVec_dotProduct hΓ,
      q, hadamardFluctVec_apply, normTraceSq_def, div_pow]
    ring

/-- Deterministic `L²` operator-norm bound from the Hadamard-square decomposition, valid for all
`n, p : ℕ` and real symmetric `Γ`. -/
theorem l2_opNorm_hadamardSqCentered_le {n p : ℕ} {Γ : Matrix (Fin p) (Fin p) ℝ}
    (hΓ : Γ.IsHermitian) (x : Fin n → Fin p → ℝ) :
    ‖hadamardSqCentered Γ x‖ ≤
      ‖hadamardSqCore Γ x‖ +
        2 * (√(n : ℝ) + 1) *
          ‖(WithLp.toLp 2 (hadamardFluctVec Γ x) : EuclideanSpace ℝ (Fin n))‖ := by
  set q := hadamardFluctVec Γ x
  set qE : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 q
  set one : Fin n → ℝ := fun _ => 1
  have h1_norm : ‖(WithLp.toLp 2 one : EuclideanSpace ℝ (Fin n))‖ = √(n : ℝ) := by
    rw [EuclideanSpace.norm_eq]
    simp [one]
  have hd_le : ‖Matrix.diagonal q‖ ≤ ‖qE‖ := by
    rw [Matrix.l2_opNorm_diagonal]
    exact (pi_norm_le_iff_of_nonneg (norm_nonneg qE)).2 fun i => PiLp.norm_apply_le qE i
  rw [hadamardSqCentered_eq_decomp hΓ x]
  have h1 := norm_sub_le (hadamardSqCore Γ x + Matrix.vecMulVec q one + Matrix.vecMulVec one q)
    ((2 : ℝ) • Matrix.diagonal q)
  have h2 := norm_add_le (hadamardSqCore Γ x + Matrix.vecMulVec q one) (Matrix.vecMulVec one q)
  have h3 := norm_add_le (hadamardSqCore Γ x) (Matrix.vecMulVec q one)
  rw [norm_smul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 2)] at h1
  rw [Cslib.ForMathlib.Matrix.l2_opNorm_vecMulVec, h1_norm] at h3 h2
  nlinarith

end HadamardSquare

/-! ### Non-vacuity witness -/

private example :
    let Γ : Matrix (Fin 2) (Fin 2) ℝ := 1
    let x : Fin 2 → Fin 2 → ℝ := fun i => Pi.single i 1
    (hadamardSqCentered Γ x).IsHermitian ∧
      ‖centeringMat 2‖ = 1 ∧
      (centeredMat 1 1 (hadamardSqCentered Γ x) - hadamardSqCentered Γ x).rank ≤ 2 ∧
      ‖hadamardSqCentered Γ x‖ ≤
        ‖hadamardSqCore Γ x‖ +
          2 * (√(2 : ℝ) + 1) *
            ‖(WithLp.toLp 2 (hadamardFluctVec Γ x) : EuclideanSpace ℝ (Fin 2))‖ := by
  refine ⟨isHermitian_hadamardSqCentered _ _, (l2_opNorm_centeringMat_eq_one_iff 2).mpr (by omega),
    rank_doubleCentered_sub_le_two _, l2_opNorm_hadamardSqCentered_le Matrix.isHermitian_one _⟩

end Cslib.MachineLearning.Kernel.RandomMatrix
