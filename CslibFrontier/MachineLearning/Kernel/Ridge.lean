/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.MachineLearning.Kernel.Basic
public import CslibFrontier.MachineLearning.Kernel.Representer
public import CslibFrontier.MachineLearning.LossMinimization.Squared
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Closed-form kernel ridge regression from the shifted Gram system

This module solves kernel ridge regression in closed form over any real reproducing kernel Hilbert
space `H` (without finite-dimensionality or compactness assumptions) by solving the shifted sample
Gram linear system [ShalevShwartzBenDavid2014, Section 16.2 and Exercise 16.3]:

1. **Shifted Gram system.** Given a kernel `K : Matrix X X ℝ`, sample inputs `x : Fin m → X`,
   labels `y : Fin m → ℝ`, and regularization weight `r > 0`, the shifted sample Gram matrix
   `kernelRidgeMatrix K x r = K.submatrix x x + (2 * m * r) • 1` is positive definite whenever
   `(K.submatrix x x).PosSemidef` (`posDef_kernelRidgeMatrix`), hence invertible via Mathlib's
   `Matrix.PosDef.isUnit`, `Matrix.PosDef.det_pos`, `Matrix.PosDef.mulVec_injective`, and
   `Matrix.PosDef.inv`. The dual coefficient vector `α = kernelRidgeCoeffs K x y r` is the unique
   solution to `kernelRidgeMatrix K x r *ᵥ α = y` (`kernelRidgeMatrix_mulVec_eq_iff`).
2. **Exact optimality and uniqueness over all of `H`.** For the predictor
   `f = kernelRidge H x y r = ∑ i, α i • feature H (x i)`, the shifted system gives the pointwise
   residual identity `f (x i) - y i = -(2 * m * r) * α i` (`kernelRidge_apply_sample_sub`). Pairing
   this with `⟪f, h⟫ = ∑ i, α i * h (x i)` yields the exact quadratic excess identity
   `J (f + h) - J f = (∑ i, h (x i)²) / (2 * m) + r * ‖h‖²` for **every** `h : H`, including
   directions outside `sampleSpan H x` (`kernelRidge_objective_sub`,
   `kernelRidge_empiricalRisk_add_sub`). Consequently `kernelRidge` is an unconstrained Tikhonov
   RLM rule (`isRLM_kernelRidge`) and is the **unique** minimizer of the kernel ridge objective on
   every sample (`isMinOn_kernelRidge_iff`, `Cslib.MachineLearning.IsRLM.eq_kernelRidge`).
3. **Repeated observations and non-unique dual representations.** Two finite kernel expansions
   agree in `H` if and only if their coefficient vectors have the same Gram image `G *ᵥ β = G *ᵥ α`
   (`sum_smul_feature_eq_iff`), and `β` minimizes `gramObjective` for squared loss if and only if
   `G *ᵥ β = G *ᵥ α` (`isMinOn_gramObjective_squaredLoss_iff`). When `G` is singular (for instance
   under repeated inputs `x i = x j` with `i ≠ j`), every `β ∈ α + ker G` represents the same
   unique RKHS minimizer `f` and satisfies the normal equations `G *ᵥ ((G + (2 * m * r) • 1) *ᵥ β -
   y) = 0`. Adding `(2 * m * r) • 1` shifts `ker G` from eigenvalue `0` to `2 * m * r > 0` and
   enforces the pointwise residual relation `α i = (y i - f (x i)) / (2 * m * r)`, uniquely fixing
   the `ker G` component of `α` (so repeated points with distinct labels receive distinct dual
   coefficients even though `f` assigns them a common prediction).
4. **Scaling and empty-sample conventions.** Both the library's `squaredLoss` and
   [ShalevShwartzBenDavid2014, Exercise 16.3, eqs. (16.8)-(16.9)] use the halved squared loss
   `(1 / (2 * m)) * ∑ i, (f (x i) - y i)²` with penalty weight `r = λ` on `‖f‖²`, so
   `isRLM_kernelRidge` and the shifted Gram system `(G + (2 * m * λ) • 1) *ᵥ α = y` match
   Exercise 16.3 directly (at `m = 1`, `G = [1]`, `y = [1]`, `r = λ = 1`, this gives `α = 1 / 3`).
   For callers using the equivalent doubled-objective unhalved squared-loss convention
   `(1 / m) * ∑ i, (f (x i) - y i)² + lam * ‖f‖²` with `lam = 2 * λ` (i.e., `r = lam / 2`),
   `kernelRidgeMatrix_half` gives `kernelRidgeMatrix K x (lam / 2) = G + (lam * m) • 1` and
   `isRLM_kernelRidge_sq` packages the corresponding unhalved-loss RLM rule. For `m = 0`, `Fin 0`
   is empty, the `0 × 0` shifted Gram matrix is vacuously positive definite, `empiricalRisk` is
   `0`, and `kernelRidge H x y r = 0` is the unique minimizer of `r * ‖f‖²`.

## Main definitions

* `Cslib.MachineLearning.Kernel.kernelRidgeMatrix`: the shifted sample Gram matrix
  `G + (2 * m * r) • 1`.
* `Cslib.MachineLearning.Kernel.kernelRidgeCoeffs`: the dual solution
  `(kernelRidgeMatrix K x r)⁻¹ *ᵥ y`.
* `Cslib.MachineLearning.Kernel.kernelRidge`: the explicit RKHS kernel ridge predictor
  `∑ i, α i • feature H (x i)`.

## Main results

* `Cslib.MachineLearning.Kernel.posDef_kernelRidgeMatrix`: positive definiteness of
  `kernelRidgeMatrix K x r` for `r > 0` and PSD sample Gram matrix.
* `Cslib.MachineLearning.Kernel.kernelRidgeMatrix_mulVec_eq_iff`: existence and uniqueness of the
  shifted Gram system solution `α = kernelRidgeCoeffs K x y r`.
* `Cslib.MachineLearning.Kernel.kernelRidge_apply_sample_sub`: pointwise residual identity
  `f (x i) - y i = -(2 * m * r) * α i`.
* `Cslib.MachineLearning.Kernel.kernelRidge_objective_sub`,
  `Cslib.MachineLearning.Kernel.kernelRidge_empiricalRisk_add_sub`: exact quadratic excess identity
  for arbitrary perturbations `h : H`.
* `Cslib.MachineLearning.Kernel.isMinOn_kernelRidge_iff`,
  `Cslib.MachineLearning.Kernel.isRLM_kernelRidge`,
  `Cslib.MachineLearning.IsRLM.eq_kernelRidge`: global optimality, `IsRLM` packaging, and
  uniqueness of the RKHS minimizer (directly matching [ShalevShwartzBenDavid2014,
  Exercise 16.3, eqs. (16.8)-(16.9)] at `r = λ`).
* `Cslib.MachineLearning.Kernel.sum_smul_feature_eq_iff`,
  `Cslib.MachineLearning.Kernel.isMinOn_gramObjective_squaredLoss_iff`: exact characterization of
  equal kernel expansions and `gramObjective` minimizers under singular Gram matrices.
* `Cslib.MachineLearning.Kernel.isRLM_kernelRidge_sq`: equivalent doubled-objective unhalved
  squared-loss corollary (`1 / m` loss with penalty `lam = 2 * λ`, shifted Gram matrix
  `G + (lam * m) • 1`).

## References

* [S. Shalev-Shwartz, S. Ben-David, *Understanding Machine Learning: From Theory to
  Algorithms*][ShalevShwartzBenDavid2014], Section 16.2 and Exercise 16.3 (p. 225)
-/

public noncomputable section

open Finset Matrix
open scoped BigOperators RealInnerProductSpace

namespace Cslib.MachineLearning.Kernel

/-! ### Shifted Gram matrix and linear system -/

section ShiftedGram

variable {X : Type*}

/-- The shifted sample Gram matrix `G + (2 * m * r) • 1` for kernel ridge regression with the
halved squared loss `squaredLoss`, directly matching [ShalevShwartzBenDavid2014, Exercise 16.3,
eqs. (16.8)-(16.9)] at `r = λ`. -/
def kernelRidgeMatrix (K : Matrix X X ℝ) {m : ℕ} (x : Fin m → X) (r : ℝ) :
    Matrix (Fin m) (Fin m) ℝ :=
  K.submatrix x x + (2 * (m : ℝ) * r) • 1

/-- Defining equation of `kernelRidgeMatrix`. -/
theorem kernelRidgeMatrix_def (K : Matrix X X ℝ) {m : ℕ} (x : Fin m → X) (r : ℝ) :
    kernelRidgeMatrix K x r = K.submatrix x x + (2 * (m : ℝ) * r) • 1 := by
  rw [kernelRidgeMatrix]

/-- Entrywise formula for the shifted sample Gram matrix `kernelRidgeMatrix`. -/
@[simp, scoped grind =]
theorem kernelRidgeMatrix_apply (K : Matrix X X ℝ) {m : ℕ} (x : Fin m → X) (r : ℝ)
    (i j : Fin m) :
    kernelRidgeMatrix K x r i j = K (x i) (x j) + if i = j then 2 * (m : ℝ) * r else 0 := by
  rw [kernelRidgeMatrix_def, Matrix.add_apply, Matrix.submatrix_apply, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul]
  split_ifs <;> ring

/-- At `r = lam / 2`, the shifted Gram matrix equals `G + (lam * m) • 1`, corresponding to the
doubled-objective unhalved squared-loss convention (`1 / m` residual average with penalty weight
`lam = 2 * λ` relative to [ShalevShwartzBenDavid2014, Exercise 16.3]). -/
theorem kernelRidgeMatrix_half (K : Matrix X X ℝ) {m : ℕ} (x : Fin m → X) (lam : ℝ) :
    kernelRidgeMatrix K x (lam / 2) = K.submatrix x x + (lam * (m : ℝ)) • 1 := by
  rw [kernelRidgeMatrix_def]
  congr 2
  ring

/-- The dual coefficient vector `α = (G + (2 * m * r) • 1)⁻¹ *ᵥ y` of kernel ridge regression. -/
def kernelRidgeCoeffs (K : Matrix X X ℝ) {m : ℕ} (x : Fin m → X) (y : Fin m → ℝ) (r : ℝ) :
    Fin m → ℝ :=
  (kernelRidgeMatrix K x r)⁻¹ *ᵥ y

/-- Defining equation of `kernelRidgeCoeffs`. -/
theorem kernelRidgeCoeffs_def (K : Matrix X X ℝ) {m : ℕ} (x : Fin m → X) (y : Fin m → ℝ)
    (r : ℝ) :
    kernelRidgeCoeffs K x y r = (kernelRidgeMatrix K x r)⁻¹ *ᵥ y := by
  rw [kernelRidgeCoeffs]

/-- For a positive semidefinite sample Gram matrix `K.submatrix x x` and `r > 0`, the shifted
Gram matrix `kernelRidgeMatrix K x r` is positive definite (hence invertible via
`Matrix.PosDef.isUnit`, `Matrix.PosDef.det_pos`, `Matrix.PosDef.mulVec_injective`, and
`Matrix.PosDef.inv`). -/
theorem posDef_kernelRidgeMatrix {K : Matrix X X ℝ} {m : ℕ} {x : Fin m → X}
    (hG : (K.submatrix x x).PosSemidef) {r : ℝ} (hr : 0 < r) :
    (kernelRidgeMatrix K x r).PosDef := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact ⟨by ext i; exact Fin.elim0 i, fun v hv => (hv (Subsingleton.elim v 0)).elim⟩
  · rw [kernelRidgeMatrix_def]
    exact Matrix.PosDef.posSemidef_add hG (Matrix.PosDef.one.smul (by positivity))

/-- The dual coefficient vector `kernelRidgeCoeffs K x y r` satisfies the shifted Gram system
`kernelRidgeMatrix K x r *ᵥ α = y`. -/
@[simp, scoped grind =]
theorem kernelRidgeMatrix_mulVec_kernelRidgeCoeffs {K : Matrix X X ℝ} {m : ℕ} {x : Fin m → X}
    (hG : (K.submatrix x x).PosSemidef) (y : Fin m → ℝ) {r : ℝ} (hr : 0 < r) :
    kernelRidgeMatrix K x r *ᵥ kernelRidgeCoeffs K x y r = y := by
  rw [kernelRidgeCoeffs_def, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _
      ((Matrix.isUnit_iff_isUnit_det _).mp (posDef_kernelRidgeMatrix hG hr).isUnit),
    Matrix.one_mulVec]

/-- Existence and uniqueness of the shifted Gram linear system solution: for PSD sample Gram
matrix and `r > 0`, `α` solves `kernelRidgeMatrix K x r *ᵥ α = y` if and only if
`α = kernelRidgeCoeffs K x y r`. -/
theorem kernelRidgeMatrix_mulVec_eq_iff {K : Matrix X X ℝ} {m : ℕ} {x : Fin m → X}
    (hG : (K.submatrix x x).PosSemidef) (y : Fin m → ℝ) {r : ℝ} (hr : 0 < r) (α : Fin m → ℝ) :
    kernelRidgeMatrix K x r *ᵥ α = y ↔ α = kernelRidgeCoeffs K x y r := by
  constructor
  · intro hα
    exact (posDef_kernelRidgeMatrix hG hr).mulVec_injective
      (hα.trans (kernelRidgeMatrix_mulVec_kernelRidgeCoeffs hG y hr).symm)
  · rintro rfl
    exact kernelRidgeMatrix_mulVec_kernelRidgeCoeffs hG y hr

end ShiftedGram

/-! ### Explicit RKHS predictor, exact quadratic excess, and uniqueness -/

section RKHS

variable {X : Type*} (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [RKHS ℝ H X ℝ]

/-- The explicit kernel ridge regression predictor `∑ i, α i • feature H (x i)` in a real RKHS
`H`, where `α = kernelRidgeCoeffs (scalarKernel H) x y r`. -/
def kernelRidge {m : ℕ} (x : Fin m → X) (y : Fin m → ℝ) (r : ℝ) : H :=
  ∑ i, kernelRidgeCoeffs (scalarKernel H) x y r i • feature H (x i)

/-- Defining equation of `kernelRidge`. -/
theorem kernelRidge_def {m : ℕ} (x : Fin m → X) (y : Fin m → ℝ) (r : ℝ) :
    kernelRidge H x y r = ∑ i, kernelRidgeCoeffs (scalarKernel H) x y r i • feature H (x i) := by
  rw [kernelRidge]

/-- Point evaluation of `kernelRidge H x y r` at any input `z : X`. -/
theorem kernelRidge_apply {m : ℕ} (x : Fin m → X) (y : Fin m → ℝ) (r : ℝ) (z : X) :
    kernelRidge H x y r z =
      ∑ i, kernelRidgeCoeffs (scalarKernel H) x y r i * scalarKernel H (x i) z := by
  rw [kernelRidge_def, sum_smul_feature_apply]

/-- Pointwise residual identity: at every sample point `x i`, the kernel ridge predictor satisfies
`kernelRidge H x y r (x i) - y i = -(2 * m * r) * α i`. -/
theorem kernelRidge_apply_sample_sub {m : ℕ} (x : Fin m → X) (y : Fin m → ℝ) {r : ℝ}
    (hr : 0 < r) (i : Fin m) :
    kernelRidge H x y r (x i) - y i =
      -(2 * (m : ℝ) * r) * kernelRidgeCoeffs (scalarKernel H) x y r i := by
  have hsys := congrFun
    (kernelRidgeMatrix_mulVec_kernelRidgeCoeffs ((posSemidef_scalarKernel H).submatrix x) y hr) i
  rw [kernelRidgeMatrix_def, Matrix.add_mulVec, Pi.add_apply, Matrix.smul_mulVec,
    Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul, ← sum_smul_feature_apply_sample,
    ← kernelRidge_def] at hsys
  linarith

/-- Exact quadratic excess identity for kernel ridge regression: perturbing
`f = kernelRidge H x y r` by **any** `h : H` (including directions outside `sampleSpan H x`)
increases the regularized objective by `(∑ i, h (x i)²) / (2 * m) + r * ‖h‖²`. -/
theorem kernelRidge_objective_sub {m : ℕ} (x : Fin m → X) (y : Fin m → ℝ) {r : ℝ}
    (hr : 0 < r) (h : H) :
    let f := kernelRidge H x y r
    ((∑ i, ((f + h) (x i) - y i) ^ 2) / (2 * (m : ℝ)) + r * ‖f + h‖ ^ 2) -
      ((∑ i, (f (x i) - y i) ^ 2) / (2 * (m : ℝ)) + r * ‖f‖ ^ 2) =
      (∑ i, h (x i) ^ 2) / (2 * (m : ℝ)) + r * ‖h‖ ^ 2 := by
  dsimp only
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [kernelRidge_def]
  · set α := kernelRidgeCoeffs (scalarKernel H) x y r
    set f := kernelRidge H x y r
    have hinner : ⟪f, h⟫ = ∑ i, α i * h (x i) := by
      rw [show f = ∑ i, α i • feature H (x i) from kernelRidge_def H x y r, sum_inner]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [real_inner_smul_left, feature_inner]
    have hnorm : r * ‖f + h‖ ^ 2 - r * ‖f‖ ^ 2 =
        2 * r * (∑ i, α i * h (x i)) + r * ‖h‖ ^ 2 := by
      rw [norm_add_sq_real, hinner]
      ring
    have hterm : ∀ i : Fin m,
        ((f + h) (x i) - y i) ^ 2 - (f (x i) - y i) ^ 2 =
          -(4 * (m : ℝ) * r) * (α i * h (x i)) + h (x i) ^ 2 := by
      intro i
      rw [RKHS.coe_add, Pi.add_apply]
      linear_combination 2 * h (x i) * kernelRidge_apply_sample_sub H x y hr i
    have hsum :
        (∑ i, ((f + h) (x i) - y i) ^ 2) - (∑ i, (f (x i) - y i) ^ 2) =
          -(4 * (m : ℝ) * r) * (∑ i, α i * h (x i)) + ∑ i, h (x i) ^ 2 := by
      rw [← Finset.sum_sub_distrib, Finset.sum_congr rfl fun i _ => hterm i,
        Finset.sum_add_distrib, ← Finset.mul_sum]
    have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hm.ne'
    have hdiv :
        (∑ i, ((f + h) (x i) - y i) ^ 2) / (2 * (m : ℝ)) -
          (∑ i, (f (x i) - y i) ^ 2) / (2 * (m : ℝ)) =
          -(2 * r * (∑ i, α i * h (x i))) + (∑ i, h (x i) ^ 2) / (2 * (m : ℝ)) := by
      rw [← sub_div, hsum]
      field_simp [hmR]
      ring
    linarith

/-- Exact quadratic excess identity stated in terms of `empiricalRisk` and `squaredLoss` for an
arbitrary perturbation `h : H`. -/
theorem kernelRidge_empiricalRisk_add_sub {Z : Type*} (x : Z → X) (y : Z → ℝ) {r : ℝ}
    (hr : 0 < r) {m : ℕ} (S : Fin m → Z) (h : H) :
    let ℓ := fun f : H => fun z : Z => squaredLoss f (feature H (x z)) (y z)
    let f := kernelRidge H (x ∘ S) (y ∘ S) r
    (empiricalRisk ℓ S (f + h) + r * ‖f + h‖ ^ 2) -
      (empiricalRisk ℓ S f + r * ‖f‖ ^ 2) =
      (∑ i, h (x (S i)) ^ 2) / (2 * (m : ℝ)) + r * ‖h‖ ^ 2 := by
  have hrewrite : ∀ g : H,
      empiricalRisk (fun f : H => fun z : Z => squaredLoss f (feature H (x z)) (y z)) S g =
        (∑ i, (g (x (S i)) - y (S i)) ^ 2) / (2 * (m : ℝ)) := fun g => by
    simp only [empiricalRisk_eq_sum_div, squaredLoss_def, inner_feature, ← Finset.sum_div,
      div_div]
  simpa only [hrewrite, Function.comp_apply] using
    kernelRidge_objective_sub H (x ∘ S) (y ∘ S) hr h

/-- Global optimality and uniqueness: for `r > 0`, a predictor `g : H` minimizes the kernel ridge
regression objective over `H` if and only if `g = kernelRidge H (x ∘ S) (y ∘ S) r`. -/
theorem isMinOn_kernelRidge_iff {Z : Type*} (x : Z → X) (y : Z → ℝ) {r : ℝ} (hr : 0 < r)
    {m : ℕ} (S : Fin m → Z) (g : H) :
    IsMinOn
      (fun f : H =>
        empiricalRisk (fun f : H => fun z : Z => squaredLoss f (feature H (x z)) (y z)) S f +
          r * ‖f‖ ^ 2)
      Set.univ g ↔ g = kernelRidge H (x ∘ S) (y ∘ S) r := by
  let ℓ := fun f : H => fun z : Z => squaredLoss f (feature H (x z)) (y z)
  let f := kernelRidge H (x ∘ S) (y ∘ S) r
  constructor
  · intro hg
    have hle : empiricalRisk ℓ S g + r * ‖g‖ ^ 2 ≤ empiricalRisk ℓ S f + r * ‖f‖ ^ 2 :=
      hg (Set.mem_univ f)
    have hexcess := kernelRidge_empiricalRisk_add_sub H x y hr S (g - f)
    dsimp only at hexcess
    rw [show kernelRidge H (x ∘ S) (y ∘ S) r = f from rfl, add_sub_cancel] at hexcess
    have hnonneg : 0 ≤ (∑ i, (g - f) (x (S i)) ^ 2) / (2 * (m : ℝ)) := by positivity
    have hnorm_le : r * ‖g - f‖ ^ 2 ≤ 0 := by linarith
    have hnorm_eq : ‖g - f‖ = 0 :=
      sq_eq_zero_iff.1 (le_antisymm (nonpos_of_mul_nonpos_right hnorm_le hr) (sq_nonneg _))
    exact sub_eq_zero.1 (norm_eq_zero.1 hnorm_eq)
  · rintro rfl
    refine isMinOn_univ_iff.2 fun p => ?_
    have hexcess := kernelRidge_empiricalRisk_add_sub H x y hr S (p - f)
    dsimp only at hexcess
    rw [show kernelRidge H (x ∘ S) (y ∘ S) r = f from rfl, add_sub_cancel] at hexcess
    have hnonneg : 0 ≤ (∑ i, (p - f) (x (S i)) ^ 2) / (2 * (m : ℝ)) + r * ‖p - f‖ ^ 2 := by
      positivity
    linarith

/-- The closed-form predictor `kernelRidge` is an unconstrained Tikhonov RLM rule for
`squaredLoss` over any real RKHS `H`, directly matching [ShalevShwartzBenDavid2014,
Exercise 16.3, eqs. (16.8)-(16.9)] at `r = λ` (halved `1 / (2 * m)` squared loss and shifted
Gram system `(G + (2 * m * λ) • 1) *ᵥ α = y`). -/
theorem isRLM_kernelRidge {Z : Type*} (x : Z → X) (y : Z → ℝ) {r : ℝ} (hr : 0 < r) (m : ℕ) :
    IsRLM (fun f : H => fun z : Z => squaredLoss f (feature H (x z)) (y z))
      (fun f : H => r * ‖f‖ ^ 2) Set.univ
      (fun S : Fin m → Z => kernelRidge H (x ∘ S) (y ∘ S) r) :=
  ⟨fun _ => Set.mem_univ _, fun S => (isMinOn_kernelRidge_iff H x y hr S _).2 rfl⟩

variable {H} in
/-- Uniqueness of the kernel ridge RLM rule: every unconstrained Tikhonov RLM rule for
`squaredLoss` with `r > 0` equals `kernelRidge` on every sample `S`. -/
theorem _root_.Cslib.MachineLearning.IsRLM.eq_kernelRidge {Z : Type*} {x : Z → X} {y : Z → ℝ}
    {r : ℝ} (hr : 0 < r) {m : ℕ} {A : (Fin m → Z) → H}
    (hA : IsRLM (fun f : H => fun z : Z => squaredLoss f (feature H (x z)) (y z))
      (fun f : H => r * ‖f‖ ^ 2) Set.univ A) (S : Fin m → Z) :
    A S = kernelRidge H (x ∘ S) (y ∘ S) r :=
  (isMinOn_kernelRidge_iff H x y hr S (A S)).1 (hA.isMinOn S)

/-! ### Repeated observations and `gramObjective` minimizers -/

variable {H} in
/-- Two finite kernel expansions represent the same element of `H` if and only if their coefficient
vectors have the same image under the sample Gram matrix `G = (scalarKernel H).submatrix x x`. -/
theorem sum_smul_feature_eq_iff {m : ℕ} (x : Fin m → X) (α β : Fin m → ℝ) :
    (∑ i, β i • feature H (x i)) = ∑ i, α i • feature H (x i) ↔
      ((scalarKernel H).submatrix x x) *ᵥ β = ((scalarKernel H).submatrix x x) *ᵥ α := by
  have hsub :
      (∑ i, β i • feature H (x i)) - (∑ i, α i • feature H (x i)) =
        ∑ i, (β - α) i • feature H (x i) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Pi.sub_apply, sub_smul]
  have hzero : (β - α) ⬝ᵥ (((scalarKernel H).submatrix x x) *ᵥ (β - α)) = 0 ↔
      ((scalarKernel H).submatrix x x) *ᵥ (β - α) = 0 := by
    simpa only [star_trivial] using
      ((posSemidef_scalarKernel H).submatrix x).dotProduct_mulVec_zero_iff (x := β - α)
  rw [← sub_eq_zero, hsub, ← norm_eq_zero, ← sq_eq_zero_iff, norm_sum_smul_feature_sq, hzero,
    Matrix.mulVec_sub, sub_eq_zero]

/-- Characterization of all `gramObjective` minimizers for squared loss: a coefficient vector `β`
minimizes `gramObjective` if and only if `G *ᵥ β = G *ᵥ α`, where `α = kernelRidgeCoeffs ...` is
the unique solution of the shifted Gram system `(G + (2 * m * r) • 1) *ᵥ α = y`. -/
theorem isMinOn_gramObjective_squaredLoss_iff {Z : Type*} (x : Z → X) (y : Z → ℝ) {r : ℝ}
    (hr : 0 < r) {m : ℕ} (S : Fin m → Z) (β : Fin m → ℝ) :
    IsMinOn (gramObjective (scalarKernel H) x (fun t z => (t - y z) ^ 2 / 2) r S) Set.univ β ↔
      ((scalarKernel H).submatrix (x ∘ S) (x ∘ S)) *ᵥ β =
        ((scalarKernel H).submatrix (x ∘ S) (x ∘ S)) *ᵥ
          kernelRidgeCoeffs (scalarKernel H) (x ∘ S) (y ∘ S) r := by
  rw [← isMinOn_tikhonov_sum_smul_feature_iff H x (fun t z => (t - y z) ^ 2 / 2) hr.le S β]
  have hloss :
      (fun f : H => fun z : Z => (f (x z) - y z) ^ 2 / 2) =
        fun f : H => fun z : Z => squaredLoss f (feature H (x z)) (y z) := by
    ext f z
    rw [squaredLoss_def, inner_feature]
  rw [hloss, isMinOn_kernelRidge_iff H x y hr S, kernelRidge_def]
  exact sum_smul_feature_eq_iff (x ∘ S) _ β

/-! ### Unhalved squared-loss convention (doubled objective) -/

/-- Closed-form kernel ridge regression for the alternative doubled-objective unhalved squared
loss `(f (x z) - y z)²` (`1 / m` residual average) with regularization `lam > 0` (corresponding to
`lam = 2 * λ` relative to the halved-loss objective of [ShalevShwartzBenDavid2014,
Exercise 16.3]): `kernelRidge H (x ∘ S) (y ∘ S) (lam / 2)` is an unconstrained Tikhonov `IsRLM`
rule whose dual coefficients solve `(G + (lam * m) • 1) *ᵥ α = y ∘ S` (by
`kernelRidgeMatrix_half`). Uniqueness of the minimizer follows from `isMinOn_kernelRidge_iff` via
factor-2 scaling of the objective. -/
theorem isRLM_kernelRidge_sq {Z : Type*} (x : Z → X) (y : Z → ℝ) {lam : ℝ} (hlam : 0 < lam)
    (m : ℕ) :
    IsRLM (fun f : H => fun z : Z => (f (x z) - y z) ^ 2)
      (fun f : H => lam * ‖f‖ ^ 2) Set.univ
      (fun S : Fin m → Z => kernelRidge H (x ∘ S) (y ∘ S) (lam / 2)) := by
  refine ⟨fun _ => Set.mem_univ _, fun S => isMinOn_univ_iff.2 fun g => ?_⟩
  have hscale : ∀ f : H,
      empiricalRisk (fun f : H => fun z : Z => (f (x z) - y z) ^ 2) S f + lam * ‖f‖ ^ 2 =
        2 * (empiricalRisk (fun f : H => fun z : Z => squaredLoss f (feature H (x z)) (y z)) S f +
          (lam / 2) * ‖f‖ ^ 2) := fun f => by
    simp only [empiricalRisk_eq_sum_div, squaredLoss_def, inner_feature, ← Finset.sum_div]
    ring
  rw [hscale, hscale]
  exact mul_le_mul_of_nonneg_left
    ((isRLM_kernelRidge H x y (half_pos hlam) m).le S (Set.mem_univ g)) (by norm_num)

end RKHS

end Cslib.MachineLearning.Kernel
