/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Init
import CslibFrontier.MachineLearning.Kernel.Generalization
import CslibFrontier.MachineLearning.Kernel.Representer
import CslibFrontier.MachineLearning.Kernel.Ridge
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp

/-!
# Tests for positive definite kernels, RKHS, the Representer Theorem, and kernel generalization

Boundary and client witnesses exercising `CslibFrontier.MachineLearning.Kernel`:

* Negative witnesses confirming that negative-offset polynomial kernels (`c < 0` for both odd and
  even degree) and negative-rate exponential kernels (`γ < 0`) fail `Matrix.PosSemidef`.
* Strict-monotonicity boundary for the Generalized Representer Theorem: on a two-point RKHS with
  constant regularizer `Ω = 0`, a minimizer exists outside `sampleSpan`, whereas with `Ω(t) = t²`
  every minimizer lies in `sampleSpan` and corresponds to the Gram-matrix optimum.
* Non-degeneracy of the Gaussian RBF kernel on `ℝ²` (`gaussianKernel 1 p₀ p₁ < 1`), quantitative
  non-vacuity of `gaussianKernel_submatrix_margin_bound` (error penalty strictly below `1`), and
  dot-notation chaining of infinite-dimensional Gaussian RBF Soft-SVM / Ridge Regression existence
  with the Representer Theorem expansion.
* Closed-form kernel ridge regression witnesses: exact real-arithmetic constant-1 kernel solution
  on repeated inputs with distinct labels (exhibiting unique shifted-system coefficients with
  `α 0 ≠ α 1` alongside a distinct `gramObjective` minimizer representing the same predictor),
  a unit-sample `α = ![1 / 3]` (`r = 1`) and non-span perturbation witness for
  `kernelRidge_objective_sub`, an `r = 0` sharpness witness, and `IsRLM` chaining across the
  halved-loss `isRLM_kernelRidge`, `IsRLM.eq_kernelRidge`, and the doubled-objective unhalved-loss
  `isRLM_kernelRidge_sq`.
-/

set_option linter.privateModule false

open Cslib.MachineLearning Cslib.MachineLearning.Kernel Cslib.BitString
open scoped BigOperators ComplexOrder RealInnerProductSpace

namespace CslibFrontierTests.MachineLearning.Kernel

/-! ### Negative PDS kernel boundary witnesses -/

/-- The odd-degree polynomial kernel `(⟪x, y⟫ + c) ^ 1` fails to be positive semidefinite when
`c < 0`. -/
theorem not_posSemidef_polyKernel_neg_offset_odd : ¬ (polyKernel (E := ℝ) (-1) 1).PosSemidef := by
  intro h
  have h0 := h.diag_nonneg (i := (0 : ℝ))
  simp only [polyKernel_apply, inner_zero_left, zero_add, pow_one] at h0
  norm_num at h0

/-- Even for even degree `d = 2`, the polynomial kernel `(⟪x, y⟫ + c) ^ 2` fails to be positive
semidefinite when `c < 0` (on `{0, 1}` the Gram matrix `[[1, 1], [1, 0]]` has determinant `-1`),
showing `0 ≤ c` in `posSemidef_polyKernel` is essential for all `d ≥ 1`. -/
theorem not_posSemidef_polyKernel_neg_offset_even : ¬ (polyKernel (E := ℝ) (-1) 2).PosSemidef := by
  intro h
  let v : ℝ →₀ ℝ := Finsupp.single (0 : ℝ) 1 - Finsupp.single (1 : ℝ) 2
  have hv := h.2 v
  have hne : (0 : ℝ) ≠ 1 := zero_ne_one
  have hsupp : v.support = {(0 : ℝ), (1 : ℝ)} := by
    ext x
    simp only [v, Finsupp.mem_support_iff, FunLike.coe_sub, Pi.sub_apply,
      Finsupp.single_apply, Finset.mem_insert, Finset.mem_singleton]
    by_cases h0 : x = 0
    · subst h0; simp [hne]
    · by_cases h1 : x = 1
      · subst h1; simp [hne.symm]
      · simp [h0, h1]
  simp only [Finsupp.sum, hsupp, Finset.sum_pair hne, v, FunLike.coe_sub, Pi.sub_apply,
    Finsupp.single_apply, ite_true, ite_false, hne, hne.symm, sub_zero, zero_sub,
    star_trivial, polyKernel_apply, RCLike.inner_apply, conj_trivial] at hv
  norm_num at hv

/-- The exponential kernel `exp (γ * ⟪x, y⟫)` fails to be positive semidefinite when `γ < 0`,
showing the `0 ≤ γ` hypothesis of `posSemidef_expKernel` is essential. -/
theorem not_posSemidef_expKernel_neg : ¬ (expKernel (E := ℝ) (-1)).PosSemidef := by
  intro h
  let v : ℝ →₀ ℝ := Finsupp.single (1 : ℝ) 1 - Finsupp.single (-1 : ℝ) 1
  have hv := h.2 v
  have hne : (1 : ℝ) ≠ -1 := by norm_num
  have hq :
      (v.sum fun i xi => v.sum fun j xj => star xi * expKernel (E := ℝ) (-1) i j * xj) =
        2 * Real.exp (-1) - 2 * Real.exp 1 := by
    have hsupp : v.support = {(1 : ℝ), (-1 : ℝ)} := by
      ext x
      simp only [v, Finsupp.mem_support_iff, FunLike.coe_sub, Pi.sub_apply,
        Finsupp.single_apply, Finset.mem_insert, Finset.mem_singleton]
      by_cases h1 : x = 1
      · subst h1; simp [hne]
      · by_cases h2 : x = -1
        · subst h2; simp [hne.symm]
        · simp [h1, h2]
    simp only [Finsupp.sum, hsupp, Finset.sum_pair hne, v, FunLike.coe_sub, Pi.sub_apply,
      Finsupp.single_apply, ite_true, ite_false, hne, hne.symm, sub_zero, zero_sub,
      star_trivial, expKernel_apply, RCLike.inner_apply, conj_trivial]
    ring_nf
  rw [hq] at hv
  have hlt : Real.exp (-1 : ℝ) < Real.exp 1 := Real.exp_lt_exp.2 (by norm_num)
  linarith

/-! ### Representer Theorem strict-monotonicity boundary and Gram-matrix optimum -/

/-- On the two-point identity-kernel RKHS `H = ScalarRKHS (1 : Matrix (Fin 2) (Fin 2) ℝ)` with
single training point `x₀ = 0` and loss `(f 0 - 1)²`:
with constant regularizer `Ω = 0` (monotone, not strictly monotone), `feature H 0 + feature H 1`
is a global minimizer that lies **outside** `sampleSpan H (fun _ : Fin 1 => 0)`. -/
theorem representer_strictMono_boundary :
    have : Fact (1 : Matrix (Fin 2) (Fin 2) ℝ).PosSemidef := ⟨Matrix.PosSemidef.one⟩
    let H := ScalarRKHS (1 : Matrix (Fin 2) (Fin 2) ℝ)
    let x : Fin 1 → Fin 2 := fun _ => 0
    ∃ f : H,
      (∀ p : H, (f (x 0) - 1) ^ 2 + (0 : ℝ) ≤ (p (x 0) - 1) ^ 2 + 0) ∧
      f ∉ sampleSpan H x := by
  have : Fact (1 : Matrix (Fin 2) (Fin 2) ℝ).PosSemidef := ⟨Matrix.PosSemidef.one⟩
  let H := ScalarRKHS (1 : Matrix (Fin 2) (Fin 2) ℝ)
  let x : Fin 1 → Fin 2 := fun _ => 0
  refine ⟨feature H 0 + feature H 1, ?_, ?_⟩
  · intro p
    have hf0 : (feature H 0 + feature H 1) (x 0) = 1 := by
      simp [x, H]
    rw [hf0]
    nlinarith
  · intro hmem
    obtain ⟨α, hα⟩ := (mem_sampleSpan_iff H).1 hmem
    have h1 := congrArg (fun g : H => g (1 : Fin 2)) hα
    have hker10 : scalarKernel H 1 0 = 0 := by simp [H]
    have hker11 : scalarKernel H 1 1 = 1 := by simp [H]
    have hker01 : scalarKernel H 0 1 = 0 := by simp [H]
    rw [RKHS.coe_add, Pi.add_apply, feature_apply, feature_apply, sum_smul_feature_apply,
      Fin.sum_univ_one] at h1
    simp only [hker10, hker11, hker01] at h1
    norm_num at h1

/-- With Tikhonov regularizer `Ω t = t²`, `(1/2) • feature H 0` is certified as a global minimizer
over `ScalarRKHS (1 : Matrix (Fin 2) (Fin 2) ℝ)` via `isMinOn_tikhonov_sum_smul_feature_iff`. -/
theorem tikhonov_gram_minimizer_witness :
    have : Fact (1 : Matrix (Fin 2) (Fin 2) ℝ).PosSemidef := ⟨Matrix.PosSemidef.one⟩
    let H := ScalarRKHS (1 : Matrix (Fin 2) (Fin 2) ℝ)
    let S : Fin 1 → Fin 2 × ℝ := fun _ => (0, 1)
    let loss : ℝ → Fin 2 × ℝ → ℝ := fun t z => (t - z.2) ^ 2
    IsMinOn
      (fun f : H =>
        empiricalRisk (fun f : H => fun z : Fin 2 × ℝ => loss (f z.1) z) S f + 1 * ‖f‖ ^ 2)
      Set.univ (∑ i : Fin 1, (fun _ : Fin 1 => (1 / 2 : ℝ)) i • feature H (S i).1) := by
  have : Fact (1 : Matrix (Fin 2) (Fin 2) ℝ).PosSemidef := ⟨Matrix.PosSemidef.one⟩
  let H := ScalarRKHS (1 : Matrix (Fin 2) (Fin 2) ℝ)
  let S : Fin 1 → Fin 2 × ℝ := fun _ => (0, 1)
  let loss : ℝ → Fin 2 × ℝ → ℝ := fun t z => (t - z.2) ^ 2
  rw [isMinOn_tikhonov_sum_smul_feature_iff H Prod.fst loss zero_le_one S]
  intro β _
  have hker00 : scalarKernel H 0 0 = 1 := by simp [H]
  change gramObjective (scalarKernel H) Prod.fst loss 1 S (fun _ => 1 / 2) ≤
    gramObjective (scalarKernel H) Prod.fst loss 1 S β
  simp only [gramObjective_def, Finset.expect_univ, Fintype.card_fin, Fin.sum_univ_one,
    Matrix.mulVec, dotProduct, Matrix.submatrix_apply, Function.comp_apply, S, loss, hker00]
  norm_num
  nlinarith [sq_nonneg (β 0 - 1 / 2)]

/-! ### Gaussian RBF non-degeneracy, quantitative margin bound, and RLM chaining -/

/-- The Gaussian RBF kernel (`σ = 1`) is non-degenerate on `ℝ²`: distinct points have off-diagonal
kernel entry strictly less than `1`. -/
theorem gaussian_rbf_off_diag_lt_one :
    let p₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 0]
    let p₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    gaussianKernel 1 p₀ p₁ < 1 := by
  dsimp only
  let p₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 0]
  let p₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  rw [gaussianKernel_apply, Real.exp_lt_one_iff]
  have hne : p₀ ≠ p₁ := by
    intro h
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v.ofLp 0) h
    simp [p₀, p₁] at h0
  have hpos : 0 < ‖p₀ - p₁‖ ^ 2 := sq_pos_of_pos (norm_sub_pos_iff.2 hne)
  nlinarith

/-- Quantitative non-vacuity of `gaussianKernel_submatrix_margin_bound` on a two-point subset of
`ℝ²`: at `B = 1`, `ρ = 1`, `m = 100`, `δ = 1 / 10`, the generalization penalty is strictly below
`1` (in fact `< 1/2`), so the probability bound constrains a genuinely non-empty error regime. -/
theorem gaussian_rbf_margin_nonvacuous (D : PMF (Fin 2 × Bool)) :
    let ι : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![WithLp.toLp 2 ![0, 0], WithLp.toLp 2 ![1, 0]]
    2 * (1 : ℝ) / (1 * √(100 : ℕ)) + √(Real.log (1 / (1 / 10)) / (2 * (100 : ℕ))) < 1 ∧
      ((Cslib.Probability.PMF.pi fun _ : Fin 100 => D).toOuterMeasure
        {S | ∃ h ∈ kernelPredictors
              ((gaussianKernel (E := EuclideanSpace ℝ (Fin 2)) 1).submatrix ι ι)
              ((posSemidef_gaussianKernel one_ne_zero).submatrix ι) 1,
          empiricalMarginLoss 1 h S +
            2 * 1 / (1 * √(100 : ℕ)) + √(Real.log (1 / (1 / 10)) / (2 * (100 : ℕ))) <
            (D.toOuterMeasure {p | signVal p.2 * h p.1 ≤ 0}).toReal}).toReal ≤ 1 / 10 := by
  let ι : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![WithLp.toLp 2 ![0, 0], WithLp.toLp 2 ![1, 0]]
  refine ⟨?_, gaussianKernel_submatrix_margin_bound ι one_ne_zero D (by decide) zero_le_one
    zero_lt_one (by norm_num)⟩
  have hsqrt100 : √((100 : ℕ) : ℝ) = 10 := by
    rw [show ((100 : ℕ) : ℝ) = (10 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hlog : Real.log (1 / (1 / 10 : ℝ)) ≤ 9 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 / (1 / 10 : ℝ) by norm_num)
    linarith
  have hconf : √(Real.log (1 / (1 / 10 : ℝ)) / (2 * (100 : ℕ))) ≤ 1 / 2 := by
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num at hlog ⊢
    linarith
  rw [hsqrt100]
  linarith

/-- Global existence of Kernel Soft-SVM and Kernel Ridge Regression minimizers in the
infinite-dimensional Gaussian RBF RKHS on `ℝ²`, chained directly with
`IsRLM.exists_eq_sum_smul_feature` via dot notation. -/
theorem gaussian_rbf_rlm_existence (m : ℕ) :
    have : Fact (gaussianKernel (E := EuclideanSpace ℝ (Fin 2)) 1).PosSemidef :=
      ⟨posSemidef_gaussianKernel one_ne_zero⟩
    let H := ScalarRKHS (gaussianKernel (E := EuclideanSpace ℝ (Fin 2)) 1)
    (∃ A : (Fin m → EuclideanSpace ℝ (Fin 2) × ℝ) → H,
      IsRLM (fun f : H => fun z => hingeLoss f (feature H z.1) z.2)
        (fun f : H => (1 : ℝ) * ‖f‖ ^ 2) Set.univ A ∧
      ∀ S, ∃ α : Fin m → ℝ, A S = ∑ i, α i • feature H (S i).1) ∧
    (∃ A : (Fin m → EuclideanSpace ℝ (Fin 2) × ℝ) → H,
      IsRLM (fun f : H => fun z => squaredLoss f (feature H z.1) z.2)
        (fun f : H => (1 : ℝ) * ‖f‖ ^ 2) Set.univ A ∧
      ∀ S, ∃ α : Fin m → ℝ, A S = ∑ i, α i • feature H (S i).1) := by
  have : Fact (gaussianKernel (E := EuclideanSpace ℝ (Fin 2)) 1).PosSemidef :=
    ⟨posSemidef_gaussianKernel one_ne_zero⟩
  let H := ScalarRKHS (gaussianKernel (E := EuclideanSpace ℝ (Fin 2)) 1)
  obtain ⟨A₁, hA₁⟩ := exists_isRLM_kernelSoftSVM H Prod.fst Prod.snd zero_lt_one m
  obtain ⟨A₂, hA₂⟩ := exists_isRLM_kernelRidge H Prod.fst Prod.snd zero_lt_one m
  exact ⟨⟨A₁, hA₁, fun S => hA₁.exists_eq_sum_smul_feature Prod.fst
      (fun f g z hfg => by simp only [hingeLoss_def, inner_feature, hfg]) zero_lt_one S⟩,
    ⟨A₂, hA₂, fun S => hA₂.exists_eq_sum_smul_feature Prod.fst
      (fun f g z hfg => by simp only [squaredLoss_def, inner_feature, hfg]) zero_lt_one S⟩⟩

/-! ### Kernel ridge regression: shifted Gram system and repeated observations -/

section KernelRidge

open Matrix

private theorem posSemidef_constOne : (Matrix.of fun _ _ : Unit => (1 : ℝ)).PosSemidef := by
  have h : (Matrix.of fun _ _ : Unit => (1 : ℝ)) =
      Matrix.vecMulVec (fun _ : Unit => (1 : ℝ)) (star fun _ : Unit => (1 : ℝ)) := by
    ext _ _
    simp [Matrix.vecMulVec_apply]
  rw [h]
  exact Matrix.posSemidef_vecMulVec_self_star (fun _ : Unit => (1 : ℝ))

/-- Exact real-arithmetic closed form for kernel ridge regression on two copies of a single input
with constant-1 kernel and arbitrary labels `![y₀, y₁]`: the shifted system uniquely determines
`α` with `α 0 ≠ α 1` when `y₀ ≠ y₁`, while the fitted function takes the constant value
`((y₀ + y₁) / 2) / (1 + 2 * r)` at every point. -/
theorem kernelRidge_repeated_point_closed_form (y₀ y₁ : ℝ) {r : ℝ} (hr : 0 < r) :
    have : Fact (Matrix.of fun _ _ : Unit => (1 : ℝ)).PosSemidef := ⟨posSemidef_constOne⟩
    let K : Matrix Unit Unit ℝ := Matrix.of fun _ _ => 1
    let H := ScalarRKHS K
    let x : Fin 2 → Unit := fun _ => ()
    let α : Fin 2 → ℝ := kernelRidgeCoeffs K x ![y₀, y₁] r
    α = ![((1 + 4 * r) * y₀ - y₁) / (8 * r * (1 + 2 * r)),
          ((1 + 4 * r) * y₁ - y₀) / (8 * r * (1 + 2 * r))] ∧
      ∀ z : Unit, kernelRidge H x ![y₀, y₁] r z = ((y₀ + y₁) / 2) / (1 + 2 * r) := by
  have : Fact (Matrix.of fun _ _ : Unit => (1 : ℝ)).PosSemidef := ⟨posSemidef_constOne⟩
  let K : Matrix Unit Unit ℝ := Matrix.of fun _ _ => 1
  let H := ScalarRKHS K
  let x : Fin 2 → Unit := fun _ => ()
  let α₀ : Fin 2 → ℝ :=
    ![((1 + 4 * r) * y₀ - y₁) / (8 * r * (1 + 2 * r)),
      ((1 + 4 * r) * y₁ - y₀) / (8 * r * (1 + 2 * r))]
  have hr1 : 0 < 1 + 2 * r := by linarith
  have hα : α₀ = kernelRidgeCoeffs K x ![y₀, y₁] r := by
    refine (kernelRidgeMatrix_mulVec_eq_iff (posSemidef_constOne.submatrix x) ![y₀, y₁] hr α₀).1 ?_
    ext i
    fin_cases i <;>
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, kernelRidgeMatrix_apply, x, α₀,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue, Fin.zero_eta,
        Fin.mk_one, ite_true, ite_false, zero_ne_one, one_ne_zero, Nat.cast_ofNat] <;>
      field_simp [hr.ne', hr1.ne'] <;> ring
  refine ⟨hα.symm, fun z => ?_⟩
  rw [kernelRidge_apply, scalarKernel_scalarRKHS, ← hα, Fin.sum_univ_two]
  simp only [α₀, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]
  field_simp [hr.ne', hr1.ne']
  ring

/-- Under repeated inputs with distinct labels (`y = ![1, 3]`), the shifted Gram system selects a
unique dual vector `α` with `α 0 ≠ α 1`, whereas the constant coefficient vector
`β = fun _ => 1 / (1 + 2 * r)` differs from `α` yet represents the exact same RKHS minimizer
(with common fitted value `2 / (1 + 2 * r)`) and minimizes `gramObjective`. -/
theorem kernelRidge_repeated_point_distinct_coeffs {r : ℝ} (hr : 0 < r) :
    have : Fact (Matrix.of fun _ _ : Unit => (1 : ℝ)).PosSemidef := ⟨posSemidef_constOne⟩
    let K : Matrix Unit Unit ℝ := Matrix.of fun _ _ => 1
    let H := ScalarRKHS K
    let S : Fin 2 → Unit × ℝ := ![((), (1 : ℝ)), ((), (3 : ℝ))]
    let α : Fin 2 → ℝ := kernelRidgeCoeffs (scalarKernel H) (Prod.fst ∘ S) (Prod.snd ∘ S) r
    let β : Fin 2 → ℝ := fun _ => 1 / (1 + 2 * r)
    α 0 ≠ α 1 ∧
      β ≠ α ∧
      (∀ z : Unit, kernelRidge H (Prod.fst ∘ S) (Prod.snd ∘ S) r z = 2 / (1 + 2 * r)) ∧
      (∑ i, β i • feature H (S i).1) = kernelRidge H (Prod.fst ∘ S) (Prod.snd ∘ S) r ∧
      IsMinOn (gramObjective (scalarKernel H) Prod.fst (fun t z => (t - z.2) ^ 2 / 2) r S)
        Set.univ β := by
  have : Fact (Matrix.of fun _ _ : Unit => (1 : ℝ)).PosSemidef := ⟨posSemidef_constOne⟩
  dsimp only
  let K : Matrix Unit Unit ℝ := Matrix.of fun _ _ => 1
  let H := ScalarRKHS K
  let S : Fin 2 → Unit × ℝ := ![((), (1 : ℝ)), ((), (3 : ℝ))]
  let β : Fin 2 → ℝ := fun _ => 1 / (1 + 2 * r)
  have hx : Prod.fst ∘ S = (fun _ : Fin 2 => ()) := Subsingleton.elim _ _
  have hy : Prod.snd ∘ S = ![(1 : ℝ), 3] := by ext i; fin_cases i <;> rfl
  obtain ⟨hα, hfit⟩ := kernelRidge_repeated_point_closed_form 1 3 hr
  have hr1 : 0 < 1 + 2 * r := by linarith
  have hαS : kernelRidgeCoeffs (scalarKernel H) (Prod.fst ∘ S) (Prod.snd ∘ S) r =
      ![((1 + 4 * r) * 1 - 3) / (8 * r * (1 + 2 * r)),
        ((1 + 4 * r) * 3 - 1) / (8 * r * (1 + 2 * r))] := by
    rw [scalarKernel_scalarRKHS, hx, hy, hα]
  have hα01 : kernelRidgeCoeffs (scalarKernel H) (Prod.fst ∘ S) (Prod.snd ∘ S) r 0 ≠
      kernelRidgeCoeffs (scalarKernel H) (Prod.fst ∘ S) (Prod.snd ∘ S) r 1 := by
    rw [hαS]
    intro heq
    have hdiff : (((1 + 4 * r) * 1 - 3) / (8 * r * (1 + 2 * r))) -
        (((1 + 4 * r) * 3 - 1) / (8 * r * (1 + 2 * r))) = 0 := sub_eq_zero.2 heq
    have hsimp : (((1 + 4 * r) * 1 - 3) / (8 * r * (1 + 2 * r))) -
        (((1 + 4 * r) * 3 - 1) / (8 * r * (1 + 2 * r))) = -(1 / (2 * r)) := by
      field_simp [hr.ne', hr1.ne']; ring
    have : (0 : ℝ) < 1 / (2 * r) := by positivity
    linarith
  have hGeq : ((scalarKernel H).submatrix (Prod.fst ∘ S) (Prod.fst ∘ S)) *ᵥ β =
      ((scalarKernel H).submatrix (Prod.fst ∘ S) (Prod.fst ∘ S)) *ᵥ
        kernelRidgeCoeffs (scalarKernel H) (Prod.fst ∘ S) (Prod.snd ∘ S) r := by
    rw [hαS, scalarKernel_scalarRKHS]
    ext i
    fin_cases i <;>
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.submatrix_apply, β,
        Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue] <;>
      field_simp [hr.ne', hr1.ne'] <;> ring
  refine ⟨hα01, fun hβα => hα01 ((congrFun hβα 0).symm.trans (congrFun hβα 1)), fun z => ?_,
    ?_, (isMinOn_gramObjective_squaredLoss_iff H Prod.fst Prod.snd hr S β).2 hGeq⟩
  · change kernelRidge H (Prod.fst ∘ S) (Prod.snd ∘ S) r z = 2 / (1 + 2 * r)
    rw [hx, hy, hfit z]
    ring
  · change (∑ i, β i • feature H (S i).1) = kernelRidge H (Prod.fst ∘ S) (Prod.snd ∘ S) r
    rw [kernelRidge_def]
    exact (sum_smul_feature_eq_iff (Prod.fst ∘ S) _ β).2 hGeq

/-- Non-span perturbation and unit-sample scaling witness: on the two-point identity-kernel
RKHS with single sample point `x₀ = 0` and label `y₀ = 1` (`m = 1`, `G = [1]`), at `r = 1` the
halved-loss shifted Gram system gives `α = ![1 / 3]` (contrast `1 / 2` for unhalved loss in
`tikhonov_gram_minimizer_witness`), and perturbing `kernelRidge` by
`h = feature H 1 ∉ sampleSpan` increases the objective by exactly `r`. -/
theorem kernelRidge_objective_sub_nonspan {r : ℝ} (hr : 0 < r) :
    have : Fact (1 : Matrix (Fin 2) (Fin 2) ℝ).PosSemidef := ⟨Matrix.PosSemidef.one⟩
    let H := ScalarRKHS (1 : Matrix (Fin 2) (Fin 2) ℝ)
    let x : Fin 1 → Fin 2 := fun _ => 0
    let y : Fin 1 → ℝ := ![1]
    let f := kernelRidge H x y r
    let h := feature H 1
    kernelRidgeCoeffs (scalarKernel H) x y 1 = ![1 / 3] ∧
      h ∉ sampleSpan H x ∧
      ((∑ i, ((f + h) (x i) - y i) ^ 2) / (2 * (1 : ℕ)) + r * ‖f + h‖ ^ 2) -
        ((∑ i, (f (x i) - y i) ^ 2) / (2 * (1 : ℕ)) + r * ‖f‖ ^ 2) = r := by
  have : Fact (1 : Matrix (Fin 2) (Fin 2) ℝ).PosSemidef := ⟨Matrix.PosSemidef.one⟩
  let H := ScalarRKHS (1 : Matrix (Fin 2) (Fin 2) ℝ)
  let x : Fin 1 → Fin 2 := fun _ => 0
  let y : Fin 1 → ℝ := ![1]
  refine ⟨?_, ?_, ?_⟩
  · symm
    refine (kernelRidgeMatrix_mulVec_eq_iff ((posSemidef_scalarKernel H).submatrix x) y
      zero_lt_one ![1 / 3]).1 ?_
    ext i
    fin_cases i
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_one, kernelRidgeMatrix_apply, x, y, H,
      scalarKernel_scalarRKHS, Matrix.one_apply_eq, Matrix.cons_val_zero, Fin.isValue, Nat.cast_one]
    norm_num
  · intro hmem
    obtain ⟨α, hα⟩ := (mem_sampleSpan_iff H).1 hmem
    have h1 := congrArg (fun g : H => g (1 : Fin 2)) hα
    rw [feature_apply, sum_smul_feature_apply, Fin.sum_univ_one] at h1
    simp [H] at h1
  · rw [kernelRidge_objective_sub H x y hr (feature H 1)]
    have hval : feature H 1 (0 : Fin 2) = 0 := by simp [H]
    have hnorm : ‖feature H 1‖ ^ 2 = 1 := by
      rw [norm_feature_sq]
      simp [H]
    simp [x, hval, hnorm]

/-- Sharpness boundary at `r = 0`: on the constant-1 kernel with two repeated points, the
unregularized matrix `kernelRidgeMatrix K x 0` is neither positive definite nor invertible. -/
theorem kernelRidgeMatrix_not_posDef_at_zero :
    let K : Matrix Unit Unit ℝ := Matrix.of fun _ _ => 1
    let x : Fin 2 → Unit := fun _ => ()
    ¬ (kernelRidgeMatrix K x 0).PosDef ∧ ¬ IsUnit (kernelRidgeMatrix K x 0) := by
  let K : Matrix Unit Unit ℝ := Matrix.of fun _ _ => 1
  let x : Fin 2 → Unit := fun _ => ()
  let v : Fin 2 → ℝ := ![1, -1]
  have hv0 : v ≠ 0 := fun h => by
    have h0 := congrFun h 0
    simp [v] at h0
  have hMv : kernelRidgeMatrix K x 0 *ᵥ v = 0 := by
    ext i
    fin_cases i <;>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, kernelRidgeMatrix_apply, K, x, v]
  refine ⟨fun hpd => hv0 (hpd.mulVec_injective (hMv.trans (Matrix.mulVec_zero _).symm)),
    fun hu => hv0 ?_⟩
  have hinv := Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hu)
  calc v = 1 *ᵥ v := (Matrix.one_mulVec v).symm
    _ = ((kernelRidgeMatrix K x 0)⁻¹ * kernelRidgeMatrix K x 0) *ᵥ v := by rw [hinv]
    _ = (kernelRidgeMatrix K x 0)⁻¹ *ᵥ (kernelRidgeMatrix K x 0 *ᵥ v) :=
      (Matrix.mulVec_mulVec _ _ _).symm
    _ = 0 := by rw [hMv, Matrix.mulVec_zero]

/-- Chaining witness linking the halved-loss `isRLM_kernelRidge` (`r = λ`),
`exists_isRLM_kernelRidge`, and `IsRLM.eq_kernelRidge` with the doubled-objective unhalved-loss
corollary `isRLM_kernelRidge_sq` and `kernelRidgeMatrix_half` (`lam = 2 * r`). -/
theorem kernelRidge_rlm_chaining {r : ℝ} (hr : 0 < r) (m : ℕ) :
    have : Fact (gaussianKernel (E := EuclideanSpace ℝ (Fin 2)) 1).PosSemidef :=
      ⟨posSemidef_gaussianKernel one_ne_zero⟩
    let H := ScalarRKHS (gaussianKernel (E := EuclideanSpace ℝ (Fin 2)) 1)
    let Z := EuclideanSpace ℝ (Fin 2) × ℝ
    IsRLM (fun f : H => fun z : Z => squaredLoss f (feature H z.1) z.2)
        (fun f : H => r * ‖f‖ ^ 2) Set.univ
        (fun S : Fin m → Z => kernelRidge H (Prod.fst ∘ S) (Prod.snd ∘ S) r) ∧
      (∀ A : (Fin m → Z) → H,
        IsRLM (fun f : H => fun z : Z => squaredLoss f (feature H z.1) z.2)
          (fun f : H => r * ‖f‖ ^ 2) Set.univ A →
        ∀ S, A S = kernelRidge H (Prod.fst ∘ S) (Prod.snd ∘ S) r) ∧
      IsRLM (fun f : H => fun z : Z => (f z.1 - z.2) ^ 2)
        (fun f : H => (2 * r) * ‖f‖ ^ 2) Set.univ
        (fun S : Fin m → Z => kernelRidge H (Prod.fst ∘ S) (Prod.snd ∘ S) ((2 * r) / 2)) ∧
      (∀ x : Fin m → EuclideanSpace ℝ (Fin 2),
        kernelRidgeMatrix (scalarKernel H) x ((2 * r) / 2) =
          (scalarKernel H).submatrix x x + ((2 * r) * (m : ℝ)) • 1) := by
  have : Fact (gaussianKernel (E := EuclideanSpace ℝ (Fin 2)) 1).PosSemidef :=
    ⟨posSemidef_gaussianKernel one_ne_zero⟩
  let H := ScalarRKHS (gaussianKernel (E := EuclideanSpace ℝ (Fin 2)) 1)
  obtain ⟨A, hA⟩ := exists_isRLM_kernelRidge H (Z := EuclideanSpace ℝ (Fin 2) × ℝ)
    Prod.fst Prod.snd hr m
  have _ : ∀ S, A S = kernelRidge H (Prod.fst ∘ S) (Prod.snd ∘ S) r :=
    fun S => hA.eq_kernelRidge hr S
  exact ⟨isRLM_kernelRidge H Prod.fst Prod.snd hr m,
    fun _ hB S => hB.eq_kernelRidge hr S,
    isRLM_kernelRidge_sq H Prod.fst Prod.snd (by positivity : 0 < 2 * r) m,
    fun x => kernelRidgeMatrix_half (scalarKernel H) x (2 * r)⟩

end KernelRidge

end CslibFrontierTests.MachineLearning.Kernel
