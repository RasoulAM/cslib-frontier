/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Def
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Covariance
public import Mathlib.Probability.Process.Adapted
import CslibFrontier.Foundations.Analysis.InnerProductSpace.LeastSquares
import CslibFrontier.Foundations.MeasureTheory.Function.L2Space
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence

/-!
# Mean squared error estimation

A random vector `Y` is estimated from an observed random vector `X`. The best estimate, in the sense
of the mean squared error, is the conditional expectation. The best estimate that is linear in `X`,
or affine in `X`, only depends on second moments when all variables have finite second moments.

The mean squared errors `Cslib.Probability.linearError` and `Cslib.Probability.affineError` take
values in `ℝ≥0∞` (as sums of squared `L²(μ)` seminorms), so estimates whose residuals lie outside
`L²(μ)` evaluate to `⊤` rather than collapsing to `0` under Bochner `integral_undef`. Best linear
and affine estimates exist unconditionally for arbitrary measures and random vectors. In the
orthogonality, normal-equation, and optimal-error characterizations, the variables have finite
second moments; the results on covariances are stated for a finite measure, and the normal-equation
formulas for best affine estimates for a probability measure.

## Main definitions

* `Cslib.Probability.linearError`, `Cslib.Probability.affineError`: the mean squared error of a
  linear or an affine estimate.
* `Cslib.Probability.momentMatrix`, `Cslib.Probability.covarianceMatrix`: the matrices of the second
  moments and of the covariances.

## Main results

* `Cslib.Probability.eLpNorm_sub_condExp_le`: the conditional expectation has the least mean squared
  error among all functions of the observations.
* `Cslib.Probability.ae_eq_condExp_of_eLpNorm_sub_le`: it is the only such function, up to null
  sets.
* `Cslib.Probability.linearError_lt_top_iff`, `Cslib.Probability.affineError_lt_top_iff`: finite
  mean squared error is equivalent to square-integrable coordinate residuals.
* `Cslib.Probability.linearError_eq_lintegral`, `Cslib.Probability.affineError_eq_lintegral`: for
  measurable vectors, the mean squared error is the Lebesgue integral of the sum of squared errors.
* `Cslib.Probability.linearError_eq_ofReal_integral`,
  `Cslib.Probability.affineError_eq_ofReal_integral`: under finite second moments (and a finite
  measure in the affine case), the mean squared error is `ENNReal.ofReal` of the Bochner integral
  of the sum of squared errors.
* `Cslib.Probability.forall_linearError_le_iff_orthogonal`: the orthogonality principle.
* `Cslib.Probability.forall_linearError_le_iff`: the best linear estimates are the solutions of the
  normal equations. There always is one (`Cslib.Probability.exists_forall_linearError_le`).
* `Cslib.Probability.forall_affineError_le_iff`: the best affine estimates are the solutions of the
  normal equations for covariances with mean error zero. There always is one
  (`Cslib.Probability.exists_forall_affineError_le`).
* `Cslib.Probability.linearError_eq_sub_integral`, `Cslib.Probability.linearError_eq_trace`,
  `Cslib.Probability.affineError_eq_trace`: the errors of the best linear and affine estimates.
  `Cslib.Probability.affineError_lt_linearError_iff`: when the affine one is better.
* `Cslib.Probability.condExp_ae_eq_affine`: for jointly Gaussian vectors the conditional expectation
  is affine in the observations.
* `Cslib.Probability.condExp_randomWalk`: the conditional expectation of the next value of a random
  walk is its last value.
* `Cslib.Probability.eLpNorm_sub_randomWalk_le`: this value is the best prediction.

## References

* [A. Gersho and R. M. Gray, *Vector Quantization and Signal Compression*][GershoGray1992], §4.2,
  Theorems 4.2.1 to 4.2.4, and Problems 4.1 to 4.4 and 4.6
-/

public section

open MeasureTheory ProbabilityTheory Matrix Cslib.ForMathlib.Matrix
open Cslib.ForMathlib.MeasureTheory.L2
open scoped ENNReal InnerProductSpace

namespace Cslib.Probability

variable {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω}

/-! ### The conditional expectation -/

/-- The conditional expectation as a point `P` of the subspace of the functions of the observations,
with the error orthogonal to this subspace. -/
private theorem exists_mem_lpMeas_condExp {Ω E : Type*} {m m₀ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsFiniteMeasure μ] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (hm : m ≤ m₀) {Y : Ω → E} (hY : MemLp Y 2 μ) :
    ∃ P ∈ lpMeas E ℝ m 2 μ, P =ᵐ[μ] μ[Y | m] ∧
      ∀ W ∈ lpMeas E ℝ m 2 μ, ⟪hY.toLp Y - P, W⟫_ℝ = 0 :=
  have : Fact (m ≤ m₀) := ⟨hm⟩
  ⟨_, (lpMeas E ℝ m 2 μ).starProjection_apply_mem (hY.toLp Y),
    hY.condExpL2_ae_eq_condExp (𝕜 := ℝ) hm, (lpMeas E ℝ m 2 μ).starProjection_inner_eq_zero _⟩

/-- The squared error of `W` is that of the conditional expectation `P` and their distance. -/
private theorem norm_sub_sq_eq_add {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {K : Submodule ℝ F} {y P W : F} (hP : P ∈ K) (h : ∀ W ∈ K, ⟪y - P, W⟫_ℝ = 0) (hW : W ∈ K) :
    ‖y - W‖ ^ 2 = ‖y - P‖ ^ 2 + ‖P - W‖ ^ 2 := by
  rw [← sub_add_sub_cancel y P W, norm_add_sq_real, h _ (K.sub_mem hP hW), mul_zero, add_zero]

private theorem eLpNorm_sub_condExp_le_of_memLp {Ω E : Type*} {m m₀ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsFiniteMeasure μ] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (hm : m ≤ m₀) {Y : Ω → E} (hY : MemLp Y 2 μ) :
    eLpNorm (Y - μ[Y | m]) 2 μ ≤ eLpNorm Y 2 μ := by
  obtain ⟨P, hPm, hP, h⟩ := exists_mem_lpMeas_condExp hm hY
  have hle : ‖hY.toLp Y - P‖ ≤ ‖hY.toLp Y‖ := by
    refine le_of_sq_le_sq ?_ (norm_nonneg _)
    have := norm_sub_sq_eq_add hPm h (zero_mem _)
    rw [sub_zero] at this
    exact this ▸ le_add_of_nonneg_right (sq_nonneg _)
  rw [← eLpNorm_congr_ae ((Lp.coeFn_sub _ _).trans (hY.coeFn_toLp.sub hP)),
    ← eLpNorm_congr_ae hY.coeFn_toLp]
  rwa [Lp.norm_def, Lp.norm_def, ENNReal.toReal_le_toReal (Lp.eLpNorm_ne_top _)
    (Lp.eLpNorm_ne_top _)] at hle

/-- **The conditional expectation is the best estimate.** No function `Z` of the observations, which
generate the σ-algebra `m`, has a smaller mean squared error than `μ[Y | m]`. Here `μ` is finite and
`Y` is integrable with values in a complete inner product space. -/
theorem eLpNorm_sub_condExp_le {Ω E : Type*} {m m₀ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsFiniteMeasure μ] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (hm : m ≤ m₀) {Y Z : Ω → E}
    (hY : Integrable Y μ) (hZ : AEStronglyMeasurable[m] Z μ) :
    eLpNorm (Y - μ[Y | m]) 2 μ ≤ eLpNorm (Y - Z) 2 μ := by
  by_cases h : MemLp (Y - Z) 2 μ
  swap
  · rw [memLp_iff_eLpNorm_of_ne_zero two_ne_zero, not_lt, top_le_iff] at h
    exact h ▸ le_top
  have hZi : Integrable Z μ := by simpa using hY.sub (h.integrable one_le_two)
  refine (eLpNorm_congr_ae ?_).trans_le (eLpNorm_sub_condExp_le_of_memLp hm h)
  filter_upwards [condExp_sub hY hZi m, condExp_of_aestronglyMeasurable' hm hZ hZi] with ω h₁ h₂
  simp only [Pi.sub_apply, h₁, h₂, sub_sub_sub_cancel_right]

/-- **The conditional expectation is the only best estimate**, up to null sets, if `Y` has a finite
second moment. -/
theorem ae_eq_condExp_of_eLpNorm_sub_le {Ω E : Type*} {m m₀ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsFiniteMeasure μ] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (hm : m ≤ m₀) {Y Z : Ω → E} (hY : MemLp Y 2 μ) (hZ : AEStronglyMeasurable[m] Z μ)
    (h : eLpNorm (Y - Z) 2 μ ≤ eLpNorm (Y - μ[Y | m]) 2 μ) : Z =ᵐ[μ] μ[Y | m] := by
  obtain ⟨P, hPm, hP, h0⟩ := exists_mem_lpMeas_condExp hm hY
  have hYP := (Lp.coeFn_sub _ _).trans (hY.coeFn_toLp.sub hP)
  have hZ2 : MemLp Z 2 μ := by
    simpa using hY.sub ((memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 (h.trans_lt
      ((eLpNorm_congr_ae hYP).symm.trans_lt (Lp.eLpNorm_lt_top _))))
  have e := norm_sub_sq_eq_add hPm h0
    (mem_lpMeas_iff_aestronglyMeasurable.2 (hZ.congr hZ2.coeFn_toLp.symm))
  rw [← eLpNorm_congr_ae hYP, ← eLpNorm_congr_ae ((Lp.coeFn_sub _ _).trans
    (hY.coeFn_toLp.sub hZ2.coeFn_toLp)), ← ENNReal.toReal_le_toReal (Lp.eLpNorm_ne_top _)
    (Lp.eLpNorm_ne_top _), ← Lp.norm_def, ← Lp.norm_def] at h
  have hz : ‖P - hZ2.toLp Z‖ ^ 2 ≤ 0 := by
    linarith [pow_le_pow_left₀ (norm_nonneg _) h 2]
  have hz := sub_eq_zero.1 (norm_eq_zero.1 (sq_eq_zero_iff.1 (hz.antisymm (sq_nonneg _))))
  exact hZ2.coeFn_toLp.symm.trans (hz ▸ hP)

/-- The error of the conditional expectation is orthogonal to it. -/
theorem integral_inner_condExp {Ω E : Type*} {m m₀ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsFiniteMeasure μ] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (hm : m ≤ m₀) {Y : Ω → E} (hY : MemLp Y 2 μ) :
    ∫ ω, ⟪Y ω, (μ[Y | m]) ω⟫_ℝ ∂μ = ∫ ω, ‖(μ[Y | m]) ω‖ ^ 2 ∂μ := by
  obtain ⟨P, hPm, hP, h0⟩ := exists_mem_lpMeas_condExp hm hY
  have h := h0 P hPm
  rw [inner_sub_left, sub_eq_zero, real_inner_self_eq_norm_sq, norm_sq_eq_integral,
    L2.inner_def] at h
  refine (integral_congr_ae ?_).trans (h.trans (integral_congr_ae ?_))
  · filter_upwards [hY.coeFn_toLp, hP] with ω h₁ h₂
    rw [h₁, h₂]
  · filter_upwards [hP] with ω h
    rw [h]

/-- The second moments of the conditional expectation and of its error add up to that of `Y`. -/
theorem integral_norm_sq_eq_add_condExp {Ω E : Type*} {m m₀ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsFiniteMeasure μ] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (hm : m ≤ m₀) {Y : Ω → E} (hY : MemLp Y 2 μ) :
    ∫ ω, ‖Y ω‖ ^ 2 ∂μ =
      ∫ ω, ‖Y ω - (μ[Y | m]) ω‖ ^ 2 ∂μ + ∫ ω, ‖(μ[Y | m]) ω‖ ^ 2 ∂μ := by
  obtain ⟨P, hPm, hP, h0⟩ := exists_mem_lpMeas_condExp hm hY
  have e := norm_sub_sq_eq_add hPm h0 (zero_mem _)
  simp only [sub_zero, norm_sq_eq_integral] at e
  exact ((integral_congr_ae (hY.coeFn_toLp.fun_comp (‖·‖ ^ 2))).symm.trans e).trans
    (congrArg₂ (· + ·) (integral_congr_ae
      (((Lp.coeFn_sub _ _).trans (hY.coeFn_toLp.sub hP)).fun_comp (‖·‖ ^ 2)))
      (integral_congr_ae (hP.fun_comp (‖·‖ ^ 2))))

/-! ### Linear estimates -/

variable {K N : Type*} [Fintype N]

/-- The mean squared error of the linear estimate `A X` of the random vector `Y`, valued in `ℝ≥0∞`
so that estimates outside `L²(μ)` have error `⊤`. -/
@[expose] noncomputable def linearError [Fintype K] (μ : Measure Ω) (Y : K → Ω → ℝ) (X : N → Ω → ℝ)
    (A : Matrix K N ℝ) : ℝ≥0∞ :=
  ∑ k, eLpNorm (fun ω => Y k ω - ∑ n, A k n * X n ω) 2 μ ^ 2

/-- The matrix of the second moments `E[Yₖ Xₙ]`. For `Y = X` it is the autocorrelation matrix. -/
@[expose] noncomputable def momentMatrix (μ : Measure Ω) (Y : K → Ω → ℝ)
    (X : N → Ω → ℝ) : Matrix K N ℝ :=
  of fun k n => ∫ ω, Y k ω * X n ω ∂μ

/-- A linear estimate has finite mean squared error exactly if each coordinate error is in
`L²(μ)`. -/
theorem linearError_lt_top_iff [Fintype K] {Y : K → Ω → ℝ} {X : N → Ω → ℝ} (A : Matrix K N ℝ) :
    linearError μ Y X A < ⊤ ↔ ∀ k, MemLp (fun ω => Y k ω - ∑ n, A k n * X n ω) 2 μ := by
  simp [linearError, ENNReal.sum_lt_top, ENNReal.pow_lt_top_iff,
    memLp_iff_eLpNorm_of_ne_zero two_ne_zero]

private theorem eLpNorm_sq_eq_lintegral {f : Ω → ℝ} (hf : AEStronglyMeasurable f μ) :
    eLpNorm f 2 μ ^ 2 = ∫⁻ ω, ENNReal.ofReal (f ω ^ 2) ∂μ := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hf,
    ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num
  refine lintegral_congr fun ω => ?_
  rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]

/-- For measurable random vectors, the mean squared error of a linear estimate is the Lebesgue
integral of the sum of squared errors, even when second moments are infinite. -/
theorem linearError_eq_lintegral [Fintype K] {Y : K → Ω → ℝ} {X : N → Ω → ℝ}
    (hY : ∀ k, AEStronglyMeasurable (Y k) μ) (hX : ∀ n, AEStronglyMeasurable (X n) μ)
    (A : Matrix K N ℝ) :
    linearError μ Y X A = ∫⁻ ω, ENNReal.ofReal (∑ k, (Y k ω - ∑ n, A k n * X n ω) ^ 2) ∂μ := by
  have hm (k : K) : AEStronglyMeasurable (fun ω => Y k ω - ∑ n, A k n * X n ω) μ :=
    (hY k).sub (Finset.aestronglyMeasurable_fun_sum _ fun n _ => (hX n).const_mul (A k n))
  simp_rw [linearError, eLpNorm_sq_eq_lintegral (hm _)]
  refine (lintegral_finsetSum' Finset.univ (f := fun k ω =>
      ENNReal.ofReal ((Y k ω - ∑ n, A k n * X n ω) ^ 2)) fun k _ =>
    ENNReal.measurable_ofReal.comp_aemeasurable ((hm k).aemeasurable.pow_const 2)).symm.trans ?_
  exact lintegral_congr fun ω => (ENNReal.ofReal_sum_of_nonneg fun k _ => sq_nonneg _).symm

private theorem memLp_sub_sum {y : Ω → ℝ} {X : N → Ω → ℝ} (hy : MemLp y 2 μ)
    (hX : ∀ n, MemLp (X n) 2 μ) (a : N → ℝ) : MemLp (fun ω => y ω - ∑ n, a n * X n ω) 2 μ :=
  hy.sub (memLp_finsetSum _ fun n _ => (hX n).const_mul (a n))

private theorem toLp_sub_sum {y : Ω → ℝ} {X : N → Ω → ℝ} (hy : MemLp y 2 μ)
    (hX : ∀ n, MemLp (X n) 2 μ) (a : N → ℝ) :
    hy.toLp y - ∑ n, a n • (hX n).toLp (X n) = (memLp_sub_sum hy hX a).toLp _ := by
  refine Lp.ext ?_
  filter_upwards [Lp.coeFn_sub (hy.toLp y) (∑ n, a n • (hX n).toLp (X n)), hy.coeFn_toLp,
    coeFn_sum_smul_toLp hX Finset.univ a, (memLp_sub_sum hy hX a).coeFn_toLp] with ω h₁ h₂ h₃ h₄
  rw [h₁, h₄, Pi.sub_apply, h₂, h₃]

private theorem eLpNorm_sq_eq_ofReal_integral {f : Ω → ℝ} (hf : MemLp f 2 μ) :
    eLpNorm f 2 μ ^ 2 = ENNReal.ofReal (∫ ω, f ω ^ 2 ∂μ) := by
  have h : ∫ ω, f ω ^ 2 ∂μ = ‖hf.toLp f‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_toLp_toLp]
    simp only [conj_trivial, sq]
  rw [h, Lp.norm_toLp, ENNReal.ofReal_pow ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal hf.eLpNorm_ne_top]

/-- For variables with finite second moments, the mean squared error of a linear estimate is the
integral of the sum of squared errors. -/
theorem linearError_eq_ofReal_integral [Fintype K] {Y : K → Ω → ℝ} {X : N → Ω → ℝ}
    (hY : ∀ k, MemLp (Y k) 2 μ) (hX : ∀ n, MemLp (X n) 2 μ) (A : Matrix K N ℝ) :
    linearError μ Y X A = ENNReal.ofReal (∫ ω, ∑ k, (Y k ω - ∑ n, A k n * X n ω) ^ 2 ∂μ) := by
  rw [linearError, integral_finsetSum _ fun k _ => (memLp_sub_sum (hY k) hX (A k)).integrable_sq,
    ENNReal.ofReal_sum_of_nonneg fun k _ => integral_nonneg fun ω => sq_nonneg _]
  exact Finset.sum_congr rfl fun k _ =>
    eLpNorm_sq_eq_ofReal_integral (memLp_sub_sum (hY k) hX (A k))

private theorem integral_sub_sum_sq_eq_norm {y : Ω → ℝ} {X : N → Ω → ℝ} (hy : MemLp y 2 μ)
    (hX : ∀ n, MemLp (X n) 2 μ) (a : N → ℝ) :
    ∫ ω, (y ω - ∑ n, a n * X n ω) ^ 2 ∂μ =
      ‖hy.toLp y - ∑ n, a n • (hX n).toLp (X n)‖ ^ 2 := by
  rw [toLp_sub_sum, ← real_inner_self_eq_norm_sq, inner_toLp_toLp]
  simp only [conj_trivial, sq]

private theorem gram_mulVec_eq_iff_integral {y : Ω → ℝ} {X : N → Ω → ℝ} (hy : MemLp y 2 μ)
    (hX : ∀ n, MemLp (X n) 2 μ) (a : N → ℝ) :
    gram ℝ (fun n => (hX n).toLp (X n)) *ᵥ a = (fun n => ⟪(hX n).toLp (X n), hy.toLp y⟫_ℝ) ↔
      ∀ n, ∫ ω, (y ω - ∑ i, a i * X i ω) * X n ω ∂μ = 0 := by
  rw [gram_mulVec_eq_iff, toLp_sub_sum]
  simp only [inner_toLp_toLp, conj_trivial, mul_comm (X _ _) (y _ - _)]

private theorem forall_integral_le_iff {y : Ω → ℝ} {X : N → Ω → ℝ} (hy : MemLp y 2 μ)
    (hX : ∀ n, MemLp (X n) 2 μ) (a : N → ℝ) :
    (∀ b : N → ℝ, ∫ ω, (y ω - ∑ n, a n * X n ω) ^ 2 ∂μ ≤ ∫ ω, (y ω - ∑ n, b n * X n ω) ^ 2 ∂μ) ↔
      ∀ n, ∫ ω, (y ω - ∑ i, a i * X i ω) * X n ω ∂μ = 0 := by
  simp only [integral_sub_sum_sq_eq_norm hy hX, sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
  rw [forall_norm_sub_sum_le_iff, gram_mulVec_eq_iff_integral]

/-- **The orthogonality principle**: a linear estimate has the least mean squared error exactly if
every error is orthogonal to every observation. All variables have finite second moments. -/
theorem forall_linearError_le_iff_orthogonal [Fintype K] {Y : K → Ω → ℝ} {X : N → Ω → ℝ}
    (hY : ∀ k, MemLp (Y k) 2 μ) (hX : ∀ n, MemLp (X n) 2 μ) (A : Matrix K N ℝ) :
    (∀ C, linearError μ Y X A ≤ linearError μ Y X C) ↔
      ∀ k n, ∫ ω, (Y k ω - ∑ i, A k i * X i ω) * X n ω ∂μ = 0 := by
  classical
  have h (C : Matrix K N ℝ) : linearError μ Y X C =
      ENNReal.ofReal (∑ k, ∫ ω, (Y k ω - ∑ n, C k n * X n ω) ^ 2 ∂μ) := by
    rw [linearError_eq_ofReal_integral hY hX,
      integral_finsetSum _ fun k _ => (memLp_sub_sum (hY k) hX (C k)).integrable_sq]
  simp only [h, ENNReal.ofReal_le_ofReal_iff
    (Finset.sum_nonneg fun k _ => integral_nonneg fun ω => sq_nonneg _),
    ← forall_integral_le_iff (hY _) hX]
  constructor
  · intro hA k b
    have h₁ : ∑ j ∈ Finset.univ.erase k,
        ∫ ω, (Y j ω - ∑ n, A.updateRow k b j n * X n ω) ^ 2 ∂μ =
        ∑ j ∈ Finset.univ.erase k, ∫ ω, (Y j ω - ∑ n, A j n * X n ω) ^ 2 ∂μ :=
      Finset.sum_congr rfl fun j hj => by simp [updateRow_apply, Finset.ne_of_mem_erase hj]
    have h₂ := hA (A.updateRow k b)
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k), ← Finset.add_sum_erase _ _
      (Finset.mem_univ k), h₁] at h₂
    simpa only [updateRow_self] using le_of_add_le_add_right h₂
  · exact fun hA C => Finset.sum_le_sum fun k _ => hA k (C k)

/-- **The best linear estimates** are the solutions of the normal equations `A R_X = R_YX`, for
variables with finite second moments. -/
theorem forall_linearError_le_iff [Fintype K] {Y : K → Ω → ℝ} {X : N → Ω → ℝ}
    (hY : ∀ k, MemLp (Y k) 2 μ) (hX : ∀ n, MemLp (X n) 2 μ) (A : Matrix K N ℝ) :
    (∀ C, linearError μ Y X A ≤ linearError μ Y X C) ↔
      A * momentMatrix μ X X = momentMatrix μ Y X := by
  rw [forall_linearError_le_iff_orthogonal hY hX, ← Matrix.ext_iff]
  refine forall₂_congr fun k n => ?_
  have h (i : N) : Integrable (fun ω => A k i * X i ω * X n ω) μ :=
    ((hX i).const_mul (A k i)).integrable_mul (hX n)
  have e : ∫ ω, (Y k ω - ∑ i, A k i * X i ω) * X n ω ∂μ =
      ∫ ω, Y k ω * X n ω ∂μ - ∑ i, ∫ ω, A k i * X i ω * X n ω ∂μ := by
    simp only [sub_mul, Finset.sum_mul]
    exact (integral_sub ((hY k).integrable_mul (hX n))
      (integrable_finsetSum _ fun i _ => h i)).trans
      (congrArg _ (integral_finsetSum _ fun i _ => h i))
  rw [e, sub_eq_zero, eq_comm]
  simp [Matrix.mul_apply, momentMatrix, mul_assoc, integral_const_mul]

/-- The normal equations `A R_X = R_YX` always have a solution. -/
private theorem exists_mul_momentMatrix_eq {Y : K → Ω → ℝ} {X : N → Ω → ℝ}
    (hY : ∀ k, MemLp (Y k) 2 μ) (hX : ∀ n, MemLp (X n) 2 μ) :
    ∃ A : Matrix K N ℝ, A * momentMatrix μ X X = momentMatrix μ Y X := by
  choose a ha using fun k => exists_gram_mulVec_eq (𝕜 := ℝ) (fun n => (hX n).toLp (X n))
    ((hY k).toLp (Y k))
  refine ⟨of a, Matrix.ext fun k n => ?_⟩
  have h := congrFun (ha k) n
  simp only [mulVec, dotProduct, gram_apply, inner_toLp_toLp, conj_trivial] at h
  simpa only [Matrix.mul_apply, momentMatrix, of_apply, mul_comm] using h

private def memLpSubmodule (μ : Measure Ω) (X : N → Ω → ℝ) : Submodule ℝ (N → ℝ) where
  carrier := {d | MemLp (fun ω => ∑ n, d n * X n ω) 2 μ}
  zero_mem' := show MemLp _ 2 μ by
    simpa only [Pi.zero_apply, zero_mul, Finset.sum_const_zero] using (MemLp.zero' : MemLp _ 2 μ)
  add_mem' {d₁ d₂} hd₁ hd₂ := by
    have h : (fun ω => ∑ n, (d₁ + d₂) n * X n ω) =
        (fun ω => ∑ n, d₁ n * X n ω) + fun ω => ∑ n, d₂ n * X n ω :=
      funext fun ω => by simp [add_mul, Finset.sum_add_distrib]
    exact show MemLp _ 2 μ from h ▸ hd₁.add hd₂
  smul_mem' r d hd := by
    have h : (fun ω => ∑ n, (r • d) n * X n ω) = fun ω => r * ∑ n, d n * X n ω :=
      funext fun ω => by simp [mul_assoc, Finset.mul_sum]
    exact show MemLp _ 2 μ from h ▸ hd.const_mul r

private theorem exists_forall_eLpNorm_sub_sum_le (y : Ω → ℝ) (X : N → Ω → ℝ) :
    ∃ a : N → ℝ, ∀ c : N → ℝ,
      eLpNorm (fun ω => y ω - ∑ n, a n * X n ω) 2 μ ≤
        eLpNorm (fun ω => y ω - ∑ n, c n * X n ω) 2 μ := by
  by_cases h : ∃ c₀ : N → ℝ, MemLp (fun ω => y ω - ∑ n, c₀ n * X n ω) 2 μ
  swap
  · refine ⟨0, fun c => ?_⟩
    have hc : ¬ MemLp (fun ω => y ω - ∑ n, c n * X n ω) 2 μ := fun hm => h ⟨c, hm⟩
    rw [memLp_iff_eLpNorm_of_ne_zero two_ne_zero, not_lt, top_le_iff] at hc
    exact hc ▸ le_top
  obtain ⟨c₀, hc₀⟩ := h
  obtain ⟨m, s, hs⟩ :=
    Submodule.fg_iff_exists_fin_generating_family.1 (IsNoetherian.noetherian (memLpSubmodule μ X))
  have hs_mem (i : Fin m) : MemLp (fun ω => ∑ n, s i n * X n ω) 2 μ :=
    show s i ∈ memLpSubmodule μ X from hs ▸ Submodule.subset_span ⟨i, rfl⟩
  obtain ⟨α, hα⟩ := exists_gram_mulVec_eq (𝕜 := ℝ) (fun i => (hs_mem i).toLp _) (hc₀.toLp _)
  have hpoint (β : Fin m → ℝ) :
      (fun ω => y ω - ∑ n, (c₀ n + ∑ i, β i * s i n) * X n ω) =
        (fun ω => y ω - ∑ n, c₀ n * X n ω) - fun ω => ∑ i, β i * ∑ n, s i n * X n ω :=
    funext fun ω => by
      simp only [Pi.sub_apply, add_mul, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum,
        mul_assoc, sub_sub]
      rw [Finset.sum_comm]
  have hnorm (β : Fin m → ℝ) : ‖hc₀.toLp _ - ∑ i, β i • (hs_mem i).toLp _‖ =
      (eLpNorm (fun ω => y ω - ∑ n, (c₀ n + ∑ i, β i * s i n) * X n ω) 2 μ).toReal := by
    rw [Lp.norm_def, hpoint β]
    refine congrArg ENNReal.toReal (eLpNorm_congr_ae ?_)
    filter_upwards [Lp.coeFn_sub (hc₀.toLp _) (∑ i, β i • (hs_mem i).toLp _), hc₀.coeFn_toLp,
      coeFn_sum_smul_toLp hs_mem Finset.univ β] with ω h₀ h₁ h₂
    rw [h₀, Pi.sub_apply, h₁, h₂, Pi.sub_apply]
  have hmem (β : Fin m → ℝ) : MemLp (fun ω => y ω - ∑ n, (c₀ n + ∑ i, β i * s i n) * X n ω) 2 μ :=
    hpoint β ▸ hc₀.sub (memLp_finsetSum _ fun i _ => (hs_mem i).const_mul (β i))
  refine ⟨fun n => c₀ n + ∑ i, α i * s i n, fun c => ?_⟩
  by_cases hc : MemLp (fun ω => y ω - ∑ n, c n * X n ω) 2 μ
  swap
  · rw [memLp_iff_eLpNorm_of_ne_zero two_ne_zero, not_lt, top_le_iff] at hc
    exact hc ▸ le_top
  have hsub : c - c₀ ∈ memLpSubmodule μ X := by
    have heq : (fun ω => ∑ n, (c - c₀) n * X n ω) =
        (fun ω => y ω - ∑ n, c₀ n * X n ω) - fun ω => y ω - ∑ n, c n * X n ω :=
      funext fun ω => by simp [sub_mul, Finset.sum_sub_distrib]
    exact show MemLp _ 2 μ from heq ▸ hc₀.sub hc
  obtain ⟨β, hβ⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 (hs.symm ▸ hsub)
  have hc_eq (n : N) : c₀ n + ∑ i, β i * s i n = c n := by
    have hn := congrFun hβ n
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.sub_apply] at hn
    linarith
  have hle := forall_norm_sub_sum_le_iff.2 hα β
  rw [hnorm α, hnorm β, ENNReal.toReal_le_toReal (hmem α).eLpNorm_ne_top (hmem β).eLpNorm_ne_top]
    at hle
  simpa only [hc_eq] using hle

/-- A best linear estimate always exists, also if the autocorrelation matrix is singular or second
moments are infinite. -/
theorem exists_forall_linearError_le [Fintype K] {Y : K → Ω → ℝ} {X : N → Ω → ℝ} :
    ∃ A, ∀ C, linearError μ Y X A ≤ linearError μ Y X C := by
  choose a ha using fun k => exists_forall_eLpNorm_sub_sum_le (μ := μ) (Y k) X
  exact ⟨of a, fun C => Finset.sum_le_sum fun k _ => pow_le_pow_left₀ zero_le (ha k (C k)) 2⟩

private theorem eq_mul_inv_iff_mul_eq {K N : Type*} [Fintype N] [DecidableEq N]
    {A B : Matrix K N ℝ} {R : Matrix N N ℝ} (hR : IsUnit R.det) : A = B * R⁻¹ ↔ A * R = B := by
  have := R.invertibleOfIsUnitDet hR
  exact eq_comm.trans ((mul_inv_eq_iff_eq_mul_of_invertible R B A).trans eq_comm)

/-- If the autocorrelation matrix is invertible, `R_YX R_X⁻¹` is the only best linear estimate. -/
theorem forall_linearError_le_iff_eq [Fintype K] [DecidableEq N] {Y : K → Ω → ℝ} {X : N → Ω → ℝ}
    (hY : ∀ k, MemLp (Y k) 2 μ) (hX : ∀ n, MemLp (X n) 2 μ) (hR : IsUnit (momentMatrix μ X X).det)
    (A : Matrix K N ℝ) :
    (∀ C, linearError μ Y X A ≤ linearError μ Y X C) ↔
      A = momentMatrix μ Y X * (momentMatrix μ X X)⁻¹ := by
  rw [forall_linearError_le_iff hY hX, eq_mul_inv_iff_mul_eq hR]

/-! ### Affine estimates -/

/-- The mean squared error of the affine estimate `A X + b` of the random vector `Y`, valued in
`ℝ≥0∞` so that estimates outside `L²(μ)` have error `⊤`. -/
@[expose] noncomputable def affineError [Fintype K] (μ : Measure Ω) (Y : K → Ω → ℝ) (X : N → Ω → ℝ)
    (A : Matrix K N ℝ) (b : K → ℝ) : ℝ≥0∞ :=
  ∑ k, eLpNorm (fun ω => Y k ω - (∑ n, A k n * X n ω + b k)) 2 μ ^ 2

/-- An affine estimate has finite mean squared error exactly if each coordinate error is in
`L²(μ)`. -/
theorem affineError_lt_top_iff [Fintype K] {Y : K → Ω → ℝ} {X : N → Ω → ℝ}
    (A : Matrix K N ℝ) (b : K → ℝ) :
    affineError μ Y X A b < ⊤ ↔ ∀ k, MemLp (fun ω => Y k ω - (∑ n, A k n * X n ω + b k)) 2 μ := by
  simp [affineError, ENNReal.sum_lt_top, ENNReal.pow_lt_top_iff,
    memLp_iff_eLpNorm_of_ne_zero two_ne_zero]

/-- The matrix of the covariances of `Yₖ` and `Xₙ`. -/
@[expose] noncomputable def covarianceMatrix (μ : Measure Ω) (Y : K → Ω → ℝ)
    (X : N → Ω → ℝ) : Matrix K N ℝ :=
  of fun k n => cov[Y k, X n; μ]

/-- The normal equations for covariances say that the errors do not correlate with the
observations. -/
theorem mul_covarianceMatrix_eq_iff [IsFiniteMeasure μ] {Y : K → Ω → ℝ} {X : N → Ω → ℝ}
    (hY : ∀ k, MemLp (Y k) 2 μ) (hX : ∀ n, MemLp (X n) 2 μ) {A : Matrix K N ℝ} :
    A * covarianceMatrix μ X X = covarianceMatrix μ Y X ↔
      ∀ k n, cov[fun ω => Y k ω - ∑ i, A k i * X i ω, X n; μ] = 0 := by
  rw [← Matrix.ext_iff]
  refine forall₂_congr fun k n => ?_
  have h (i : N) : MemLp (fun ω => A k i * X i ω) 2 μ := (hX i).const_mul (A k i)
  rw [covariance_fun_sub_left (hY k) (memLp_finsetSum _ fun i _ => h i) (hX n),
    covariance_fun_sum_left h (hX n), sub_eq_zero, eq_comm]
  simp [Matrix.mul_apply, covarianceMatrix, covariance_const_mul_left]

/-- The normal equations for covariances always have a solution, also if the covariance matrix is
singular. -/
theorem exists_mul_covarianceMatrix_eq [IsFiniteMeasure μ] {Y : K → Ω → ℝ} {X : N → Ω → ℝ}
    (hY : ∀ k, MemLp (Y k) 2 μ) (hX : ∀ n, MemLp (X n) 2 μ) :
    ∃ A : Matrix K N ℝ, A * covarianceMatrix μ X X = covarianceMatrix μ Y X :=
  exists_mul_momentMatrix_eq (fun k => (hY k).sub (memLp_const (∫ ω, Y k ω ∂μ)))
    fun n => (hX n).sub (memLp_const (∫ ω, X n ω ∂μ))

/-- The observations with the constant one. -/
private def withOne (X : N → Ω → ℝ) (o : Option N) : Ω → ℝ := o.elim 1 X

/-- The matrix `A` with the column `b`. -/
private def withColumn (A : Matrix K N ℝ) (b : K → ℝ) : Matrix K (Option N) ℝ :=
  of fun k o => o.elim (b k) (A k)

omit [Fintype N] in
private theorem memLp_withOne [IsFiniteMeasure μ] {X : N → Ω → ℝ} (hX : ∀ n, MemLp (X n) 2 μ)
    (o : Option N) : MemLp (withOne X o) 2 μ := by
  cases o
  · exact memLp_const 1
  · exact hX _

private theorem affineError_eq [Fintype K] (Y : K → Ω → ℝ) (X : N → Ω → ℝ) (A : Matrix K N ℝ)
    (b : K → ℝ) : affineError μ Y X A b = linearError μ Y (withOne X) (withColumn A b) := by
  simp [affineError, linearError, withColumn, withOne, Fintype.sum_option, add_comm]

/-- For measurable random vectors, the mean squared error of an affine estimate is the Lebesgue
integral of the sum of squared errors, even when second moments are infinite. -/
theorem affineError_eq_lintegral [Fintype K] {Y : K → Ω → ℝ} {X : N → Ω → ℝ}
    (hY : ∀ k, AEStronglyMeasurable (Y k) μ) (hX : ∀ n, AEStronglyMeasurable (X n) μ)
    (A : Matrix K N ℝ) (b : K → ℝ) :
    affineError μ Y X A b =
      ∫⁻ ω, ENNReal.ofReal (∑ k, (Y k ω - (∑ n, A k n * X n ω + b k)) ^ 2) ∂μ := by
  have h1 (o : Option N) : AEStronglyMeasurable (withOne X o) μ := by
    cases o
    · exact aestronglyMeasurable_const
    · exact hX _
  rw [affineError_eq, linearError_eq_lintegral hY h1]
  simp [withColumn, withOne, Fintype.sum_option, add_comm]

/-- For variables with finite second moments on a finite measure space, the mean squared error of an
affine estimate is the integral of the sum of squared errors. -/
theorem affineError_eq_ofReal_integral [Fintype K] [IsFiniteMeasure μ] {Y : K → Ω → ℝ}
    {X : N → Ω → ℝ} (hY : ∀ k, MemLp (Y k) 2 μ) (hX : ∀ n, MemLp (X n) 2 μ) (A : Matrix K N ℝ)
    (b : K → ℝ) :
    affineError μ Y X A b =
      ENNReal.ofReal (∫ ω, ∑ k, (Y k ω - (∑ n, A k n * X n ω + b k)) ^ 2 ∂μ) := by
  rw [affineError_eq, linearError_eq_ofReal_integral hY (memLp_withOne hX)]
  simp [withColumn, withOne, Fintype.sum_option, add_comm]

omit [Fintype N] in
private theorem exists_withColumn_eq (C : Matrix K (Option N) ℝ) : ∃ A b, withColumn A b = C :=
  ⟨of fun k n => C k (some n), fun k => C k none, by ext k o; cases o <;> rfl⟩

/-- **The best affine estimates** solve the normal equations for covariances, and their constant
makes the mean error zero, for variables with finite second moments on a probability space. -/
theorem forall_affineError_le_iff [Fintype K] [IsProbabilityMeasure μ] {Y : K → Ω → ℝ}
    {X : N → Ω → ℝ} (hY : ∀ k, MemLp (Y k) 2 μ) (hX : ∀ n, MemLp (X n) 2 μ) (A : Matrix K N ℝ)
    (b : K → ℝ) :
    (∀ C d, affineError μ Y X A b ≤ affineError μ Y X C d) ↔
      A * covarianceMatrix μ X X = covarianceMatrix μ Y X ∧
        ∀ k, b k = ∫ ω, Y k ω ∂μ - ∑ n, A k n * ∫ ω, X n ω ∂μ := by
  have hall : (∀ C d, affineError μ Y X A b ≤ affineError μ Y X C d) ↔
      ∀ C, linearError μ Y (withOne X) (withColumn A b) ≤ linearError μ Y (withOne X) C := by
    simp only [affineError_eq]
    refine ⟨fun h C => ?_, fun h C d => h _⟩
    obtain ⟨C, d, rfl⟩ := exists_withColumn_eq C
    exact h C d
  rw [hall, forall_linearError_le_iff_orthogonal hY (memLp_withOne hX),
    mul_covarianceMatrix_eq_iff hY hX, ← forall_and]
  refine forall_congr' fun k => ?_
  have hS : MemLp (fun ω => ∑ n, A k n * X n ω) 2 μ :=
    memLp_finsetSum _ fun n _ => (hX n).const_mul _
  set e : Ω → ℝ := fun ω => Y k ω - ∑ n, A k n * X n ω with hedef
  have he2 : MemLp e 2 μ := (hY k).sub hS
  have hint : ∫ ω, e ω ∂μ = ∫ ω, Y k ω ∂μ - ∑ n, A k n * ∫ ω, X n ω ∂μ := by
    rw [integral_sub ((hY k).integrable one_le_two) (hS.integrable one_le_two),
      integral_finsetSum _ fun n _ => ((hX n).integrable one_le_two).const_mul _]
    simp only [integral_const_mul]
  have h1 (ω : Ω) : Y k ω - ∑ o, withColumn A b k o * withOne X o ω = e ω - b k := by
    simp [withColumn, withOne, Fintype.sum_option, hedef]; ring
  have h2 : ∫ ω, (e ω - b k) * withOne X none ω ∂μ = ∫ ω, e ω ∂μ - b k := by
    simp [withOne, integral_sub (he2.integrable one_le_two) (integrable_const _)]
  have h3 (n : N) : ∫ ω, (e ω - b k) * withOne X (some n) ω ∂μ =
      cov[e, X n; μ] + (∫ ω, e ω ∂μ - b k) * ∫ ω, X n ω ∂μ := by
    have h : ∫ ω, (e ω - b k) * X n ω ∂μ = ∫ ω, e ω * X n ω ∂μ - b k * ∫ ω, X n ω ∂μ := by
      simp only [sub_mul]
      exact (integral_sub (he2.integrable_mul (hX n))
        (((hX n).integrable one_le_two).const_mul _)).trans (congrArg _ (integral_const_mul _ _))
    rw [covariance_eq_sub he2 (hX n)]
    simp only [withOne, Option.elim_some, h, Pi.mul_apply]
    ring
  simp only [h1, Option.forall, h2, h3, ← hint]
  constructor
  · rintro ⟨h, h'⟩
    exact ⟨fun n => by simpa [h] using h' n, by linarith⟩
  · rintro ⟨h, h'⟩
    exact ⟨by linarith, fun n => by simp [h, h']⟩

/-- A best affine estimate always exists, also if the covariance matrix is singular or second
moments are infinite. -/
theorem exists_forall_affineError_le [Fintype K] {Y : K → Ω → ℝ} {X : N → Ω → ℝ} :
    ∃ A b, ∀ C d, affineError μ Y X A b ≤ affineError μ Y X C d := by
  obtain ⟨C, hC⟩ := exists_forall_linearError_le (μ := μ) (Y := Y) (X := withOne X)
  obtain ⟨A, b, rfl⟩ := exists_withColumn_eq C
  exact ⟨A, b, fun C d => by simpa only [affineError_eq] using hC _⟩

/-- If the covariance matrix `K_X` is invertible, the only best affine estimate has the matrix
`K_YX K_X⁻¹` and the constant that makes the mean error zero. -/
theorem forall_affineError_le_iff_eq [Fintype K] [DecidableEq N] [IsProbabilityMeasure μ]
    {Y : K → Ω → ℝ} {X : N → Ω → ℝ} (hY : ∀ k, MemLp (Y k) 2 μ) (hX : ∀ n, MemLp (X n) 2 μ)
    (hK : IsUnit (covarianceMatrix μ X X).det) (A : Matrix K N ℝ) (b : K → ℝ) :
    (∀ C d, affineError μ Y X A b ≤ affineError μ Y X C d) ↔
      A = covarianceMatrix μ Y X * (covarianceMatrix μ X X)⁻¹ ∧
        ∀ k, b k = ∫ ω, Y k ω ∂μ - ∑ n, A k n * ∫ ω, X n ω ∂μ := by
  rw [forall_affineError_le_iff hY hX, eq_mul_inv_iff_mul_eq hK]

/-! ### The errors of the best estimates -/

private theorem integral_mul_sum {y : Ω → ℝ} {X : N → Ω → ℝ} (hy : MemLp y 2 μ)
    (hX : ∀ n, MemLp (X n) 2 μ) (a : N → ℝ) :
    ∫ ω, y ω * ∑ n, a n * X n ω ∂μ = ∑ n, a n * ∫ ω, y ω * X n ω ∂μ := by
  have hi (n : N) : Integrable (fun ω => a n * (y ω * X n ω)) μ :=
    (hy.integrable_mul (hX n)).const_mul (a n)
  simp only [Finset.mul_sum, mul_left_comm (y _), ← integral_const_mul]
  exact integral_finsetSum _ fun n _ => hi n

private theorem integral_sum_sq {y : Ω → ℝ} {X : N → Ω → ℝ} (hy : MemLp y 2 μ)
    (hX : ∀ n, MemLp (X n) 2 μ) {a : N → ℝ}
    (h : ∀ n, ∫ ω, (y ω - ∑ i, a i * X i ω) * X n ω ∂μ = 0) :
    ∫ ω, (∑ n, a n * X n ω) ^ 2 ∂μ = ∫ ω, y ω * ∑ n, a n * X n ω ∂μ := by
  have hS : MemLp (fun ω => ∑ n, a n * X n ω) 2 μ :=
    memLp_finsetSum _ fun n _ => (hX n).const_mul _
  have h₀ := integral_mul_sum (memLp_sub_sum hy hX a) hX a
  have h₁ : Integrable (fun ω => y ω * ∑ n, a n * X n ω) μ := hy.integrable_mul hS
  simp only [h, mul_zero, Finset.sum_const_zero] at h₀
  simp only [sub_mul, ← sq] at h₀
  exact (sub_eq_zero.1 ((integral_sub h₁ hS.integrable_sq).symm.trans h₀)).symm

private theorem integral_sub_sum_sq {y : Ω → ℝ} {X : N → Ω → ℝ} (hy : MemLp y 2 μ)
    (hX : ∀ n, MemLp (X n) 2 μ) {a : N → ℝ}
    (h : ∀ n, ∫ ω, (y ω - ∑ i, a i * X i ω) * X n ω ∂μ = 0) :
    ∫ ω, (y ω - ∑ n, a n * X n ω) ^ 2 ∂μ =
      ∫ ω, y ω ^ 2 ∂μ - ∫ ω, (∑ n, a n * X n ω) ^ 2 ∂μ := by
  have h₀ := integral_sub_sum_sq_eq_norm hy hX 0
  have h₁ := integral_sub_sum_sq_eq_norm (MemLp.zero : MemLp (0 : Ω → ℝ) 2 μ) hX a
  simp only [Pi.zero_apply, zero_mul, zero_smul, Finset.sum_const_zero, sub_zero, zero_sub, neg_sq,
    MemLp.toLp_zero, norm_neg] at h₀ h₁
  rw [h₀, h₁, integral_sub_sum_sq_eq_norm hy hX]
  exact norm_sub_sum_sq_eq_sub_of_gram_mulVec_eq ((gram_mulVec_eq_iff_integral hy hX a).2 h)

/-- **The mean squared error of a best linear estimate** is the difference of the mean squares of
the vector and of the estimate. -/
theorem linearError_eq_sub_integral [Fintype K] {Y : K → Ω → ℝ} {X : N → Ω → ℝ}
    (hY : ∀ k, MemLp (Y k) 2 μ) (hX : ∀ n, MemLp (X n) 2 μ) {A : Matrix K N ℝ}
    (hA : A * momentMatrix μ X X = momentMatrix μ Y X) :
    linearError μ Y X A =
      ENNReal.ofReal (∫ ω, ∑ k, Y k ω ^ 2 ∂μ - ∫ ω, ∑ k, (∑ n, A k n * X n ω) ^ 2 ∂μ) := by
  have ho := (forall_linearError_le_iff_orthogonal hY hX A).1
    ((forall_linearError_le_iff hY hX A).2 hA)
  rw [linearError_eq_ofReal_integral hY hX]
  refine congrArg ENNReal.ofReal ?_
  rw [integral_finsetSum _ fun k _ => (memLp_sub_sum (hY k) hX (A k)).integrable_sq,
    integral_finsetSum _ fun k _ => (hY k).integrable_sq,
    integral_finsetSum _ fun k _ => (memLp_finsetSum _ fun n _ =>
      (hX n).const_mul (A k n)).integrable_sq, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun k _ => integral_sub_sum_sq (hY k) hX (ho k)

/-- The mean squared error of a best linear estimate, in terms of second moments. -/
theorem linearError_eq_trace [Fintype K] {Y : K → Ω → ℝ} {X : N → Ω → ℝ}
    (hY : ∀ k, MemLp (Y k) 2 μ) (hX : ∀ n, MemLp (X n) 2 μ) {A : Matrix K N ℝ}
    (hA : A * momentMatrix μ X X = momentMatrix μ Y X) :
    linearError μ Y X A =
      ENNReal.ofReal ((momentMatrix μ Y Y).trace - (A * momentMatrix μ X Y).trace) := by
  have ho := (forall_linearError_le_iff_orthogonal hY hX A).1
    ((forall_linearError_le_iff hY hX A).2 hA)
  rw [linearError_eq_sub_integral hY hX hA, integral_finsetSum _ fun k _ => (hY k).integrable_sq,
    integral_finsetSum _ fun k _ => (memLp_finsetSum _ fun n _ =>
      (hX n).const_mul (A k n)).integrable_sq]
  refine congrArg ENNReal.ofReal ?_
  congr 1
  · simp [trace, momentMatrix, sq]
  · refine Finset.sum_congr rfl fun k _ => ?_
    refine ((integral_sum_sq (hY k) hX (ho k)).trans (integral_mul_sum (hY k) hX (A k))).trans ?_
    simp [Matrix.mul_apply, momentMatrix, mul_comm (Y k _)]

/-- The same formula with covariances, for the affine estimates that solve the normal equations for
covariances and have mean error zero. On a probability space these are the best affine estimates. -/
theorem affineError_eq_trace [Fintype K] [IsFiniteMeasure μ] {Y : K → Ω → ℝ} {X : N → Ω → ℝ}
    (hY : ∀ k, MemLp (Y k) 2 μ) (hX : ∀ n, MemLp (X n) 2 μ) {A : Matrix K N ℝ} {b : K → ℝ}
    (hA : A * covarianceMatrix μ X X = covarianceMatrix μ Y X)
    (hb : ∀ k, b k = ∫ ω, Y k ω ∂μ - ∑ n, A k n * ∫ ω, X n ω ∂μ) :
    affineError μ Y X A b =
      ENNReal.ofReal ((covarianceMatrix μ Y Y).trace - (A * covarianceMatrix μ X Y).trace) := by
  refine Eq.trans ?_ (linearError_eq_trace (fun k => (hY k).sub (memLp_const (∫ ω, Y k ω ∂μ)))
    (fun n => (hX n).sub (memLp_const (∫ ω, X n ω ∂μ))) hA)
  refine Finset.sum_congr rfl fun k _ => congrArg (· ^ 2) (congrArg (fun f => eLpNorm f 2 μ) ?_)
  ext ω
  simp only [hb, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
  ring

/-- **A best affine estimate is better than a best linear one** exactly if the best linear estimate
has a mean error that is not zero. -/
theorem affineError_lt_linearError_iff [Fintype K] [IsProbabilityMeasure μ] {Y : K → Ω → ℝ}
    {X : N → Ω → ℝ} (hY : ∀ k, MemLp (Y k) 2 μ) (hX : ∀ n, MemLp (X n) 2 μ)
    {A C : Matrix K N ℝ} {b : K → ℝ} (hA : ∀ A' b', affineError μ Y X A b ≤ affineError μ Y X A' b')
    (hC : ∀ C', linearError μ Y X C ≤ linearError μ Y X C') :
    affineError μ Y X A b < linearError μ Y X C ↔
      ∃ k, ∫ ω, Y k ω ∂μ ≠ ∑ n, C k n * ∫ ω, X n ω ∂μ := by
  have h0 (B : Matrix K N ℝ) : affineError μ Y X B 0 = linearError μ Y X B := by
    simp [affineError, linearError]
  have hle := (hA C 0).trans_eq (h0 C)
  rw [hle.lt_iff_ne, ← not_iff_not, not_ne_iff, not_exists]
  simp only [not_not]
  constructor
  · intro h k
    have := ((forall_affineError_le_iff hY hX C 0).1 fun A' b' =>
      ((h0 C).trans h.symm).trans_le (hA A' b')).2 k
    exact sub_eq_zero.1 this.symm
  · intro h
    refine le_antisymm hle ?_
    rw [← h0 C]
    refine (forall_affineError_le_iff hY hX C 0).2 ⟨?_, fun k => by simp [h k]⟩ A b
    rw [mul_covarianceMatrix_eq_iff hY hX]
    intro k n
    have he := memLp_sub_sum (hY k) hX (C k)
    have hz : ∫ ω, (Y k ω - ∑ i, C k i * X i ω) ∂μ = 0 := by
      rw [integral_sub ((hY k).integrable one_le_two)
        ((memLp_finsetSum _ fun n _ => (hX n).const_mul _).integrable one_le_two),
        integral_finsetSum _ fun n _ => ((hX n).integrable one_le_two).const_mul _]
      simp [integral_const_mul, h k]
    rw [covariance_eq_sub he (hX n), hz, zero_mul, sub_zero]
    exact (forall_linearError_le_iff_orthogonal hY hX C).1 hC k n

/-- For `Y = X = 1` the best linear estimate is `X`, and an affine estimate is not better, although
the mean of `X` is not zero. -/
private example {X : Unit → Unit → ℝ} (hX : X = fun _ _ => 1) {A C : Matrix Unit Unit ℝ}
    {b : Unit → ℝ}
    (hA : ∀ A' b', affineError (Measure.dirac ()) X X A b ≤
      affineError (Measure.dirac ()) X X A' b')
    (hC : ∀ C', linearError (Measure.dirac ()) X X C ≤ linearError (Measure.dirac ()) X X C') :
    ¬ affineError (Measure.dirac ()) X X A b < linearError (Measure.dirac ()) X X C := by
  have hm (n : Unit) : MemLp (X n) 2 (Measure.dirac ()) := hX ▸ memLp_const 1
  have h := hC 1
  rw [linearError_eq_ofReal_integral hm hm, linearError_eq_ofReal_integral hm hm] at h
  have h0 : (1 - C () ()) ^ 2 ≤ 0 := by simpa [hX] using h
  have h1 : C () () = 1 := by nlinarith
  rw [affineError_lt_linearError_iff hm hm hA hC]
  simp [hX, h1]

/-! ### Gaussian vectors -/

private theorem condExp_ae_eq_affine_of_measurable [Finite K] {Y : K → Ω → ℝ} {X : N → Ω → ℝ}
    (hY : ∀ k, Measurable (Y k)) (hX : ∀ n, Measurable (X n))
    (hG : HasGaussianLaw (fun ω => (fun n => X n ω, fun k => Y k ω)) μ) {A : Matrix K N ℝ}
    (hA : A * covarianceMatrix μ X X = covarianceMatrix μ Y X) (k : K) :
    μ[Y k | MeasurableSpace.comap (fun ω n => X n ω) MeasurableSpace.pi] =ᵐ[μ] fun ω =>
      ∑ n, A k n * X n ω + (∫ ω, Y k ω ∂μ - ∑ n, A k n * ∫ ω, X n ω ∂μ) := by
  have := hG.isProbabilityMeasure
  have := Fintype.ofFinite K
  have hGX : HasGaussianLaw (fun ω n => X n ω) μ :=
    HasGaussianLaw.fst (X := fun ω n => X n ω) (Y := fun ω k => Y k ω) hG
  have hGY : HasGaussianLaw (fun ω k => Y k ω) μ :=
    HasGaussianLaw.snd (X := fun ω n => X n ω) (Y := fun ω k => Y k ω) hG
  have hX2 (n : N) : MemLp (X n) 2 μ := (hGX.eval n).memLp_two
  have hY2 (k : K) : MemLp (Y k) 2 μ := (hGY.eval k).memLp_two
  let e : K → Ω → ℝ := fun k ω => Y k ω - ∑ n, A k n * X n ω
  let L : ((N → ℝ) × (K → ℝ)) →L[ℝ] (N → ℝ) × (K → ℝ) :=
    (ContinuousLinearMap.fst ℝ _ _).prod
      (ContinuousLinearMap.snd ℝ _ _ - (A.mulVecLin.toContinuousLinearMap ∘L
        ContinuousLinearMap.fst ℝ _ _))
  have hGe : HasGaussianLaw (fun ω => (fun n => X n ω, fun k => e k ω)) μ := hG.map_fun L
  have hind := hGe.indepFun_of_covariance_eval fun n k => by
    rw [covariance_comm]; exact (mul_covarianceMatrix_eq_iff hY2 hX2).1 hA k n
  have hXm : Measurable fun ω n => X n ω := Measurable.of_eval hX
  have hem (k : K) : Measurable (e k) :=
    (hY k).sub (Finset.measurable_sum _ fun n _ => (hX n).const_mul _)
  have hevm : Measurable fun ω k => e k ω := Measurable.of_eval hem
  have hS : MemLp (fun ω => ∑ n, A k n * X n ω) 2 μ :=
    memLp_finsetSum _ fun n _ => (hX2 n).const_mul _
  have he2 : MemLp (e k) 2 μ := (hY2 k).sub hS
  have h1 : μ[e k | MeasurableSpace.comap (fun ω n => X n ω) MeasurableSpace.pi] =ᵐ[μ]
      fun _ => ∫ ω, e k ω ∂μ :=
    condExp_indep_eq hevm.comap_le hXm.comap_le
      ((measurable_pi_apply k).comp
        (comap_measurable fun ω k => e k ω)).stronglyMeasurable hind.symm
  have h2 : μ[fun ω => ∑ n, A k n * X n ω |
      MeasurableSpace.comap (fun ω n => X n ω) MeasurableSpace.pi] =
      fun ω => ∑ n, A k n * X n ω :=
    condExp_of_stronglyMeasurable hXm.comap_le (Measurable.stronglyMeasurable
      (Finset.measurable_sum _ fun n _ =>
        ((measurable_pi_apply n).comp (comap_measurable fun ω n => X n ω)).const_mul _))
      (hS.integrable one_le_two)
  have hint : ∫ ω, e k ω ∂μ = ∫ ω, Y k ω ∂μ - ∑ n, A k n * ∫ ω, X n ω ∂μ := by
    rw [integral_sub ((hY2 k).integrable one_le_two) (hS.integrable one_le_two),
      integral_finsetSum _ fun n _ => ((hX2 n).integrable one_le_two).const_mul _]
    simp only [integral_const_mul]
  have hYk : Y k = (fun ω => ∑ n, A k n * X n ω) + e k := by
    funext ω; simp [e]
  rw [hYk]
  refine (condExp_add (hS.integrable one_le_two) (he2.integrable one_le_two) _).trans ?_
  rw [h2]
  filter_upwards [h1] with ω h
  rw [Pi.add_apply, h, hint, ← hYk]

/-- **For jointly Gaussian vectors the best estimate is affine.** If `A` solves the normal equations
for covariances, the conditional expectation of `Y` given the measurable `X` is `A X` plus the
constant that makes the mean error zero. By `exists_mul_covarianceMatrix_eq` there is such an `A`,
and by `forall_affineError_le_iff` this is a best affine estimate. -/
theorem condExp_ae_eq_affine {Y : K → Ω → ℝ} {X : N → Ω → ℝ}
    (hX : ∀ n, Measurable (X n))
    (hG : HasGaussianLaw (fun ω => (fun n => X n ω, fun k => Y k ω)) μ) {A : Matrix K N ℝ}
    (hA : A * covarianceMatrix μ X X = covarianceMatrix μ Y X) (k : K) :
    μ[Y k | MeasurableSpace.comap (fun ω n => X n ω) MeasurableSpace.pi] =ᵐ[μ] fun ω =>
      ∑ n, A k n * X n ω + (∫ ω, Y k ω ∂μ - ∑ n, A k n * ∫ ω, X n ω ∂μ) := by
  let L : ((N → ℝ) × (K → ℝ)) →L[ℝ] (N → ℝ) × (Unit → ℝ) :=
    (ContinuousLinearMap.fst ℝ _ _).prod
      (ContinuousLinearMap.pi fun _ => ContinuousLinearMap.proj k ∘L ContinuousLinearMap.snd ℝ _ _)
  have hL : Measurable L := measurable_fst.prodMk
    (Measurable.of_eval fun _ => (measurable_pi_apply k).comp measurable_snd)
  have hGk : HasGaussianLaw (fun ω => (fun n => X n ω, fun _ : Unit => Y k ω)) μ :=
    hG.map_of_measurable L hL
  have hm : AEMeasurable (Y k) μ :=
    (measurable_pi_apply k).comp_aemeasurable (measurable_snd.comp_aemeasurable hG.aemeasurable)
  have hG' : HasGaussianLaw (fun ω => (fun n => X n ω, fun _ : Unit => hm.mk (Y k) ω)) μ :=
    hGk.congr <| hm.ae_eq_mk.mono fun ω h => Prod.ext rfl (funext fun _ => h)
  have hA' : (of fun _ : Unit => A k) * covarianceMatrix μ X X =
      covarianceMatrix μ (fun _ => hm.mk (Y k)) X := by
    ext _ n
    refine (congrFun (congrFun hA k) n).trans ?_
    simp only [covarianceMatrix, of_apply, covariance]
    refine integral_congr_ae (hm.ae_eq_mk.mono fun ω h => ?_)
    simp only [h, integral_congr_ae hm.ae_eq_mk]
  rw [integral_congr_ae hm.ae_eq_mk]
  exact (condExp_congr_ae hm.ae_eq_mk).trans
    (condExp_ae_eq_affine_of_measurable (fun _ => hm.measurable_mk) hX hG' hA' ())

/-! ### A random walk -/

/-- The conditional expectation of the next value of a random walk, given all values up to now, is
the last value. -/
theorem condExp_randomWalk {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] {W : ℕ → Ω → E}
    (hW : ∀ i, StronglyMeasurable (W i))
    (hi : ∀ i, Integrable (W i) μ) (h : iIndepFun W μ) {n : ℕ} (h0 : ∫ ω, W n ω ∂μ = 0) :
    μ[∑ i ∈ Finset.range (n + 1), W i | Filtration.natural (fun k => ∑ i ∈ Finset.range k, W i)
      (fun _ => Finset.stronglyMeasurable_sum _ fun i _ => hW i) n] =ᵐ[μ]
      ∑ i ∈ Finset.range n, W i := by
  have := h.isProbabilityMeasure
  set 𝓕 := Filtration.natural (fun k => ∑ i ∈ Finset.range k, W i)
    fun k => Finset.stronglyMeasurable_sum _ fun i _ => hW i
  have hX : StronglyMeasurable[𝓕 n] ((fun k => ∑ i ∈ Finset.range k, W i) n) :=
    Filtration.stronglyAdapted_natural (fun k => Finset.stronglyMeasurable_sum _ fun i _ => hW i) n
  -- the walk up to the time `n` only uses the steps before `n`
  have hle : 𝓕 n ≤ ⨆ i ∈ Set.Iio n, MeasurableSpace.comap (W i) inferInstance :=
    iSup₂_le fun _ hk => by
      refine measurable_iff_comap_le.1 (?_ : Measurable[⨆ i ∈ Set.Iio n,
        MeasurableSpace.comap (W i) inferInstance] (∑ i ∈ Finset.range _, W i))
      rw [Finset.sum_fn]
      refine Finset.measurable_sum _ fun i hik => (comap_measurable (W i)).mono ?_ le_rfl
      exact le_iSup₂_of_le
        (f := fun i (_ : i ∈ Set.Iio n) => MeasurableSpace.comap (W i) inferInstance) i
        ((Finset.mem_range.1 hik).trans_le hk) le_rfl
  -- `iIndepFun.indep_comap_natural_of_lt` is this for the filtration of the steps
  have hind : Indep (MeasurableSpace.comap (W n) inferInstance) (𝓕 n) μ := by
    refine indep_of_indep_of_le_right ?_ hle
    have := indep_iSup_of_disjoint (fun k => (hW k).measurable.comap_le) h
      (S := {n}) (T := Set.Iio n) (by simp)
    rwa [iSup_singleton] at this
  have hc := condExp_indep_eq (hW n).measurable.comap_le (𝓕.le n)
    (comap_measurable (W n)).stronglyMeasurable hind
  rw [Finset.sum_range_succ]
  filter_upwards [condExp_add (integrable_finsetSum' _ fun i _ => hi i) (hi n) (𝓕 n), hc]
    with ω h₁ h₂
  rw [h₁, Pi.add_apply, h₂, h0, add_zero, condExp_of_stronglyMeasurable (𝓕.le n) hX
    (integrable_finsetSum' _ fun i _ => hi i)]

/-- **The best prediction of a random walk is its last value**: no function of the values up to now
has a smaller mean squared error. -/
theorem eLpNorm_sub_randomWalk_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {W : ℕ → Ω → E} (hW : ∀ i, StronglyMeasurable (W i)) (hi : ∀ i, Integrable (W i) μ)
    (h : iIndepFun W μ) {n : ℕ} (h0 : ∫ ω, W n ω ∂μ = 0) {Z : Ω → E}
    (hZ : AEStronglyMeasurable[Filtration.natural (fun k => ∑ i ∈ Finset.range k, W i)
      (fun _ => Finset.stronglyMeasurable_sum _ fun i _ => hW i) n] Z μ) :
    eLpNorm (∑ i ∈ Finset.range (n + 1), W i - ∑ i ∈ Finset.range n, W i) 2 μ ≤
      eLpNorm (∑ i ∈ Finset.range (n + 1), W i - Z) 2 μ := by
  have := h.isProbabilityMeasure
  rw [← eLpNorm_congr_ae ((ae_eq_refl _).sub (condExp_randomWalk hW hi h h0))]
  exact eLpNorm_sub_condExp_le (Filtration.le _ n) (integrable_finsetSum' _ fun i _ => hi i) hZ

end Cslib.Probability
