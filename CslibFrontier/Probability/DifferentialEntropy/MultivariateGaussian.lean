/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Probability.DifferentialEntropy.Extended
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
import CslibFrontier.Foundations.Probability.Gaussian.Standard
import CslibFrontier.Foundations.Probability.Gaussian.WishartSpectral
import CslibFrontier.Probability.DifferentialEntropy.Affine
import Mathlib.Probability.Distributions.Gaussian.Fernique

/-!
# Differential entropy of a Gaussian vector

The log density of the standard Gaussian is affine in the squared norm.
Applying the covariance square root adds half the log determinant.

## References

* [PolyanskiyWu2025], CUP prepublication 2024-08-16, Example 2.4, p. 27, (2.18).
-/

public section

namespace Cslib.Probability

open MeasureTheory ProbabilityTheory Real Matrix Module Cslib.ForMathlib.Analysis
open Cslib.ForMathlib.ProbabilityTheory
open scoped MatrixOrder

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private theorem stdGaussian_ac : stdGaussian E ≪ volume := by
  rw [stdGaussian_eq_withDensity]
  exact withDensity_absolutelyContinuous _ _

/-- Log density of the standard Gaussian relative to volume. -/
theorem stdGaussian_log_density :
    (fun x => log (((stdGaussian E).rnDeriv volume x).toReal)) =ᵐ[volume]
      fun x => -‖x‖ ^ 2 / 2 - finrank ℝ E * (log (2 * π) / 2) := by
  rw [stdGaussian_eq_withDensity]
  filter_upwards [Measure.rnDeriv_withDensity (volume : Measure E)
    (f := fun x => ENNReal.ofReal (exp (-‖x‖ ^ 2 / 2) / √(2 * π) ^ finrank ℝ E))
    (by fun_prop)] with x hx
  rw [hx, ENNReal.toReal_ofReal (by positivity), log_div (by positivity) (by positivity),
    log_exp, log_pow, log_sqrt (by positivity)]

private theorem stdGaussian_sq_integrable :
    Integrable (fun x : E => ‖x‖ ^ 2) (stdGaussian E) :=
  (IsGaussian.memLp_two_id (μ := stdGaussian E)).integrable_norm_pow (by decide)

private theorem integrable_stdGaussian_log_density :
    Integrable (fun x => log (((stdGaussian E).rnDeriv volume x).toReal)) (stdGaussian E) :=
  ((stdGaussian_sq_integrable.neg.div_const 2).sub (integrable_const _)).congr
    (stdGaussian_ac.ae_le stdGaussian_log_density.symm)

/-- Differential entropy of the standard Gaussian in nats. -/
theorem diffEntropy_stdGaussian :
    diffEntropy volume (fun x => ((stdGaussian E).rnDeriv volume x).toReal) =
      finrank ℝ E * log (2 * π * exp 1) / 2 := by
  rw [diffEntropy_eq_neg_log stdGaussian_ac, integral_neg,
    integral_congr_ae (stdGaussian_ac.ae_le stdGaussian_log_density),
    integral_sub (f := fun x : E => -‖x‖ ^ 2 / 2) (stdGaussian_sq_integrable.neg.div_const 2)
      (integrable_const _), integral_div, integral_neg,
    integral_norm_sq_stdGaussian, integral_const, probReal_univ, one_smul,
    log_mul (by positivity) (exp_pos 1).ne', log_exp]
  ring

private theorem det_sqrt_toEuclideanLin {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) :
    LinearMap.det (toEuclideanLin (CFC.sqrt S)) = √S.det := by
  rw [toEuclideanLin_eq_toLin_orthonormal, LinearMap.det_toLin]
  simpa using hS.det_sqrt

/-- An invertible square root gives the affine representation of a nondegenerate
Gaussian and the Jacobian of its change of variables. -/
theorem exists_multivariateGaussian_affine {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    ∃ A : EuclideanSpace ℝ ι ≃ₗ[ℝ] EuclideanSpace ℝ ι,
      A.toLinearMap = toEuclideanLin (CFC.sqrt S) ∧ LinearMap.det A.toLinearMap = √S.det ∧
      multivariateGaussian m S =
        (stdGaussian (EuclideanSpace ℝ ι)).map (fun x => A x + m) := by
  let L := toEuclideanLin (CFC.sqrt S)
  have hd : LinearMap.det L = √S.det := det_sqrt_toEuclideanLin hS.posSemidef
  have hpos := hS.det_pos
  let A := L.equivOfDetNeZero (by rw [hd]; positivity)
  refine ⟨A, rfl, hd, ?_⟩
  rw [multivariateGaussian]
  congr 1
  funext x
  rw [add_comm]
  rfl

/-- Formula (2.18) for a Gaussian with arbitrary mean and positive definite covariance. -/
theorem diffEntropy_multivariateGaussian {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    diffEntropy volume (fun x => ((multivariateGaussian m S).rnDeriv volume x).toReal) =
      log ((2 * π * exp 1) ^ Fintype.card ι * S.det) / 2 := by
  obtain ⟨A, _, hd, hp⟩ := exists_multivariateGaussian_affine m hS
  have hpos := hS.det_pos
  rw [hp, diffEntropy_map_affine stdGaussian_ac integrable_stdGaussian_log_density,
    diffEntropy_stdGaussian, finrank_euclideanSpace,
    hd, abs_of_nonneg (sqrt_nonneg _), log_sqrt hpos.le, log_mul (by positivity) hpos.ne', log_pow]
  ring

/-- The singular case of (2.18). A proper affine subspace carries the entire law,
so the extended differential entropy is negative infinity. -/
theorem extendedDiffEntropy_multivariateGaussian_of_det_zero
    {ι : Type*} [Fintype ι] [DecidableEq ι] (m : EuclideanSpace ℝ ι)
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (hz : S.det = 0) :
    extendedDiffEntropy (multivariateGaussian m S) volume = some ⊥ := by
  let L := toEuclideanLin (CFC.sqrt S)
  have hd : LinearMap.det L = 0 := by
    rw [det_sqrt_toEuclideanLin hS, hz, sqrt_zero]
  have hnull := Measure.addHaar_submodule volume L.range
    (LinearMap.range_lt_top_of_det_eq_zero hd).ne
  let s := (fun y => y + -m) ⁻¹' (L.range : Set (EuclideanSpace ℝ ι))
  have hs : MeasurableSet s :=
    L.range.isClosed_of_finiteDimensional.measurableSet.preimage (by fun_prop)
  have hv : volume s = 0 := by
    unfold s
    rw [← Measure.map_apply (by fun_prop) L.range.isClosed_of_finiteDimensional.measurableSet,
      map_add_right_eq_self]
    exact hnull
  have hn : ¬ multivariateGaussian m S ≪ volume := by
    intro h
    have he := h hv
    change (multivariateGaussian m S) s = 0 at he
    rw [multivariateGaussian, Measure.map_apply (by fun_prop) hs] at he
    have hu : (fun x => m + L x) ⁻¹' s = Set.univ := by
      ext x
      simp only [s, Set.mem_preimage, add_comm m, add_neg_cancel_right, Set.mem_univ, iff_true]
      exact LinearMap.mem_range_self L x
    change stdGaussian _ ((fun x => m + L x) ⁻¹' s) = 0 at he
    simp [hu] at he
  exact extendedDiffEntropy_of_not_ac hn

end Cslib.Probability
