/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
import CslibFrontier.Foundations.Probability.Gaussian.Moments
import CslibFrontier.Foundations.Probability.Gaussian.Multivariate

/-!
# Moments of standard Gaussian projections

The projection along `u` has the same law as a scalar standard Gaussian
multiplied by `‖u‖`. This includes the zero vector and the zeroth moment.
-/

public section

open MeasureTheory ProbabilityTheory Real
open scoped RealInnerProductSpace

namespace Cslib.ForMathlib.ProbabilityTheory

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

private theorem integral_projection (u : E) {f : ℝ → ℝ} (hf : Continuous f) :
    (∫ x, f ⟪u, x⟫ ∂stdGaussian E) = ∫ z, f (‖u‖ * z) ∂gaussianReal 0 1 := by
  have he : (stdGaussian E).map (fun x => ⟪u, x⟫) =
      (gaussianReal 0 1).map (‖u‖ * ·) := by
    rw [stdGaussian_map_inner, gaussianReal_map_const_mul, mul_zero, mul_one]
    congr 1
  rw [← integral_map (f := f) (by fun_prop) hf.aestronglyMeasurable, he,
    integral_map (by fun_prop) hf.aestronglyMeasurable]

/-- First absolute moment of a linear projection of a standard Gaussian. -/
theorem integral_abs_inner_stdGaussian (u : E) :
    (∫ x, |⟪u, x⟫| ∂stdGaussian E) = ‖u‖ * √(2 / π) := by
  rw [integral_projection u (f := fun z => |z|) (by fun_prop)]
  simp_rw [abs_mul, abs_of_nonneg (norm_nonneg u)]
  rw [integral_const_mul, integral_abs_gaussianReal]

/-- Raw moments of a Gaussian projection reduce to scalar Gaussian moments. -/
theorem integral_inner_pow_stdGaussian (u : E) (n : ℕ) :
    (∫ x, ⟪u, x⟫ ^ n ∂stdGaussian E) = ‖u‖ ^ n * ∫ z, z ^ n ∂gaussianReal 0 1 := by
  rw [integral_projection u (f := fun z => z ^ n) (by fun_prop)]
  simp_rw [mul_pow]
  rw [integral_const_mul]

end Cslib.ForMathlib.ProbabilityTheory
