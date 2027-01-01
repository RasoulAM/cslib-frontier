/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Analysis.DifferentialEntropy
public import Mathlib.Probability.Distributions.Gaussian.Real
import CslibFrontier.Foundations.Probability.Gaussian.Real

/-!
# Differential entropy of a real Gaussian

The negative log density is a constant plus the squared centered observation
divided by twice the variance. Its expectation is finite for every positive variance.

## References

* [PolyanskiyWu2025], CUP prepublication 2024-08-16, Example 2.4, p. 27, (2.17).
-/

public section

namespace Cslib.Probability

open MeasureTheory ProbabilityTheory Real Cslib.ForMathlib.Analysis
open scoped NNReal

/-- Differential entropy in nats of a nondegenerate scalar Gaussian, (2.17). -/
theorem diffEntropy_gaussianPDFReal (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    diffEntropy volume (gaussianPDFReal m v) = log (2 * π * exp 1 * v) / 2 := by
  have hv' : 0 < (v : ℝ) := by positivity
  have hs : Integrable (fun x => (x - m) ^ 2) (gaussianReal m v) :=
    ((memLp_id_gaussianReal' 2 (by norm_num)).sub (memLp_const m)).integrable_sq
  calc
    _ = ∫ x, log (2 * π * v) / 2 + (x - m) ^ 2 / (2 * v) ∂gaussianReal m v := by
      rw [diffEntropy, integral_gaussianReal_eq_integral_smul hv]
      congr 1
      funext x
      simp only [negMulLog_def, smul_eq_mul, neg_mul, ← mul_neg]
      congr 1
      simp only [gaussianPDFReal_def]
      rw [log_mul (by positivity) (by positivity), log_inv,
        log_sqrt (by positivity), log_exp]
      ring
    _ = _ := by
      rw [integral_add (integrable_const _) (hs.div_const _), integral_const,
        probReal_univ, one_smul, integral_div,
        Cslib.ForMathlib.ProbabilityTheory.integral_sub_mean_sq_gaussianReal,
        mul_right_comm (2 * π) (exp 1), log_mul (by positivity) (exp_pos 1).ne', log_exp]
      field_simp

end Cslib.Probability
