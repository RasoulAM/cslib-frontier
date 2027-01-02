/-
Copyright (c) 2027 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Probability.Gaussian.Correlated
public import CslibFrontier.Probability.MutualInformation.Measure
import CslibFrontier.Foundations.Probability.Gaussian.Moments
import CslibFrontier.Foundations.Probability.Gaussian.Real
import CslibFrontier.Probability.Divergence.Gaussian
import CslibFrontier.Probability.MutualInformation.Projection
import Mathlib.Tactic.Ring

/-!
# Mutual Information and KL Divergence of Bivariate Correlated Gaussians

Exact closed-form mutual information and product-reference Kullback--Leibler divergence of
`ProbabilityTheory.correlatedGaussian ρ` for `|ρ| < 1`:
`I(X; Y) = D_KL(correlatedGaussian ρ ‖ γ ⊗ γ) = -(1 / 2) * log (1 - ρ²)` nats
(`Cslib.Probability.measureMutualInfo_correlatedGaussian`,
`Cslib.Probability.klDiv_correlatedGaussian_prod`).

## Attribution

Clean-room formalization building read-only on merged Apache-2.0 `CslibFrontier` modules by
Vincent Liew (`Correlated`, `Moments`), Samuel Schlesinger (`Moments`, `Real`), Davide Paglieri
(`Real`), Matthew Doty (`Divergence.Gaussian`), and Brandon Weeks (`MutualInformation.Measure`,
`MutualInformation.Projection`).

## References

* [CoverThomas2006], Section 8.5 (Differential entropy and mutual information of bivariate
  Gaussians).
* P. Raghavendra and N. Tan, *Approximating CSPs with Global Cardinality Constraints Using SDP
  Hierarchies*, SODA 2012, pp. 373--387 (arXiv:1110.1064v1, Section 5.3, Lemma 5.5).
-/

public section

namespace Cslib.Probability

open MeasureTheory ProbabilityTheory InformationTheory Real Cslib.ForMathlib.ProbabilityTheory
open scoped ENNReal

/-- **Bivariate Gaussian mutual information**: for `|ρ| < 1`,
`measureMutualInfo (correlatedGaussian ρ) = ENNReal.ofReal (-(1 / 2) * log (1 - ρ²))`. -/
theorem measureMutualInfo_correlatedGaussian {ρ : ℝ} (hρ : |ρ| < 1) :
    measureMutualInfo (correlatedGaussian ρ) =
      ENNReal.ofReal (-(1 / 2) * Real.log (1 - ρ ^ 2)) := by
  have h1ρ : 0 < 1 - ρ ^ 2 := sub_pos.2 ((sq_lt_one_iff_abs_lt_one ρ).2 hρ)
  set γ := gaussianReal 0 1
  let f : ℝ × ℝ → ℝ := fun p => ρ * p.1 + √(1 - ρ ^ 2) * p.2
  have hf : Measurable f := by unfold f; fun_prop
  let κ : Kernel ℝ ℝ := (Kernel.id ×ₖ Kernel.const ℝ γ).map f
  let : IsMarkovKernel κ := Kernel.IsMarkovKernel.map (Kernel.id ×ₖ Kernel.const ℝ γ) hf
  have hκx (x : ℝ) : κ x = gaussianReal (ρ * x) (Real.toNNReal (1 - ρ ^ 2)) := by
    rw [Kernel.map_apply _ hf, Kernel.prod_apply, Kernel.id_apply, Kernel.const_apply,
      Measure.dirac_prod, Measure.map_map hf (by fun_prop),
      show f ∘ Prod.mk x = (ρ * x + ·) ∘ (√(1 - ρ ^ 2) * ·) by funext y; rfl,
      ← Measure.map_map (by fun_prop) (by fun_prop),
      gaussianReal_map_const_mul, gaussianReal_map_const_add]
    congr 1
    · simp
    · ext; simp [Real.coe_toNNReal _ h1ρ.le, sq_sqrt h1ρ.le]
  have hcomp : γ ⊗ₘ κ = correlatedGaussian ρ := by
    ext s hs
    rw [Measure.compProd_apply hs, correlatedGaussian_def,
      Measure.map_apply (measurable_fst.prodMk hf) hs,
      ← lintegral_indicator_one (hs.preimage (measurable_fst.prodMk hf)),
      lintegral_prod _ (measurable_one.indicator
        (hs.preimage (measurable_fst.prodMk hf))).aemeasurable]
    refine lintegral_congr fun x => ?_
    rw [Kernel.map_apply _ hf, Kernel.prod_apply, Kernel.id_apply, Kernel.const_apply,
      Measure.map_apply hf (hs.preimage measurable_prodMk_left),
      ← lintegral_indicator_one ((hs.preimage measurable_prodMk_left).preimage hf),
      Measure.dirac_prod, lintegral_map (measurable_one.indicator
        ((hs.preimage measurable_prodMk_left).preimage hf)) (by fun_prop)]
    rfl
  rw [← hcomp, measureMutualInfo_compProd_eq_lintegral, show κ ∘ₘ γ = γ by
    rw [← Measure.snd_compProd, hcomp, Measure.snd, correlatedGaussian_map_snd hρ.le]]
  simp_rw [show ∀ x : ℝ, klDiv (κ x) γ =
      ENNReal.ofReal ((-Real.log (1 - ρ ^ 2) + ρ ^ 2 * (x ^ 2 - 1)) / 2) from fun x => by
    rw [hκx x]
    dsimp only [γ]
    rw [klDiv_gaussianReal _ _ (ne_of_gt (Real.toNNReal_pos.2 h1ρ)) one_ne_zero]
    congr 1
    simp only [NNReal.coe_one, Real.coe_toNNReal _ h1ρ.le, one_div, Real.log_inv, sub_zero, div_one]
    ring]
  have hsq : Integrable (fun x : ℝ => x ^ 2) γ :=
    integrable_of_abs_le_poly_gaussianReal 0 1 (by fun_prop) (C := 1) (k := 2) fun x => by
      rw [abs_of_nonneg (sq_nonneg x)]; nlinarith [abs_nonneg x, sq_abs x]
  have hsub : Integrable (fun x : ℝ => ρ ^ 2 * (x ^ 2 - 1)) γ :=
    (hsq.sub (integrable_const 1)).const_mul _
  have hint : Integrable (fun x : ℝ => (-Real.log (1 - ρ ^ 2) + ρ ^ 2 * (x ^ 2 - 1)) / 2) γ :=
    ((integrable_const _).add hsub).div_const 2
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (ae_of_all _ fun x => by
      dsimp only [Pi.zero_apply]
      nlinarith [Real.log_le_sub_one_of_pos h1ρ, sq_nonneg (ρ * x), mul_pow ρ x 2])]
  congr 1
  rw [integral_div, integral_add (integrable_const _) hsub, integral_const_mul,
    integral_sub hsq (integrable_const 1), integral_sq_gaussianReal, integral_const,
    integral_const, probReal_univ, smul_eq_mul, smul_eq_mul, one_mul, one_mul]
  ring

/-- **Bivariate Gaussian KL divergence**: for `|ρ| < 1`,
`klDiv (correlatedGaussian ρ) (γ.prod γ) = ENNReal.ofReal (-(1 / 2) * log (1 - ρ²))`. -/
theorem klDiv_correlatedGaussian_prod {ρ : ℝ} (hρ : |ρ| < 1) :
    klDiv (correlatedGaussian ρ) ((gaussianReal 0 1).prod (gaussianReal 0 1)) =
      ENNReal.ofReal (-(1 / 2) * Real.log (1 - ρ ^ 2)) := by
  have h := measureMutualInfo_correlatedGaussian hρ
  rwa [measureMutualInfo, Measure.fst, correlatedGaussian_map_fst, Measure.snd,
    correlatedGaussian_map_snd hρ.le] at h

end Cslib.Probability
