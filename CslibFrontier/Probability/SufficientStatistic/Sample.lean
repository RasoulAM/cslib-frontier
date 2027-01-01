/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Probability.SufficientStatistic
public import CslibFrontier.Probability.PMF.Coin
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Distributions.Gaussian.Real
import CslibFrontier.Foundations.Probability.Gaussian.PiDensity
import CslibFrontier.Foundations.MeasureTheory.Constructions.PiWithDensity
import CslibFrontier.Probability.PMF.ToMeasure
import CslibFrontier.Probability.Product

/-!
# Scalar sufficient statistics of independent samples

In each model the dependence on the parameter factors through a single
number, with the rest of the density common to every parameter.

## References

* [PolyanskiyWu2025], CUP prepublication 2024-08-16, p. 55, Example 3.8.
-/

public section

namespace Cslib.Probability

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal unitInterval

variable {ι : Type*} [Fintype ι]

private lemma of_factorization {Θ X T : Type*} [MeasurableSpace X] [MeasurableSpace T]
    [StandardBorelSpace X] [Nonempty X] {P : Θ → Measure X} [∀ θ, IsProbabilityMeasure (P θ)]
    (μ : Measure X) [SigmaFinite μ] {f : X → T} (hf : Measurable f)
    (h : X → ℝ≥0∞) (g : Θ → T → ℝ≥0∞) (hh : Measurable h)
    (hg : ∀ θ, Measurable (g θ)) (he : ∀ θ, P θ = μ.withDensity (h * (g θ ∘ f))) :
    IsSufficientStatistic P (Kernel.deterministic f hf) :=
  (isSufficientStatistic_iff_factorization P (μ := μ)
    (fun θ => (he θ).symm ▸ withDensity_absolutelyContinuous _ _) hf).mpr
    ⟨h, g, hh, fun θ => ⟨hg θ, he θ⟩⟩

/-- The sample mean is sufficient for the unknown mean of independent
normal observations with unit variance. -/
theorem isSufficientStatistic_gaussianMean [Nonempty ι] :
    IsSufficientStatistic (fun m => Measure.pi (fun _ : ι => gaussianReal m 1))
      (Kernel.deterministic (fun x => (∑ i, x i) / (Fintype.card ι : ℝ)) (by fun_prop)) := by
  let n : ℝ := Fintype.card ι
  have hn : n ≠ 0 := by unfold n; positivity
  refine of_factorization volume _ (fun x => ENNReal.ofReal (gaussProd 0 1 x))
    (fun m t => ENNReal.ofReal (Real.exp (m * (t * n) - n * m ^ 2 / 2)))
    (measurable_gaussProd _ _).ennreal_ofReal (by intro; fun_prop) fun m => ?_
  rw [pi_gaussianReal_eq_withDensity (fun _ => m) one_ne_zero]
  apply withDensity_congr_ae
  refine Filter.Eventually.of_forall fun x => ?_
  simp only [Pi.mul_apply, Function.comp_apply]
  rw [← ENNReal.ofReal_mul (gaussProd_nonneg _ _ _), gaussProd_eq, gaussProd_eq,
    mul_assoc _ (Real.exp _) _, ← Real.exp_add]
  simp only [NNReal.coe_one, Pi.zero_apply, sub_zero]
  congr 3
  rw [show (∑ i, x i) / (Fintype.card ι : ℝ) * n = ∑ i, x i from div_mul_cancel₀ _ hn]
  simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.sum_mul,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, n]
  ring

/-- Counting successes is sufficient for an unknown coin bias, including
both deterministic endpoint biases. -/
theorem isSufficientStatistic_coinCount :
    IsSufficientStatistic (fun p => Measure.pi (fun _ : ι => (PMF.coin p).toMeasure))
      (Kernel.deterministic (fun x => (Finset.univ.filter fun i => x i = true).card)
        (measurable_of_countable _)) := by
  classical
  refine of_factorization Measure.count _ 1
    (fun (p : I) (k : ℕ) => ENNReal.ofReal p ^ k *
      ENNReal.ofReal (1 - p) ^ (Fintype.card ι - k))
    measurable_one (fun _ => measurable_of_countable _) fun p => ?_
  rw [← PMF.toMeasure_pi (fun _ : ι => PMF.coin p), PMF.toMeasure_eq_sum,
    count_withDensity]
  congr 1
  funext x
  rw [PMF.pi_apply, one_mul]
  simp only [PMF.coin_apply, Finset.prod_ite, Finset.prod_const, Function.comp_apply]
  have h := Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun i => x i = true)
  rw [Finset.card_univ] at h
  rw [← h, Nat.add_sub_cancel_left]

local instance (t : Set.Ioi (0 : ℝ)) :
    IsProbabilityMeasure (ProbabilityTheory.cond volume (Set.Ioo 0 t.val)) := by
  apply cond_isProbabilityMeasure_of_finite
  · rw [Real.volume_Ioo, sub_zero]
    exact (ENNReal.ofReal_pos.mpr t.property).ne'
  · simp [Real.volume_Ioo]

/-- The maximum of independent uniform observations on an interval with
known lower endpoint zero is sufficient for its unknown upper endpoint. -/
theorem isSufficientStatistic_uniformMax [Nonempty ι] :
    IsSufficientStatistic (fun t : Set.Ioi (0 : ℝ) =>
      Measure.pi fun _ : ι => ProbabilityTheory.cond volume (Set.Ioo 0 t.val))
      (Kernel.deterministic (fun x : ι → ℝ => Finset.univ.sup' Finset.univ_nonempty x)
        (Continuous.finset_sup'_apply (f := fun i (x : ι → ℝ) => x i)
          Finset.univ_nonempty (fun i _ => continuous_apply i)).measurable) := by
  let J := fun t : Set.Ioi (0 : ℝ) => Set.Ioo 0 t.val
  let D := {x : ι → ℝ | ∀ i, 0 < x i}
  have hd : MeasurableSet D := by
    simp only [D, Set.ofPred_forall]
    exact MeasurableSet.iInter fun i => measurableSet_lt measurable_const (measurable_pi_apply i)
  let c := fun t => (volume (J t))⁻¹
  refine of_factorization volume _ (D.indicator 1)
    (fun t => (Set.Iio t.val).indicator fun _ => c t ^ Fintype.card ι)
    (measurable_one.indicator hd) (fun _ => measurable_const.indicator measurableSet_Iio)
    fun t => ?_
  let p := (J t).indicator (c t • (1 : ℝ → ℝ≥0∞))
  have hp : Measurable p := (measurable_one.const_smul _).indicator measurableSet_Ioo
  have he : ProbabilityTheory.cond volume (J t) = volume.withDensity p := by
    rw [show p = (J t).indicator (c t • (1 : ℝ → ℝ≥0∞)) from rfl,
      withDensity_indicator measurableSet_Ioo, withDensity_smul _ measurable_one, withDensity_one]
    rfl
  have : SigmaFinite (volume.withDensity p) := he ▸ inferInstance
  change Measure.pi (fun _ : ι => ProbabilityTheory.cond volume (J t)) = _
  simp_rw [he]
  rw [Measure.pi_withDensity (fun _ => hp), ← volume_pi]
  apply withDensity_congr_ae
  refine Filter.Eventually.of_forall fun x => ?_
  simp only [Pi.mul_apply, Function.comp_apply, Set.indicator, Set.mem_Iio, Finset.sup'_lt_iff,
    Finset.mem_univ, forall_const, Pi.one_apply, p, J, Set.mem_Ioo, Pi.smul_apply, smul_eq_mul,
    mul_one, D, Set.mem_ofPred_eq]
  by_cases h : ∀ i, 0 < x i ∧ x i < t.val
  · simp [h]
  obtain ⟨i, hi⟩ := not_forall.mp h
  rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])]
  split_ifs <;> simp_all

end Cslib.Probability
