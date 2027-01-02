/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Probability.Entropy
public import Mathlib.Probability.Kernel.Composition.MeasureComp
public import Mathlib.Probability.Kernel.Posterior
public import CslibFrontier.Probability.Entropy.CrossEntropy

/-!
# Conditional entropy given an arbitrary observation

A Markov kernel from observations to a countable alphabet specifies the posterior.
Integrating its entropy gives the expected posterior logarithmic loss. Replacing the
posterior model by the marginal gives the unconditional entropy, so optimal log loss
bounds conditional entropy even when either side is infinite.

## Main results

* `Cslib.Probability.kernelConditionalEntropy_eq_iff`
* `Cslib.Probability.kernelConditionalEntropy_le_posterior_comp`

## References

* [PolyanskiyWu2025], CUP prepublication 2024-08-16, pp. 10–11, Definition 1.3 and
  Theorem 1.4(d). Equality also occurs for infinite conditional entropy.
-/

public section

namespace Cslib.Probability

open MeasureTheory ProbabilityTheory
open scoped ENNReal

variable {Y X : Type*} [MeasurableSpace Y] [MeasurableSpace X]
  [Countable X] [MeasurableSingletonClass X] (μ : Measure Y) (κ : Kernel Y X) [IsMarkovKernel κ]

/-- Conditional entropy in bits of the second coordinate given the first under
the joint law `μ ⊗ₘ κ` [PolyanskiyWu2025, Definition 1.3]. -/
@[expose] noncomputable def kernelConditionalEntropy : ℝ≥0∞ :=
  ∫⁻ y, PMF.extendedEntropy (κ y).toPMF ∂μ

private lemma measurable_surprisal (x : X) :
    Measurable fun y => ENNReal.ofReal (PMF.surprisal (κ y).toPMF x) := by
  simp only [PMF.surprisal, Measure.toPMF_apply, Real.logb]
  have h := κ.measurable_coe (measurableSet_singleton x)
  fun_prop

/-- Cross entropy against a fixed prediction is measurable in the observation. -/
theorem measurable_crossEntropy_kernel (q : PMF X) :
    Measurable fun y => PMF.crossEntropy (κ y).toPMF q := by
  simp only [PMF.crossEntropy, Measure.toPMF_apply]
  exact Measurable.tsum fun x => (κ.measurable_coe (measurableSet_singleton x)).mul_const _

/-- Entropy of a countable posterior is measurable in the observation. -/
theorem measurable_extendedEntropy_kernel :
    Measurable fun y => PMF.extendedEntropy (κ y).toPMF := by
  simp only [PMF.extendedEntropy_eq_tsum]
  exact Measurable.tsum fun x =>
    (κ.measurable_coe (measurableSet_singleton x)).mul (measurable_surprisal κ x)

/-- For a discrete observation, taking the posterior from the joint mass function
recovers the discrete conditional entropy. -/
theorem kernelConditionalEntropy_eq_extendedConditionalEntropy
    [Countable Y] [MeasurableSingletonClass Y] (joint : PMF (Y × X))
    (h : ∀ᵐ y ∂(joint.map Prod.fst).toMeasure, (κ y).toPMF = PMF.conditionalSnd joint y) :
    kernelConditionalEntropy (joint.map Prod.fst).toMeasure κ =
      PMF.extendedConditionalEntropy joint := by
  trans ∫⁻ y, PMF.extendedEntropy (PMF.conditionalSnd joint y) ∂(joint.map Prod.fst).toMeasure
  · exact lintegral_congr_ae (h.mono fun _ hy => congrArg PMF.extendedEntropy hy)
  rw [lintegral_countable', PMF.extendedConditionalEntropy]
  refine tsum_congr fun y => ?_
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton y), mul_comm]

/-- The conditional entropy of a countable kernel is the discrete conditional
entropy of its joint law. No choice of conditional law on null atoms matters. -/
theorem kernelConditionalEntropy_compProd [Countable Y] [MeasurableSingletonClass Y]
    [IsProbabilityMeasure μ] :
    kernelConditionalEntropy μ κ = PMF.extendedConditionalEntropy (μ ⊗ₘ κ).toPMF := by
  let p := (μ ⊗ₘ κ).toPMF
  have hf : (p.map Prod.fst).toMeasure = μ := by
    rw [← PMF.toMeasure_map _ _ measurable_fst, show p.toMeasure = μ ⊗ₘ κ from
      Measure.toPMF_toMeasure _]
    exact Measure.fst_compProd _ _
  have ha (y) : (p.map Prod.fst) y = μ {y} := by
    rw [← PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), hf]
  rw [← kernelConditionalEntropy_eq_extendedConditionalEntropy κ p, hf]
  rw [hf, ae_iff_of_countable]
  intro y hy
  ext x
  have hs : y ∈ (p.map Prod.fst).support := by rwa [PMF.mem_support_iff, ha]
  rw [PMF.conditionalSnd_apply p y hs, ha, Measure.toPMF_apply]
  unfold p
  rw [Measure.toPMF_apply, ← Set.singleton_prod_singleton,
    Measure.compProd_apply_prod (measurableSet_singleton _) (measurableSet_singleton _),
    lintegral_singleton, ENNReal.mul_div_cancel_right hy (measure_ne_top _ _)]

/-- Conditional entropy is the expectation of posterior information content under the joint
law. The value of the logarithm on zero posterior mass does not affect the integral. -/
theorem kernelConditionalEntropy_eq_lintegral [SFinite μ] :
    kernelConditionalEntropy μ κ =
      ∫⁻ z, ENNReal.ofReal (PMF.surprisal (κ z.1).toPMF z.2) ∂(μ ⊗ₘ κ) := by
  rw [Measure.lintegral_compProd (measurable_from_prod_countable_left
    (fun x => measurable_surprisal κ x))]
  refine lintegral_congr fun y => ?_
  rw [PMF.extendedEntropy_eq_tsum, lintegral_countable']
  exact tsum_congr fun x => mul_comm _ _

/-- Zero conditional entropy means the discrete outcome is a measurable function of
the observation almost surely. Select the first supported value in an enumeration. -/
theorem kernelConditionalEntropy_eq_zero_iff [SFinite μ] :
    kernelConditionalEntropy μ κ = 0 ↔
      ∃ f : Y → X, Measurable f ∧ ∀ᵐ z ∂μ ⊗ₘ κ, z.2 = f z.1 := by
  classical
  rw [kernelConditionalEntropy, lintegral_eq_zero_iff (measurable_extendedEntropy_kernel κ)]
  have hgraph (f : Y → X) (hf : Measurable f) :=
    Measure.ae_compProd_iff (μ := μ) (κ := κ) (p := fun z => z.2 = f z.1)
      (measurableSet_eq_fun measurable_snd (hf.comp measurable_fst))
  constructor
  · intro h
    rcases isEmpty_or_nonempty Y with hy | hy
    · exact ⟨isEmptyElim, measurable_of_empty _, (hgraph _ (measurable_of_empty _)).mpr
        (Filter.Eventually.of_forall isEmptyElim)⟩
    have : Nonempty X := nonempty_of_isProbabilityMeasure (κ hy.some)
    obtain ⟨e, he⟩ := exists_surjective_nat X
    have hs (y : Y) : ∃ n, κ y {e n} ≠ 0 := by
      obtain ⟨x, hx⟩ := (κ y).toPMF.support_nonempty
      obtain ⟨n, rfl⟩ := he x
      exact ⟨n, hx⟩
    have hm : Measurable fun y => Nat.find (hs y) :=
      measurable_find hs fun n =>
        (κ.measurable_coe (measurableSet_singleton (e n))) (measurableSet_singleton 0).compl
    have hf := (measurable_of_countable e).comp hm
    refine ⟨_, hf, (hgraph _ hf).mpr ?_⟩
    filter_upwards [h] with y hy
    exact ae_iff_of_countable.mpr fun x hx => (PMF.extendedEntropy_eq_zero_iff _).mp hy
      hx (Nat.find_spec (hs y))
  · rintro ⟨f, hf, h⟩
    filter_upwards [(hgraph f hf).mp h] with y hy
    have he := ae_iff_of_countable.mp hy
    exact (PMF.extendedEntropy_eq_zero_iff _).mpr fun x hx x' hx' =>
      (he x hx).trans (he x' hx').symm

variable [IsProbabilityMeasure μ]

/-- Marginal log loss averaged over posteriors equals the marginal entropy. -/
theorem lintegral_crossEntropy_marginal :
    (∫⁻ y, PMF.crossEntropy (κ y).toPMF (κ ∘ₘ μ).toPMF ∂μ) =
      PMF.extendedEntropy (κ ∘ₘ μ).toPMF := by
  rw [← PMF.crossEntropy_self]
  simp only [PMF.crossEntropy, Measure.toPMF_apply]
  rw [lintegral_tsum (fun x =>
    ((κ.measurable_coe (measurableSet_singleton x)).mul_const _).aemeasurable)]
  refine tsum_congr fun x => ?_
  rw [lintegral_mul_const _ (κ.measurable_coe (measurableSet_singleton x)),
    ← Measure.bind_apply (measurableSet_singleton x) κ.aemeasurable]

/-- An arbitrary observation cannot increase the entropy of a countable outcome. -/
theorem kernelConditionalEntropy_le :
    kernelConditionalEntropy μ κ ≤ PMF.extendedEntropy (κ ∘ₘ μ).toPMF := by
  rw [← lintegral_crossEntropy_marginal]
  exact lintegral_mono fun _ => PMF.extendedEntropy_le_crossEntropy _ _

/-- Corrected equality criterion for [PolyanskiyWu2025, Theorem 1.4(d)]. At finite
conditional entropy, equality characterizes independence. -/
theorem kernelConditionalEntropy_eq_iff :
    kernelConditionalEntropy μ κ = PMF.extendedEntropy (κ ∘ₘ μ).toPMF ↔
      kernelConditionalEntropy μ κ = ⊤ ∨ μ ⊗ₘ κ = μ.prod (κ ∘ₘ μ) := by
  rw [← Measure.compProd_const, Kernel.compProd_eq_iff, ← lintegral_crossEntropy_marginal]
  constructor
  · intro h
    by_cases ht : kernelConditionalEntropy μ κ = ⊤
    · exact Or.inl ht
    right
    have hg := measurable_crossEntropy_kernel κ (κ ∘ₘ μ).toPMF
    have he := ae_eq_of_ae_le_of_lintegral_le
      (Filter.Eventually.of_forall fun y =>
        PMF.extendedEntropy_le_crossEntropy (κ y).toPMF (κ ∘ₘ μ).toPMF) ht hg.aemeasurable h.ge
    filter_upwards [he, ae_lt_top (measurable_extendedEntropy_kernel κ) ht] with y hy hfin
    have hp := ((PMF.crossEntropy_eq_iff _ _).mp hy.symm).resolve_left hfin.ne
    simpa only [Measure.toPMF_toMeasure, Kernel.const_apply] using congrArg PMF.toMeasure hp
  · rintro (ht | h)
    · rw [lintegral_crossEntropy_marginal]
      exact le_antisymm (kernelConditionalEntropy_le μ κ) (ht ▸ le_top)
    refine lintegral_congr_ae ?_
    filter_upwards [h] with y hy
    rw [Kernel.const_apply] at hy
    simp [hy]

private lemma lintegral_posterior [Nonempty X]
    (π : Measure X) [IsFiniteMeasure π] (K : Kernel X Y) [IsMarkovKernel K]
    (g : Y → X → ℝ≥0∞) (hg : ∀ x, Measurable fun y => g y x) :
    (∫⁻ y, ∫⁻ x, g y x ∂(K†π) y ∂(K ∘ₘ π)) = ∫⁻ x, ∫⁻ y, g y x ∂K x ∂π := by
  have hm : Measurable (Function.uncurry g) := measurable_from_prod_countable_left hg
  erw [← Measure.lintegral_compProd hm, compProd_posterior_eq_map_swap,
    lintegral_map hm measurable_swap, Measure.lintegral_compProd (hm.comp measurable_swap)]
  rfl

/-- Processing the observation through another channel can only increase the remaining
uncertainty about the discrete input. Both posterior kernels use the same finite prior. -/
theorem kernelConditionalEntropy_le_posterior_comp {Z : Type*} [MeasurableSpace Z]
    [Nonempty X]
    (π : Measure X) [IsFiniteMeasure π] (K : Kernel X Y) [IsMarkovKernel K]
    (L : Kernel Y Z) [IsMarkovKernel L] :
    kernelConditionalEntropy (K ∘ₘ π) (K†π) ≤
      kernelConditionalEntropy ((L ∘ₖ K) ∘ₘ π) ((L ∘ₖ K)†π) := by
  let M := (L ∘ₖ K)†π
  let loss := fun z x => if M z {x} = 0 then ⊤ else ENNReal.ofReal (PMF.surprisal (M z).toPMF x)
  have hm (x : X) : Measurable fun z => loss z x :=
    Measurable.ite (measurableSet_eq_fun (M.measurable_coe (measurableSet_singleton x))
      measurable_const) measurable_const (measurable_surprisal M x)
  have hce (ν : Measure X) [IsProbabilityMeasure ν] (z : Z) :
      PMF.crossEntropy ν.toPMF (M z).toPMF = ∫⁻ x, loss z x ∂ν := by
    rw [lintegral_countable']
    simp only [PMF.crossEntropy, Measure.toPMF_apply]
    exact tsum_congr fun x => mul_comm _ _
  unfold kernelConditionalEntropy
  calc
    _ ≤ ∫⁻ y, ∫⁻ x, ∫⁻ z, loss z x ∂L y ∂(K†π) y ∂(K ∘ₘ π) := by
      refine lintegral_mono fun y => ?_
      rw [lintegral_lintegral_swap (f := fun x z => loss z x)
        (measurable_from_prod_countable_right hm).aemeasurable]
      simpa only [lintegral_const, measure_univ, mul_one] using
        (lintegral_mono (μ := L y) fun z =>
          (PMF.extendedEntropy_le_crossEntropy ((K†π) y).toPMF (M z).toPMF).trans_eq
            (hce _ z))
    _ = ∫⁻ z, ∫⁻ x, loss z x ∂M z ∂((L ∘ₖ K) ∘ₘ π) := by
      rw [lintegral_posterior π K (fun y x => ∫⁻ z, loss z x ∂L y)
        (fun x => (hm x).lintegral_kernel), lintegral_posterior π (L ∘ₖ K) loss hm]
      exact lintegral_congr fun x => (Kernel.lintegral_comp L K x (hm x)).symm
    _ = _ := lintegral_congr fun z => (hce (M z) z).symm.trans (PMF.crossEntropy_self _)

end Cslib.Probability
