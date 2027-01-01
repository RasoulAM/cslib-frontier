/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Probability.Entropy.Kernel
public import CslibFrontier.Probability.MutualInformation.Measure
import CslibFrontier.Foundations.Analysis.ENNRealAdd
import CslibFrontier.Foundations.MeasureTheory.Measure.Count
import CslibFrontier.Probability.Divergence.Density
import CslibFrontier.Probability.Divergence.LogRatio
import CslibFrontier.Probability.Entropy.Infinite
import CslibFrontier.Probability.MutualInformation.Projection
import CslibFrontier.Probability.PMF.RestrictSupport
import CslibFrontier.Probability.PMF.Uniform

/-!
# Entropy decomposed into information and remaining uncertainty

Marginal log loss equals the sum of posterior entropy and divergence from the
marginal. The identity is additive even when both entropies are infinite.

## References

* [PolyanskiyWu2025], CUP prepublication 2024-08-16, p. 44, Theorem 3.4(a–c).
  See also p. 45, Theorem 3.4(e).
-/

public section

namespace Cslib.Probability

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal

variable {X Y : Type*} [MeasurableSpace X] [Countable X] [MeasurableSingletonClass X]

namespace PMF

private lemma loss_difference (p q : PMF X) (x : X) :
    logRatioPos p.toMeasure q.toMeasure Measure.count x * p x +
      p x * ENNReal.ofReal (surprisal p x) * ENNReal.ofReal (Real.log 2) =
    logRatioPos q.toMeasure p.toMeasure Measure.count x * p x +
      p x * (if q x = 0 then ⊤ else ENNReal.ofReal (surprisal q x)) *
        ENNReal.ofReal (Real.log 2) := by
  rw [logRatioPos_eq, logRatioPos_eq, rnDeriv_toMeasure_count, rnDeriv_toMeasure_count]
  by_cases hp : p x = 0
  · simp [hp]
  have hl := Real.log_pos one_lt_two
  by_cases hq : q x = 0
  · simp [hq, ENNReal.div_zero hp, ENNReal.top_mul hp, ENNReal.mul_top hp,
      ENNReal.top_mul (ENNReal.ofReal_pos.mpr hl).ne']
  have ha := p.apply_ne_top x
  have hb := q.apply_ne_top x
  have h₁ := ENNReal.toReal_pos hp ha
  have h₂ := ENNReal.toReal_pos hq hb
  rw [ite_eq_right hq, ENNReal.log_pos_real (by simp [hp, hb]) (ENNReal.div_ne_top ha hq),
    ENNReal.log_pos_real (by simp [hq, ha]) (ENNReal.div_ne_top hb hp)]
  simp only [EReal.real_coe_toENNReal, ENNReal.toReal_div, Real.log_div h₁.ne' h₂.ne',
    Real.log_div h₂.ne' h₁.ne']
  apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
  rw [ENNReal.toReal_add (by finiteness) (by finiteness),
    ENNReal.toReal_add (by finiteness) (by finiteness)]
  simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal hl.le,
    ENNReal.toReal_ofReal (surprisal_nonneg _ _), ENNReal.toReal_ofReal']
  simp only [surprisal, Real.logb, mul_assoc, neg_mul, div_mul_cancel₀ _ hl.ne']
  rcases le_total (Real.log (p x).toReal) (Real.log (q x).toReal) with h | h
  · rw [max_eq_right (sub_nonpos.mpr h), max_eq_left (sub_nonneg.mpr h)]
    ring
  · rw [max_eq_left (sub_nonneg.mpr h), max_eq_right (sub_nonpos.mpr h)]
    ring

/-- In nats, cross entropy is entropy plus divergence, even when the model assigns
zero probability to an observed outcome or the entropy is infinite. -/
theorem klDiv_add_extendedEntropy (p q : PMF X) :
    klDiv p.toMeasure q.toMeasure + extendedEntropy p * ENNReal.ofReal (Real.log 2) =
      crossEntropy p q * ENNReal.ofReal (Real.log 2) := by
  have hn := ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    (lintegral_logRatioPos_reverse_le_exp_neg_one
      (ForMathlib.Measure.absolutelyContinuous_count p.toMeasure)
      q.toMeasure)
  apply (ENNReal.add_right_inj hn).mp
  rw [← add_assoc, add_comm _ (klDiv _ _),
    ← lintegral_logRatioPos_eq (Q := q.toMeasure)
      (ForMathlib.Measure.absolutelyContinuous_count p.toMeasure),
    extendedEntropy_eq_tsum, crossEntropy, lintegral_countable', lintegral_countable']
  simp only [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    ← ENNReal.tsum_mul_right, ← tsum_add]
  exact tsum_congr (loss_difference p q)

end PMF

variable [MeasurableSpace Y]

/-- The discrete entropy of an outcome is the information supplied by an arbitrary
observation plus the remaining uncertainty. Entropies are converted from bits to nats. -/
theorem measureMutualInfo_add_kernelConditionalEntropy (μ : Measure Y)
    [IsProbabilityMeasure μ] (κ : Kernel Y X) [IsMarkovKernel κ] :
    measureMutualInfo (μ ⊗ₘ κ) + kernelConditionalEntropy μ κ * ENNReal.ofReal (Real.log 2) =
      PMF.extendedEntropy (κ ∘ₘ μ).toPMF * ENNReal.ofReal (Real.log 2) := by
  rw [measureMutualInfo_compProd_eq_lintegral, kernelConditionalEntropy,
    ← lintegral_crossEntropy_marginal, ← lintegral_mul_const _
      (measurable_extendedEntropy_kernel κ),
    ← lintegral_add_right _ ((measurable_extendedEntropy_kernel κ).mul_const _)]
  have hm := measurable_crossEntropy_kernel κ (κ ∘ₘ μ).toPMF
  rw [← lintegral_mul_const _ hm]
  refine lintegral_congr fun y => ?_
  simpa only [Measure.toPMF_toMeasure] using
    PMF.klDiv_add_extendedEntropy (κ y).toPMF (κ ∘ₘ μ).toPMF

/-- A discrete observation fully reveals itself, also at infinite entropy. -/
theorem measureMutualInfo_diag (μ : Measure X) [IsProbabilityMeasure μ] :
    measureMutualInfo (μ.map Function.diag) =
      PMF.extendedEntropy μ.toPMF * ENNReal.ofReal (Real.log 2) := by
  have h := measureMutualInfo_add_kernelConditionalEntropy μ Kernel.id
  have hz (x : X) : PMF.extendedEntropy (PMF.pure x) = 0 := by
    rw [PMF.extendedEntropy_eq_zero_iff, PMF.support_pure]
    exact Set.subsingleton_singleton
  simpa only [Measure.compProd_id, Measure.id_comp, kernelConditionalEntropy, Kernel.id_apply,
    PMF.toPMF_dirac, hz, lintegral_zero, zero_mul, add_zero] using h

omit [Countable X] in
/-- The self-information identity also holds for discrete laws on uncountable spaces.
Only the support of the mass function needs to be countable. -/
theorem PMF.measureMutualInfo_diag (p : PMF X) :
    measureMutualInfo (p.toMeasure.map Function.diag) =
      PMF.extendedEntropy p * ENNReal.ofReal (Real.log 2) := by
  let q := PMF.restrictSupport p
  have : Countable p.support := p.support_countable.to_subtype
  have he := MeasurableEmbedding.subtypeVal p.support_countable.measurableSet
  have h := measureMutualInfo_map (q.toMeasure.map Function.diag) he he
  rw [Measure.map_map (he.measurable.prodMap he.measurable) (by fun_prop),
    Cslib.Probability.measureMutualInfo_diag, PMF.toMeasure_toPMF] at h
  have hm : q.toMeasure.map Subtype.val = p.toMeasure := by
    rw [PMF.toMeasure_map _ _ he.measurable, PMF.restrictSupport_map_val]
  have hh := PMF.extendedEntropy_map_of_injOn q he.injective.injOn
  rw [PMF.restrictSupport_map_val] at hh
  rw [← hm, Measure.map_map (by fun_prop) he.measurable, hh]
  exact h

/-- For two discrete coordinates, information plus joint entropy equals the sum of
marginal entropies, in nats. No entropy finiteness is needed. -/
theorem measureMutualInfo_add_joint_entropy [Countable Y] [MeasurableSingletonClass Y]
    (P : Measure (Y × X)) [IsProbabilityMeasure P] :
    measureMutualInfo P + PMF.extendedEntropy P.toPMF * ENNReal.ofReal (Real.log 2) =
      (PMF.extendedEntropy P.fst.toPMF + PMF.extendedEntropy P.snd.toPMF) *
        ENNReal.ofReal (Real.log 2) := by
  have hf : P.toPMF.map Prod.fst = P.fst.toPMF := by
    rw [eq_comm, PMF.toPMF_eq_iff_toMeasure_eq, ← PMF.toMeasure_map _ _ measurable_fst,
      Measure.toPMF_toMeasure]
    rfl
  have : Nonempty X := nonempty_of_isProbabilityMeasure P.snd
  have he := kernelConditionalEntropy_compProd P.fst P.condKernel
  simp only [Measure.disintegrate] at he
  have h := measureMutualInfo_add_kernelConditionalEntropy P.fst P.condKernel
  have hs : P.condKernel ∘ₘ P.fst = P.snd := by
    rw [← Measure.snd_compProd, Measure.disintegrate]
  simp only [hs, Measure.disintegrate, he] at h
  rw [PMF.extendedEntropy_chain_rule, hf, add_mul, add_mul, ← h]
  ac_rfl

/-- Zero conditional entropy means the discrete outcome is a measurable function of
the observation almost surely. Select the first supported value in an enumeration. -/
theorem kernelConditionalEntropy_eq_zero_iff (μ : Measure Y) [IsProbabilityMeasure μ]
    (κ : Kernel Y X) [IsMarkovKernel κ] :
    kernelConditionalEntropy μ κ = 0 ↔
      ∃ f : Y → X, Measurable f ∧ ∀ᵐ z ∂μ ⊗ₘ κ, z.2 = f z.1 := by
  classical
  rw [kernelConditionalEntropy, lintegral_eq_zero_iff (measurable_extendedEntropy_kernel κ)]
  have hgraph (f : Y → X) (hf : Measurable f) :=
    Measure.ae_compProd_iff (μ := μ) (κ := κ) (p := fun z => z.2 = f z.1)
      (measurableSet_eq_fun measurable_snd (hf.comp measurable_fst))
  constructor
  · intro h
    have : Nonempty X := nonempty_of_isProbabilityMeasure (κ ∘ₘ μ)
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

/-- Information is bounded by the discrete marginal entropy. Equality means
exact recovery unless information is infinite, when equality is automatic. -/
theorem measureMutualInfo_le_entropy (P : Measure (Y × X)) [IsProbabilityMeasure P] :
    let I := measureMutualInfo P
    let H := PMF.extendedEntropy P.snd.toPMF * ENNReal.ofReal (Real.log 2)
    I ≤ H ∧ (I = H ↔ I = ⊤ ∨ ∃ f : Y → X, Measurable f ∧ ∀ᵐ z ∂P, z.2 = f z.1) := by
  intro I H
  have : Nonempty X := nonempty_of_isProbabilityMeasure P.snd
  have he := measureMutualInfo_add_kernelConditionalEntropy P.fst P.condKernel
  have hs : P.condKernel ∘ₘ P.fst = P.snd := by
    rw [← Measure.snd_compProd, Measure.disintegrate]
  simp only [hs, Measure.disintegrate] at he
  have hz := kernelConditionalEntropy_eq_zero_iff P.fst P.condKernel
  rw [Measure.disintegrate] at hz
  change I + _ = H at he
  rw [← he, ← hz]
  refine ⟨le_self_add, ?_⟩
  rw [eq_comm, ForMathlib.ENNReal.add_eq_self_iff, mul_eq_zero,
    or_iff_left (ENNReal.ofReal_pos.mpr (Real.log_pos one_lt_two)).ne']

-- When both coordinates are discrete, either direction of recovery suffices.
private example [Countable Y] [MeasurableSingletonClass Y]
    (P : Measure (Y × X)) [IsProbabilityMeasure P] :
    let I := measureMutualInfo P
    let c := ENNReal.ofReal (Real.log 2)
    let H := min (PMF.extendedEntropy P.fst.toPMF * c) (PMF.extendedEntropy P.snd.toPMF * c)
    I ≤ H ∧ (I = H ↔ I = ⊤ ∨ (∃ f : X → Y, ∀ᵐ z ∂P, z.1 = f z.2) ∨
      ∃ g : Y → X, ∀ᵐ z ∂P, z.2 = g z.1) := by
  have hx := measureMutualInfo_le_entropy P
  have hy := measureMutualInfo_le_entropy (P.map Prod.swap)
  have ha (f : X → Y) : (∀ᵐ z ∂P.map Prod.swap, z.2 = f z.1) ↔ ∀ᵐ z ∂P, z.1 = f z.2 :=
    ae_map_iff measurable_swap.aemeasurable
      (measurableSet_eq_fun measurable_snd ((measurable_of_countable f).comp measurable_fst))
  simp only [measureMutualInfo_swap, Measure.snd_map_swap,
    measurable_of_countable, true_and, ha] at hx hy
  refine ⟨le_min hy.1 hx.1, ?_⟩
  have he {a b : ℝ≥0∞} (h : a ≤ b) : b ≤ a ↔ a = b :=
    ⟨le_antisymm h, fun e => e.ge⟩
  rw [le_antisymm_iff, and_iff_right (le_min hy.1 hx.1), min_le_iff, he hy.1, he hx.1, hy.2, hx.2]
  tauto

-- Theorem 3.4(e) needs the infinite-information exception. Two observations
-- share an infinite-entropy coordinate and have independent private bits.
private example :
    ∃ (P : Measure ((ℕ × Bool) × ℕ × Bool)) (_ : IsProbabilityMeasure P),
      measureMutualInfo P = ⊤ ∧
      (¬ ∃ f : ℕ × Bool → ℕ × Bool, ∀ᵐ z ∂P, z.1 = f z.2) ∧
      (¬ ∃ g : ℕ × Bool → ℕ × Bool, ∀ᵐ z ∂P, z.2 = g z.1) := by
  obtain ⟨q, _, _, _, hq⟩ := PMF.exists_logTail_extendedEntropy_eq_top
  let bits := PMF.uniformOfFintype (Bool × Bool)
  let p := q.bind fun n => bits.map fun b => ((n, b.1), (n, b.2))
  obtain ⟨n, hn⟩ := q.support_nonempty
  have hs (a b : Bool) : p.toMeasure {((n, a), (n, b))} ≠ 0 := by
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
    exact (PMF.mem_support_bind_iff ..).mpr ⟨n, hn, (PMF.mem_support_map_iff ..).mpr
      ⟨(a, b), PMF.mem_support_uniformOfFintype _, rfl⟩⟩
  refine ⟨p.toMeasure, inferInstance, ?_, ?_, ?_⟩
  · have he : p.map (Prod.map Prod.fst Prod.fst) = q.map Function.diag := by
      simp only [p, PMF.map_bind, PMF.map_comp, Function.comp_def, Prod.map_apply]
      exact congrArg q.bind (funext fun a => PMF.map_const bits (a, a))
    have h := measureMutualInfo_map_le p.toMeasure measurable_fst measurable_fst
    rw [PMF.toMeasure_map _ _ (measurable_fst.prodMap measurable_fst), he,
      ← PMF.toMeasure_map _ _ (by fun_prop), PMF.measureMutualInfo_diag, hq,
      ENNReal.top_mul (ENNReal.ofReal_pos.mpr (Real.log_pos one_lt_two)).ne'] at h
    exact top_unique h
  · rintro ⟨f, hf⟩
    have h := ae_iff_of_countable.mp hf
    exact Bool.false_ne_true (congrArg Prod.snd
      ((h _ (hs false false)).trans (h _ (hs true false)).symm))
  · rintro ⟨g, hg⟩
    have h := ae_iff_of_countable.mp hg
    exact Bool.false_ne_true (congrArg Prod.snd
      ((h _ (hs false false)).trans (h _ (hs false true)).symm))

end Cslib.Probability
