/-
Copyright (c) 2026 Maya Kaczorowski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Maya Kaczorowski
-/

module
-- upstream: candidate

public import CslibFrontier.Probability.Entropy.NoGap
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Conditional entropy as an expected conditional surprisal

For a random variable `X` with values in a finite alphabet and a sub-σ-algebra `m`, let
`p(X | m)` be the conditional probability of the observed value, `P(X = a | m)` at `a = X`. Its
expected surprisal is the conditional entropy:
`E[−log₂ p(X | m)] = E[∑ₐ −P(X = a | m) log₂ P(X = a | m)] = H(X | m)`
(`integral_neg_logb_condProbObs`). With `X = X₀` and `m` the σ-algebra of the infinite past, the
left side is Cover and Thomas's definition of `H∞`, (16.178), p. 645, and the right side is the
form (16.195), p. 647, in which the no-gap lemma
(`Cslib.Probability.antitone_tendsto_condEntropy_past`) states `H∞`; the book passes from one to
the other in (16.196) without comment [CoverThomas2006].

The same theorem identifies the two forms of `Hₖ` used in (16.194), with `m` the σ-algebra of
`X₋₁, …, X₋ₖ`. Neither specialization is stated separately here.

The proof uses a general fact about conditional expectations,
`setLIntegral_eq_lintegral_condExp_mul`: a nonnegative `m`-measurable function integrates over a
set `A` as against the conditional probability of `A` given `m`.

## Main definitions

* `Cslib.Probability.condProbObs`: `p(X | m)`, the conditional probability of the observed value.

## Main results

* `Cslib.Probability.integral_neg_logb_condProbObs`: `E[−log₂ p(X | m)] = H(X | m)`.
* `Cslib.Probability.integrable_neg_logb_condProbObs`: `−log₂ p(X | m)` is integrable.
* `Cslib.Probability.setLIntegral_eq_lintegral_condExp_mul`: `∫⁻_A h = ∫⁻ P(A | m) · h` for a
  nonnegative `m`-measurable `h`.

## References

* [T. M. Cover, J. A. Thomas, *Elements of Information Theory*][CoverThomas2006], 2nd ed.,
  §16.8, pp. 645–647.
-/

public section

open MeasureTheory Filter

namespace Cslib.Probability

section CondExp

variable {Ω : Type*} {m : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
  [IsFiniteMeasure μ]

/-- A nonnegative `m`-measurable function integrates over a measurable set `A` as against the
conditional probability `P(A | m)`. -/
theorem setLIntegral_eq_lintegral_condExp_mul (hm : m ≤ mΩ) {A : Set Ω} (hA : MeasurableSet A)
    {h : Ω → ENNReal} (hh : Measurable[m] h) :
    ∫⁻ x in A, h x ∂μ =
      ∫⁻ x, ENNReal.ofReal (μ[A.indicator fun _ => (1 : ℝ) | m] x) * h x ∂μ := by
  set q := μ[A.indicator fun _ => (1 : ℝ) | m]
  have hint : Integrable (A.indicator fun _ => (1 : ℝ)) μ :=
    (integrable_const 1).indicator hA
  have hq : Measurable[m] fun x => ENNReal.ofReal (q x) :=
    stronglyMeasurable_condExp.measurable.ennreal_ofReal
  have hq0 : 0 ≤ᵐ[μ] q := condExp_nonneg (Eventually.of_forall fun x =>
    Set.indicator_nonneg (fun _ _ => zero_le_one) x)
  have key : (μ.restrict A).trim hm = (μ.trim hm).withDensity fun x => ENNReal.ofReal (q x) := by
    refine @Measure.ext _ m _ _ fun B hB => ?_
    have e1 : (A.indicator fun _ => (1 : ℝ)) = A.indicator 1 := rfl
    rw [trim_measurableSet_eq hm hB, withDensity_apply _ hB, restrict_trim hm _ hB,
      lintegral_trim hm hq, Measure.restrict_apply (hm B hB),
      ← ofReal_integral_eq_lintegral_ofReal integrable_condExp.integrableOn
        (ae_restrict_of_ae hq0), setIntegral_condExp hm hint hB, e1,
      integral_indicator_one hA, measureReal_restrict_apply hA, measureReal_def, Set.inter_comm,
      ENNReal.ofReal_toReal (measure_ne_top _ _)]
  rw [← lintegral_trim hm hh, key, lintegral_withDensity_eq_lintegral_mul _ hq hh,
    lintegral_trim hm (hq.mul hh)]
  rfl

end CondExp

section Surprisal

variable {Ω α : Type*}

/-- The conditional probability `p(X | m)` of the observed value of `X` given the
sub-σ-algebra `m`: at `ω`, the conditional expectation `μ[{X = a}.indicator 1 | m]` evaluated
at `a = X ω`. It is determined up to a null set; this is the version mathlib's `condExp` picks. -/
noncomputable def condProbObs (m : MeasurableSpace Ω) [MeasurableSpace Ω] (μ : Measure Ω)
    (X : Ω → α) (ω : Ω) : ℝ :=
  μ[(X ⁻¹' {X ω}).indicator fun _ => (1 : ℝ) | m] ω

/-- `p(X | m)` at `ω` is the conditional probability of `{X = X ω}` given `m`, at `ω`. -/
theorem condProbObs_eq (m : MeasurableSpace Ω) [MeasurableSpace Ω] (μ : Measure Ω) (X : Ω → α)
    (ω : Ω) : condProbObs m μ X ω = μ[(X ⁻¹' {X ω}).indicator fun _ => (1 : ℝ) | m] ω := by
  rw [condProbObs]

variable [Fintype α]

/-- A sum over the letters of indicators of the events `{X = a}` picks out the observed letter. -/
private lemma sum_indicator_preimage_singleton (X : Ω → α) (g : α → Ω → ℝ) (ω : Ω) :
    ∑ a, (X ⁻¹' {a}).indicator (g a) ω = g (X ω) ω :=
  (Fintype.sum_eq_single (X ω) fun _ hb => Set.indicator_of_notMem (Ne.symm hb) _).trans
    (Set.indicator_of_mem rfl _)

variable {m : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
  [MeasurableSpace α] [MeasurableSingletonClass α] {X : Ω → α}

omit [MeasurableSpace α] [MeasurableSingletonClass α] [IsFiniteMeasure μ] in
private lemma neg_logb_condProbObs (ω : Ω) :
    -Real.logb 2 (condProbObs m μ X ω) = ∑ a, (X ⁻¹' {a}).indicator
      (fun ω => -Real.logb 2 (μ[(X ⁻¹' {a}).indicator fun _ => (1 : ℝ) | m] ω)) ω := by
  rw [sum_indicator_preimage_singleton X
    (fun a ω => -Real.logb 2 (μ[(X ⁻¹' {a}).indicator fun _ => (1 : ℝ) | m] ω)) ω,
    condProbObs_eq]

omit [IsFiniteMeasure μ] [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α] in
private lemma measurable_neg_logb_condExp (X : Ω → α) (a : α) :
    Measurable[m] fun ω => -Real.logb 2 (μ[(X ⁻¹' {a}).indicator fun _ => (1 : ℝ) | m] ω) :=
  ((Real.measurable_log.comp stronglyMeasurable_condExp.measurable).div_const _).neg

omit [Fintype α] in
/-- On `{X = a}`, the surprisal `−log₂ P(X = a | m)` integrates to
`E[−P(X = a | m) log₂ P(X = a | m)]`, as a lower integral. -/
private lemma setLIntegral_neg_logb_condExp (hm : m ≤ mΩ) (hX : Measurable X) (a : α) :
    ∫⁻ ω in X ⁻¹' {a},
        ENNReal.ofReal (-Real.logb 2 (μ[(X ⁻¹' {a}).indicator fun _ => (1 : ℝ) | m] ω)) ∂μ =
      ∫⁻ ω, ENNReal.ofReal (Real.negMulLog
        (μ[(X ⁻¹' {a}).indicator fun _ => (1 : ℝ) | m] ω) / Real.log 2) ∂μ := by
  have hh := measurable_neg_logb_condExp (μ := μ) (m := m) X a
  rw [setLIntegral_eq_lintegral_condExp_mul hm (hX (measurableSet_singleton a)) hh.ennreal_ofReal]
  refine lintegral_congr_ae ?_
  filter_upwards [condExp_indicator_mem_Icc (μ := μ) hm hX a] with ω hω
  rw [← ENNReal.ofReal_mul hω.1]
  congr 1
  simp only [Real.negMulLog, Real.logb]
  ring

omit [Fintype α] in
private lemma integrable_indicator_neg_logb_condExp (hm : m ≤ mΩ) (hX : Measurable X) (a : α) :
    Integrable ((X ⁻¹' {a}).indicator
      fun ω => -Real.logb 2 (μ[(X ⁻¹' {a}).indicator fun _ => (1 : ℝ) | m] ω)) μ := by
  have hh := measurable_neg_logb_condExp (μ := μ) (m := m) X a
  have hI := condExp_indicator_mem_Icc (μ := μ) hm hX a
  refine (integrable_indicator_iff (hX (measurableSet_singleton a))).2
    ⟨(hh.mono hm le_rfl).aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral, lintegral_congr_ae (ae_restrict_of_ae (hI.mono fun ω hω =>
      Real.eNorm_eq_ofReal (neg_nonneg.2 (Real.logb_nonpos one_lt_two hω.1 hω.2)))),
    setLIntegral_neg_logb_condExp hm hX a]
  exact lt_of_le_of_lt (lintegral_mono fun ω => Real.ofReal_le_eNorm _)
    ((integrable_negMulLog_condExp hm hX a).div_const (Real.log 2)).hasFiniteIntegral

omit [Fintype α] in
/-- The surprisal `−log₂ p(X | m)` of the observed value is integrable. -/
theorem integrable_neg_logb_condProbObs [Finite α] (hm : m ≤ mΩ) (hX : Measurable X) :
    Integrable (fun ω => -Real.logb 2 (condProbObs m μ X ω)) μ := by
  have := Fintype.ofFinite α
  simp_rw [neg_logb_condProbObs]
  exact integrable_finsetSum _ fun a _ => integrable_indicator_neg_logb_condExp hm hX a

/-- **Conditional entropy as expected surprisal**: `E[−log₂ p(X | m)] = H(X | m)`, where
`p(X | m)` is the conditional probability of the observed value (`condProbObs`) and `H(X | m)` is
`condEntropy`, `E[∑ₐ −P(X = a | m) log₂ P(X = a | m)]`. With `X = X₀` and `m` the σ-algebra of
the infinite past, this identifies Cover and Thomas's `H∞` (16.178) with the form (16.195) of
the no-gap lemma, the step (16.196). -/
theorem integral_neg_logb_condProbObs (hm : m ≤ mΩ) (hX : Measurable X) :
    ∫ ω, -Real.logb 2 (condProbObs m μ X ω) ∂μ = condEntropy μ X m := by
  simp_rw [neg_logb_condProbObs]
  rw [integral_finsetSum _ fun a _ => integrable_indicator_neg_logb_condExp hm hX a,
    condEntropy_eq_sum hm hX, Finset.sum_div]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hI := condExp_indicator_mem_Icc (μ := μ) hm hX a
  have hqm : Measurable[m] (μ[(X ⁻¹' {a}).indicator fun _ => (1 : ℝ) | m]) :=
    stronglyMeasurable_condExp.measurable
  rw [integral_indicator (hX (measurableSet_singleton a)), ← integral_div,
    integral_eq_lintegral_of_nonneg_ae (ae_restrict_of_ae (hI.mono fun ω hω =>
      neg_nonneg.2 (Real.logb_nonpos one_lt_two hω.1 hω.2)))
      ((measurable_neg_logb_condExp (μ := μ) X a).mono hm le_rfl).aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae (hI.mono fun ω hω =>
      div_nonneg (Real.negMulLog_nonneg hω.1 hω.2) (Real.log_pos one_lt_two).le)
      ((Real.continuous_negMulLog.measurable.comp (hqm.mono hm le_rfl)).div_const
        _).aestronglyMeasurable,
    setLIntegral_neg_logb_condExp hm hX a]

end Surprisal

end Cslib.Probability
