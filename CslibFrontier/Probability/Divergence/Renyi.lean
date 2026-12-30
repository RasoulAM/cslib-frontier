/-
Copyright (c) 2026 Pierre Tholoniat. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Tholoniat
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Probability.Renyi
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import Mathlib.Probability.Kernel.Composition.MeasureComp
import CslibFrontier.Foundations.MeasureTheory.Constructions.PiWithDensity
import CslibFrontier.Foundations.MeasureTheory.Integral.Pi
import CslibFrontier.Probability.Divergence
import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import Mathlib.Probability.Kernel.Composition.RadonNikodym

/-!
# Measure-theoretic Rényi divergence

For two measures `μ, ν` on a measurable space `Ω` and a finite order `1 < α`, the measure-level
*Rényi moment* is `measureRenyiMoment α μ ν = ∫⁻ x, (μ.rnDeriv ν x) ^ α ∂ν` when `μ ≪ ν` and `⊤`
otherwise, and the *Rényi divergence* in natural logarithms is
`measureRenyiDiv α μ ν = ofReal (log (measureRenyiMoment α μ ν).toReal / (α - 1))` when the moment
is finite and `⊤` otherwise ([BunSteinke2016, Definition 2.1, p. 11; Mironov2017, Definition 3,
p. 3]). This module covers finite orders `1 < α`; the `α → 1` Kullback–Leibler limit is
Mathlib's `InformationTheory.klDiv` and the `α = ∞` max-divergence endpoint is not modelled here.

On countable discrete spaces, `measureRenyiMoment` and `measureRenyiDiv` agree with the `PMF`
notions `Cslib.Probability.renyiMoment` and `Cslib.Probability.PMF.renyiDiv`
(`measureRenyiMoment_toMeasure_eq`, `measureRenyiDiv_toMeasure_eq`). For probability measures,
`measureRenyiDiv` satisfies nonnegativity and definiteness (`one_le_measureRenyiMoment`,
`measureRenyiDiv_eq_zero_iff`, [BunSteinke2016, Lemma 2.2]), order monotonicity
(`measureRenyiDiv_mono`, [Mironov2017, Proposition 9; BunSteinke2016, Lemma 2.2]), data processing
under measurable maps and Markov kernels (`measureRenyiDiv_map_le`,
`measureRenyiDiv_comp_right_le`, [Mironov2017, Section III; BunSteinke2016, Lemma 2.2]), adaptive
sequential composition along `Measure.compProd` (`measureRenyiDiv_compProd_le`,
[Mironov2017, Proposition 1; BunSteinke2016, Lemma 2.2]), exact tensorization across finite
products (`measureRenyiDiv_pi`, [BunSteinke2016, Lemma 2.2]), probability preservation
(`measure_le_rpow_of_measureRenyiDiv_le`, [Mironov2017, Proposition 10]), and both sharp and
Markov conversions to approximate `(ε', δ)` event bounds
(`measure_le_mul_add_of_measureRenyiDiv_le_sharp`,
`measure_le_mul_add_of_measureRenyiDiv_le_sharp_eps`,
`measure_le_mul_add_of_measureRenyiDiv_le`, [CanonneKamathSteinke2020, Proposition 12;
Mironov2017, Proposition 3]).

## Main definitions

* `Cslib.Probability.measureRenyiMoment`: order-`α` Rényi moment `∫⁻ x, (μ.rnDeriv ν x) ^ α ∂ν`
  (or `⊤` when `¬ μ ≪ ν`).
* `Cslib.Probability.measureRenyiDiv`: order-`α` extended `ℝ≥0∞`-valued Rényi divergence
  `D_α(μ ‖ ν)` in nats [BunSteinke2016, Definition 2.1; Mironov2017, Definition 3].

## Main results

* `Cslib.Probability.measureRenyiMoment_withDensity_left`: evaluation for `μ = ν.withDensity f`.
* `Cslib.Probability.measureRenyiMoment_toMeasure_eq`,
  `Cslib.Probability.measureRenyiDiv_toMeasure_eq`: agreement with `PMF` Rényi divergence on
  countable spaces.
* `Cslib.Probability.one_le_measureRenyiMoment`, `Cslib.Probability.measureRenyiDiv_self`,
  `Cslib.Probability.measureRenyiDiv_le_ofReal_iff`,
  `Cslib.Probability.measureRenyiDiv_eq_zero_iff`: nonnegativity, finite-bound characterization,
  and definiteness [BunSteinke2016, Lemma 2.2].
* `Cslib.Probability.measureRenyiDiv_mono`: order monotonicity for `1 < α ≤ β`
  [Mironov2017, Proposition 9; BunSteinke2016, Lemma 2.2].
* `Cslib.Probability.measureRenyiDiv_map_le`, `Cslib.Probability.measureRenyiDiv_compProd_left`,
  `Cslib.Probability.measureRenyiDiv_comp_right_le`: data processing under measurable maps and
  Markov kernels [Mironov2017, Section III; BunSteinke2016, Lemma 2.2].
* `Cslib.Probability.measureRenyiDiv_compProd_le`, `Cslib.Probability.measureRenyiDiv_pi`:
  adaptive composition and exact product tensorization
  [Mironov2017, Proposition 1; BunSteinke2016, Lemma 2.2].
* `Cslib.Probability.measure_le_rpow_of_measureRenyiDiv_le`: probability preservation
  [Mironov2017, Proposition 10].
* `Cslib.Probability.measure_le_mul_add_of_measureRenyiDiv_le_sharp`,
  `Cslib.Probability.measure_le_mul_add_of_measureRenyiDiv_le_sharp_eps`,
  `Cslib.Probability.measure_le_mul_add_of_measureRenyiDiv_le`: sharp and Markov event conversions
  [CanonneKamathSteinke2020, Proposition 12; Mironov2017, Proposition 3].

## References

* [M. Bun and T. Steinke, *Concentrated Differential Privacy: Simplifications, Extensions, and
  Lower Bounds*][BunSteinke2016]
* [C. L. Canonne, G. Kamath, and T. Steinke, *The Discrete Gaussian for Differential
  Privacy*][CanonneKamathSteinke2020]
* [I. Mironov, *Rényi differential privacy*][Mironov2017]
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

public section

namespace Cslib.Probability

section Defs

variable {Ω : Type*} [MeasurableSpace Ω]

open scoped Classical in
/-- The order-`α` measure-level Rényi moment `∫⁻ x, (μ.rnDeriv ν x) ^ α ∂ν` when `μ ≪ ν`, and `⊤`
otherwise. -/
noncomputable def measureRenyiMoment (α : ℝ) (μ ν : Measure Ω) : ℝ≥0∞ :=
  if μ ≪ ν then ∫⁻ x, (μ.rnDeriv ν x) ^ α ∂ν else ⊤

/-- The order-`α` Rényi divergence `D_α(μ ‖ ν) = log (∫⁻ (dμ/dν)^α dν) / (α - 1)` in nats for
finite orders `1 < α`, taking the value `⊤` when `¬ μ ≪ ν` or the Rényi moment is infinite
[BunSteinke2016, Definition 2.1; Mironov2017, Definition 3]. -/
noncomputable def measureRenyiDiv (α : ℝ) (μ ν : Measure Ω) : ℝ≥0∞ :=
  if measureRenyiMoment α μ ν = ⊤ then ⊤
  else ENNReal.ofReal (Real.log (measureRenyiMoment α μ ν).toReal / (α - 1))

theorem measureRenyiMoment_of_ac (α : ℝ) {μ ν : Measure Ω} (hμν : μ ≪ ν) :
    measureRenyiMoment α μ ν = ∫⁻ x, (μ.rnDeriv ν x) ^ α ∂ν :=
  ite_eq_left hμν

@[simp]
theorem measureRenyiMoment_of_not_ac (α : ℝ) {μ ν : Measure Ω} (hμν : ¬ μ ≪ ν) :
    measureRenyiMoment α μ ν = ⊤ :=
  ite_eq_right hμν

@[simp]
theorem measureRenyiDiv_of_not_ac (α : ℝ) {μ ν : Measure Ω} (hμν : ¬ μ ≪ ν) :
    measureRenyiDiv α μ ν = ⊤ := by
  simp [measureRenyiDiv, measureRenyiMoment_of_not_ac α hμν]

theorem measureRenyiDiv_of_renyiMoment_eq_top (α : ℝ) {μ ν : Measure Ω}
    (h : measureRenyiMoment α μ ν = ⊤) :
    measureRenyiDiv α μ ν = ⊤ :=
  ite_eq_left h

theorem measureRenyiDiv_of_ne_top (α : ℝ) {μ ν : Measure Ω}
    (h : measureRenyiMoment α μ ν ≠ ⊤) :
    measureRenyiDiv α μ ν =
      ENNReal.ofReal (Real.log (measureRenyiMoment α μ ν).toReal / (α - 1)) :=
  ite_eq_right h

theorem measureRenyiMoment_ne_top_iff_ac_and_lintegral (α : ℝ) (μ ν : Measure Ω) :
    measureRenyiMoment α μ ν ≠ ⊤ ↔ μ ≪ ν ∧ ∫⁻ x, (μ.rnDeriv ν x) ^ α ∂ν ≠ ⊤ := by
  by_cases h : μ ≪ ν <;> simp [measureRenyiMoment, h]

@[simp]
theorem measureRenyiDiv_eq_top_iff (α : ℝ) (μ ν : Measure Ω) :
    measureRenyiDiv α μ ν = ⊤ ↔ measureRenyiMoment α μ ν = ⊤ := by
  by_cases h : measureRenyiMoment α μ ν = ⊤
  · simp [measureRenyiDiv, h]
  · simp [measureRenyiDiv, h, ENNReal.ofReal_ne_top]

/-- Evaluating `measureRenyiMoment` when `μ` has a measurable density `f` with respect to a
`σ`-finite measure `ν`. -/
theorem measureRenyiMoment_withDensity_left (α : ℝ) (ν : Measure Ω) [SigmaFinite ν]
    {f : Ω → ℝ≥0∞} (hf : Measurable f) :
    measureRenyiMoment α (ν.withDensity f) ν = ∫⁻ x, (f x) ^ α ∂ν := by
  rw [measureRenyiMoment_of_ac α (withDensity_absolutelyContinuous ν f)]
  refine lintegral_congr_ae ?_
  filter_upwards [Measure.rnDeriv_withDensity ν hf] with x hx
  rw [hx]

@[simp]
theorem measureRenyiMoment_self (α : ℝ) (μ : Measure Ω) [IsProbabilityMeasure μ] :
    measureRenyiMoment α μ μ = 1 := by
  rw [measureRenyiMoment_of_ac α Measure.AbsolutelyContinuous.rfl]
  have h1 : (fun x => (μ.rnDeriv μ x) ^ α) =ᵐ[μ] fun _ => (1 : ℝ≥0∞) := by
    filter_upwards [μ.rnDeriv_self] with x hx
    simp [hx]
  rw [lintegral_congr_ae h1, lintegral_one, measure_univ]

@[simp]
theorem measureRenyiDiv_self (α : ℝ) (μ : Measure Ω) [IsProbabilityMeasure μ] :
    measureRenyiDiv α μ μ = 0 := by
  rw [measureRenyiDiv_of_ne_top α (by simp), measureRenyiMoment_self]
  simp

/-- For `1 < α` and `σ`-finite `μ ≪ ν`, `measureRenyiMoment α μ ν` equals the `μ`-expectation
`∫⁻ x, (μ.rnDeriv ν x) ^ (α - 1) ∂μ`. -/
theorem measureRenyiMoment_eq_lintegral_sub_one {α : ℝ} (hα : 1 < α) {μ ν : Measure Ω}
    [SigmaFinite μ] [SigmaFinite ν] (hμν : μ ≪ ν) :
    measureRenyiMoment α μ ν = ∫⁻ x, (μ.rnDeriv ν x) ^ (α - 1) ∂μ := by
  rw [measureRenyiMoment_of_ac α hμν]
  let f : Ω → ℝ≥0∞ := μ.rnDeriv ν
  change ∫⁻ x, f x ^ α ∂ν = ∫⁻ x, f x ^ (α - 1) ∂μ
  rw [← Measure.withDensity_rnDeriv_eq μ ν hμν,
    lintegral_withDensity_eq_lintegral_mul _ (Measure.measurable_rnDeriv μ ν)
      ((Measure.measurable_rnDeriv μ ν).pow_const (α - 1))]
  refine lintegral_congr fun x => ?_
  set r := μ.rnDeriv ν x
  have hα0 : 0 < α := zero_lt_one.trans hα
  have hα1 : 0 < α - 1 := sub_pos.mpr hα
  rcases eq_or_ne r 0 with hr | hr
  · simp [f, r, hr, ENNReal.zero_rpow_of_pos hα0, ENNReal.zero_rpow_of_pos hα1]
  rcases eq_or_ne r ⊤ with hr_top | hr_top
  · simp [f, r, hr_top, hα0, hα1, ENNReal.top_rpow_of_pos]
  · change r ^ α = r * r ^ (α - 1)
    calc r ^ α = r ^ (1 + (α - 1)) := by ring_nf
      _ = r ^ (1 : ℝ) * r ^ (α - 1) := ENNReal.rpow_add 1 (α - 1) hr hr_top
      _ = r * r ^ (α - 1) := by rw [ENNReal.rpow_one]

end Defs

section Basic

variable {Ω : Type*} [MeasurableSpace Ω]

/-- For `1 < α` and probability measures `μ, ν`, `1 ≤ measureRenyiMoment α μ ν`
(nonnegativity of `measureRenyiDiv`, [Mironov2017, Proposition 8; BunSteinke2016, Lemma 2.2]). -/
theorem one_le_measureRenyiMoment {α : ℝ} (hα : 1 < α) (μ ν : Measure Ω)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    1 ≤ measureRenyiMoment α μ ν := by
  by_cases hμν : μ ≪ ν
  swap; · simp [hμν]
  rw [measureRenyiMoment_of_ac α hμν]
  have hconj : Real.HolderConjugate α (α / (α - 1)) := Real.HolderConjugate.conjExponent hα
  have hα0 : 0 < α := zero_lt_one.trans hα
  have hhold := ENNReal.lintegral_mul_le_Lp_mul_Lq ν hconj
    (Measure.measurable_rnDeriv μ ν).aemeasurable aemeasurable_const (g := fun _ => (1 : ℝ≥0∞))
  simp only [Pi.mul_apply, mul_one, ENNReal.one_rpow, lintegral_const, measure_univ] at hhold
  have h1 : (1 : ℝ≥0∞) ≤ (∫⁻ x, (μ.rnDeriv ν x) ^ α ∂ν) ^ (1 / α) := by
    rwa [Measure.lintegral_rnDeriv hμν, measure_univ] at hhold
  have hrpow := ENNReal.rpow_le_rpow h1 hα0.le
  rw [ENNReal.one_rpow, ← ENNReal.rpow_mul, one_div_mul_cancel hα0.ne', ENNReal.rpow_one] at hrpow
  exact hrpow

/-- Finite-bound characterization: for `1 < α`, `0 ≤ c`, and probability measures `μ, ν`,
`measureRenyiDiv α μ ν ≤ ofReal c ↔ measureRenyiMoment α μ ν ≤ ofReal (exp ((α - 1) * c))`. -/
theorem measureRenyiDiv_le_ofReal_iff {α : ℝ} (hα : 1 < α) (μ ν : Measure Ω)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {c : ℝ} (hc : 0 ≤ c) :
    measureRenyiDiv α μ ν ≤ ENNReal.ofReal c ↔
      measureRenyiMoment α μ ν ≤ ENNReal.ofReal (Real.exp ((α - 1) * c)) := by
  have ht : 0 < α - 1 := sub_pos.mpr hα
  by_cases htop : measureRenyiMoment α μ ν = ⊤
  · simp [measureRenyiDiv_of_renyiMoment_eq_top α htop, htop, ENNReal.ofReal_ne_top]
  · rw [measureRenyiDiv_of_ne_top α htop]
    have hM1 : (1 : ℝ≥0∞) ≤ measureRenyiMoment α μ ν := one_le_measureRenyiMoment hα μ ν
    have hM1_real : 1 ≤ (measureRenyiMoment α μ ν).toReal := by
      simpa using ENNReal.toReal_mono htop hM1
    have hMpos : 0 < (measureRenyiMoment α μ ν).toReal := zero_lt_one.trans_le hM1_real
    rw [ENNReal.ofReal_le_ofReal_iff hc, div_le_iff₀ ht, mul_comm c (α - 1),
      Real.log_le_iff_le_exp hMpos]
    constructor
    · intro h
      rw [← ENNReal.ofReal_toReal htop]
      exact ENNReal.ofReal_le_ofReal h
    · intro h
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h).trans_eq
        (ENNReal.toReal_ofReal (Real.exp_pos _).le)

private theorem eq_one_of_rpow_eq_linear {α t : ℝ} (hα : 1 < α) (ht : 0 ≤ t)
    (heq : 1 / α * t ^ α + (1 - 1 / α) = t) : t = 1 := by
  have hα0 : 0 < α := zero_lt_one.trans hα
  have h1α : 0 < 1 / α := one_div_pos.mpr hα0
  have h1sub : 0 < 1 - 1 / α := sub_pos.mpr ((div_lt_one hα0).mpr hα)
  have hprod : (t ^ α) ^ (1 / α) * (1 : ℝ) ^ (1 - 1 / α) = 1 / α * t ^ α + (1 - 1 / α) * 1 := by
    rw [← Real.rpow_mul ht, mul_one_div_cancel hα0.ne', Real.rpow_one, Real.one_rpow, mul_one,
      mul_one]
    exact heq.symm
  have htα : t ^ α = 1 :=
    (Real.geom_mean_eq_arith_mean2_weighted_iff_of_pos h1α h1sub (Real.rpow_nonneg ht α)
      zero_le_one (by ring)).mp hprod
  have h := congrArg (fun x : ℝ => x ^ (1 / α)) htα
  rwa [← Real.rpow_mul ht, mul_one_div_cancel hα0.ne', Real.rpow_one, Real.one_rpow] at h

private theorem rnDeriv_rpow_ae_ofReal_and_integrable {α : ℝ} (hα0 : 0 < α)
    (μ ν : Measure Ω) [SigmaFinite μ]
    (hfin : ∫⁻ x, (μ.rnDeriv ν x) ^ α ∂ν ≠ ⊤) :
    ((fun x => (μ.rnDeriv ν x) ^ α) =ᵐ[ν]
      fun x => ENNReal.ofReal ((μ.rnDeriv ν x).toReal ^ α)) ∧
      Integrable (fun x => (μ.rnDeriv ν x).toReal ^ α) ν := by
  have h_rpow_eq : (fun x => (μ.rnDeriv ν x) ^ α) =ᵐ[ν]
      fun x => ENNReal.ofReal ((μ.rnDeriv ν x).toReal ^ α) := by
    filter_upwards [Measure.rnDeriv_lt_top μ ν] with x hx
    rw [← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hα0.le,
      ENNReal.ofReal_toReal hx.ne]
  refine ⟨h_rpow_eq, (lintegral_ofReal_ne_top_iff_integrable
    ((Measure.measurable_rnDeriv μ ν).ennreal_toReal.pow_const α).aestronglyMeasurable
    (ae_of_all _ fun _ => Real.rpow_nonneg ENNReal.toReal_nonneg α)).mp ?_⟩
  rwa [← lintegral_congr_ae h_rpow_eq]

/-- **Definiteness of measure-level Rényi divergence** [BunSteinke2016, Lemma 2.2]: for `1 < α`
and probability measures `μ, ν`, `measureRenyiDiv α μ ν = 0 ↔ μ = ν`. -/
theorem measureRenyiDiv_eq_zero_iff {α : ℝ} (hα : 1 < α) (μ ν : Measure Ω)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    measureRenyiDiv α μ ν = 0 ↔ μ = ν := by
  refine ⟨fun h => ?_, fun h => by rw [h, measureRenyiDiv_self]⟩
  have hle : measureRenyiMoment α μ ν ≤ 1 := by
    have h' := (measureRenyiDiv_le_ofReal_iff hα μ ν le_rfl).mp (by simp [h])
    simpa using h'
  have hmom : measureRenyiMoment α μ ν = 1 :=
    le_antisymm hle (one_le_measureRenyiMoment hα μ ν)
  have hμν : μ ≪ ν := by
    by_contra hnot
    rw [measureRenyiMoment_of_not_ac α hnot] at hmom
    exact ENNReal.top_ne_one hmom
  have hα0 : 0 < α := zero_lt_one.trans hα
  have h1α : 0 < 1 / α := one_div_pos.mpr hα0
  have h1sub : 0 < 1 - 1 / α := sub_pos.mpr ((div_lt_one hα0).mpr hα)
  have hw : 1 / α + (1 - 1 / α) = 1 := by ring
  have hfin : ∫⁻ x, (μ.rnDeriv ν x) ^ α ∂ν = 1 := by
    rwa [measureRenyiMoment_of_ac α hμν] at hmom
  have h_ae_lt : ∀ᵐ x ∂ν, μ.rnDeriv ν x < ⊤ := Measure.rnDeriv_lt_top μ ν
  obtain ⟨h_rpow_eq, h_int_rpow⟩ :=
    rnDeriv_rpow_ae_ofReal_and_integrable hα0 μ ν (hfin ▸ ENNReal.one_ne_top)
  have h_eq_rpow : ∫ x, (μ.rnDeriv ν x).toReal ^ α ∂ν = 1 := by
    have hof := ofReal_integral_eq_lintegral_ofReal h_int_rpow
      (ae_of_all _ fun _ => Real.rpow_nonneg ENNReal.toReal_nonneg α)
    rw [← lintegral_congr_ae h_rpow_eq, hfin, ← ENNReal.ofReal_one] at hof
    exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun _ =>
      Real.rpow_nonneg ENNReal.toReal_nonneg α) zero_le_one).mp hof
  have h_eq_id : ∫ x, (μ.rnDeriv ν x).toReal ∂ν = 1 := by
    rw [integral_toReal (Measure.measurable_rnDeriv μ ν).aemeasurable h_ae_lt,
      Measure.lintegral_rnDeriv hμν, measure_univ, ENNReal.toReal_one]
  set g : Ω → ℝ := fun x =>
    1 / α * (μ.rnDeriv ν x).toReal ^ α + (1 - 1 / α) - (μ.rnDeriv ν x).toReal
  have hg_nonneg : ∀ x, 0 ≤ g x := fun x => by
    have ham := Real.geom_mean_le_arith_mean2_weighted h1α.le h1sub.le
      (Real.rpow_nonneg (x := (μ.rnDeriv ν x).toReal) ENNReal.toReal_nonneg α) zero_le_one hw
    rw [← Real.rpow_mul ENNReal.toReal_nonneg, mul_one_div_cancel hα0.ne', Real.rpow_one,
      Real.one_rpow, mul_one, mul_one] at ham
    exact sub_nonneg.mpr ham
  have h_int_mul : Integrable (fun x => 1 / α * (μ.rnDeriv ν x).toReal ^ α) ν :=
    h_int_rpow.const_mul (1 / α)
  have h_int_add : Integrable (fun x => 1 / α * (μ.rnDeriv ν x).toReal ^ α + (1 - 1 / α)) ν :=
    h_int_mul.add (integrable_const (1 - 1 / α))
  have hg_zero : ∫ x, g x ∂ν = 0 := by
    change ∫ x, (1 / α * (μ.rnDeriv ν x).toReal ^ α + (1 - 1 / α)) - (μ.rnDeriv ν x).toReal ∂ν = 0
    rw [integral_sub h_int_add Measure.integrable_toReal_rnDeriv,
      integral_add h_int_mul (integrable_const (1 - 1 / α)),
      integral_const_mul, h_eq_rpow, h_eq_id, integral_const, probReal_univ, smul_eq_mul, mul_one]
    ring
  have h_ae_zero : g =ᵐ[ν] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ hg_nonneg)
      (h_int_add.sub Measure.integrable_toReal_rnDeriv)).mp hg_zero
  have h_rn_one : μ.rnDeriv ν =ᵐ[ν] 1 := by
    filter_upwards [h_ae_lt, h_ae_zero] with x hx hgx
    have hr1 : (μ.rnDeriv ν x).toReal = 1 :=
      eq_one_of_rpow_eq_linear hα ENNReal.toReal_nonneg (sub_eq_zero.mp hgx)
    rw [← ENNReal.ofReal_toReal hx.ne, hr1, ENNReal.ofReal_one]
    rfl
  rw [← Measure.withDensity_rnDeriv_eq μ ν hμν, withDensity_congr_ae h_rn_one, withDensity_one]

/-- **Order monotonicity of measure-level Rényi divergence** [Mironov2017, Proposition 9;
BunSteinke2016, Lemma 2.2]: for `1 < α ≤ β` and probability measures `μ, ν`,
`measureRenyiDiv α μ ν ≤ measureRenyiDiv β μ ν`. -/
theorem measureRenyiDiv_mono {α β : ℝ} (hα : 1 < α) (hαβ : α ≤ β) (μ ν : Measure Ω)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    measureRenyiDiv α μ ν ≤ measureRenyiDiv β μ ν := by
  rcases hαβ.eq_or_lt with rfl | hlt
  · exact le_rfl
  by_cases htop : measureRenyiMoment β μ ν = ⊤
  · rw [measureRenyiDiv_of_renyiMoment_eq_top β htop]
    exact le_top
  have hμν : μ ≪ ν := ((measureRenyiMoment_ne_top_iff_ac_and_lintegral β μ ν).mp htop).1
  have hβ : 1 < β := hα.trans hlt
  set p := (β - 1) / (α - 1)
  have hp : 1 < p := (one_lt_div (sub_pos.mpr hα)).mpr (by linarith)
  have hconj := Real.HolderConjugate.conjExponent hp
  have hα1 : 0 < α - 1 := sub_pos.mpr hα
  have hβ1 : 0 < β - 1 := sub_pos.mpr hβ
  have hhold := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hconj
    ((Measure.measurable_rnDeriv μ ν).pow_const (α - 1)).aemeasurable aemeasurable_const
    (g := fun _ => (1 : ℝ≥0∞))
  simp only [Pi.mul_apply, mul_one, ENNReal.one_rpow, lintegral_const, measure_univ] at hhold
  have hpow : ∀ x, ((μ.rnDeriv ν x) ^ (α - 1)) ^ p = (μ.rnDeriv ν x) ^ (β - 1) := fun x => by
    rw [← ENNReal.rpow_mul, show (α - 1) * p = β - 1 by dsimp [p]; field_simp [hα1.ne']]
  simp_rw [hpow] at hhold
  rw [← measureRenyiMoment_eq_lintegral_sub_one hα hμν,
    ← measureRenyiMoment_eq_lintegral_sub_one hβ hμν] at hhold
  have htop_α : measureRenyiMoment α μ ν ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.rpow_ne_top_of_nonneg (by positivity) htop) hhold
  rw [measureRenyiDiv_of_ne_top α htop_α, measureRenyiDiv_of_ne_top β htop]
  refine ENNReal.ofReal_le_ofReal ?_
  have hMα_pos : 0 < (measureRenyiMoment α μ ν).toReal :=
    zero_lt_one.trans_le
      (by simpa using ENNReal.toReal_mono htop_α (one_le_measureRenyiMoment hα μ ν))
  have hMβ_pos : 0 < (measureRenyiMoment β μ ν).toReal :=
    zero_lt_one.trans_le
      (by simpa using ENNReal.toReal_mono htop (one_le_measureRenyiMoment hβ μ ν))
  have hreal : (measureRenyiMoment α μ ν).toReal ≤
      (measureRenyiMoment β μ ν).toReal ^ (1 / p) := by
    have := ENNReal.toReal_mono (ENNReal.rpow_ne_top_of_nonneg (by positivity) htop) hhold
    rwa [← ENNReal.toReal_rpow] at this
  have hlog : Real.log (measureRenyiMoment α μ ν).toReal ≤
      (1 / p) * Real.log (measureRenyiMoment β μ ν).toReal := by
    calc Real.log (measureRenyiMoment α μ ν).toReal
        ≤ Real.log ((measureRenyiMoment β μ ν).toReal ^ (1 / p)) :=
          Real.log_le_log hMα_pos hreal
      _ = (1 / p) * Real.log (measureRenyiMoment β μ ν).toReal := Real.log_rpow hMβ_pos _
  rw [div_le_div_iff₀ hα1 hβ1]
  have hp_eq : 1 / p = (α - 1) / (β - 1) := by dsimp [p]; rw [one_div_div]
  rw [hp_eq] at hlog
  have := mul_le_mul_of_nonneg_right hlog hβ1.le
  rw [mul_right_comm, div_mul_cancel₀ _ hβ1.ne'] at this
  linarith

end Basic

section PMFBridge

variable {X : Type*} [Countable X] [MeasurableSpace X] [MeasurableSingletonClass X]

/-- On a countable measurable space with measurable singletons, `measureRenyiMoment` on `PMF`
measures equals the discrete `renyiMoment` for `1 < α`. -/
theorem measureRenyiMoment_toMeasure_eq {α : ℝ} (hα : 1 < α) (p q : PMF X) :
    measureRenyiMoment α p.toMeasure q.toMeasure = renyiMoment α p q := by
  have hα0 : 0 < α := zero_lt_one.trans hα
  have hα1 : 0 < α - 1 := sub_pos.mpr hα
  by_cases hsupp : p.support ⊆ q.support
  · have hae : (fun a => (p.toMeasure.rnDeriv q.toMeasure a) ^ α) =ᵐ[q.toMeasure]
        fun a => (p a / q a) ^ α :=
      (PMF.rnDeriv_toMeasure_ae hsupp).mono fun a ha => congrArg (· ^ α) ha
    rw [measureRenyiMoment_of_ac α (PMF.toMeasure_absolutelyContinuous_iff.mpr hsupp),
      lintegral_congr_ae hae, lintegral_countable', renyiMoment]
    refine tsum_congr fun a => ?_
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton a)]
    by_cases hpa : p a = 0
    · simp [hpa, ENNReal.zero_rpow_of_pos hα0]
    · have hqa : q a ≠ 0 :=
        (PMF.mem_support_iff q a).mp (hsupp ((PMF.mem_support_iff p a).mpr hpa))
      have hr0 : p a / q a ≠ 0 := ENNReal.div_ne_zero.mpr ⟨hpa, q.apply_ne_top a⟩
      have hrtop : p a / q a ≠ ⊤ := ENNReal.div_ne_top (p.apply_ne_top a) hqa
      have hrpow : (p a / q a) ^ α = (p a / q a) * (p a / q a) ^ (α - 1) := by
        calc (p a / q a) ^ α = (p a / q a) ^ (1 + (α - 1)) := by ring_nf
          _ = (p a / q a) ^ (1 : ℝ) * (p a / q a) ^ (α - 1) := ENNReal.rpow_add 1 (α - 1) hr0 hrtop
          _ = (p a / q a) * (p a / q a) ^ (α - 1) := by rw [ENNReal.rpow_one]
      rw [hrpow, mul_comm _ (q a), ← mul_assoc, ENNReal.mul_div_cancel hqa (q.apply_ne_top a)]
  · have hnac : ¬ p.toMeasure ≪ q.toMeasure := PMF.toMeasure_absolutelyContinuous_iff.not.mpr hsupp
    rw [measureRenyiMoment_of_not_ac α hnac]
    obtain ⟨a, hpa, hqa⟩ := Set.not_subset.mp hsupp
    rw [PMF.mem_support_iff] at hpa hqa
    push Not at hqa
    symm
    refine tsum_eq_top_of_eq_top ⟨a, ?_⟩
    simp [hqa, ENNReal.div_zero hpa, ENNReal.top_rpow_of_pos hα1, ENNReal.mul_top hpa]

/-- On a countable measurable space with measurable singletons, `measureRenyiDiv` on `PMF`
measures equals `PMF.renyiDiv` for `1 < α`. -/
theorem measureRenyiDiv_toMeasure_eq {α : ℝ} (hα : 1 < α) (p q : PMF X) :
    measureRenyiDiv α p.toMeasure q.toMeasure = PMF.renyiDiv α p q := by
  by_cases htop : renyiMoment α p q = ⊤
  · have htop' : measureRenyiMoment α p.toMeasure q.toMeasure = ⊤ := by
      rwa [measureRenyiMoment_toMeasure_eq hα p q]
    rw [measureRenyiDiv_of_renyiMoment_eq_top α htop', (PMF.renyiDiv_eq_top_iff α p q).mpr htop]
  · have htop' : measureRenyiMoment α p.toMeasure q.toMeasure ≠ ⊤ := by
      rwa [measureRenyiMoment_toMeasure_eq hα p q]
    rw [measureRenyiDiv_of_ne_top α htop', PMF.renyiDiv_of_ne_top htop,
      measureRenyiMoment_toMeasure_eq hα p q]

end PMFBridge

section DataProcessingAndComposition

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']

/-- **Data processing for `measureRenyiMoment`** under a measurable map: for `1 < α` and
finite measures `μ, ν`,
`measureRenyiMoment α (μ.map g) (ν.map g) ≤ measureRenyiMoment α μ ν`. -/
theorem measureRenyiMoment_map_le {α : ℝ} (hα : 1 < α) (μ ν : Measure Ω)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] {g : Ω → Ω'} (hg : Measurable g) :
    measureRenyiMoment α (μ.map g) (ν.map g) ≤ measureRenyiMoment α μ ν := by
  by_cases htop : measureRenyiMoment α μ ν = ⊤
  · simp [htop]
  obtain ⟨hμν, hfin⟩ := (measureRenyiMoment_ne_top_iff_ac_and_lintegral α μ ν).mp htop
  have hα0 : 0 < α := zero_lt_one.trans hα
  have hf_cvx : ConvexOn ℝ (Ici 0) (fun t : ℝ => t ^ α) := convexOn_rpow hα.le
  have hf_sm : StronglyMeasurable (fun t : ℝ => t ^ α) :=
    (Real.continuous_rpow_const hα0.le).stronglyMeasurable
  have hf_cont : ContinuousWithinAt (fun t : ℝ => t ^ α) (Ici 0) 0 :=
    (Real.continuous_rpow_const hα0.le).continuousWithinAt
  obtain ⟨h_rpow_eq, h_int⟩ := rnDeriv_rpow_ae_ofReal_and_integrable hα0 μ ν hfin
  have h_int_map : Integrable (fun y => ((μ.map g).rnDeriv (ν.map g) y).toReal ^ α) (ν.map g) :=
    hf_cvx.integrable_comp_rnDeriv_map hμν hg hf_sm hf_cont h_int
  have h_rpow_map_eq : (fun y => ((μ.map g).rnDeriv (ν.map g) y) ^ α) =ᵐ[ν.map g]
      fun y => ENNReal.ofReal (((μ.map g).rnDeriv (ν.map g) y).toReal ^ α) := by
    filter_upwards [Measure.rnDeriv_lt_top (μ.map g) (ν.map g)] with y hy
    rw [← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hα0.le,
      ENNReal.ofReal_toReal hy.ne]
  rw [measureRenyiMoment_of_ac α (hμν.map hg), measureRenyiMoment_of_ac α hμν,
    lintegral_congr_ae h_rpow_map_eq, lintegral_congr_ae h_rpow_eq,
    ← ofReal_integral_eq_lintegral_ofReal h_int_map
      (ae_of_all _ fun _ => Real.rpow_nonneg ENNReal.toReal_nonneg α),
    ← ofReal_integral_eq_lintegral_ofReal h_int
      (ae_of_all _ fun _ => Real.rpow_nonneg ENNReal.toReal_nonneg α)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h_asm : AEStronglyMeasurable (fun y => ((μ.map g).rnDeriv (ν.map g) y).toReal ^ α)
      (ν.map g) :=
    ((Measure.measurable_rnDeriv (μ.map g) (ν.map g)).ennreal_toReal.pow_const α)
      |>.aestronglyMeasurable
  rw [integral_map hg.aemeasurable h_asm]
  calc ∫ x, ((μ.map g).rnDeriv (ν.map g) (g x)).toReal ^ α ∂ν
      ≤ ∫ x, (ν[fun y => (μ.rnDeriv ν y).toReal ^ α | ‹MeasurableSpace Ω'›.comap g]) x ∂ν := by
        refine integral_mono_ae ?_ integrable_condExp
          (hf_cvx.comp_rnDeriv_map_le hμν hg hf_sm hf_cont h_int)
        exact (integrable_map_measure h_asm hg.aemeasurable).mp h_int_map
    _ = ∫ x, (μ.rnDeriv ν x).toReal ^ α ∂ν := integral_condExp hg.comap_le

/-- **Data processing inequality** [Mironov2017, Section III; BunSteinke2016, Lemma 2.2]: applying
a measurable map `g` cannot increase `measureRenyiDiv` for `1 < α`. -/
theorem measureRenyiDiv_map_le {α : ℝ} (hα : 1 < α) (μ ν : Measure Ω)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {g : Ω → Ω'} (hg : Measurable g) :
    measureRenyiDiv α (μ.map g) (ν.map g) ≤ measureRenyiDiv α μ ν := by
  have : IsProbabilityMeasure (μ.map g) :=
    (Measure.isProbabilityMeasure_map_iff hg.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure (ν.map g) :=
    (Measure.isProbabilityMeasure_map_iff hg.aemeasurable).mpr inferInstance
  by_cases htop : measureRenyiMoment α μ ν = ⊤
  · rw [measureRenyiDiv_of_renyiMoment_eq_top α htop]; exact le_top
  have hle := measureRenyiMoment_map_le hα μ ν hg
  have htop₁ : measureRenyiMoment α (μ.map g) (ν.map g) ≠ ⊤ := ne_top_of_le_ne_top htop hle
  rw [measureRenyiDiv_of_ne_top α htop₁, measureRenyiDiv_of_ne_top α htop]
  have hpos₁ : 0 < (measureRenyiMoment α (μ.map g) (ν.map g)).toReal :=
    zero_lt_one.trans_le
      (by simpa using ENNReal.toReal_mono htop₁ (one_le_measureRenyiMoment hα (μ.map g) (ν.map g)))
  refine ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right ?_ (sub_pos.mpr hα).le)
  exact Real.log_le_log hpos₁ (ENNReal.toReal_mono htop hle)

/-- Appending the same Markov kernel `κ` to both measures preserves `measureRenyiMoment`. -/
theorem measureRenyiMoment_compProd_left (α : ℝ) (μ ν : Measure Ω)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (κ : Kernel Ω Ω') [IsMarkovKernel κ] :
    measureRenyiMoment α (μ ⊗ₘ κ) (ν ⊗ₘ κ) = measureRenyiMoment α μ ν := by
  by_cases hμν : μ ≪ ν
  · have hac : μ ⊗ₘ κ ≪ ν ⊗ₘ κ := hμν.compProd_left κ
    rw [measureRenyiMoment_of_ac α hac, measureRenyiMoment_of_ac α hμν]
    have hae : (fun p : Ω × Ω' => ((μ ⊗ₘ κ).rnDeriv (ν ⊗ₘ κ) p) ^ α) =ᵐ[ν ⊗ₘ κ]
        fun p => (μ.rnDeriv ν p.1) ^ α :=
      (rnDeriv_measure_compProd_left μ ν κ).mono fun p hp => by dsimp only; rw [hp]
    rw [lintegral_congr_ae hae, Measure.lintegral_compProd
      (f := fun p : Ω × Ω' => (μ.rnDeriv ν p.1) ^ α) (by fun_prop)]
    simp [measure_univ]
  · have hnac : ¬ μ ⊗ₘ κ ≪ ν ⊗ₘ κ :=
      (Measure.absolutelyContinuous_compProd_left_iff (μ := μ) (ν := ν) (κ := κ)).not.mpr hμν
    rw [measureRenyiMoment_of_not_ac α hnac, measureRenyiMoment_of_not_ac α hμν]

/-- Appending the same Markov kernel `κ` to both measures preserves `measureRenyiDiv`. -/
theorem measureRenyiDiv_compProd_left (α : ℝ) (μ ν : Measure Ω)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (κ : Kernel Ω Ω') [IsMarkovKernel κ] :
    measureRenyiDiv α (μ ⊗ₘ κ) (ν ⊗ₘ κ) = measureRenyiDiv α μ ν := by
  simp only [measureRenyiDiv, measureRenyiMoment_compProd_left]

/-- **Data processing inequality for Markov kernels** [Mironov2017, Section III;
BunSteinke2016, Lemma 2.2]: post-processing by a Markov kernel `κ` cannot increase
`measureRenyiDiv` for `1 < α`. -/
theorem measureRenyiDiv_comp_right_le {α : ℝ} (hα : 1 < α) (μ ν : Measure Ω)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (κ : Kernel Ω Ω') [IsMarkovKernel κ] :
    measureRenyiDiv α (κ ∘ₘ μ) (κ ∘ₘ ν) ≤ measureRenyiDiv α μ ν := by
  calc measureRenyiDiv α (κ ∘ₘ μ) (κ ∘ₘ ν)
      ≤ measureRenyiDiv α (μ ⊗ₘ κ) (ν ⊗ₘ κ) := by
        rw [← Measure.snd_compProd, ← Measure.snd_compProd]
        exact measureRenyiDiv_map_le hα (μ ⊗ₘ κ) (ν ⊗ₘ κ) measurable_snd
    _ = measureRenyiDiv α μ ν := measureRenyiDiv_compProd_left α μ ν κ

/-- **Adaptive sequential composition for measure-level Rényi divergence** [Mironov2017,
Proposition 1; BunSteinke2016, Lemma 2.2]: if `1 < α` and `D_α(κ x ‖ η x) ≤ B` for every `x`,
then `D_α(μ ⊗ₘ κ ‖ ν ⊗ₘ η) ≤ D_α(μ ‖ ν) + B`. -/
theorem measureRenyiDiv_compProd_le [MeasurableSpace.CountableOrCountablyGenerated Ω Ω']
    {α : ℝ} (hα : 1 < α) (μ ν : Measure Ω)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {κ η : Kernel Ω Ω'} [IsMarkovKernel κ] [IsMarkovKernel η] {B : ℝ≥0∞}
    (hκη : ∀ x, measureRenyiDiv α (κ x) (η x) ≤ B) :
    measureRenyiDiv α (μ ⊗ₘ κ) (ν ⊗ₘ η) ≤ measureRenyiDiv α μ ν + B := by
  by_cases hB : B = ⊤
  · simp [hB]
  by_cases htop : measureRenyiMoment α μ ν = ⊤
  · rw [measureRenyiDiv_of_renyiMoment_eq_top α htop]
    simp
  set ε₂ := B.toReal
  have hε₂ : 0 ≤ ε₂ := ENNReal.toReal_nonneg
  have hB_eq : B = ENNReal.ofReal ε₂ := (ENNReal.ofReal_toReal hB).symm
  rw [hB_eq] at hκη ⊢
  obtain ⟨hμν, _⟩ := (measureRenyiMoment_ne_top_iff_ac_and_lintegral α μ ν).mp htop
  have hα0 : 0 < α := zero_lt_one.trans hα
  have ht : 0 < α - 1 := sub_pos.mpr hα
  have hmom_ker : ∀ x, measureRenyiMoment α (κ x) (η x) ≤
      ENNReal.ofReal (Real.exp ((α - 1) * ε₂)) :=
    fun x => (measureRenyiDiv_le_ofReal_iff hα (κ x) (η x) hε₂).mp (hκη x)
  have hac_ker : ∀ x, κ x ≪ η x := fun x =>
    ((measureRenyiMoment_ne_top_iff_ac_and_lintegral α (κ x) (η x)).mp
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hmom_ker x))).1
  have hac_joint : μ ⊗ₘ κ ≪ ν ⊗ₘ η := hμν.compProd (ae_of_all _ hac_ker)
  have hae : (fun p : Ω × Ω' => ((μ ⊗ₘ κ).rnDeriv (ν ⊗ₘ η) p) ^ α) =ᵐ[ν ⊗ₘ η]
      fun p => (μ.rnDeriv ν p.1) ^ α * (κ.rnDeriv η p.1 p.2) ^ α :=
    (rnDeriv_measure_compProd μ ν κ η).mono fun p hp => by
      dsimp only
      rw [hp, ENNReal.mul_rpow_of_nonneg _ _ hα0.le]
  have hjoint_le : measureRenyiMoment α (μ ⊗ₘ κ) (ν ⊗ₘ η) ≤
      measureRenyiMoment α μ ν * ENNReal.ofReal (Real.exp ((α - 1) * ε₂)) := by
    rw [measureRenyiMoment_of_ac α hac_joint, measureRenyiMoment_of_ac α hμν,
      lintegral_congr_ae hae, Measure.lintegral_compProd
        (f := fun p : Ω × Ω' => (μ.rnDeriv ν p.1) ^ α * (κ.rnDeriv η p.1 p.2) ^ α)
        ((((Measure.measurable_rnDeriv μ ν).comp measurable_fst).pow_const α).mul
          ((Kernel.measurable_rnDeriv κ η).pow_const α))]
    calc ∫⁻ x, ∫⁻ y, (μ.rnDeriv ν x) ^ α * (κ.rnDeriv η x y) ^ α ∂(η x) ∂ν
        = ∫⁻ x, (μ.rnDeriv ν x) ^ α * ∫⁻ y, ((κ x).rnDeriv (η x) y) ^ α ∂(η x) ∂ν := by
          refine lintegral_congr fun x => ?_
          rw [lintegral_const_mul _ (f := fun y => κ.rnDeriv η x y ^ α)
            (((Kernel.measurable_rnDeriv κ η).comp measurable_prodMk_left).pow_const α)]
          congr 1
          refine lintegral_congr_ae ?_
          filter_upwards [Kernel.rnDeriv_eq_rnDeriv_measure (κ := κ) (η := η) (a := x)] with y hy
          rw [hy]
      _ ≤ ∫⁻ x, (μ.rnDeriv ν x) ^ α * ENNReal.ofReal (Real.exp ((α - 1) * ε₂)) ∂ν := by
          refine lintegral_mono fun x => mul_le_mul_right ?_ _
          simpa only [measureRenyiMoment_of_ac α (hac_ker x)] using hmom_ker x
      _ = (∫⁻ x, (μ.rnDeriv ν x) ^ α ∂ν) * ENNReal.ofReal (Real.exp ((α - 1) * ε₂)) := by
          rw [lintegral_mul_const _ ((Measure.measurable_rnDeriv μ ν).pow_const α)]
  have hM1 : (1 : ℝ≥0∞) ≤ measureRenyiMoment α μ ν := one_le_measureRenyiMoment hα μ ν
  have hM1_r : 1 ≤ (measureRenyiMoment α μ ν).toReal := by
    simpa using ENNReal.toReal_mono htop hM1
  have hD_nonneg : 0 ≤ Real.log (measureRenyiMoment α μ ν).toReal / (α - 1) :=
    div_nonneg (Real.log_nonneg hM1_r) ht.le
  rw [measureRenyiDiv_of_ne_top α htop, ← ENNReal.ofReal_add hD_nonneg hε₂,
    measureRenyiDiv_le_ofReal_iff hα (μ ⊗ₘ κ) (ν ⊗ₘ η) (add_nonneg hD_nonneg hε₂)]
  refine hjoint_le.trans_eq ?_
  have hexp : Real.exp ((α - 1) * (Real.log (measureRenyiMoment α μ ν).toReal / (α - 1) + ε₂)) =
      (measureRenyiMoment α μ ν).toReal * Real.exp ((α - 1) * ε₂) := by
    rw [mul_add, Real.exp_add, mul_div_cancel₀ _ ht.ne', Real.exp_log (zero_lt_one.trans_le hM1_r)]
  rw [hexp, ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal htop]

/-- **Exact product tensorization of `measureRenyiMoment`** over a finite index type:
`measureRenyiMoment α (Measure.pi μ) (Measure.pi ν) = ∏ i, measureRenyiMoment α (μ i) (ν i)`. -/
theorem measureRenyiMoment_pi {ι : Type*} [Fintype ι] {X : ι → Type*}
    [∀ i, MeasurableSpace (X i)] {α : ℝ} (hα : 1 < α)
    (μ ν : (i : ι) → Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)]
    [∀ i, IsProbabilityMeasure (ν i)] :
    measureRenyiMoment α (Measure.pi μ) (Measure.pi ν) =
      ∏ i, measureRenyiMoment α (μ i) (ν i) := by
  classical
  have hα0 : 0 < α := zero_lt_one.trans hα
  by_cases hac : ∀ i, μ i ≪ ν i
  · have hpi : Measure.pi μ =
        (Measure.pi ν).withDensity (fun x => ∏ i, (μ i).rnDeriv (ν i) (x i)) := by
      have : ∀ i, SigmaFinite ((ν i).withDensity ((μ i).rnDeriv (ν i))) :=
        fun i => (Measure.withDensity_rnDeriv_eq (μ i) (ν i) (hac i)).symm ▸ inferInstance
      rw [← Measure.pi_withDensity (fun i => Measure.measurable_rnDeriv (μ i) (ν i))]
      exact congrArg Measure.pi
        (funext fun i => (Measure.withDensity_rnDeriv_eq (μ i) (ν i) (hac i)).symm)
    have hprod_meas : Measurable (fun x : (i : ι) → X i => ∏ i, (μ i).rnDeriv (ν i) (x i)) :=
      Finset.measurable_prod Finset.univ fun i _ =>
        (Measure.measurable_rnDeriv (μ i) (ν i)).comp (measurable_pi_apply i)
    rw [hpi, measureRenyiMoment_withDensity_left α (Measure.pi ν) hprod_meas]
    have hrpow : (fun x : (i : ι) → X i => (∏ i, (μ i).rnDeriv (ν i) (x i)) ^ α) =
        fun x => ∏ i, ((μ i).rnDeriv (ν i) (x i)) ^ α :=
      funext fun x => (ENNReal.prod_rpow_of_nonneg hα0.le).symm
    rw [hrpow, lintegral_fintype_prod_eq_prod fun i =>
      (Measure.measurable_rnDeriv (μ i) (ν i)).pow_const α]
    exact Finset.prod_congr rfl fun i _ => (measureRenyiMoment_of_ac α (hac i)).symm
  · push Not at hac
    obtain ⟨i₀, hi₀⟩ := hac
    have hnac : ¬ Measure.pi μ ≪ Measure.pi ν := by
      intro hpi
      have heval := hpi.map (measurable_pi_apply i₀)
      rw [(measurePreserving_eval μ i₀).map_eq, (measurePreserving_eval ν i₀).map_eq] at heval
      exact hi₀ heval
    rw [measureRenyiMoment_of_not_ac α hnac]
    symm
    exact WithTop.prod_eq_top (Finset.mem_univ i₀) (measureRenyiMoment_of_not_ac α hi₀) fun i _ =>
      ((show (0 : ℝ≥0∞) < 1 from zero_lt_one).trans_le
        (one_le_measureRenyiMoment hα (μ i) (ν i))).ne'

/-- **Exact product tensorization of `measureRenyiDiv`** [BunSteinke2016, Lemma 2.2]: for `1 < α`
and finitely many probability measures, `D_α(∏ᵢ μᵢ ‖ ∏ᵢ νᵢ) = ∑ᵢ D_α(μᵢ ‖ νᵢ)`. -/
theorem measureRenyiDiv_pi {ι : Type*} [Fintype ι] {X : ι → Type*}
    [∀ i, MeasurableSpace (X i)] {α : ℝ} (hα : 1 < α)
    (μ ν : (i : ι) → Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)]
    [∀ i, IsProbabilityMeasure (ν i)] :
    measureRenyiDiv α (Measure.pi μ) (Measure.pi ν) =
      ∑ i, measureRenyiDiv α (μ i) (ν i) := by
  classical
  have ht : 0 < α - 1 := sub_pos.mpr hα
  by_cases htop : ∃ i, measureRenyiMoment α (μ i) (ν i) = ⊤
  · obtain ⟨i₀, hi₀⟩ := htop
    have hpi_top : measureRenyiMoment α (Measure.pi μ) (Measure.pi ν) = ⊤ := by
      rw [measureRenyiMoment_pi hα μ ν]
      exact WithTop.prod_eq_top (Finset.mem_univ i₀) hi₀ fun i _ =>
        ((show (0 : ℝ≥0∞) < 1 from zero_lt_one).trans_le
          (one_le_measureRenyiMoment hα (μ i) (ν i))).ne'
    rw [measureRenyiDiv_of_renyiMoment_eq_top α hpi_top]
    symm
    exact ENNReal.sum_eq_top.mpr ⟨i₀, Finset.mem_univ i₀,
      measureRenyiDiv_of_renyiMoment_eq_top α hi₀⟩
  · push Not at htop
    have hpi_ne : measureRenyiMoment α (Measure.pi μ) (Measure.pi ν) ≠ ⊤ := by
      rw [measureRenyiMoment_pi hα μ ν]
      exact ENNReal.prod_ne_top fun i _ => htop i
    have hM1 (i : ι) : 1 ≤ (measureRenyiMoment α (μ i) (ν i)).toReal := by
      simpa using ENNReal.toReal_mono (htop i) (one_le_measureRenyiMoment hα (μ i) (ν i))
    have hMpos (i : ι) : 0 < (measureRenyiMoment α (μ i) (ν i)).toReal :=
      zero_lt_one.trans_le (hM1 i)
    rw [measureRenyiDiv_of_ne_top α hpi_ne, measureRenyiMoment_pi hα μ ν, ENNReal.toReal_prod,
      Real.log_prod fun i _ => (hMpos i).ne', Finset.sum_div,
      ENNReal.ofReal_sum_of_nonneg fun i _ => div_nonneg (Real.log_nonneg (hM1 i)) ht.le]
    exact Finset.sum_congr rfl fun i _ => (measureRenyiDiv_of_ne_top α (htop i)).symm

end DataProcessingAndComposition

section EventBounds

variable {Ω : Type*} [MeasurableSpace Ω]

/-- **Probability preservation** [Mironov2017, Proposition 10]: for `1 < α`, `0 ≤ ε`, and
probability measures `μ, ν` with `measureRenyiDiv α μ ν ≤ ofReal ε`, every set `A` satisfies
`μ A ≤ (exp ε · ν A) ^ ((α - 1) / α)`. -/
theorem measure_le_rpow_of_measureRenyiDiv_le {α ε : ℝ} (hα : 1 < α) (hε : 0 ≤ ε)
    {μ ν : Measure Ω} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : measureRenyiDiv α μ ν ≤ ENNReal.ofReal ε) (A : Set Ω) :
    μ A ≤ (ENNReal.ofReal (Real.exp ε) * ν A) ^ ((α - 1) / α) := by
  have hmom : measureRenyiMoment α μ ν ≤ ENNReal.ofReal (Real.exp ((α - 1) * ε)) :=
    (measureRenyiDiv_le_ofReal_iff hα μ ν hε).mp h
  have hμν : μ ≪ ν :=
    ((measureRenyiMoment_ne_top_iff_ac_and_lintegral α μ ν).mp
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hmom)).1
  have hα0 : 0 < α := zero_lt_one.trans hα
  have ht : 0 < α - 1 := sub_pos.mpr hα
  have hconj : Real.HolderConjugate α (α / (α - 1)) := Real.HolderConjugate.conjExponent hα
  obtain ⟨t, hAt, ht_meas, hνt⟩ : ∃ t, A ⊆ t ∧ MeasurableSet t ∧ ν t = ν A :=
    ⟨_, subset_toMeasurable ν A, measurableSet_toMeasurable ν A, measure_toMeasurable A⟩
  have hhold := ENNReal.lintegral_mul_le_Lp_mul_Lq ν hconj
    (Measure.measurable_rnDeriv μ ν).aemeasurable
    (measurable_one.indicator ht_meas).aemeasurable
  have hind_rpow : ∀ x, (t.indicator (1 : Ω → ℝ≥0∞) x) ^ (α / (α - 1)) = t.indicator 1 x :=
    fun x => by by_cases hx : x ∈ t <;> simp [hx, div_pos hα0 ht]
  simp_rw [hind_rpow] at hhold
  have hmul_ind : ∫⁻ a, (μ.rnDeriv ν * t.indicator (1 : Ω → ℝ≥0∞)) a ∂ν = μ t := by
    have : (fun a => (μ.rnDeriv ν * t.indicator (1 : Ω → ℝ≥0∞)) a) = t.indicator (μ.rnDeriv ν) := by
      ext a; by_cases ha : a ∈ t <;> simp [ha]
    rw [this, lintegral_indicator ht_meas, Measure.setLIntegral_rnDeriv hμν t]
  rw [hmul_ind, lintegral_indicator_one ht_meas, hνt, one_div_div] at hhold
  calc μ A ≤ μ t := measure_mono hAt
    _ ≤ (∫⁻ x, (μ.rnDeriv ν x) ^ α ∂ν) ^ (1 / α) * (ν A) ^ ((α - 1) / α) := hhold
    _ ≤ (ENNReal.ofReal (Real.exp ((α - 1) * ε))) ^ (1 / α) * (ν A) ^ ((α - 1) / α) := by
        rw [measureRenyiMoment_of_ac α hμν] at hmom
        gcongr
    _ = (ENNReal.ofReal (Real.exp ε) * ν A) ^ ((α - 1) / α) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
          ENNReal.ofReal_rpow_of_pos (Real.exp_pos _),
          ENNReal.ofReal_rpow_of_pos (Real.exp_pos _),
          ← Real.exp_mul, ← Real.exp_mul]
        congr 3
        ring

/-- **Sharp conversion from measure-level Rényi divergence to approximate event closeness**
[CanonneKamathSteinke2020, Proposition 12, eq. (12)]: for `1 < α`, `0 ≤ ε`, arbitrary `ε' : ℝ`,
and probability measures `μ, ν` with `measureRenyiDiv α μ ν ≤ ofReal ε`, every set `A` satisfies
`μ A ≤ exp ε' · ν A + exp ((α - 1) * (ε - ε')) / (α - 1) * (1 - 1 / α) ^ α`. -/
theorem measure_le_mul_add_of_measureRenyiDiv_le_sharp {α ε : ℝ} (hα : 1 < α) (hε : 0 ≤ ε)
    (ε' : ℝ) {μ ν : Measure Ω} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : measureRenyiDiv α μ ν ≤ ENNReal.ofReal ε) (A : Set Ω) :
    μ A ≤ ENNReal.ofReal (Real.exp ε') * ν A +
      ENNReal.ofReal (Real.exp ((α - 1) * (ε - ε')) / (α - 1) * (1 - 1 / α) ^ α) := by
  have hmom : measureRenyiMoment α μ ν ≤ ENNReal.ofReal (Real.exp ((α - 1) * ε)) :=
    (measureRenyiDiv_le_ofReal_iff hα μ ν hε).mp h
  have hμν : μ ≪ ν :=
    ((measureRenyiMoment_ne_top_iff_ac_and_lintegral α μ ν).mp
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hmom)).1
  obtain ⟨t, hAt, ht_meas, hνt⟩ : ∃ t, A ⊆ t ∧ MeasurableSet t ∧ ν t = ν A :=
    ⟨_, subset_toMeasurable ν A, measurableSet_toMeasurable ν A, measure_toMeasurable A⟩
  set C := ENNReal.ofReal (Real.exp (-((α - 1) * ε')) / (α - 1) * (1 - 1 / α) ^ α)
  have hα0 : 0 < α := zero_lt_one.trans hα
  have ht : 0 < α - 1 := sub_pos.mpr hα
  have h1α : 0 < 1 - 1 / α := sub_pos.mpr ((div_lt_one hα0).mpr hα)
  have hC_eq : Real.exp (-((α - 1) * ε')) / ((α - 1) + 1) * ((α - 1) / ((α - 1) + 1)) ^ (α - 1) =
      Real.exp (-((α - 1) * ε')) / (α - 1) * (1 - 1 / α) ^ α := by
    have hfrac : 1 - 1 / α = (α - 1) / α := by field_simp [hα0.ne']
    have hpow : ((α - 1) / α) ^ α = ((α - 1) / α) ^ (α - 1) * ((α - 1) / α) := by
      simpa only [sub_add_cancel] using Real.rpow_add_one (div_pos ht hα0).ne' (α - 1)
    rw [sub_add_cancel, hfrac, hpow]
    field_simp [hα0.ne', ht.ne']
  have hpt : ∀ r : ℝ≥0∞, r ≤ ENNReal.ofReal (Real.exp ε') + C * r ^ α := fun r => by
    have hstep := tsub_le_iff_left.mp (tsub_mul_exp_le_sharp_mul_rpow ht.le ε' r 1)
    have hrpow : r * (r / 1) ^ (α - 1) = r ^ α := by
      rw [div_one]
      rcases eq_or_ne r 0 with rfl | hr0
      · simp [ENNReal.zero_rpow_of_pos hα0]
      rcases eq_or_ne r ⊤ with rfl | hrtop
      · simp [ENNReal.top_rpow_of_pos ht, ENNReal.top_rpow_of_pos hα0]
      calc r * r ^ (α - 1) = r ^ (1 : ℝ) * r ^ (α - 1) := by rw [ENNReal.rpow_one]
        _ = r ^ (1 + (α - 1)) := (ENNReal.rpow_add 1 (α - 1) hr0 hrtop).symm
        _ = r ^ α := by rw [add_sub_cancel]
    simpa only [mul_one, hC_eq, hrpow] using hstep
  calc μ A ≤ μ t := measure_mono hAt
    _ = ∫⁻ x in t, μ.rnDeriv ν x ∂ν := (Measure.setLIntegral_rnDeriv hμν t).symm
    _ ≤ ∫⁻ x in t, (ENNReal.ofReal (Real.exp ε') + C * (μ.rnDeriv ν x) ^ α) ∂ν :=
        setLIntegral_mono' ht_meas fun x _ => hpt (μ.rnDeriv ν x)
    _ = ENNReal.ofReal (Real.exp ε') * ν t + C * ∫⁻ x in t, (μ.rnDeriv ν x) ^ α ∂ν := by
        rw [lintegral_add_left measurable_const, lintegral_const,
          lintegral_const_mul _ ((Measure.measurable_rnDeriv μ ν).pow_const α),
          Measure.restrict_apply_univ]
    _ ≤ ENNReal.ofReal (Real.exp ε') * ν A + C * ∫⁻ x, (μ.rnDeriv ν x) ^ α ∂ν := by
        rw [hνt]
        exact add_le_add le_rfl (mul_le_mul_right (setLIntegral_le_lintegral t _) C)
    _ ≤ ENNReal.ofReal (Real.exp ε') * ν A + C * ENNReal.ofReal (Real.exp ((α - 1) * ε)) := by
        rw [measureRenyiMoment_of_ac α hμν] at hmom
        gcongr
    _ = ENNReal.ofReal (Real.exp ε') * ν A +
          ENNReal.ofReal (Real.exp ((α - 1) * (ε - ε')) / (α - 1) * (1 - 1 / α) ^ α) := by
        congr 1
        dsimp [C]
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1
        rw [show (α - 1) * (ε - ε') = -((α - 1) * ε') + (α - 1) * ε by ring, Real.exp_add]
        ring

/-- **Sharp `ε`-form conversion from measure-level Rényi divergence**
[CanonneKamathSteinke2020, Proposition 12, eq. (13)]: for `1 < α`, `0 ≤ ε`, `0 < δ`, and
probability measures `μ, ν` with `measureRenyiDiv α μ ν ≤ ofReal ε`, every set `A` satisfies
`μ A ≤ exp (ε + (log (1 / δ) + (α - 1) * log (1 - 1 / α) - log α) / (α - 1)) · ν A + ofReal δ`. -/
theorem measure_le_mul_add_of_measureRenyiDiv_le_sharp_eps {α ε δ : ℝ} (hα : 1 < α) (hε : 0 ≤ ε)
    (hδ : 0 < δ) {μ ν : Measure Ω} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : measureRenyiDiv α μ ν ≤ ENNReal.ofReal ε) (A : Set Ω) :
    μ A ≤ ENNReal.ofReal (Real.exp (ε + (Real.log (1 / δ) +
        (α - 1) * Real.log (1 - 1 / α) - Real.log α) / (α - 1))) * ν A + ENNReal.ofReal δ := by
  have hα0 : 0 < α := zero_lt_one.trans hα
  have ht : 0 < α - 1 := sub_pos.mpr hα
  have h1α : 0 < 1 - 1 / α := sub_pos.mpr ((div_lt_one hα0).mpr hα)
  set ε' := ε + (Real.log (1 / δ) + (α - 1) * Real.log (1 - 1 / α) - Real.log α) / (α - 1)
  refine (measure_le_mul_add_of_measureRenyiDiv_le_sharp hα hε ε' h A).trans_eq ?_
  congr 2
  have hexp : (α - 1) * (ε - ε') =
      -(Real.log (1 / δ) + (α - 1) * Real.log (1 - 1 / α) - Real.log α) := by
    dsimp [ε']
    field_simp [ht.ne']
    ring
  rw [hexp, show -(Real.log (1 / δ) + (α - 1) * Real.log (1 - 1 / α) - Real.log α) =
      Real.log δ + Real.log α - (α - 1) * Real.log (1 - 1 / α) by
        rw [one_div, Real.log_inv]; ring,
    Real.exp_sub, Real.exp_add, Real.exp_log hδ, Real.exp_log hα0,
    mul_comm (α - 1), Real.exp_mul, Real.exp_log h1α,
    show (1 - 1 / α) ^ α = (1 - 1 / α) ^ (α - 1) * (1 - 1 / α) by
      simpa only [sub_add_cancel] using Real.rpow_add_one h1α.ne' (α - 1)]
  have h1α_eq : 1 - 1 / α = (α - 1) / α := by field_simp [hα0.ne']
  rw [h1α_eq]
  field_simp [ht.ne', hα0.ne', (Real.rpow_pos_of_pos h1α (α - 1)).ne']

/-- **Conversion from measure-level Rényi divergence to approximate event closeness**
[Mironov2017, Proposition 3]: for `1 < α`, `0 ≤ ε`, `0 < δ`, and probability measures `μ, ν` with
`measureRenyiDiv α μ ν ≤ ofReal ε`, every set `A` satisfies
`μ A ≤ exp (ε + log (1 / δ) / (α - 1)) · ν A + ofReal δ`. -/
theorem measure_le_mul_add_of_measureRenyiDiv_le {α ε δ : ℝ} (hα : 1 < α) (hε : 0 ≤ ε)
    (hδ : 0 < δ) {μ ν : Measure Ω} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : measureRenyiDiv α μ ν ≤ ENNReal.ofReal ε) (A : Set Ω) :
    μ A ≤ ENNReal.ofReal (Real.exp (ε + Real.log (1 / δ) / (α - 1))) * ν A + ENNReal.ofReal δ := by
  have hα0 : 0 < α := zero_lt_one.trans hα
  have ht : 0 < α - 1 := sub_pos.mpr hα
  have h1α : 0 < 1 - 1 / α := sub_pos.mpr ((div_lt_one hα0).mpr hα)
  refine (measure_le_mul_add_of_measureRenyiDiv_le_sharp_eps hα hε hδ h A).trans ?_
  gcongr
  have hlog1 : Real.log (1 - 1 / α) ≤ 0 := Real.log_nonpos h1α.le (sub_le_self 1 (by positivity))
  have hlog2 : 0 ≤ Real.log α := Real.log_nonneg hα.le
  nlinarith

end EventBounds

end Cslib.Probability
