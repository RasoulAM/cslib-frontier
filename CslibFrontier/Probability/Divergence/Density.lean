/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Basic
import CslibFrontier.Probability.Divergence
import Mathlib.Probability.Kernel.RadonNikodym

/-!
# Divergence as a log-likelihood integral or series

The positive part may diverge even with nested supports. The negative part has mass
at most `1/e`, so splitting the sum gives a well-defined extended value in nats.

## References

* [PolyanskiyWu2025], CUP prepublication 2024-08-16, p. 21, (2.1), (2.2) and (2.4),
  p. 22, (2.5) and its support condition, p. 26, (2.15), and p. 31, Theorem 2.12.
-/

public section

namespace Cslib.Probability

open InformationTheory MeasureTheory
open scoped ENNReal

variable {α : Type*}

private theorem klTerm_add_neg {u v : ℝ≥0∞} (hu : u ≠ ⊤) (hv : v ≠ ⊤)
    (hs : v = 0 → u = 0) :
    v * ENNReal.ofReal (klFun (u.toReal / v.toReal)) +
      ENNReal.ofReal (-(u.toReal * Real.log (u.toReal / v.toReal))) + u =
      ENNReal.ofReal (u.toReal * Real.log (u.toReal / v.toReal)) + v := by
  rcases eq_or_ne v 0 with rfl | h
  · simp [hs rfl]
  have hpos := ENNReal.toReal_pos h hv
  rw [← ENNReal.ofReal_toReal hv]
  simp only [ENNReal.toReal_ofReal hpos.le]
  rw [← ENNReal.ofReal_mul hpos.le]
  apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
  rw [ENNReal.toReal_add (by finiteness) hu, ENNReal.toReal_add (by finiteness) (by finiteness),
    ENNReal.toReal_add (by finiteness) (by finiteness),
    ENNReal.toReal_ofReal (mul_nonneg hpos.le (klFun_nonneg (by positivity))),
    ENNReal.toReal_ofReal hpos.le, ENNReal.toReal_ofReal', ENNReal.toReal_ofReal', klFun_apply]
  rw [mul_sub, mul_add, ← mul_assoc, mul_div_cancel₀ _ hpos.ne', mul_one]
  grind

private theorem neg_logRatio_le (u : ℝ≥0∞) {v : ℝ≥0∞} (hv : v ≠ ⊤) :
    ENNReal.ofReal (-(u.toReal * Real.log (u.toReal / v.toReal))) ≤
      v * ENNReal.ofReal (Real.exp (-1)) := by
  rcases eq_or_ne v 0 with rfl | h
  · simp
  have hp := ENNReal.toReal_pos h hv
  let x := u.toReal / v.toReal
  rcases (div_nonneg ENNReal.toReal_nonneg hp.le : 0 ≤ x).eq_or_lt with hx | hx
  · simp [show u.toReal / v.toReal = 0 from hx.symm]
  have he := Real.mul_exp_neg_le_exp_neg_one (-Real.log x)
  rw [neg_neg, Real.exp_log hx, neg_mul, mul_comm] at he
  have hb := mul_le_mul_of_nonneg_left he hp.le
  rw [mul_neg, ← mul_assoc, show v.toReal * x = u.toReal from mul_div_cancel₀ _ hp.ne'] at hb
  simpa only [ENNReal.ofReal_mul hp.le, ENNReal.ofReal_toReal hv] using ENNReal.ofReal_le_ofReal hb

variable [MeasurableSpace α] {P Q μ : Measure α} [IsProbabilityMeasure P]
  [IsProbabilityMeasure Q] [P.HaveLebesgueDecomposition μ] [Q.HaveLebesgueDecomposition μ]

-- Uniqueness here uses integrability of the density, so the ambient measure
-- need not be sigma-finite.
private theorem density_factorization (hp : P ≪ μ) (h : P ≪ Q)
    (hs : P.rnDeriv Q =ᵐ[Q.singularPart μ] 0) :
    P.rnDeriv μ =ᵐ[μ] Q.rnDeriv μ * P.rnDeriv Q := by
  rw [← withDensity_eq_iff (Measure.measurable_rnDeriv _ _).aemeasurable
    ((Measure.measurable_rnDeriv _ _).mul (Measure.measurable_rnDeriv _ _)).aemeasurable
    (by rw [Measure.lintegral_rnDeriv hp, measure_univ]; exact ENNReal.one_ne_top),
    withDensity_mul _ (Measure.measurable_rnDeriv _ _) (Measure.measurable_rnDeriv _ _),
    Measure.withDensity_rnDeriv_eq _ _ hp]
  have e := congrArg (fun ν : Measure α => ν.withDensity (P.rnDeriv Q))
    (Q.haveLebesgueDecomposition_add μ)
  rwa [Measure.withDensity_rnDeriv_eq _ _ h, withDensity_add_measure,
    withDensity_congr_ae hs, withDensity_zero, zero_add] at e

omit [IsProbabilityMeasure P] [IsProbabilityMeasure Q] in
/-- Support inclusion for densities when the data law is dominated. Any singular
part of the reference is irrelevant to the comparison. -/
theorem absolutelyContinuous_iff_rnDeriv_zero (hp : P ≪ μ) :
    P ≪ Q ↔ ∀ᵐ x ∂μ, Q.rnDeriv μ x = 0 → P.rnDeriv μ x = 0 := by
  constructor
  · intro h
    have hs : ∀ᵐ x ∂P, Q.rnDeriv μ x ≠ 0 := (h.withDensity_rnDeriv hp).ae_le
      ((ae_withDensity_iff (Measure.measurable_rnDeriv _ _)).mpr
        (Filter.Eventually.of_forall fun _ hn => hn))
    rw [← Measure.withDensity_rnDeriv_eq P μ hp,
      ae_withDensity_iff (Measure.measurable_rnDeriv _ _)] at hs
    exact hs.mono fun _ hx hz => Classical.byContradiction fun hn => hx hn hz
  · intro h
    rw [← Measure.ae_le_iff_absolutelyContinuous]
    intro s hs
    change ∀ᵐ x ∂Q, x ∈ s at hs
    change ∀ᵐ x ∂P, x ∈ s
    have hs' := (ae_withDensity_iff (Measure.measurable_rnDeriv Q μ)).mp
      (ae_mono (Measure.withDensity_rnDeriv_le Q μ) hs)
    rw [← Measure.withDensity_rnDeriv_eq P μ hp,
      ae_withDensity_iff (Measure.measurable_rnDeriv _ _)]
    filter_upwards [hs', h] with x hx hz hn
    exact hx (mt hz hn)

/-- The negative part of the density log-likelihood integral has mass at most `1/e` nat. -/
theorem lintegral_neg_logRatio_le_exp_neg_one (P : Measure α)
    (Q μ : Measure α) [IsProbabilityMeasure Q] :
    (∫⁻ x, ENNReal.ofReal (-((P.rnDeriv μ x).toReal *
      Real.log ((P.rnDeriv μ x).toReal / (Q.rnDeriv μ x).toReal))) ∂μ) ≤
      ENNReal.ofReal (Real.exp (-1)) := by
  refine le_trans (lintegral_mono_ae ((Measure.rnDeriv_ne_top Q μ).mono fun x hv =>
    neg_logRatio_le (P.rnDeriv μ x) hv)) ?_
  rw [lintegral_mul_const _ (Measure.measurable_rnDeriv _ _)]
  exact mul_le_of_le_one_left'
    (Measure.lintegral_rnDeriv_le.trans_eq (measure_univ : Q Set.univ = 1))

/-- Density formula in nats for probability laws when the data law is dominated.
The reference law may also have a singular part.
If the reference vanishes on a set of positive data mass the divergence is infinite.
Otherwise this is the signed integral, even when the positive part diverges. -/
theorem klDiv_eq_lintegral_logRatio (hp : P ≪ μ) [Decidable (P ≪ Q)] :
    klDiv P Q = if P ≪ Q then
      (∫⁻ x, ENNReal.ofReal ((P.rnDeriv μ x).toReal *
        Real.log ((P.rnDeriv μ x).toReal / (Q.rnDeriv μ x).toReal)) ∂μ) -
      ∫⁻ x, ENNReal.ofReal (-((P.rnDeriv μ x).toReal *
        Real.log ((P.rnDeriv μ x).toReal / (Q.rnDeriv μ x).toReal))) ∂μ
      else ⊤ := by
  split
  case isFalse h => exact klDiv_of_not_ac h
  case isTrue h =>
    have hzero := (absolutelyContinuous_iff_rnDeriv_zero (Q := Q) hp).mp h
    have he := lintegral_congr_ae ((Measure.rnDeriv_ne_top P μ).and
      ((Measure.rnDeriv_ne_top Q μ).and hzero) |>.mono fun x ⟨hu, hv, hz⟩ =>
        klTerm_add_neg hu hv hz)
    rw [lintegral_add_right _ (Measure.measurable_rnDeriv _ _),
      lintegral_add_right _ (by fun_prop), lintegral_add_right _ (Measure.measurable_rnDeriv _ _),
      Measure.lintegral_rnDeriv hp, measure_univ] at he
    have hs : P.rnDeriv Q =ᵐ[Q.singularPart μ] 0 :=
      Measure.rnDeriv_eq_zero_of_mutuallySingular
        ((Q.mutuallySingular_singularPart μ).symm.mono_ac hp Measure.AbsolutelyContinuous.rfl)
        (Measure.absolutelyContinuous_of_le (Q.singularPart_le μ))
    have hk : klDiv P Q = Q.singularPart μ Set.univ +
        ∫⁻ x, Q.rnDeriv μ x * ENNReal.ofReal
          (klFun ((P.rnDeriv μ x).toReal / (Q.rnDeriv μ x).toReal)) ∂μ := by
      rw [klDiv_eq_lintegral_klFun_of_ac h]
      conv_lhs => arg 1; rw [Q.haveLebesgueDecomposition_add μ]
      rw [lintegral_add_measure, lintegral_withDensity_eq_lintegral_mul _
        (Measure.measurable_rnDeriv _ _) (by fun_prop)]
      congr 1
      · rw [lintegral_congr_ae (hs.mono fun x hx => by rw [hx])]
        simp [klFun_zero]
      · apply lintegral_congr_ae
        filter_upwards [density_factorization hp h hs, Measure.rnDeriv_ne_top Q μ] with x hx ht
        rcases eq_or_ne (Q.rnDeriv μ x) 0 with hz | hz
        · simp [hz]
        rw [Pi.mul_apply, mul_comm] at hx
        rw [Pi.mul_apply, hx, ← ENNReal.toReal_div,
          ENNReal.mul_div_cancel_right hz ht]
    have hm : Q.singularPart μ Set.univ + (∫⁻ x, Q.rnDeriv μ x ∂μ) = 1 := by
      rw [← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ, ← add_apply,
        ← Q.haveLebesgueDecomposition_add μ, measure_univ]
    replace he := congrArg (Q.singularPart μ Set.univ + ·) he
    rw [← add_assoc, ← add_assoc, ← hk, add_left_comm _ _ (∫⁻ x, Q.rnDeriv μ x ∂μ), hm] at he
    rw [← (ENNReal.add_left_inj ENNReal.one_ne_top).mp he,
      ENNReal.add_sub_cancel_right (ne_top_of_le_ne_top ENNReal.ofReal_ne_top
        (lintegral_neg_logRatio_le_exp_neg_one P Q μ))]

namespace PMF

omit [MeasurableSpace α] in
/-- The negative log-likelihood contributions sum to at most `1/e` nat. -/
theorem tsum_neg_logRatio_le_exp_neg_one (p q : PMF α) :
    (∑' a, ENNReal.ofReal (-((p a).toReal * Real.log ((p a).toReal / (q a).toReal)))) ≤
      ENNReal.ofReal (Real.exp (-1)) :=
  (tsum_le_tsum fun a => neg_logRatio_le (p a) (q.apply_ne_top a)).trans_eq (by
    rw [ENNReal.tsum_mul_right, q.tsum_coe, one_mul])

variable [MeasurableSingletonClass α] [Countable α]

/-- The density of a discrete law relative to counting measure is its mass function. -/
theorem rnDeriv_toMeasure_count (p : PMF α) : p.toMeasure.rnDeriv Measure.count = p := by
  have hp : p.toMeasure = Measure.count.withDensity p := Measure.ext_of_singleton fun a => by
    simp [PMF.toMeasure_apply_singleton, withDensity_apply _ (measurableSet_singleton a)]
  rw [hp]
  exact funext (Measure.ae_count_iff.mp (Measure.rnDeriv_withDensity _
    (measurable_of_countable _)))

/-- Countable divergence in nats, as the positive series minus the finite negative
series on nested supports and infinity otherwise. Zero data masses contribute zero. -/
theorem klDiv_toMeasure_eq_tsum
    (p q : PMF α) [Decidable (p.support ⊆ q.support)] :
    klDiv p.toMeasure q.toMeasure =
      if p.support ⊆ q.support then
        (∑' a, ENNReal.ofReal ((p a).toReal * Real.log ((p a).toReal / (q a).toReal))) -
        ∑' a, ENNReal.ofReal (-((p a).toReal * Real.log ((p a).toReal / (q a).toReal)))
      else ⊤ := by
  classical
  have hac (r : PMF α) : r.toMeasure ≪ Measure.count := by
    intro s hs
    rw [Measure.count_eq_zero_iff.mp hs, measure_empty]
  simpa only [toMeasure_absolutelyContinuous_iff, rnDeriv_toMeasure_count, lintegral_count]
    using klDiv_eq_lintegral_logRatio (Q := q.toMeasure) (hac p)

end PMF

-- Doob's jointly measurable density (Theorem 2.12). The exceptional sets where
-- Mathlib's extended density is infinite can depend on the input. Replacing
-- infinity by zero everywhere still gives a valid density for every row.
open ProbabilityTheory in
open scoped NNReal in
private example {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace.CountablyGenerated Y] (P Q : Kernel X Y)
    [IsMarkovKernel P] [IsMarkovKernel Q] (h : ∀ x, P x ≪ Q x) :
    ∃ f : X × Y → ℝ≥0, Measurable f ∧
      ∀ x s, MeasurableSet s → (∫⁻ y in s, (f (x, y) : ℝ≥0∞) ∂Q x) = P x s := by
  refine ⟨fun z => (P.rnDeriv Q z.1 z.2).toNNReal, (P.measurable_rnDeriv Q).ennreal_toNNReal,
    fun x s hs => ?_⟩
  rw [← Kernel.setLIntegral_rnDeriv (h x) hs]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_restrict_of_ae (P.rnDeriv_ne_top Q (a := x))] with y hy
  exact ENNReal.coe_toNNReal hy

end Cslib.Probability
