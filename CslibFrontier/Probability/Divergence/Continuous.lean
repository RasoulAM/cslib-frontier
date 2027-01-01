/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
import CslibFrontier.Probability.ChangeOfMeasure
import CslibFrontier.Probability.Divergence.Quantization
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Continuous tests for relative entropy

Approximate simple tests in the sum measure. Clipping preserves convergence
and supplies a common integrable bound for the exponentials as well.
-/

public section

namespace Cslib.Probability

open MeasureTheory InformationTheory Filter
open scoped ENNReal Topology BoundedContinuousFunction

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [NormalSpace X]

private lemma approx_simple {μ : Measure X} [IsFiniteMeasure μ] [μ.WeaklyRegular]
    (f : SimpleFunc X ℝ) :
    ∃ (g : ℕ → X →ᵇ ℝ) (C : ℝ), (∀ n x, ‖g n x‖ ≤ C) ∧
      ∀ᵐ x ∂μ, Tendsto (fun n => g n x) atTop (𝓝 (f x)) := by
  obtain ⟨ε, -, hε, he⟩ := exists_seq_strictAnti_tendsto' ENNReal.zero_lt_top
  have hf : MemLp f 1 μ := memLp_one_iff_integrable.mpr f.integrable_of_isFiniteMeasure
  choose g hg _ using fun n => hf.exists_boundedContinuous_eLpNorm_sub_le
    ENNReal.one_ne_top (hε n).1.ne'
  have ht : TendstoInMeasure μ (fun n => ⇑(g n)) atTop f := by
    apply tendstoInMeasure_of_tendsto_eLpNorm (one_ne_zero : (1 : ℝ≥0∞) ≠ 0)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds he
      (fun _ => bot_le) (fun n => by rw [eLpNorm_sub_comm]; exact hg n)
  obtain ⟨u, -, hu⟩ := ht.exists_seq_tendsto_ae
  obtain ⟨C, hc⟩ := f.exists_forall_norm_le
  let clip := fun a : ℝ => max (-C) (min C a)
  have hb (n : ℕ) (x : X) : ‖clip (g (u n) x)‖ ≤ C := by
    have h := (norm_nonneg _).trans (hc x)
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  refine ⟨fun n => BoundedContinuousFunction.ofNormedAddCommGroup _
    (by unfold clip; fun_prop) C (hb n), C, hb, ?_⟩
  filter_upwards [hu] with x hx
  have h := (show Continuous clip by unfold clip; fun_prop).continuousAt.tendsto.comp hx
  have ha := abs_le.mp (show |f x| ≤ C from hc x)
  rw [show clip (f x) = f x by unfold clip; rw [min_eq_right ha.2, max_eq_right ha.1]] at h
  exact h

private theorem approx_integrals (P Q : Measure X) [IsFiniteMeasure P]
    [IsFiniteMeasure Q] [(P + Q).WeaklyRegular] (f : SimpleFunc X ℝ) :
    ∃ g : ℕ → X →ᵇ ℝ,
      Tendsto (fun n => ∫ x, g n x ∂P) atTop (𝓝 (∫ x, f x ∂P)) ∧
      Tendsto (fun n => ∫ x, Real.exp (g n x) ∂Q) atTop
        (𝓝 (∫ x, Real.exp (f x) ∂Q)) := by
  obtain ⟨g, C, hb, ht⟩ := approx_simple (μ := P + Q) f
  obtain ⟨hp, hq⟩ := ae_add_measure_iff.mp ht
  have h₁ := tendsto_integral_of_dominated_convergence (μ := P) (F := fun n => ⇑(g n))
    (fun _ => C) (fun n => (g n).continuous.aestronglyMeasurable)
    (integrable_const _) (fun n => Eventually.of_forall (hb n)) hp
  have h₂ := tendsto_integral_of_dominated_convergence (μ := Q)
    (F := fun n x => Real.exp (g n x)) (f := fun x => Real.exp (f x))
    (fun _ => Real.exp C) (fun n => (g n).continuous.rexp.aestronglyMeasurable)
    (integrable_const _) (fun n => Eventually.of_forall fun x => by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_exp.mpr ((le_abs_self _).trans (hb n x)))
    (hq.mono fun x hx => hx.rexp)
  exact ⟨g, h₁, h₂⟩

/-- Corrected simultaneous limits in [PolyanskiyWu2025, (4.14), p. 72].
The exponential of a scaled indicator equals one on the complement. -/
theorem exists_tendsto_indicator_integral_exp (P Q : Measure X) [IsFiniteMeasure P]
    [IsFiniteMeasure Q] [(P + Q).WeaklyRegular] {A : Set X} (hA : MeasurableSet A)
    (a : ℝ) :
    ∃ g : ℕ → X →ᵇ ℝ,
      Tendsto (fun n => ∫ x, g n x ∂P) atTop (𝓝 (a * P.real A)) ∧
      Tendsto (fun n => ∫ x, Real.exp (g n x) ∂Q) atTop
        (𝓝 (Real.exp a * Q.real A + Q.real Aᶜ)) := by
  classical
  let f := SimpleFunc.piecewise A hA (SimpleFunc.const X a) 0
  obtain ⟨g, hp, hq⟩ := approx_integrals P Q f
  have he : (fun x => Real.exp (f x)) =
      A.piecewise (fun _ => Real.exp a) (fun _ => (1 : ℝ)) := by
    funext x
    by_cases hx : x ∈ A <;> simp [f, SimpleFunc.coe_piecewise, Set.piecewise, hx]
  refine ⟨g, ?_, ?_⟩
  · simpa [f, SimpleFunc.coe_piecewise, Set.piecewise_eq_indicator, integral_indicator hA,
      setIntegral_const, mul_comm] using hp
  rw [he, integral_piecewise hA (integrable_const _).integrableOn
    (integrable_const _).integrableOn] at hq
  simpa [setIntegral_const, mul_comm] using hq

-- For the empty event the printed pair of limits would require exp(0) = 0.
private example : ¬ ∃ g : ℕ → Unit →ᵇ ℝ,
    Tendsto (fun n => ∫ x, g n x ∂Measure.dirac ()) atTop (𝓝 0) ∧
    Tendsto (fun n => ∫ x, Real.exp (g n x) ∂Measure.dirac ()) atTop (𝓝 0) := by
  rintro ⟨g, hp, hq⟩
  simp only [integral_dirac] at hp hq
  have h := tendsto_nhds_unique hp.rexp hq
  exact (Real.exp_pos _).ne' h

omit [BorelSpace X] [NormalSpace X] in
/-- Every bounded continuous test gives a lower bound, independently of
regularity of the two measures. -/
theorem boundedContinuousTest_le_klDiv [OpensMeasurableSpace X]
    (P Q : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (f : X →ᵇ ℝ) :
    ENNReal.ofReal ((∫ x, f x ∂P) - Real.log (∫ x, Real.exp (f x) ∂Q)) ≤ klDiv P Q := by
  by_cases h : klDiv P Q = ⊤
  · rw [h]
    exact le_top
  have hi : Integrable (fun x => Real.exp (f x)) Q :=
    (integrable_const (Real.exp ‖f‖)).mono' f.continuous.rexp.aestronglyMeasurable
      (Eventually.of_forall fun x => by
        rw [Real.norm_of_nonneg (Real.exp_pos _).le]
        exact Real.exp_le_exp.mpr ((le_abs_self _).trans (f.norm_coe_le_norm x)))
  have hl := integral_le_toReal_klDiv_add_log_integral_exp h (f.integrable P) hi
  exact (ENNReal.ofReal_le_ofReal (sub_le_iff_le_add.mpr hl)).trans_eq (ENNReal.ofReal_toReal h)

/-- The bounded continuous Donsker–Varadhan formula, [PolyanskiyWu2025],
CUP prepublication 2024-08-16, Theorem 4.6, pp. 72–73, (4.12).
We require weak regularity of the sum measure for approximation, as in
the regularity step of the proof. Normality alone does not supply it.
Negative objectives are clipped at the value of the zero test. -/
theorem klDiv_eq_iSup_boundedContinuous (P Q : Measure X) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] [(P + Q).WeaklyRegular] :
    klDiv P Q = ⨆ f : X →ᵇ ℝ, ENNReal.ofReal
      ((∫ x, f x ∂P) - Real.log (∫ x, Real.exp (f x) ∂Q)) := by
  apply le_antisymm
  · rw [klDiv_eq_iSup_simple]
    refine iSup_le fun f => ?_
    obtain ⟨g, h₁, h₂⟩ := approx_integrals P Q f
    have he : Integrable (fun x => Real.exp (f x)) Q :=
      (f.map Real.exp).integrable_of_isFiniteMeasure
    exact le_of_tendsto (ENNReal.tendsto_ofReal (h₁.sub (h₂.log (integral_exp_pos he).ne')))
      (Eventually.of_forall fun n => le_iSup_of_le (g n) le_rfl)
  exact iSup_le (boundedContinuousTest_le_klDiv P Q)

end Cslib.Probability
