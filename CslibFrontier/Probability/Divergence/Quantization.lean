/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.InformationTheory.KullbackLeibler.Basic
import CslibFrontier.Probability.ChangeOfMeasure
import Mathlib.InformationTheory.KullbackLeibler.DataProcessing

/-!
# Finite quantization of relative entropy

Approximate the likelihood integrand from below by choosing the best
among finitely many affine minorants, including the zero minorant. A
simple test factors through its finite range.
-/

public section

namespace Cslib.Probability

open MeasureTheory InformationTheory Filter
open scoped ENNReal Topology

variable {X : Type*} [MeasurableSpace X] {P Q : Measure X}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

private noncomputable def payoff (x t : ℝ) := x * t + 1 - Real.exp t

private lemma klFun_le_of_payoff {x : ℝ} (hx : 0 ≤ x) {b : ℝ≥0∞}
    (h : ∀ q : ℚ, ENNReal.ofReal (payoff x q) ≤ b) :
    ENNReal.ofReal (klFun x) ≤ b := by
  have he (t : ℝ) : ENNReal.ofReal (payoff x t) ≤ b := by
    apply Rat.denseRange_cast.induction_on (p := fun r : ℝ => ENNReal.ofReal (payoff x r) ≤ b) t
    · exact isClosed_le (by apply ENNReal.continuous_ofReal.comp; unfold payoff; fun_prop)
        continuous_const
    exact h
  rcases hx.eq_or_lt with h0 | hp
  · subst x
    have ht : Tendsto (fun t => ENNReal.ofReal (payoff 0 t)) atBot
        (𝓝 (ENNReal.ofReal (klFun 0))) := by
      simpa [payoff, klFun_apply] using
        ENNReal.tendsto_ofReal (tendsto_const_nhds (x := (1 : ℝ)) |>.sub Real.tendsto_exp_atBot)
    exact le_of_tendsto ht (Eventually.of_forall he)
  simpa only [payoff, Real.exp_log hp, klFun_apply] using he (Real.log x)

private lemma finite_test {r : X → ℝ} (hr : Measurable r) (s : Finset ℚ) :
    ∃ f : SimpleFunc X ℝ, ∀ x, 0 ≤ payoff (r x) (f x) ∧
      s.sup (fun q => ENNReal.ofReal (payoff (r x) q)) =
        ENNReal.ofReal (payoff (r x) (f x)) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp [payoff]⟩
  | @insert a s ha ih =>
    obtain ⟨f, hf⟩ := ih
    let S := {x | payoff (r x) (f x) ≤ payoff (r x) a}
    have hm : MeasurableSet S := by
      have := f.measurable
      exact measurableSet_le (by unfold payoff; fun_prop) (by unfold payoff; fun_prop)
    refine ⟨SimpleFunc.piecewise S hm (SimpleFunc.const X (a : ℝ)) f, fun x => ?_⟩
    rw [SimpleFunc.piecewise_apply, Finset.sup_insert, (hf x).2]
    split
    · next h =>
      exact ⟨(hf x).1.trans h, sup_eq_left.mpr (ENNReal.ofReal_le_ofReal h)⟩
    · next h =>
      exact ⟨(hf x).1, sup_eq_right.mpr (ENNReal.ofReal_le_ofReal (le_of_not_ge h))⟩

private lemma payoff_le (hp : P ≪ Q) (f : SimpleFunc X ℝ)
    (hn : ∀ x, 0 ≤ payoff (P.rnDeriv Q x).toReal (f x)) :
    (∫⁻ x, ENNReal.ofReal (payoff (P.rnDeriv Q x).toReal (f x)) ∂Q) ≤
      ENNReal.ofReal ((∫ x, f x ∂P) - Real.log (∫ x, Real.exp (f x) ∂Q)) := by
  have hi := (integrable_toReal_rnDeriv_mul_iff hp).mpr f.integrable_of_isFiniteMeasure
  have he : Integrable (fun x => Real.exp (f x)) Q :=
    (f.map Real.exp).integrable_of_isFiniteMeasure
  have ht : Integrable (fun x => payoff (P.rnDeriv Q x).toReal (f x)) Q :=
    (hi.add (integrable_const _)).sub he
  rw [← ofReal_integral_eq_lintegral_ofReal ht (Eventually.of_forall hn)]
  unfold payoff
  erw [integral_sub (hi.add (integrable_const _)) he, integral_add hi (integrable_const _),
    integral_const, probReal_univ, one_smul, integral_toReal_rnDeriv_mul hp]
  exact ENNReal.ofReal_le_ofReal (by linarith [Real.log_le_sub_one_of_pos (integral_exp_pos he)])

private lemma klDiv_le_simple_of_ac (hp : P ≪ Q) :
    klDiv P Q ≤ ⨆ f : SimpleFunc X ℝ, ENNReal.ofReal
      ((∫ x, f x ∂P) - Real.log (∫ x, Real.exp (f x) ∂Q)) := by
  let r := fun x => (P.rnDeriv Q x).toReal
  have hr : Measurable r := (P.measurable_rnDeriv Q).ennreal_toReal
  let F := fun (s : Finset ℚ) x => s.sup (fun q => ENNReal.ofReal (payoff (r x) q))
  have hm (s : Finset ℚ) : Measurable (F s) := by
    obtain ⟨f, hf⟩ := finite_test hr s
    rw [show F s = _ from funext fun x => (hf x).2]
    have := f.measurable
    unfold payoff
    fun_prop
  have hd : Directed (· ≤ ·) F := fun s t =>
    ⟨s ∪ t, fun _ => Finset.sup_mono Finset.subset_union_left,
      fun _ => Finset.sup_mono Finset.subset_union_right⟩
  rw [klDiv_eq_lintegral_klFun_of_ac hp]
  refine le_trans (b := ∫⁻ x, ⨆ s, F s x ∂Q) (lintegral_mono fun x => ?_) ?_
  · refine klFun_le_of_payoff ENNReal.toReal_nonneg fun q => ?_
    exact le_iSup_of_le {q} (by simp [F, r])
  rw [lintegral_iSup_directed_of_measurable hm hd]
  refine iSup_le fun s => ?_
  obtain ⟨f, hf⟩ := finite_test hr s
  rw [show F s = _ from funext fun x => (hf x).2]
  exact le_iSup_of_le f (payoff_le hp f fun x => (hf x).1)

private lemma simple_top_of_not_ac (hp : ¬ P ≪ Q) :
    (⨆ f : SimpleFunc X ℝ, ENNReal.ofReal
      ((∫ x, f x ∂P) - Real.log (∫ x, Real.exp (f x) ∂Q))) = ⊤ := by
  have ht : ∃ s, MeasurableSet s ∧ Q s = 0 ∧ P s ≠ 0 := by
    by_contra! h
    apply hp
    intro s hs
    exact measure_mono_null (subset_toMeasurable Q s)
      (h _ (measurableSet_toMeasurable _ _) (by rw [measure_toMeasurable, hs]))
  obtain ⟨s, hs, hq, hps⟩ := ht
  have hpos : 0 < P.real s := ENNReal.toReal_pos hps (measure_ne_top _ _)
  apply top_unique
  refine le_of_tendsto ENNReal.tendsto_ofReal_atTop (Eventually.of_forall fun r => ?_)
  let f := SimpleFunc.piecewise s hs (SimpleFunc.const X (r / P.real s)) 0
  refine le_iSup_of_le f ?_
  have h₁ : (∫ x, f x ∂P) = r := by
    change (∫ x, s.indicator (fun _ => r / P.real s) x ∂P) = r
    rw [integral_indicator_const _ hs, smul_eq_mul]
    field_simp
  have h₂ : (∫ x, Real.exp (f x) ∂Q) = 1 := by
    have he : (fun x => Real.exp (f x)) =ᵐ[Q] fun _ => (1 : ℝ) := by
      filter_upwards [show ∀ᵐ x ∂Q, x ∉ s by simpa [ae_iff] using hq] with x hx
      simp [f, SimpleFunc.piecewise_apply, hx]
    rw [integral_congr_ae he, integral_const, probReal_univ, one_smul]
  simp [h₁, h₂]

/-- Donsker–Varadhan restricted to real simple functions, [PolyanskiyWu2025],
CUP prepublication 2024-08-16, Theorem 4.6, p. 72. This is the simple
function part of (4.11), including infinite divergence. Negative objectives
are clipped at zero, the value attained by the constant zero test. -/
theorem klDiv_eq_iSup_simple (P Q : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    klDiv P Q = ⨆ f : SimpleFunc X ℝ, ENNReal.ofReal
      ((∫ x, f x ∂P) - Real.log (∫ x, Real.exp (f x) ∂Q)) := by
  apply le_antisymm
  · by_cases hp : P ≪ Q
    · exact klDiv_le_simple_of_ac hp
    rw [simple_top_of_not_ac hp]
    exact le_top
  by_cases h : klDiv P Q = ⊤
  · rw [h]
    exact le_top
  refine iSup_le fun f => ?_
  have hi : Integrable (fun x => Real.exp (f x)) Q :=
    (f.map Real.exp).integrable_of_isFiniteMeasure
  have hl := integral_le_toReal_klDiv_add_log_integral_exp h f.integrable_of_isFiniteMeasure hi
  exact (ENNReal.ofReal_le_ofReal (sub_le_iff_le_add.mpr hl)).trans_eq (ENNReal.ofReal_toReal h)

/-- Gelfand–Yaglom–Perez, [PolyanskiyWu2025], CUP prepublication 2024-08-16,
Theorem 4.5, pp. 70–71, equation (4.9). The cells of the finite measurable
partition are the fibers of the quantizer. The finite sum is expressed as
KL of the two induced laws, so positive mass on a null cell gives infinity.
Allowing empty fibers does not affect these laws on occupied cells. -/
theorem klDiv_eq_iSup_map_fin (P Q : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    klDiv P Q = ⨆ (n : ℕ) (f : X → Fin n) (_ : Measurable f), klDiv (P.map f) (Q.map f) := by
  classical
  refine le_antisymm ?_ (iSup_le fun n => iSup_le fun f => iSup_le fun hf => klDiv_map_le P Q hf)
  rw [klDiv_eq_iSup_simple]
  refine iSup_le fun f => ?_
  let := f.finite_range.fintype
  let e := Fintype.equivFin (Set.range f)
  let g := fun x => e (Set.rangeFactorization f x)
  have hg : Measurable g :=
    (measurable_of_countable e).comp f.measurable.subtype_mk
  let h := SimpleFunc.ofFinite (fun i => (e.symm i).val)
  have he (x : X) : h (g x) = f x := by
    change (e.symm (e _)).val = _
    rw [e.symm_apply_apply]
    rfl
  refine le_iSup_of_le _ (le_iSup_of_le g (le_iSup_of_le hg ?_))
  rw [klDiv_eq_iSup_simple]
  refine le_iSup_of_le h ?_
  rw [integral_map hg.aemeasurable h.measurable.aestronglyMeasurable,
    integral_map hg.aemeasurable h.measurable.exp.aestronglyMeasurable]
  simp only [he, le_refl]

end Cslib.Probability
