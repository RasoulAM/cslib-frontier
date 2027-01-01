/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
public import Mathlib.InformationTheory.KullbackLeibler.Basic
import CslibFrontier.Probability.ChangeOfMeasure
import CslibFrontier.Probability.Divergence.Quantization

/-!
# Extended tests for relative entropy
-/

public section

namespace Cslib.Probability

open MeasureTheory InformationTheory
open scoped ENNReal

variable {X : Type*} [MeasurableSpace X] {P Q : Measure X}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {f : X → EReal}

/-- The integrability assertion of [PolyanskiyWu2025], CUP prepublication
2024-08-16, Theorem 4.6, p. 72. A finite exponential moment suffices even
when it vanishes. Only the negative part may have infinite integral. -/
theorem lintegral_posPart_ne_top_of_klDiv_ne_top (h : klDiv P Q ≠ ⊤)
    (hm : Measurable f) (hz : ∫⁻ x, (f x).exp ∂Q ≠ ⊤) :
    ∫⁻ x, (f x).toENNReal ∂P ≠ ⊤ := by
  let g := fun x => (f x).toENNReal.toReal
  have hg : ∀ x, 0 ≤ g x := fun _ => ENNReal.toReal_nonneg
  have hi : Integrable g P := by
    apply integrable_of_lintegral_exp_ne_top h (by unfold g; fun_prop) hg
    refine ne_top_of_le_ne_top (b := ∫⁻ x, 1 + (f x).exp ∂Q) ?_ (lintegral_mono fun x => ?_)
    · rw [lintegral_add_left measurable_const]
      simp [hz]
    dsimp only [g]
    cases f x with
    | bot => simp
    | top => simp
    | coe r =>
      rw [EReal.toENNReal_of_ne_top (EReal.coe_ne_top _), EReal.toReal_coe]
      by_cases hr : 0 ≤ r
      · rw [ENNReal.toReal_ofReal hr, EReal.exp_coe]
        exact le_add_self
      simp [ENNReal.ofReal_of_nonpos (le_of_not_ge hr)]
  have hl := (hasFiniteIntegral_iff_ofReal (ae_of_all _ hg)).mp hi.hasFiniteIntegral
  have ht := (klDiv_ne_top_iff.mp h).1.ae_le (ae_lt_top hm.ereal_exp hz)
  refine ne_top_of_le_ne_top hl.ne (lintegral_mono_ae ?_)
  filter_upwards [ht] with x hx
  exact (ENNReal.ofReal_toReal (EReal.toENNReal_ne_top_iff.mpr
    (EReal.exp_lt_top_iff.mp hx).ne)).symm.le

private lemma real_test_le (h : klDiv P Q ≠ ⊤) (hm : Measurable f)
    (ht : ∀ x, f x ≠ ⊤) (hz : ∫⁻ x, (f x).exp ∂Q ≠ ⊤)
    (hz₀ : 0 < ∫⁻ x, (f x).exp ∂Q) (ha : ∀ᵐ x ∂P, f x ≠ ⊥)
    (hi : Integrable (fun x => (f x).toReal) P) :
    (∫ x, (f x).toReal ∂P) - Real.log (∫⁻ x, (f x).exp ∂Q).toReal ≤ (klDiv P Q).toReal := by
  let z := (∫⁻ x, (f x).exp ∂Q).toReal
  have hz' : 0 < z := ENNReal.toReal_pos hz₀.ne' hz
  rw [sub_le_iff_le_add, ← sub_le_iff_le_add', Real.le_log_iff_exp_le hz']
  refine le_of_forall_pos_le_add fun ε hε => ?_
  classical
  let g := fun x => if f x = ⊥ then Real.log ε else (f x).toReal
  have hg : Measurable g := Measurable.ite (hm (measurableSet_singleton ⊥))
    measurable_const (by fun_prop)
  have he : (fun x => (f x).toReal) =ᵐ[P] g := ha.mono fun x hx => (ite_eq_right hx).symm
  have hi' : Integrable (fun x => (f x).exp.toReal + ε) Q :=
    (integrable_toReal_of_lintegral_ne_top hm.ereal_exp.aemeasurable hz).add (integrable_const ε)
  have hb : ∀ᵐ x ∂Q, Real.exp (g x) ≤ (f x).exp.toReal + ε := by
    refine ae_of_all _ fun x => ?_
    dsimp only [g]
    split
    · rw [Real.exp_log hε]
      exact le_add_of_nonneg_left ENNReal.toReal_nonneg
    next hx =>
      conv_rhs => rw [← EReal.coe_toReal (ht x) hx, EReal.exp_coe,
        ENNReal.toReal_ofReal (Real.exp_pos _).le]
      exact le_add_of_nonneg_right hε.le
  have hj := hi'.mono_nonneg hg.exp.aestronglyMeasurable
    (ae_of_all _ fun x => (Real.exp_pos (g x)).le) hb
  rw [integral_congr_ae he]
  refine (Real.exp_le_exp.mpr (sub_le_iff_le_add'.mpr
    (integral_le_toReal_klDiv_add_log_integral_exp h (hi.congr he) hj))).trans ?_
  rw [Real.exp_log (integral_exp_pos hj)]
  simpa [integral_add (integrable_toReal_of_lintegral_ne_top hm.ereal_exp.aemeasurable hz)
    (integrable_const ε), integral_toReal hm.ereal_exp.aemeasurable
      (ae_lt_top hm.ereal_exp hz), z] using integral_mono_ae hj hi' hb

private lemma extended_test_le (h : klDiv P Q ≠ ⊤) (hm : Measurable f)
    (ht : ∀ x, f x ≠ ⊤) (hz : ∫⁻ x, (f x).exp ∂Q ≠ ⊤)
    (hz₀ : 0 < ∫⁻ x, (f x).exp ∂Q) :
    ((↑(∫⁻ x, (f x).toENNReal ∂P) : EReal) - ↑(∫⁻ x, (-f x).toENNReal ∂P) -
      ENNReal.log (∫⁻ x, (f x).exp ∂Q)).toENNReal ≤ klDiv P Q := by
  have hp := lintegral_posPart_ne_top_of_klDiv_ne_top h hm hz
  have hz' := ENNReal.log_ofReal_of_pos (ENNReal.toReal_pos hz₀.ne' hz)
  rw [ENNReal.ofReal_toReal hz] at hz'
  rw [hz', ← EReal.coe_ennreal_toReal hp]
  by_cases hn : ∫⁻ x, (-f x).toENNReal ∂P = ⊤
  · simp [hn, sub_eq_add_neg]
  have hm₁ : Measurable (fun x => (f x).toENNReal) := by fun_prop
  have hm₂ : Measurable (fun x => (-f x).toENNReal) := by fun_prop
  have ha : ∀ᵐ x ∂P, f x ≠ ⊥ := (ae_lt_top hm₂ hn).mono fun x hx he => by
    simp [he] at hx
  have hi := integrable_toReal_of_lintegral_ne_top hm₁.aemeasurable hp
  have hj := integrable_toReal_of_lintegral_ne_top hm₂.aemeasurable hn
  have he : (fun x => (f x).toENNReal.toReal - (-f x).toENNReal.toReal) =ᵐ[P]
      fun x => (f x).toReal := by
    filter_upwards [ha] with x hx
    rw [← EReal.coe_toReal (ht x) hx, ← EReal.coe_neg]
    simp only [EReal.toENNReal_of_ne_top (EReal.coe_ne_top _), EReal.toReal_coe,
      ENNReal.toReal_ofReal']
    grind
  have hb := real_test_le h hm ht hz hz₀ ha ((hi.sub hj).congr he)
  rw [← integral_congr_ae he, integral_sub hi hj,
    integral_toReal hm₁.aemeasurable (ae_lt_top hm₁ hp),
    integral_toReal hm₂.aemeasurable (ae_lt_top hm₂ hn)] at hb
  rw [← EReal.coe_ennreal_toReal hn, ← EReal.coe_sub, ← EReal.coe_sub,
    EReal.toENNReal_of_ne_top (EReal.coe_ne_top _), EReal.toReal_coe]
  exact (ENNReal.ofReal_le_ofReal hb).trans_eq (ENNReal.ofReal_toReal h)

/-- Donsker–Varadhan, [PolyanskiyWu2025], CUP prepublication 2024-08-16,
Theorem 4.6, p. 72, equation (4.11). Tests may take the value negative
infinity. Omit undefined expectations (both parts infinite), a restriction
that is automatic for finite divergence. Negative objectives are clipped at
zero, attained by the zero test. All logarithms are natural. -/
theorem klDiv_eq_iSup_ereal (P Q : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    klDiv P Q = ⨆ (f : X → EReal) (_ : Measurable f) (_ : ∀ x, f x ≠ ⊤)
      (_ : 0 < ∫⁻ x, (f x).exp ∂Q) (_ : ∫⁻ x, (f x).exp ∂Q ≠ ⊤)
      (_ : (∫⁻ x, (f x).toENNReal ∂P) ≠ ⊤ ∨ (∫⁻ x, (-f x).toENNReal ∂P) ≠ ⊤),
      ((↑(∫⁻ x, (f x).toENNReal ∂P) : EReal) - ↑(∫⁻ x, (-f x).toENNReal ∂P) -
        ENNReal.log (∫⁻ x, (f x).exp ∂Q)).toENNReal := by
  refine le_antisymm ?_ ?_
  · rw [klDiv_eq_iSup_simple]
    refine iSup_le fun g => ?_
    have hi : Integrable g P := g.integrable_of_isFiniteMeasure
    have hj : Integrable (fun x => Real.exp (g x)) Q :=
      (g.map Real.exp).integrable_of_isFiniteMeasure
    have hp : (∫⁻ x, ENNReal.ofReal (g x) ∂P) ≠ ⊤ :=
      ((lintegral_ofReal_le_lintegral_eNorm _).trans_lt hi.hasFiniteIntegral).ne
    have hn : (∫⁻ x, ENNReal.ofReal (-g x) ∂P) ≠ ⊤ :=
      ((lintegral_ofReal_le_lintegral_eNorm _).trans_lt hi.neg.hasFiniteIntegral).ne
    have hz := ofReal_integral_eq_lintegral_ofReal hj
      (ae_of_all _ fun x => (Real.exp_pos (g x)).le)
    refine le_iSup_of_le (fun x => (g x : EReal)) (le_iSup_of_le (by fun_prop)
      (le_iSup_of_le (fun x => EReal.coe_ne_top _) ?_))
    simp only [EReal.exp_coe, ← hz, ← EReal.coe_neg,
      EReal.toENNReal_of_ne_top (EReal.coe_ne_top _), EReal.toReal_coe]
    refine le_iSup_of_le (ENNReal.ofReal_pos.mpr (integral_exp_pos hj))
      (le_iSup_of_le ENNReal.ofReal_ne_top (le_iSup_of_le (Or.inl hp) ?_))
    rw [ENNReal.log_ofReal_of_pos (integral_exp_pos hj), ← EReal.coe_ennreal_toReal hp,
      ← EReal.coe_ennreal_toReal hn, ← EReal.coe_sub, ← EReal.coe_sub,
      EReal.toENNReal_of_ne_top (EReal.coe_ne_top _), EReal.toReal_coe,
      integral_eq_lintegral_pos_part_sub_lintegral_neg_part hi]
  by_cases h : klDiv P Q = ⊤
  · rw [h]
    exact le_top
  exact iSup_le fun f => iSup_le fun hm => iSup_le fun ht => iSup_le fun hz₀ =>
    iSup_le fun hz => iSup_le fun _ => extended_test_le h hm ht hz hz₀

end Cslib.Probability
