/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
public import Mathlib.InformationTheory.KullbackLeibler.Basic
import CslibFrontier.Probability.Divergence.Density
import CslibFrontier.Tactic.ENNRealToReal
import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp

/-!
# Extended log-likelihood ratios

The positive part of a log ratio and the positive part of the reversed ratio
represent the two parts of the signed integrand wherever at least one density is finite.
Both parts vanish at a common zero. At two infinite densities both quotients are zero,
so both logarithms are negative infinity and the representation fails. The integral
comparisons below exclude that case almost everywhere. Only the data law must be
dominated by the base measure. The other laws may have singular parts.

## References

* [PolyanskiyWu2025], CUP prepublication 2024-08-16, Lemma 2.5 and Remark 2.1,
  pp. 25–26, including (2.15) for the two-law negative part.
-/

public section

namespace Cslib.Probability

open MeasureTheory InformationTheory
open scoped ENNReal

variable {α : Type*} [MeasurableSpace α]

/-- Extended logarithm of a quotient in nats, with value zero at a common zero.
For finite inputs this is (2.10) of [PolyanskiyWu2025]. -/
noncomputable def extendedLogRatio (a b : ℝ≥0∞) : EReal :=
  if a = 0 ∧ b = 0 then 0 else ENNReal.log (a / b)

/-- Evaluate the signed log ratio, including the common-zero convention of (2.10). -/
theorem extendedLogRatio_eq (a b : ℝ≥0∞) :
    extendedLogRatio a b = if a = 0 ∧ b = 0 then 0 else ENNReal.log (a / b) := by
  unfold extendedLogRatio
  rfl

/-- Exchanging arguments negates the log ratio unless both are infinite. -/
theorem extendedLogRatio_swap {a b : ℝ≥0∞} (hfin : a ≠ ⊤ ∨ b ≠ ⊤) :
    extendedLogRatio b a = -extendedLogRatio a b := by
  by_cases h : a = 0 ∧ b = 0
  · simp [extendedLogRatio, h.1, h.2]
  rw [extendedLogRatio, extendedLogRatio, ite_eq_right (mt And.symm h), ite_eq_right h,
    ← ENNReal.log_inv, ENNReal.inv_div hfin.symm (by tauto)]

/-- A positive finite intermediate density splits the log ratio away from a common zero. -/
theorem extendedLogRatio_chain {a b c : ℝ≥0∞} (h : ¬ (a = 0 ∧ b = 0))
    (hc : c ≠ 0) (hct : c ≠ ⊤) :
    extendedLogRatio a b = extendedLogRatio a c + extendedLogRatio c b := by
  simp only [extendedLogRatio, h, hc, false_and, and_false, ↓reduceIte]
  rw [← ENNReal.log_mul_add, div_eq_mul_inv c b, ← mul_assoc, ENNReal.div_mul_cancel hc hct,
    div_eq_mul_inv]

/-- Scaling the numerator by a positive finite factor adds its logarithm. -/
theorem extendedLogRatio_mul_left {a b c : ℝ≥0∞} (h : ¬ (a = 0 ∧ b = 0))
    (hc : c ≠ 0) (hct : c ≠ ⊤) :
    extendedLogRatio a b = extendedLogRatio (a * c) b - ENNReal.log c := by
  have hn : ¬ (a * c = 0 ∧ b = 0) := by simp [hc, h]
  rw [extendedLogRatio, extendedLogRatio, ite_eq_right h, ite_eq_right hn,
    div_eq_mul_inv (a * c), mul_right_comm, ← div_eq_mul_inv, ENNReal.log_mul_add,
    ENNReal.log_pos_real hc hct,
    EReal.add_sub_cancel_right]

/-- The positive part of the log density ratio in nats. The negative part is obtained
by exchanging the laws unless both densities are infinite. At a common zero both parts vanish. -/
noncomputable def logRatioPos (P Q μ : Measure α) (x : α) : ℝ≥0∞ :=
  (extendedLogRatio (P.rnDeriv μ x) (Q.rnDeriv μ x)).toENNReal

/-- Positive log likelihood from the quotient, including jointly null points. -/
theorem logRatioPos_eq (P Q μ : Measure α) (x : α) :
    logRatioPos P Q μ x = (ENNReal.log (P.rnDeriv μ x / Q.rnDeriv μ x)).toENNReal := by
  rw [logRatioPos, extendedLogRatio_eq]
  split
  · next h => simp [h.1, h.2]
  · rfl

@[fun_prop]
theorem measurable_logRatioPos (P Q μ : Measure α) : Measurable (logRatioPos P Q μ) := by
  rw [show logRatioPos P Q μ = _ from funext (logRatioPos_eq P Q μ)]
  fun_prop

variable {P Q R μ : Measure α} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
  [IsProbabilityMeasure R] [P.HaveLebesgueDecomposition μ]
  [Q.HaveLebesgueDecomposition μ] [R.HaveLebesgueDecomposition μ]

private theorem logPos_real {a b : ℝ≥0∞} (ha : a ≠ ⊤) (hb : b ≠ ⊤) (h : b = 0 → a = 0) :
    (ENNReal.log (a / b)).toENNReal = ENNReal.ofReal (Real.log (a.toReal / b.toReal)) := by
  rcases eq_or_ne a 0 with rfl | ha₀
  · simp
  have hb₀ := mt h ha₀
  rw [ENNReal.log_pos_real (by simp [ha₀, hb]) (ENNReal.div_ne_top ha hb₀),
    ENNReal.toReal_div, EReal.real_coe_toENNReal]

omit [IsProbabilityMeasure P] in
private theorem negPart_eq (hp : P ≪ μ) (Q : Measure α) [IsProbabilityMeasure Q] :
    ∫⁻ x, logRatioPos Q P μ x ∂P = ∫⁻ x, ENNReal.ofReal (-((P.rnDeriv μ x).toReal *
      Real.log ((P.rnDeriv μ x).toReal / (Q.rnDeriv μ x).toReal))) ∂μ := by
  rw [← lintegral_rnDeriv_mul hp (measurable_logRatioPos _ _ _).aemeasurable]
  apply lintegral_congr_ae
  filter_upwards [Measure.rnDeriv_ne_top Q μ] with x hb
  rcases eq_or_ne (P.rnDeriv μ x) ⊤ with ha | ha
  · simp [logRatioPos_eq, ha]
  rcases eq_or_ne (P.rnDeriv μ x) 0 with h | h
  · simp [h]
  rw [logRatioPos_eq, logPos_real hb ha (fun hz => (h hz).elim), ← inv_div, Real.log_inv,
    ← mul_neg, ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal ha]

omit [IsProbabilityMeasure P] in
/-- The negative part has expectation at most `1/e` nat even without absolute continuity
of the data law relative to the reference. -/
theorem lintegral_logRatioPos_reverse_le_exp_neg_one (hp : P ≪ μ) (Q : Measure α)
    [IsProbabilityMeasure Q] :
    (∫⁻ x, logRatioPos Q P μ x ∂P) ≤ ENNReal.ofReal (Real.exp (-1)) := by
  rw [negPart_eq hp Q]
  exact lintegral_neg_logRatio_le_exp_neg_one P Q μ

/-- The positive log-likelihood integral equals divergence plus the finite negative
part, including when absolute continuity fails. -/
theorem lintegral_logRatioPos_eq (hp : P ≪ μ) :
    ∫⁻ x, logRatioPos P Q μ x ∂P = klDiv P Q + ∫⁻ x, logRatioPos Q P μ x ∂P := by
  classical
  by_cases h : P ≪ Q
  · have hzero := (absolutelyContinuous_iff_rnDeriv_zero (Q := Q) hp).mp h
    have hs : klDiv P Q =
        (∫⁻ x, logRatioPos P Q μ x ∂P) - ∫⁻ x, logRatioPos Q P μ x ∂P := by
      rw [klDiv_eq_lintegral_logRatio hp, ite_eq_left h, negPart_eq hp Q,
        ← lintegral_rnDeriv_mul hp (measurable_logRatioPos _ _ _).aemeasurable]
      congr 1
      apply lintegral_congr_ae
      filter_upwards [Measure.rnDeriv_ne_top P μ, Measure.rnDeriv_ne_top Q μ, hzero]
        with x ha hb hz
      rw [logRatioPos_eq, logPos_real ha hb hz, ENNReal.ofReal_mul ENNReal.toReal_nonneg,
        ENNReal.ofReal_toReal ha]
    rcases eq_or_ne (klDiv P Q) 0 with hz | hz
    · rw [hz, zero_add, klDiv_eq_zero_iff.mp hz]
    · rw [hs, tsub_add_cancel_of_le (lt_of_not_ge (mt tsub_eq_zero_of_le (hs ▸ hz))).le]
  · rw [klDiv_of_not_ac h, top_add]
    by_contra hfin
    have ht := ae_lt_top (measurable_logRatioPos _ _ _) hfin
    generalize hfun : logRatioPos P Q μ = f at ht
    rw [← Measure.withDensity_rnDeriv_eq P μ hp,
      ae_withDensity_iff (Measure.measurable_rnDeriv _ _)] at ht
    rw [← hfun] at ht
    apply h
    refine (absolutelyContinuous_iff_rnDeriv_zero (Q := Q) hp).mpr ?_
    filter_upwards [ht] with x hx hz
    by_contra hn
    simpa [logRatioPos_eq, hz, ENNReal.div_zero hn] using hx hn

private theorem logPos_cycle {a b c : ℝ≥0∞} (ha : a ≠ ⊤) (hb : b ≠ ⊤) (hc : c ≠ ⊤)
    (ha₀ : a ≠ 0) :
    (ENNReal.log (c / b)).toENNReal + (ENNReal.log (a / c)).toENNReal +
        (ENNReal.log (b / a)).toENNReal =
      (ENNReal.log (b / c)).toENNReal + (ENNReal.log (a / b)).toENNReal +
        (ENNReal.log (c / a)).toENNReal := by
  rcases eq_or_ne b 0 with rfl | hb₀
  · rcases eq_or_ne c 0 with rfl | hc₀
    · rfl
    · simp [ENNReal.div_zero ha₀, ENNReal.div_zero hc₀]
  rcases eq_or_ne c 0 with rfl | hc₀
  · simp [ENNReal.div_zero ha₀, ENNReal.div_zero hb₀]
  have hx := (ENNReal.toReal_pos ha₀ ha).ne'
  have hy := (ENNReal.toReal_pos hb₀ hb).ne'
  have hz := (ENNReal.toReal_pos hc₀ hc).ne'
  simp only [logPos_real ha hb (by simp [hb₀]), logPos_real hb ha (by simp [ha₀]),
    logPos_real ha hc (by simp [hc₀]), logPos_real hc ha (by simp [ha₀]),
    logPos_real hb hc (by simp [hc₀]), logPos_real hc hb (by simp [hb₀])]
  ennreal_to_real
  simp only [ENNReal.toReal_ofReal',
    Real.log_div hx hy, Real.log_div hy hx, Real.log_div hx hz, Real.log_div hz hx,
    Real.log_div hy hz, Real.log_div hz hy]
  grind

omit [Q.HaveLebesgueDecomposition μ] in
private theorem lintegral_reverse_ne_top (hp : P ≪ μ)
    (h : klDiv P R ≠ ⊤) : ∫⁻ x, logRatioPos Q R μ x ∂P ≠ ⊤ := by
  have hbound : (∫⁻ x, logRatioPos Q R μ x ∂P) ≤
      ∫⁻ x, logRatioPos Q P μ x + logRatioPos P R μ x ∂P := by
    apply lintegral_mono_ae
    filter_upwards [Measure.rnDeriv_pos hp, hp.ae_le (Measure.rnDeriv_ne_top P μ),
      hp.ae_le (Measure.rnDeriv_ne_top Q μ), hp.ae_le (Measure.rnDeriv_ne_top R μ)]
      with x ha₀ ha hb hc
    simp only [logRatioPos_eq]
    rcases eq_or_ne (R.rnDeriv μ x) 0 with hz | hz
    · simp [hz, ENNReal.div_zero ha₀.ne']
    rcases eq_or_ne (Q.rnDeriv μ x) 0 with hw | hw
    · simp [hw]
    rw [logPos_real hb hc (by simp [hz]), logPos_real hb ha (by simp [ha₀.ne']),
      logPos_real ha hc (by simp [hz])]
    have hp' := (ENNReal.toReal_pos ha₀.ne' ha).ne'
    have hq' := (ENNReal.toReal_pos hw hb).ne'
    have hr' := (ENNReal.toReal_pos hz hc).ne'
    rw [Real.log_div hq' hr', Real.log_div hq' hp', Real.log_div hp' hr',
      ← sub_add_sub_cancel _ (Real.log (P.rnDeriv μ x).toReal) (Real.log (R.rnDeriv μ x).toReal)]
    exact ENNReal.ofReal_add_le
  rw [lintegral_add_left (measurable_logRatioPos _ _ _),
    lintegral_logRatioPos_eq (Q := R) hp] at hbound
  exact ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr
    ⟨ne_top_of_le_ne_top ENNReal.ofReal_ne_top (lintegral_logRatioPos_reverse_le_exp_neg_one hp Q),
      ENNReal.add_ne_top.mpr ⟨h, ne_top_of_le_ne_top ENNReal.ofReal_ne_top
        (lintegral_logRatioPos_reverse_le_exp_neg_one hp R)⟩⟩) hbound

/-- Expected log density ratio as a difference of divergences, (2.11).
The disjunction ensures that the signed expectation is defined. The equality is
cross-added so that neither subtraction can discard a negative value. -/
theorem lintegral_logRatioPos_difference (hp : P ≪ μ)
    (h : klDiv P Q ≠ ⊤ ∨ klDiv P R ≠ ⊤) :
    ((∫⁻ x, logRatioPos R Q μ x ∂P) ≠ ⊤ ∨ (∫⁻ x, logRatioPos Q R μ x ∂P) ≠ ⊤) ∧
    (∫⁻ x, logRatioPos R Q μ x ∂P) + klDiv P R =
      (∫⁻ x, logRatioPos Q R μ x ∂P) + klDiv P Q := by
  refine ⟨h.imp (lintegral_reverse_ne_top (Q := R) hp)
    (lintegral_reverse_ne_top (Q := Q) hp), ?_⟩
  have hc : (fun x => logRatioPos R Q μ x + logRatioPos P R μ x + logRatioPos Q P μ x)
      =ᵐ[P] fun x => logRatioPos Q R μ x + logRatioPos P Q μ x + logRatioPos R P μ x := by
    filter_upwards [Measure.rnDeriv_pos hp, hp.ae_le (Measure.rnDeriv_ne_top P μ),
      hp.ae_le (Measure.rnDeriv_ne_top Q μ), hp.ae_le (Measure.rnDeriv_ne_top R μ)]
      with x ha₀ ha hb hc
    simp only [logRatioPos_eq]
    exact logPos_cycle ha hb hc ha₀.ne'
  have he := lintegral_congr_ae hc
  rw [lintegral_add_right _ (measurable_logRatioPos _ _ _),
    lintegral_add_left (measurable_logRatioPos _ _ _),
    lintegral_add_right _ (measurable_logRatioPos _ _ _),
    lintegral_add_left (measurable_logRatioPos _ _ _),
    lintegral_logRatioPos_eq (Q := R) hp, lintegral_logRatioPos_eq (Q := Q) hp,
    ← add_assoc, ← add_assoc, add_right_comm _ (∫⁻ x, logRatioPos R P μ x ∂P)] at he
  exact (ENNReal.add_left_inj (ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    (lintegral_logRatioPos_reverse_le_exp_neg_one hp Q))).mp
      ((ENNReal.add_left_inj (ne_top_of_le_ne_top ENNReal.ofReal_ne_top
        (lintegral_logRatioPos_reverse_le_exp_neg_one hp R))).mp he)

end Cslib.Probability
