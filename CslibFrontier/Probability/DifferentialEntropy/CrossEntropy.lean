/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Probability.DifferentialEntropy.Extended
public import Mathlib.InformationTheory.KullbackLeibler.Basic

/-!
# Differential entropy and a reference density

Finite expected absolute log loss under a dominating probability law ensures that
differential entropy exists. Its value is the expected loss minus divergence,
including the possible value negative infinity.
-/

public section

namespace Cslib.Probability

open MeasureTheory InformationTheory Real
open scoped ENNReal

variable {α : Type*} [MeasurableSpace α] {P Q μ : Measure α}
  [IsProbabilityMeasure P] [IsProbabilityMeasure Q] [SigmaFinite μ]

omit [IsProbabilityMeasure P] in
private theorem ofReal_integral_part_ne_top {f : α → ℝ} (hf : Measurable f) :
    (∫⁻ x, ENNReal.ofReal (f x) ∂P) ≠ ⊤ ↔ Integrable (fun x => max (f x) 0) P := by
  rw [← lintegral_ofReal_ne_top_iff_integrable (f := fun x => max (f x) 0) (by fun_prop)
    (Filter.Eventually.of_forall fun _ => le_max_right _ _)]
  simp

/-- Entropy in nats as a difference of expected log loss and divergence.
Integrability is required only for the reference log density, so the result
includes sources of entropy negative infinity. -/
theorem extendedDiffEntropy_eq_sub_klDiv (hp : P ≪ Q) (hq : Q ≪ μ)
    (hi : Integrable (llr Q μ) P) :
    extendedDiffEntropy P μ =
      some ((-(∫ x, llr Q μ x ∂P) : ℝ) - (klDiv P Q : EReal)) := by
  have h := hp.trans hq
  have he : llr P μ =ᵐ[P] fun x => llr P Q x + llr Q μ x := by
    filter_upwards [h.ae_le (Measure.rnDeriv_mul_rnDeriv (κ := μ) hp),
      Measure.rnDeriv_pos hp, hp.ae_le (Measure.rnDeriv_ne_top P Q),
      hp.ae_le (Measure.rnDeriv_pos hq), h.ae_le (Measure.rnDeriv_ne_top Q μ)]
      with x hx ha hb hc hd
    rw [llr, ← hx, Pi.mul_apply, ENNReal.toReal_mul,
      log_mul (ENNReal.toReal_pos ha.ne' hb).ne' (ENNReal.toReal_pos hc.ne' hd).ne']
    rfl
  by_cases hk : klDiv P Q ≠ ⊤
  · have hik := (klDiv_ne_top_iff.mp hk).2
    have hip : Integrable (llr P μ) P := (hik.add hi).congr he.symm
    have hi' : Integrable (fun x => Real.negMulLog (P.rnDeriv μ x).toReal) μ := by
      have hi'' := (integrable_toReal_rnDeriv_mul_iff h).mpr hip.neg
      simpa only [llr, Pi.neg_apply, negMulLog_def, neg_mul, mul_neg] using hi''
    rw [extendedDiffEntropy_eq_diffEntropy h hi', diffEntropy_eq_neg_log h, integral_neg,
      ← EReal.coe_ennreal_toReal hk, toReal_klDiv_of_measure_eq hp (by simp), ← EReal.coe_sub]
    change some ((-(∫ x, llr P μ x ∂P) : ℝ) : EReal) = _
    rw [integral_congr_ae he, integral_add hik hi, neg_add, add_comm, sub_eq_add_neg]
  · have hrev : Integrable (fun x => (Q.rnDeriv P x).toReal) P :=
      integrableOn_univ.mp (Measure.integrableOn_toReal_rnDeriv (measure_ne_top Q _))
    have hn : Integrable (fun x => max (-llr P μ x) 0) P := by
      refine (hrev.add hi.abs).mono' (by fun_prop) ?_
      filter_upwards [he, exp_neg_llr hp] with x hx hy
      rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _), hx, Pi.add_apply, ← hy]
      exact max_le (by linarith [add_one_le_exp (-llr P Q x), neg_le_abs (llr Q μ x)])
        (by positivity)
    have hpos : (∫⁻ x, ENNReal.ofReal (llr P μ x) ∂P) = ⊤ := by
      by_contra hfin
      have hi₁ := (ofReal_integral_part_ne_top (measurable_llr P μ)).mp hfin
      have hip : Integrable (llr P μ) P := (hi₁.sub hn).congr (Filter.Eventually.of_forall
        fun x => by simp only [Pi.sub_apply]; grind)
      apply hk
      exact klDiv_ne_top hp ((hip.sub hi).congr (he.mono fun x hx => by
        simp only [Pi.sub_apply, hx, add_sub_cancel_right]))
    have hneg := (ofReal_integral_part_ne_top (P := P) (f := fun x => -llr P μ x)
      (by fun_prop)).mpr hn
    rw [extendedDiffEntropy_eq_expectation h, not_ne_iff.mp hk, EReal.coe_ennreal_top,
      EReal.sub_top]
    simp only [llr] at hpos hneg
    simp [hpos, hneg]

end Cslib.Probability
