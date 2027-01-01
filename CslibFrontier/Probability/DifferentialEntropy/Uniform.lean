/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Analysis.DifferentialEntropy
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
import Mathlib.Analysis.Convex.Integral

/-!
# Uniform densities maximize differential entropy

Strict Jensen on a support of positive finite measure gives the bound and identifies
the unique maximizing density up to almost-everywhere equality.

## References

* [PolyanskiyWu2025], CUP prepublication 2024-08-16, Theorem 2.7(a), p. 27.
-/

public section

namespace Cslib.Probability

open MeasureTheory Real Cslib.ForMathlib.Analysis
open scoped ENNReal

/-- Among densities supported on a set of positive finite measure, the uniform density
uniquely attains the logarithmic bound. Entropy is finite and measured in nats. -/
private theorem diffEntropy_le_log_measureReal {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {s : Set α} {f : α → ℝ} (hs₀ : μ s ≠ 0) (hs : μ s ≠ ⊤)
    (hf : 0 ≤ᵐ[μ] f) (h₁ : ∫ x, f x ∂μ = 1) (hsupp : ∀ᵐ x ∂μ, x ∉ s → f x = 0)
    (hi : Integrable (negMulLog ∘ f) μ) :
    diffEntropy μ f ≤ log (μ.real s) ∧
      (diffEntropy μ f = log (μ.real s) ↔ f =ᵐ[μ.restrict s] fun _ => (μ.real s)⁻¹) := by
  have hm : 0 < μ.real s := ENNReal.toReal_pos hs₀ hs
  have hfi : Integrable f μ := Integrable.of_integral_ne_zero (by rw [h₁]; norm_num)
  have he : diffEntropy μ f = ∫ x in s, negMulLog (f x) ∂μ := by
    apply Eq.symm
    refine setIntegral_eq_integral_of_ae_compl_eq_zero ?_
    filter_upwards [hsupp] with x hx hxs
    simp [hx hxs]
  have hu (h : f =ᵐ[μ.restrict s] fun _ => (μ.real s)⁻¹) :
      diffEntropy μ f = log (μ.real s) := by
    rw [he, integral_congr_ae (h.mono fun _ hx => congrArg negMulLog hx),
      setIntegral_const, smul_eq_mul]
    simp only [negMulLog_def, log_inv]
    field_simp
  let : IsFiniteMeasure (μ.restrict s) := ⟨by simp [hs.lt_top]⟩
  have ha : ⨍ x in s, f x ∂μ = (μ.real s)⁻¹ := by
    rw [setAverage_eq, setIntegral_eq_integral_of_ae_compl_eq_zero hsupp, h₁, smul_eq_mul, mul_one]
  have hj := strictConcaveOn_negMulLog.ae_eq_const_or_lt_map_average
    (μ := μ.restrict s) (f := f)
    continuous_negMulLog.continuousOn isClosed_Ici (ae_restrict_of_ae hf)
    hfi.restrict hi.restrict
  rw [ha] at hj
  rcases hj with h | h
  · exact ⟨(hu h).le, iff_of_true (hu h) h⟩
  · rw [setAverage_eq, ← he, smul_eq_mul] at h
    simp only [negMulLog_def, log_inv, neg_mul_neg] at h
    have hlt := lt_of_mul_lt_mul_left h (inv_nonneg.mpr hm.le)
    exact ⟨hlt.le, ⟨fun heq => (hlt.ne heq).elim, hu⟩⟩

/-- A finite differential entropy is bounded by the log measure of any support.
Equality requires finite volume and the uniform density. Normalization excludes
a support of measure zero. -/
theorem diffEntropy_le_log_measure {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {s : Set α} {f : α → ℝ} (hf : 0 ≤ᵐ[μ] f) (h₁ : ∫ x, f x ∂μ = 1)
    (hsupp : ∀ᵐ x ∂μ, x ∉ s → f x = 0) (hi : Integrable (negMulLog ∘ f) μ) :
    (diffEntropy μ f : EReal) ≤ (μ s).log ∧
      ((diffEntropy μ f : EReal) = (μ s).log ↔
        μ s ≠ ⊤ ∧ f =ᵐ[μ.restrict s] fun _ => (μ.real s)⁻¹) := by
  have h₀ : μ s ≠ 0 := by
    intro hz
    rw [← setIntegral_eq_integral_of_ae_compl_eq_zero hsupp,
      Measure.restrict_eq_zero.mpr hz] at h₁
    simp at h₁
  rcases eq_or_ne (μ s) ⊤ with ht | ht
  · simp [ht]
  · rw [ENNReal.log_pos_real h₀ ht]
    simpa only [ht, ne_eq, not_false_eq_true, true_and, EReal.coe_le_coe_iff,
      EReal.coe_eq_coe_iff, measureReal_def] using
        diffEntropy_le_log_measureReal h₀ ht hf h₁ hsupp hi

end Cslib.Probability
