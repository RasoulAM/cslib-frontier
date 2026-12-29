/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
import CslibFrontier.Foundations.MeasureTheory.Integral.Hellinger
import CslibFrontier.Foundations.Probability.Gaussian.LipschitzConcentration
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Tactic.Linarith

/-!
# Comparing a standard Gaussian with its dilation

The mass of an event changes by at most `√d * |a - 1|` under scaling by any real
factor `a` in dimension `d`. For positive factors, the geometric mean of the Lebesgue
densities is a multiple of another Gaussian density. The Hellinger affinity bound
then controls the change in mass, using a common measurable hull for both integrals.
-/

public section

open MeasureTheory ProbabilityTheory Real Module Set
open scoped Pointwise RealInnerProductSpace

namespace Cslib.ForMathlib.ProbabilityTheory

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

private noncomputable def density (a : ℝ) (x : E) : ℝ :=
  a ^ finrank ℝ E * (exp (-‖a • x‖ ^ 2 / 2) / √(2 * π) ^ finrank ℝ E)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem density_nonneg {a : ℝ} (ha : 0 < a) (x : E) : 0 ≤ density a x := by
  unfold density
  positivity

private theorem integral_density {a : ℝ} (ha : 0 < a) (s : Set E) :
    ∫ x in s, density a x = (stdGaussian E).real (a • s) := by
  let p := fun x : E => exp (-‖x‖ ^ 2 / 2) / √(2 * π) ^ finrank ℝ E
  change (∫ x in s, a ^ finrank ℝ E * p (a • x)) = _
  rw [integral_const_mul, Measure.setIntegral_comp_smul_of_pos volume p s ha, smul_eq_mul,
    mul_inv_cancel_left₀ (by positivity : a ^ finrank ℝ E ≠ 0)]
  have hr : (∫ _ in a • s, (1 : ℝ) ∂stdGaussian E) = (stdGaussian E).real (a • s) := by
    rw [setIntegral_const, smul_eq_mul, mul_one]
  rw [← hr, stdGaussian_eq_withDensity, setIntegral_withDensity_eq_setIntegral_toReal_smul'
    _ (by fun_prop) (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  refine .of_forall fun x => ?_
  change p x = (ENNReal.ofReal (p x)).toReal • (1 : ℝ)
  rw [ENNReal.toReal_ofReal (by unfold p; positivity), smul_eq_mul, mul_one]

private theorem integral_density_univ {a : ℝ} (ha : 0 < a) :
    ∫ x : E, density a x = 1 := by
  simpa only [setIntegral_univ, smul_set_univ₀ ha.ne', probReal_univ] using
    integral_density ha (univ : Set E)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem density_geometric_mean {a b c : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hb₂ : b ^ 2 = (1 + a ^ 2) / 2) (hc : c ^ 2 = a / b ^ 2) (x : E) :
    (c ^ finrank ℝ E * density b x) ^ 2 = density a x * density 1 x := by
  have he : exp (-‖b • x‖ ^ 2 / 2) ^ 2 =
      exp (-‖a • x‖ ^ 2 / 2) * exp (-‖x‖ ^ 2 / 2) := by
    rw [sq, ← exp_add, ← exp_add, norm_smul, norm_smul, Real.norm_of_nonneg ha.le,
      Real.norm_of_nonneg hb.le, mul_pow, mul_pow, hb₂]
    ring_nf
  unfold density
  have hpow : (c ^ finrank ℝ E) ^ 2 * (b ^ finrank ℝ E) ^ 2 = a ^ finrank ℝ E := by
    rw [← mul_pow, ← mul_pow, ← pow_mul, mul_comm _ 2, pow_mul, mul_pow, hc,
      div_mul_cancel₀ _ (by positivity : b ^ 2 ≠ 0)]
  rw [mul_pow, mul_pow, div_pow, he, ← mul_assoc, hpow, one_smul, one_pow]
  ring

/-- The Gaussian probability of an event changes by at most `√d |a - 1|` under a
scaling by any real factor `a` in dimension `d`. -/
theorem abs_measureReal_stdGaussian_smul_sub_le (a : ℝ) (s : Set E) :
    |(stdGaussian E).real (a • s) - (stdGaussian E).real s| ≤
      √(finrank ℝ E) * |a - 1| := by
  rcases le_or_gt a 0 with ha | ha
  · rcases subsingleton_or_nontrivial E with h | h
    · have he : a • s = s := by
        change (fun x : E => a • x) '' s = s
        rw [show (fun x : E => a • x) = id from funext fun _ => Subsingleton.elim _ _, image_id]
      rw [he, sub_self, abs_zero]
      positivity
    have hd : (1 : ℝ) ≤ finrank ℝ E := by exact_mod_cast Module.finrank_pos (R := ℝ) (M := E)
    refine le_trans (b := (1 : ℝ)) ?_ (one_le_mul_of_one_le_of_one_le
      (Real.one_le_sqrt.mpr hd) (by linarith [neg_le_abs (a - 1)]))
    exact abs_sub_le_iff.mpr ⟨sub_le_self _ measureReal_nonneg |>.trans measureReal_le_one,
      sub_le_self _ measureReal_nonneg |>.trans measureReal_le_one⟩
  let b := √((1 + a ^ 2) / 2)
  have hb : 0 < b := by unfold b; positivity
  have hb₂ : b ^ 2 = (1 + a ^ 2) / 2 := sq_sqrt (by positivity)
  let c := √(a / b ^ 2)
  have hc : 0 ≤ c := sqrt_nonneg _
  have hc₂ : c ^ 2 = a / b ^ 2 := sq_sqrt (by positivity)
  let d := finrank ℝ E
  have h := Cslib.Probability.sq_setIntegral_sub_le_of_affinity
    (density_nonneg ha) (density_nonneg one_pos)
    (integral_density_univ ha) (integral_density_univ one_pos) (measurableSet_toMeasurable volume s)
  have hmean (x : E) : √(density a x) * √(density 1 x) = c ^ d * density b x := by
    rw [← sqrt_mul (density_nonneg ha x), ← density_geometric_mean ha hb hb₂ hc₂,
      sqrt_sq (mul_nonneg (by positivity) (density_nonneg hb x))]
  simp only [Measure.restrict_toMeasurable_of_sfinite, hmean] at h
  rw [integral_density ha, integral_density one_pos, one_smul, integral_const_mul,
    integral_density_univ hb, mul_one, ← pow_mul, mul_comm d, pow_mul] at h
  have hl : 1 - c ^ 2 ≤ (a - 1) ^ 2 := by
    rw [hc₂, hb₂, show 1 - a / ((1 + a ^ 2) / 2) = (a - 1) ^ 2 / (1 + a ^ 2) by
      field_simp; ring]
    exact div_le_self (sq_nonneg _) (le_add_of_nonneg_right (sq_nonneg _))
  have hp := one_add_mul_le_pow (show -2 ≤ c ^ 2 - 1 by nlinarith) d
  rw [add_sub_cancel] at hp
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs, mul_pow, sq_sqrt (by positivity), sq_abs]
  exact h.trans (by linarith [mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α := ℝ) d)])

/-- Translating a set by `u` loses at most a factor `exp R` in Gaussian mass if
`⟪u,x⟫ + ‖u‖²/2 ≤ R` throughout the set. -/
theorem measureReal_stdGaussian_le_exp_mul_image_add (u : E) {s : Set E}
    {R : ℝ} (hr : ∀ x ∈ s, ⟪u, x⟫ + ‖u‖ ^ 2 / 2 ≤ R) :
    (stdGaussian E).real s ≤ exp R * (stdGaussian E).real ((u + ·) '' s) := by
  have hm := measurePreserving_add_left (volume : Measure E) u
  have he := hm.setIntegral_preimage_emb (MeasurableEquiv.addLeft u).measurableEmbedding
    (density 1) ((u + ·) '' s)
  rw [preimage_image_eq _ (add_right_injective u)] at he
  have hi : Integrable (density 1 : E → ℝ) :=
    Integrable.of_integral_ne_zero ((integral_density_univ one_pos).trans_ne one_ne_zero)
  have h (A : Set E) : (stdGaussian E).real A = ∫ x in A, density 1 x := by
    simpa only [one_smul] using (integral_density one_pos A).symm
  rw [h, h, ← he, ← integral_const_mul]
  apply integral_mono_ae hi.integrableOn
    (((hm.integrable_comp_of_integrable hi).const_mul _).integrableOn)
  have hle : ∀ᵐ x ∂(volume.restrict s), ⟪u, x⟫ + ‖u‖ ^ 2 / 2 ≤ R :=
    (ae_restrict_iff (isClosed_le (by fun_prop) continuous_const).measurableSet).mpr
      (Filter.Eventually.of_forall hr)
  filter_upwards [hle] with x hx
  simp only [Function.comp_apply, density, one_smul, one_pow, one_mul, ← mul_div_assoc, ← exp_add]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [exp_le_exp, norm_add_sq_real]
  linarith

end Cslib.ForMathlib.ProbabilityTheory
