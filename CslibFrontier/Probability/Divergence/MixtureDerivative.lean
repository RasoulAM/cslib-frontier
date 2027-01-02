/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Probability.Divergence.ChiSquareDensity
public import Mathlib.InformationTheory.KullbackLeibler.Basic
import CslibFrontier.Probability.FDivergence.Generators
import Mathlib.Analysis.Calculus.LHopital
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Decomposition.IntegralRNDeriv

/-!
# Right derivatives of divergence along a mixture

The forward derivative vanishes at the reference law for finite divergence.
In the reverse direction the derivative measures the missing mass of the
Radon–Nikodym density. The forward second-order limit is half the
Pearson χ²-divergence. Fatou’s lemma handles infinite values.

## References

* [PolyanskiyWu2025], CUP prepublication 2024-08-16, Propositions 2.20–2.21 and
  Remark 2.2, pp. 36–38.
-/

public section

namespace Cslib.Probability

open MeasureTheory InformationTheory Filter Real Set
open scoped ENNReal Topology

variable {α : Type*} [MeasurableSpace α] {P Q : Measure α}
  [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

/-- The mixture with weight `t` on `P` and weight `1 - t` on `Q` for `0 ≤ t ≤ 1`.
Outside this interval negative weights are truncated to zero. -/
noncomputable def lawMix (P Q : Measure α) (t : ℝ) : Measure α :=
  ENNReal.ofReal t • P + ENNReal.ofReal (1 - t) • Q

private theorem lawMix_prob (P Q : Measure α) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : IsProbabilityMeasure (lawMix P Q t) where
  measure_univ := by
    simp [lawMix, ← ENNReal.ofReal_add ht.1 (sub_nonneg.mpr ht.2)]

private theorem density_lawMix (P Q : Measure α) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ∀ᵐ x ∂Q, ((lawMix P Q t).rnDeriv Q x).toReal =
      t * (P.rnDeriv Q x).toReal + (1 - t) := by
  have := Measure.smul_finite P (ENNReal.ofReal_ne_top (r := t))
  have := Measure.smul_finite Q (ENNReal.ofReal_ne_top (r := 1 - t))
  filter_upwards [Measure.rnDeriv_add (ENNReal.ofReal t • P) (ENNReal.ofReal (1 - t) • Q) Q,
    Measure.rnDeriv_smul_left_of_ne_top P Q (ENNReal.ofReal_ne_top (r := t)),
    Measure.rnDeriv_smul_left_of_ne_top Q Q (ENNReal.ofReal_ne_top (r := 1 - t)),
    Measure.rnDeriv_self Q, Measure.rnDeriv_ne_top P Q] with x ha hp hq he hn
  rw [lawMix, ha, Pi.add_apply, hp, hq, Pi.smul_apply, Pi.smul_apply, smul_eq_mul,
    smul_eq_mul, he, mul_one, ENNReal.toReal_add (by finiteness) (by finiteness),
    ENNReal.toReal_mul, ENNReal.toReal_ofReal ht.1, ENNReal.toReal_ofReal (sub_nonneg.mpr ht.2)]

private theorem klFun_mix_le {t u : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hu : 0 ≤ u) :
    klFun (t * u + (1 - t)) ≤ t * klFun u := by
  simpa only [smul_eq_mul, mul_one, klFun_one, mul_zero, add_zero] using
    convexOn_klFun.2 (show u ∈ Ici 0 from hu) (show (1 : ℝ) ∈ Ici 0 from zero_le_one)
      ht.1 (sub_nonneg.mpr ht.2) (by ring)

/-- Finiteness along the forward segment, so real conversion preserves divergence. -/
theorem klDiv_lawMix_left_ne_top (h : klDiv P Q ≠ ⊤) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    klDiv (lawMix P Q t) Q ≠ ⊤ := by
  have := lawMix_prob P Q ht
  obtain ⟨ha, hi⟩ := klDiv_ne_top_iff.mp h
  have hm : lawMix P Q t ≪ Q :=
    (ha.smul_left _).add_left (Measure.AbsolutelyContinuous.rfl.smul_left _)
  refine klDiv_ne_top hm ((integrable_klFun_rnDeriv_iff hm).mp ?_)
  apply (((integrable_klFun_rnDeriv_iff ha).mpr hi).const_mul t).mono' (by
    apply Measurable.aestronglyMeasurable; fun_prop)
  filter_upwards [density_lawMix P Q ht] with x hx
  rw [Real.norm_eq_abs, abs_of_nonneg (klFun_nonneg ENNReal.toReal_nonneg), hx]
  exact klFun_mix_le ht ENNReal.toReal_nonneg

private theorem deriv_integral_mix {Q : Measure α} {u bound : α → ℝ} (hu : Measurable u)
    {g : ℝ → ℝ} (hg : Measurable g) {c : ℝ} (hd : HasDerivAt g c 1) (hg1 : g 1 = 0)
    (hi : Integrable bound Q)
    (hb : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ᵐ x ∂Q, |g (t * u x + (1 - t))| ≤ t * bound x)
    {F : ℝ → ℝ} (h0 : F 0 = 0)
    (he : ∀ᶠ t in 𝓝[>] (0 : ℝ), F t = ∫ x, g (t * u x + (1 - t)) ∂Q) :
    HasDerivWithinAt F (∫ x, (u x - 1) * c ∂Q) (Ici 0) 0 := by
  let G := fun (t : ℝ) x => g (t * u x + (1 - t)) / t
  have ht : Tendsto (fun t => ∫ x, G t x ∂Q) (𝓝[>] 0) (𝓝 (∫ x, (u x - 1) * c ∂Q)) := by
    refine tendsto_integral_filter_of_dominated_convergence bound
      (Eventually.of_forall fun t => ?_) ?_ hi (Eventually.of_forall fun x => ?_)
    · apply Measurable.aestronglyMeasurable
      exact (hg.comp ((measurable_const.mul hu).add measurable_const)).div_const t
    · filter_upwards [hb, self_mem_nhdsWithin] with t h ht
      filter_upwards [h] with x hx
      have ht' : 0 < t := ht
      unfold G
      rw [Real.norm_eq_abs, abs_div, abs_of_pos ht', div_le_iff₀ ht', mul_comm (bound x)]
      exact hx
    · have hd' : HasDerivAt (fun t => t * u x + (1 - t)) (u x - 1) 0 := by
        simpa [sub_eq_add_neg] using! (((hasDerivAt_id' (0 : ℝ)).mul_const (u x)).add
          ((hasDerivAt_id' (0 : ℝ)).const_sub 1))
      have hd'' : HasDerivAt g c (0 * u x + (1 - 0)) := by simpa using hd
      simpa [G, Function.comp_def, hg1, div_eq_inv_mul, mul_comm] using
        (hd''.comp 0 hd').tendsto_slope_zero_right
  rw [hasDerivWithinAt_iff_tendsto_slope, show Ici (0 : ℝ) \ {0} = Ioi 0 by
    ext; simp]
  refine ht.congr' ?_
  filter_upwards [he] with t h
  simp only [G, integral_div, slope_def_field, h0, sub_zero, h]

/-- The right derivative of forward KL vanishes for finite initial divergence.
See `klDiv_lawMix_left_ne_top` for finiteness on the segment. -/
theorem hasDerivWithinAt_klDiv_lawMix_left (h : klDiv P Q ≠ ⊤) :
    HasDerivWithinAt (fun t => (klDiv (lawMix P Q t) Q).toReal) 0 (Ici 0) 0 := by
  obtain ⟨ha, hi⟩ := klDiv_ne_top_iff.mp h
  have hd : HasDerivAt klFun 0 1 := by simpa using hasDerivAt_klFun one_ne_zero
  have ht : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Icc (0 : ℝ) 1 :=
    Icc_mem_nhdsGT zero_lt_one
  have hlim := deriv_integral_mix (Q := Q) (u := fun x => (P.rnDeriv Q x).toReal)
    (by fun_prop) measurable_klFun hd klFun_one ((integrable_klFun_rnDeriv_iff ha).mpr hi)
    (F := fun t => (klDiv (lawMix P Q t) Q).toReal)
  simp only [mul_zero, integral_zero] at hlim
  apply hlim
  · filter_upwards [ht] with t ht
    apply Eventually.of_forall
    intro x
    rw [abs_of_nonneg (klFun_nonneg (add_nonneg (mul_nonneg ht.1 ENNReal.toReal_nonneg)
      (sub_nonneg.mpr ht.2)))]
    exact klFun_mix_le ht ENNReal.toReal_nonneg
  · simp [lawMix]
  · filter_upwards [ht] with t ht
    have := lawMix_prob P Q ht
    rw [toReal_klDiv_eq_integral_klFun (klDiv_ne_top_iff.mp (klDiv_lawMix_left_ne_top h ht)).1]
    exact integral_congr_ae ((density_lawMix P Q ht).mono fun x hx => congrArg klFun hx)

private theorem abs_log_mix_le {t u : ℝ} (ht : t ∈ Icc (0 : ℝ) (1 / 2)) (hu : 0 ≤ u) :
    |log (t * u + (1 - t))| ≤ t * (u + 2) := by
  have h := mul_nonneg ht.1 hu
  have ht' := ht.2
  have hp : 0 < 1 - t := by linarith
  refine abs_le.mpr ⟨?_, ?_⟩
  · have hi : (1 - t)⁻¹ ≤ 1 + 2 * t := by
      rw [inv_le_iff_one_le_mul₀ hp]
      nlinarith [mul_nonneg ht.1 (sub_nonneg.mpr ht')]
    have hm := log_le_log hp (le_add_of_nonneg_left h)
    linarith [one_sub_inv_le_log_of_pos hp]
  · linarith [log_le_sub_one_of_pos (add_pos_of_nonneg_of_pos h hp), ht.1]

private theorem llr_lawMix (P Q : Measure α) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) (1 / 2)) :
    Q ≪ lawMix P Q t ∧ ∀ᵐ x ∂Q, llr Q (lawMix P Q t) x =
      -log (t * (P.rnDeriv Q x).toReal + (1 - t)) := by
  have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1, by linarith [ht.2]⟩
  have := lawMix_prob P Q ht'
  have ha : Q ≪ lawMix P Q t := by
    rw [lawMix, add_comm]
    exact (Measure.AbsolutelyContinuous.rfl.smul_right
      (ENNReal.ofReal_ne_zero_iff.mpr (by linarith [ht.2]))).add_right _
  refine ⟨ha, ?_⟩
  filter_upwards [neg_llr ha, density_lawMix P Q ht'] with x hx hy
  change -llr Q (lawMix P Q t) x = log (((lawMix P Q t).rnDeriv Q x).toReal) at hx
  rw [hy] at hx
  exact neg_eq_iff_eq_neg.mp hx

private lemma integrable_llr_mix {S : Measure α} [IsProbabilityMeasure S]
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) (1 / 2)) (ha : S ≪ Q)
    (hi : Integrable (fun x => (P.rnDeriv Q x).toReal) S) :
    Integrable (llr Q (lawMix P Q t)) S := by
  have := lawMix_prob P Q (t := t) ⟨ht.1, by linarith [ht.2]⟩
  apply ((hi.add (integrable_const 2)).const_mul t).mono' (by fun_prop)
  filter_upwards [ha.ae_le (llr_lawMix P Q ht).2] with x hx
  rw [hx, Real.norm_eq_abs, abs_neg]
  exact abs_log_mix_le ht ENNReal.toReal_nonneg

/-- Reverse KL is finite throughout a right neighborhood of zero. -/
theorem klDiv_lawMix_right_ne_top (P Q : Measure α) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] {t : ℝ} (ht : t ∈ Icc (0 : ℝ) (1 / 2)) :
    klDiv Q (lawMix P Q t) ≠ ⊤ := by
  have ha := (llr_lawMix P Q ht).1
  have := lawMix_prob P Q (t := t) ⟨ht.1, by linarith [ht.2]⟩
  refine klDiv_ne_top ha ?_
  exact integrable_llr_mix ht Measure.AbsolutelyContinuous.rfl Measure.integrable_toReal_rnDeriv

private lemma integral_llr_lawMix_zero {S : Measure α} (hS : S ≪ Q) (P : Measure α) :
    ∫ x, llr Q (lawMix P Q 0) x ∂S = 0 := by
  simp only [lawMix, ENNReal.ofReal_zero, zero_smul, sub_zero, ENNReal.ofReal_one,
    one_smul, zero_add]
  exact (integral_congr_ae (hS.ae_le (llr_self Q))).trans (integral_zero _ _)

private theorem deriv_llr_lawMix {S : Measure α} [IsProbabilityMeasure S]
    (hS : S ≪ Q) (hi : Integrable (fun x => (P.rnDeriv Q x).toReal) S) :
    HasDerivWithinAt (fun t => ∫ x, llr Q (lawMix P Q t) x ∂S)
      (1 - ∫ x, (P.rnDeriv Q x).toReal ∂S) (Ici 0) 0 := by
  have hd : HasDerivAt (fun z => -log z) (-1) 1 := by
    simpa using! (hasDerivAt_log one_ne_zero).neg
  have ht : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Icc (0 : ℝ) (1 / 2) :=
    Icc_mem_nhdsGT (by norm_num)
  have hlim := deriv_integral_mix (Q := S) (u := fun x => (P.rnDeriv Q x).toReal)
    (by fun_prop) (by fun_prop) hd (by simp) (hi.add (integrable_const 2))
    (F := fun t => ∫ x, llr Q (lawMix P Q t) x ∂S)
  simp only [mul_neg_one, neg_sub, integral_sub (integrable_const _) hi,
    integral_const, probReal_univ, one_smul] at hlim
  apply hlim
  · filter_upwards [ht] with t ht
    exact Eventually.of_forall fun x => by
      rw [abs_neg]
      exact abs_log_mix_le ht ENNReal.toReal_nonneg
  · exact integral_llr_lawMix_zero hS P
  · filter_upwards [ht] with t ht
    exact integral_congr_ae (hS.ae_le (llr_lawMix P Q ht).2)

/-- The reverse derivative is the mass of the singular component of `P`
relative to `Q`, expressed as one minus the integral of its density. -/
theorem hasDerivWithinAt_klDiv_lawMix_right (P Q : Measure α) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] :
    HasDerivWithinAt (fun t => (klDiv Q (lawMix P Q t)).toReal)
      (1 - ∫ x, (P.rnDeriv Q x).toReal ∂Q) (Ici 0) 0 := by
  refine (deriv_llr_lawMix (P := P) (Q := Q) Measure.AbsolutelyContinuous.rfl
    Measure.integrable_toReal_rnDeriv).congr_of_eventuallyEq ?_ ?_
  · filter_upwards [Icc_mem_nhdsGE (show (0 : ℝ) < 1 / 2 by norm_num)] with t ht
    have := lawMix_prob P Q (t := t) ⟨ht.1, by linarith [ht.2]⟩
    exact toReal_klDiv_of_measure_eq (llr_lawMix P Q ht).1 (by simp)
  · simp only [lawMix, ENNReal.ofReal_zero, zero_smul, sub_zero, ENNReal.ofReal_one,
      one_smul, zero_add]
    exact toReal_klDiv_of_measure_eq Measure.AbsolutelyContinuous.rfl rfl

/-- Equation (2.29). No support assumption or finite divergence is required. -/
theorem hasDerivWithinAt_klDiv_lawMix_right_zero_iff (P Q : Measure α) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] :
    HasDerivWithinAt (fun t => (klDiv Q (lawMix P Q t)).toReal) 0 (Ici 0) 0 ↔ P ≪ Q := by
  have hd := hasDerivWithinAt_klDiv_lawMix_right P Q
  constructor
  · intro h
    have hu := uniqueDiffWithinAt_Ici (0 : ℝ)
    have he := sub_eq_zero.mp ((hd.derivWithin hu).symm.trans (h.derivWithin hu))
    have hi := Measure.integrable_toReal_rnDeriv (μ := P) (ν := Q)
    apply Measure.absolutelyContinuous_iff_withDensity_rnDeriv_eq.mpr
    apply Measure.eq_of_le_of_measure_univ_eq (Measure.withDensity_rnDeriv_le P Q)
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ, measure_univ,
      ← ENNReal.ofReal_one, he, ofReal_integral_eq_lintegral_ofReal hi
        (Eventually.of_forall fun x => ENNReal.toReal_nonneg)]
    apply lintegral_congr_ae
    filter_upwards [Measure.rnDeriv_ne_top P Q] with x hx
    exact (ENNReal.ofReal_toReal hx).symm
  · intro h
    simpa [Measure.integral_toReal_rnDeriv h] using hd

private theorem klFun_quadratic (u : ℝ) (hu : 0 ≤ u) :
    Tendsto (fun t => klFun (t * u + (1 - t)) / t ^ 2) (𝓝[>] 0) (𝓝 ((u - 1) ^ 2 / 2)) := by
  let v := fun t : ℝ => t * u + (1 - t)
  have hv (t : ℝ) : HasDerivAt v (u - 1) t := by
    simpa [sub_eq_add_neg] using! (((hasDerivAt_id' t).mul_const u).add
      ((hasDerivAt_id' t).const_sub 1))
  have h0 : v 0 = 1 := by simp [v]
  refine HasDerivAt.lhopital_zero_nhdsGT (f := fun t => klFun (v t)) (g := fun t => t ^ 2)
    (f' := fun t => log (v t) * (u - 1)) (g' := fun t => 2 * t) ?_ ?_ ?_ ?_ ?_ ?_
  · filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 from zero_lt_one)] with t ht
    exact (hasDerivAt_klFun (show v t ≠ 0 from
      (add_pos_of_nonneg_of_pos (mul_nonneg ht.1.le hu) (sub_pos.mpr ht.2)).ne')).comp t (hv t)
  · exact Eventually.of_forall fun t => by simpa using! (hasDerivAt_id' t).pow 2
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact mul_ne_zero two_ne_zero (ne_of_gt ht)
  · have hc := (continuous_klFun.continuousAt.comp (hv 0).continuousAt).continuousWithinAt
      (s := Ioi 0)
    simpa [ContinuousWithinAt, Function.comp_def, h0, klFun_one] using hc
  · simpa using (tendsto_nhdsWithin_of_tendsto_nhds
      (show Tendsto (fun t : ℝ => t ^ 2) (𝓝 0) (𝓝 (0 ^ 2)) from (continuousAt_id.pow 2)))
  · have hd : HasDerivAt (fun t => log (v t)) (u - 1) 0 := by
      simpa [h0] using! (hv 0).log (by simp [h0])
    have h : Tendsto (fun t => log (v t) / t) (𝓝[>] 0) (𝓝 (u - 1)) := by
      simpa [h0, div_eq_inv_mul] using hd.tendsto_slope_zero_right
    convert (h.mul_const (u - 1)).div_const 2 using 1
    · ext x
      ring
    · rw [sq]

/-- The full right limit in (2.30), including singular laws and infinite χ². -/
theorem tendsto_klDiv_lawMix_div_sq (P Q : Measure α) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] :
    Tendsto (fun t : ℝ => klDiv (lawMix P Q t) Q / ENNReal.ofReal (t ^ 2))
      (𝓝[>] 0) (𝓝 (chiSquareDiv P Q / 2)) := by
  by_cases ha : P ≪ Q
  case neg =>
    rw [chiSquareDiv, ite_eq_right ha, ENNReal.top_div_of_ne_top (by norm_num)]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have hn : ¬ lawMix P Q t ≪ Q := by
      intro h
      apply ha
      exact ((Measure.absolutelyContinuous_smul (ENNReal.ofReal_ne_zero_iff.mpr ht)).trans
        (Measure.absolutelyContinuous_of_le (Measure.le_add_right le_rfl))).trans h
    rw [klDiv_of_not_ac hn, ENNReal.top_div_of_ne_top ENNReal.ofReal_ne_top]
  let u := fun x => (P.rnDeriv Q x).toReal
  let B := fun x => ENNReal.ofReal ((u x - 1) ^ 2)
  let G := fun (t : ℝ) x => ENNReal.ofReal (klFun (t * u x + (1 - t)) / t ^ 2)
  have hm (t) : Measurable (G t) := by unfold G u; fun_prop
  have hB : Measurable B := by unfold B u; fun_prop
  have hlim (x) : Tendsto (fun t => G t x) (𝓝[>] 0) (𝓝 (B x / 2)) := by
    have h := ENNReal.tendsto_ofReal (klFun_quadratic (u x) ENNReal.toReal_nonneg)
    rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2)] at h
    simpa [G, B] using h
  have ht : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioo (0 : ℝ) 1 := Ioo_mem_nhdsGT zero_lt_one
  have he : (∫⁻ x, B x / 2 ∂Q) = chiSquareDiv P Q / 2 := by
    rw [chiSquareDiv, ite_eq_left ha, div_eq_mul_inv]
    simp_rw [div_eq_mul_inv]
    exact lintegral_mul_const _ hB
  rw [← he]
  suffices h : Tendsto (fun t => ∫⁻ x, G t x ∂Q) (𝓝[>] 0) (𝓝 (∫⁻ x, B x / 2 ∂Q)) by
    refine h.congr' ?_
    filter_upwards [ht] with t ht
    have ht' := Ioo_subset_Icc_self ht
    have := lawMix_prob P Q ht'
    have hac : lawMix P Q t ≪ Q :=
      (ha.smul_left _).add_left (Measure.AbsolutelyContinuous.rfl.smul_left _)
    rw [klDiv_eq_lintegral_klFun_of_ac hac, div_eq_mul_inv, ← lintegral_mul_const _ (by fun_prop)]
    apply lintegral_congr_ae
    filter_upwards [density_lawMix P Q ht'] with x hx
    unfold G u
    rw [hx, ENNReal.ofReal_div_of_pos (pow_pos ht.1 _), div_eq_mul_inv]
  by_cases hb : (∫⁻ x, B x ∂Q) = ⊤
  · have hfatou := lintegral_liminf_le (μ := Q) (u := 𝓝[>] 0) hm
    simp_rw [(hlim _).liminf_eq] at hfatou
    apply tendsto_of_le_liminf_of_limsup_le hfatou
    simp_rw [div_eq_mul_inv]
    rw [lintegral_mul_const _ hB, hb, ENNReal.top_mul (by norm_num)]
    exact le_top
  · refine tendsto_lintegral_filter_of_dominated_convergence B
      (Eventually.of_forall hm) ?_ hb (Eventually.of_forall hlim)
    filter_upwards [ht] with t ht
    apply Eventually.of_forall
    intro x
    apply ENNReal.ofReal_le_ofReal
    rw [div_le_iff₀ (pow_pos ht.1 _)]
    have hu : 0 ≤ u x := ENNReal.toReal_nonneg
    apply (PMF.klFun_le_chiSquareGen (add_nonneg (mul_nonneg ht.1.le hu)
      (sub_nonneg.mpr ht.2.le))).trans_eq
    unfold PMF.chiSquareGen
    ring

section Variation

variable {R S : Measure α} [IsProbabilityMeasure R] [IsProbabilityMeasure S]

private lemma klDiv_split (h : klDiv P Q ≠ ⊤) (ha : Q ≪ R)
    (hi : Integrable (llr Q R) P) :
    klDiv P R ≠ ⊤ ∧ (klDiv P R).toReal = (klDiv P Q).toReal + ∫ x, llr Q R x ∂P := by
  obtain ⟨hp, hq⟩ := klDiv_ne_top_iff.mp h
  have he : llr P R =ᵐ[P] llr P Q + llr Q R := by
    filter_upwards [(hp.trans ha).ae_le (Measure.rnDeriv_mul_rnDeriv (κ := R) hp),
      Measure.rnDeriv_pos hp, hp.ae_le (Measure.rnDeriv_pos ha),
      hp.ae_le (Measure.rnDeriv_ne_top P Q), (hp.trans ha).ae_le (Measure.rnDeriv_ne_top Q R)]
      with x hx h₁ h₂ h₃ h₄
    simp only [Pi.mul_apply] at hx
    simp only [llr_def, Pi.add_apply, ← hx, ENNReal.toReal_mul,
      Real.log_mul (ENNReal.toReal_pos h₁.ne' h₃).ne' (ENNReal.toReal_pos h₂.ne' h₄).ne']
  refine ⟨klDiv_ne_top (hp.trans ha) ((hq.add hi).congr he.symm), ?_⟩
  rw [toReal_klDiv_of_measure_eq (hp.trans ha) (by simp), integral_congr_ae he,
    integral_add' hq hi, toReal_klDiv_of_measure_eq hp (by simp)]

omit [IsProbabilityMeasure P] [IsProbabilityMeasure Q] in
private lemma integral_mix {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {f : α → ℝ}
    (hp : Integrable f P) (hq : Integrable f Q) :
    Integrable f (lawMix P Q t) ∧
    ∫ x, f x ∂lawMix P Q t = t * (∫ x, f x ∂P) + (1 - t) * ∫ x, f x ∂Q := by
  have h₁ := hp.smul_measure (ENNReal.ofReal_ne_top (r := t))
  have h₂ := hq.smul_measure (ENNReal.ofReal_ne_top (r := 1 - t))
  refine ⟨h₁.add_measure h₂, ?_⟩
  rw [lawMix, integral_add_measure h₁ h₂, integral_smul_measure, integral_smul_measure,
    ENNReal.toReal_ofReal ht.1, ENNReal.toReal_ofReal (sub_nonneg.mpr ht.2), smul_eq_mul,
    smul_eq_mul]

private lemma mix_fixed {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hp : klDiv P Q ≠ ⊤) (hq : klDiv Q R ≠ ⊤) (hi : Integrable (llr Q R) P) :
    klDiv (lawMix P Q t) R ≠ ⊤ ∧
    (klDiv (lawMix P Q t) R).toReal = (klDiv (lawMix P Q t) Q).toReal +
      (t * (∫ x, llr Q R x ∂P) + (1 - t) * (klDiv Q R).toReal) := by
  have := lawMix_prob P Q ht
  obtain ⟨ha, hb⟩ := klDiv_ne_top_iff.mp hq
  obtain ⟨hf, he⟩ := integral_mix ht hi hb
  rw [toReal_klDiv_of_measure_eq ha (by simp), ← he]
  exact klDiv_split (klDiv_lawMix_left_ne_top hp ht) ha hf

/-- Right derivative against a fixed reference [PolyanskiyWu2025, Remark 2.2].
The starting divergence and the divergence of the perturbation from the starting law
are finite, and the starting log likelihood is integrable under the perturbation. -/
theorem hasDerivWithinAt_klDiv_lawMix_fixed (hp : klDiv P Q ≠ ⊤) (hq : klDiv Q R ≠ ⊤)
    (hi : Integrable (llr Q R) P) :
    (∀ t ∈ Icc (0 : ℝ) 1, klDiv (lawMix P Q t) R ≠ ⊤) ∧
    HasDerivWithinAt (fun t => (klDiv (lawMix P Q t) R).toReal)
      ((∫ x, llr Q R x ∂P) - (klDiv Q R).toReal) (Ici 0) 0 := by
  refine ⟨fun _ ht => (mix_fixed ht hp hq hi).1, ?_⟩
  have hd := hasDerivWithinAt_klDiv_lawMix_left hp
  have ht := (hasDerivAt_id' (0 : ℝ)).hasDerivWithinAt (s := Ici 0)
  have hf := hd.add ((ht.mul_const (∫ x, llr Q R x ∂P)).add
    ((ht.const_sub 1).mul_const (klDiv Q R).toReal))
  simp only [zero_add, one_mul, neg_mul, ← sub_eq_add_neg] at hf
  exact hf.congr_of_eventuallyEq
    (Eventually.mono (Icc_mem_nhdsGE zero_lt_one) fun _ ht => (mix_fixed ht hp hq hi).2)
    (mix_fixed ⟨le_rfl, zero_le_one⟩ hp hq hi).2

private lemma moving_reference {t : ℝ} (ht : t ∈ Icc (0 : ℝ) (1 / 2))
    (hp : klDiv P Q ≠ ⊤) (hq : klDiv Q R ≠ ⊤) (hi : Integrable (llr Q R) P)
    (hP : Integrable (fun x => (S.rnDeriv R x).toReal) P)
    (hQ : Integrable (fun x => (S.rnDeriv R x).toReal) Q) :
    klDiv (lawMix P Q t) (lawMix S R t) ≠ ⊤ ∧
    (klDiv (lawMix P Q t) (lawMix S R t)).toReal = (klDiv (lawMix P Q t) R).toReal +
      (t * (∫ x, llr R (lawMix S R t) x ∂P) + (1 - t) * ∫ x, llr R (lawMix S R t) x ∂Q) := by
  have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1, by linarith [ht.2]⟩
  have := lawMix_prob P Q ht'
  have := lawMix_prob S R ht'
  have ha := (klDiv_ne_top_iff.mp hq).1
  obtain ⟨hf, he⟩ := integral_mix ht'
    (integrable_llr_mix ht ((klDiv_ne_top_iff.mp hp).1.trans ha) hP)
    (integrable_llr_mix ht ha hQ)
  rw [← he]
  exact klDiv_split (mix_fixed ht' hp hq hi).1 (llr_lawMix S R ht).1 hf

/-- Right derivative when both laws vary [PolyanskiyWu2025, Remark 2.2].
Here the data move from `Q` to `P` and the reference from `R` to `S`. In addition to
the fixed-reference conditions, the reference perturbation density must be integrable
under both data laws. When `S ≪ R` this is the density in the printed formula.
The conclusion includes local finiteness so that real conversion preserves the values. -/
theorem hasDerivWithinAt_klDiv_lawMix_both
    (hp : klDiv P Q ≠ ⊤) (hq : klDiv Q R ≠ ⊤) (hi : Integrable (llr Q R) P)
    (hP : Integrable (fun x => (S.rnDeriv R x).toReal) P)
    (hQ : Integrable (fun x => (S.rnDeriv R x).toReal) Q) :
    (∀ᶠ t in 𝓝[≥] (0 : ℝ), klDiv (lawMix P Q t) (lawMix S R t) ≠ ⊤) ∧
    HasDerivWithinAt (fun t => (klDiv (lawMix P Q t) (lawMix S R t)).toReal)
      ((∫ x, llr Q R x ∂P) - (klDiv Q R).toReal + (1 - ∫ x, (S.rnDeriv R x).toReal ∂Q))
      (Ici 0) 0 := by
  have ht : ∀ᶠ t in 𝓝[≥] (0 : ℝ), t ∈ Icc (0 : ℝ) (1 / 2) :=
    Icc_mem_nhdsGE (by norm_num)
  refine ⟨ht.mono fun _ h => (moving_reference h hp hq hi hP hQ).1, ?_⟩
  have ha := (klDiv_ne_top_iff.mp hq).1
  have hb := (klDiv_ne_top_iff.mp hp).1.trans ha
  have hd := (hasDerivAt_id' (0 : ℝ)).hasDerivWithinAt (s := Ici 0)
  have hf := (hasDerivWithinAt_klDiv_lawMix_fixed hp hq hi).2.add
    ((hd.mul (deriv_llr_lawMix hb hP)).add ((hd.const_sub 1).mul (deriv_llr_lawMix ha hQ)))
  simp only [integral_llr_lawMix_zero hb, integral_llr_lawMix_zero ha, mul_zero, zero_mul,
    zero_add, sub_zero, one_mul] at hf
  exact hf.congr_of_eventuallyEq (ht.mono fun _ h => (moving_reference h hp hq hi hP hQ).2)
    (moving_reference ⟨le_rfl, by norm_num⟩ hp hq hi hP hQ).2

end Variation

end Cslib.Probability
