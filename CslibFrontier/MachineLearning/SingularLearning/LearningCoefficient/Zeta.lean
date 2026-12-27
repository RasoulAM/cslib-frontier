/-
Copyright (c) 2026 Richard Dodson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Richard Dodson
-/

module
-- upstream: candidate

public import CslibFrontier.MachineLearning.SingularLearning.LearningCoefficient.VolumeOrder
public import Mathlib.Analysis.Meromorphic.Order
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import CslibFrontier.Foundations.Analysis.Complex.MeromorphicOrder
import CslibFrontier.Foundations.MeasureTheory.Function.Powers
import CslibFrontier.MachineLearning.SingularLearning.LearningCoefficient.MomentLayers
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Probability.Moments.ComplexMGF

/-!
# The first pole of the zeta integral on a fixed ball

## Main results

For a measurable loss bounded above almost everywhere on a ball of finite volume,
`analyticAt_integral_cpow` gives analyticity of the integral of the complex power on
`-l < z.re` for any positive lower bound `l` on the volume exponent of that ball.
Finiteness of `negPowerIntegral K w r t` for `t > 0` forces `K > 0` almost everywhere.

If the moment diverges at `l`, even agreement on the real line just to the right of
`-l` rules out continuity there (`not_continuousAt_of_negPowerIntegral_eq_top`).
Thus a function that agrees with the integral to the right of `-l` and is meromorphic at
`-l` has a pole there, and it is analytic on the half-plane to the right
(`zeta_rightmost_of_negPowerIntegral_eq_top`). This is a statement about one ball.
Its exponent can differ from the local learning coefficient at the center.

For sublevel volume comparable to `ε ^ l * (-log ε) ^ p` at a positive exponent `l`,
`VolumeBounds.zeta_order` gives pole order `p + 1` without any upper bound on the loss.
On all sufficiently small balls, `HasVolumeOrder.zeta_rightmost` identifies the pole
location and order with the negative learning coefficient and logarithmic multiplicity.

## Proof of the order formula

The negative moment is a weighted integral of sublevel volumes over all logarithmic
levels. Two-sided bounds on its tail reduce the comparison to the gamma integral.
As `t` tends to `l` from below, multiplying the moment by `(l - t) ^ (p + 1)` keeps it
bounded above and away from zero. Meromorphy then gives order zero for the product.
-/

public section

open MeasureTheory Metric Set Filter
open scoped Topology ENNReal
namespace Cslib.MachineLearning
variable {E : Type*} [PseudoMetricSpace E] [MeasureSpace E]
  {K : E → ℝ} {w : E} {r l : ℝ}

section
variable {F : ℂ → ℂ}

private theorem finite_moment (hvol : volume (ball w r) ≠ ⊤)
    (hK : AEMeasurable K (volume.restrict (ball w r)))
    (he : (l : EReal) ≤ volumeExponent K w r) {t : ℝ} (ht : 0 < t) (htl : t < l) :
    (∀ᵐ x ∂volume.restrict (ball w r), 0 < K x) ∧
    IntegrableOn (fun x => K x ^ (-t)) (ball w r) ∧
    ENNReal.ofReal (∫ x in ball w r, K x ^ (-t)) = negPowerIntegral K w r t := by
  have hfin := negPowerIntegral_ne_top_of_lt_volumeExponent (K := K) hvol ht.le
    ((EReal.coe_lt_coe_iff.mpr htl).trans_le he)
  rw [negPowerIntegral_eq] at hfin ⊢
  have hp : ∀ᵐ x ∂volume.restrict (ball w r), 0 < K x := by
    filter_upwards [ae_lt_top' (hK.ennreal_ofReal.pow_const (-t)) hfin] with x hx
    by_contra! hn
    simp [ENNReal.ofReal_eq_zero.mpr hn, ENNReal.zero_rpow_of_neg (neg_lt_zero.mpr ht)] at hx
  have hnn : 0 ≤ᵐ[volume.restrict (ball w r)] fun x => K x ^ (-t) :=
    hp.mono fun x hx => Real.rpow_nonneg hx.le _
  have heq := lintegral_congr_ae (hp.mono fun x hx =>
    ENNReal.ofReal_rpow_of_pos (p := -t) hx)
  rw [heq] at hfin ⊢
  have hi := (lintegral_ofReal_ne_top_iff_integrable
    (hK.pow_const (-t)).aestronglyMeasurable hnn).mp hfin
  exact ⟨hp, hi, ofReal_integral_eq_lintegral_ofReal hi hnn⟩

private theorem moment_of_real {t : ℝ}
    (hp : ∀ᵐ x ∂volume.restrict (ball w r), 0 < K x)
    (h : F (-(t : ℂ)) = ∫ x in ball w r, (K x : ℂ) ^ (-(t : ℂ))) :
    F (-(t : ℂ)) = ↑(∫ x in ball w r, K x ^ (-t)) := by
  rw [h, ← integral_complex_ofReal]
  apply integral_congr_ae
  filter_upwards [hp] with x hx
  rw [Complex.ofReal_cpow hx.le, Complex.ofReal_neg]

private theorem tendsto_neg_real (l : ℝ) :
    Tendsto (fun t : ℝ => -(t : ℂ)) (𝓝[<] l) (𝓝[≠] (-(l : ℂ))) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · exact Complex.continuous_ofReal.continuousAt.tendsto.neg.mono_left nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin] with t (ht : t < l)
  simpa using ht.ne

/-- Divergence at the endpoint prevents continuity even if agreement with the integral
is required only along the real axis immediately to the right of the endpoint. -/
theorem not_continuousAt_of_negPowerIntegral_eq_top
    (hvol : volume (ball w r) ≠ ⊤)
    (hK : AEMeasurable K (volume.restrict (ball w r)))
    (hl : 0 < l) (he : (l : EReal) ≤ volumeExponent K w r)
    (hd : negPowerIntegral K w r l = ⊤)
    (hag : ∀ᶠ t : ℝ in 𝓝[<] l,
      F (-(t : ℂ)) = ∫ x in ball w r, (K x : ℂ) ^ (-(t : ℂ))) :
    ¬ ContinuousAt F (-(l : ℂ)) := by
  intro hc
  have hp := (finite_moment hvol hK he (half_pos hl) (half_lt_self hl)).1
  have ht : Tendsto (fun t : ℝ => -(t : ℂ)) (𝓝[<] l) (𝓝 (-(l : ℂ))) :=
    (Complex.continuous_ofReal.continuousAt.tendsto.neg).mono_left nhdsWithin_le_nhds
  have hlim : Tendsto (negPowerIntegral K w r) (𝓝[<] l)
      (𝓝 (ENNReal.ofReal (F (-(l : ℂ))).re)) := by
    apply (ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (Complex.continuous_re.continuousAt.tendsto.comp (hc.tendsto.comp ht))).congr'
    filter_upwards [hag, mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hl), self_mem_nhdsWithin]
      with t h ht0 htl
    have eq := moment_of_real hp h
    simpa only [Function.comp_apply, eq, Complex.ofReal_re] using
      (finite_moment hvol hK he ht0 htl).2.2
  have hle : negPowerIntegral K w r l ≤ liminf (fun s => negPowerIntegral K w r s) (𝓝[<] l) := by
    simp only [negPowerIntegral_eq]
    refine le_trans (lintegral_mono_ae ?_) (lintegral_liminf_le'
      (u := 𝓝[<] l) fun t : ℝ => hK.ennreal_ofReal.pow_const (-t))
    filter_upwards [hp] with x hx
    simp only [ENNReal.ofReal_rpow_of_pos hx]
    exact (Tendsto.liminf_eq (((ENNReal.continuous_ofReal.comp
      ((Real.continuous_const_rpow hx.ne').comp continuous_neg)).continuousAt.tendsto).mono_left
        nhdsWithin_le_nhds)).ge
  rw [hd, hlim.liminf_eq] at hle
  exact ENNReal.ofReal_ne_top (top_unique hle)

/-- The integral of the complex power of an essentially bounded loss is analytic
on the half-plane to the right of the negative of a positive lower bound on the
volume exponent of the ball. -/
theorem analyticAt_integral_cpow
    (hvol : volume (ball w r) ≠ ⊤)
    (hK : AEMeasurable K (volume.restrict (ball w r)))
    (hb : ∃ M : ℝ, ∀ᵐ x ∂volume.restrict (ball w r), K x ≤ M)
    (hl : 0 < l) (he : (l : EReal) ≤ volumeExponent K w r) :
    ∀ z : ℂ, -l < z.re →
      AnalyticAt ℂ (fun y : ℂ => ∫ x in ball w r, (K x : ℂ) ^ y) z := by
  intro z hz
  let μ := volume.restrict (ball w r)
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hvol
  let X := Real.log ∘ K
  obtain ⟨t, ht, ht'⟩ := exists_between (max_lt hl (neg_lt.mp hz))
  obtain ⟨hp, hi, -⟩ := finite_moment hvol hK he (lt_of_le_of_lt (le_max_left _ _) ht) ht'
  have ht0 : -t < z.re := neg_lt.mp (lt_of_le_of_lt (le_max_right _ _) ht)
  have hneg : Integrable (fun x => Real.exp (-t * X x)) μ := by
    apply hi.integrable.congr
    filter_upwards [hp] with x hx
    rw [Real.rpow_def_of_pos hx, mul_comm]
    rfl
  obtain ⟨B, hb⟩ := hb
  let a := max 0 (z.re + 1)
  have ha : z.re < a := lt_max_of_lt_right (by linarith)
  have hpos : Integrable (fun x => Real.exp (a * X x)) μ := by
    apply ProbabilityTheory.integrable_exp_mul_of_le a (Real.log B) (le_max_left _ _) hK.log
    exact (hp.and hb).mono fun _ hx => Real.log_le_log hx.1 hx.2
  have hmgf : (fun y : ℂ => ∫ x in ball w r, (K x : ℂ) ^ y) =
      ProbabilityTheory.complexMGF X μ :=
    funext fun y => integral_congr_ae (Cslib.ForMathlib.ae_cpow_eq_exp_mul_log hp y)
  rw [hmgf]
  apply ProbabilityTheory.analyticAt_complexMGF
  apply mem_interior_iff_mem_nhds.mpr
  exact mem_of_superset (Ioo_mem_nhds ht0 ha) fun _ hy =>
    ProbabilityTheory.integrable_exp_mul_of_le_of_le hneg hpos hy.1.le hy.2.le

/-- If the endpoint moment diverges, a continuation meromorphic at the endpoint
has a pole there and is analytic to its right. Meromorphy is assumed only at the endpoint. -/
theorem zeta_rightmost_of_negPowerIntegral_eq_top
    (hvol : volume (ball w r) ≠ ⊤)
    (hK : AEMeasurable K (volume.restrict (ball w r)))
    (hb : ∃ M : ℝ, ∀ᵐ x ∂volume.restrict (ball w r), K x ≤ M)
    (hl : 0 < l) (he : (l : EReal) ≤ volumeExponent K w r)
    (hd : negPowerIntegral K w r l = ⊤)
    (hm : MeromorphicAt F (-(l : ℂ)))
    (hag : ∀ z : ℂ, -l < z.re → F z = ∫ x in ball w r, (K x : ℂ) ^ z) :
    meromorphicOrderAt F (-(l : ℂ)) < 0 ∧
      ∀ z : ℂ, -l < z.re → AnalyticAt ℂ F z := by
  constructor
  · by_contra! hn
    obtain ⟨g, hg, hfg⟩ := hm.meromorphicOrderAt_nonneg_iff.mp hn
    apply not_continuousAt_of_negPowerIntegral_eq_top hvol hK hl he hd _ hg.continuousAt
    have ht := tendsto_neg_real l
    filter_upwards [ht.eventually hfg, self_mem_nhdsWithin] with t ht (htl : t < l)
    exact ht.symm.trans (hag _ (by simpa using htl))
  · intro z hz
    have hloc := analyticAt_integral_cpow hvol hK hb hl he z hz
    apply hloc.congr
    filter_upwards [Complex.continuous_re.continuousAt.preimage_mem_nhds
      (lt_mem_nhds hz)] with y hy
    exact (hag y hy).symm

end

open Real
open ENNReal (ofReal)

private theorem scaled_moment {p : ℕ} (h : VolumeBounds K w r l p)
    (hvol : volume (ball w r) ≠ ⊤) (hK : AEMeasurable K (volume.restrict (ball w r)))
    (hl : 0 < l) :
    ∃ a b A B : ℝ, 0 < a ∧ ∀ᶠ t : ℝ in 𝓝[<] l,
      let m := (l - t) ^ (p + 1)
      let I := ∫ x in ball w r, K x ^ (-t)
      a * t - A * m ≤ m * I ∧ m * I ≤ b * t + B * m := by
  have he := h.volumeExponent_eq.ge
  obtain ⟨c, C, hc, hcC, hv⟩ := h
  have hC := hc.trans_le hcC
  have ht : Tendsto (fun u : ℝ => exp (-u)) atTop (𝓝[>] 0) :=
    tendsto_exp_atBot_nhdsGT.comp tendsto_neg_atTop_atBot
  obtain ⟨R, hR⟩ := eventually_atTop.1 ((ht.eventually hv).and (eventually_ge_atTop 0))
  have hr := (hR R le_rfl).2
  let M := (volume (ball w r)).toReal
  let G := Gamma ((p + 1 : ℕ) : ℝ)
  refine ⟨c * G, C * G, c * l * R ^ p * R, M * exp (l * R), by positivity, ?_⟩
  filter_upwards [mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hl), self_mem_nhdsWithin]
    with t ht (htl : t < l)
  have hb := sub_pos.mpr htl
  have hm : 0 < (l - t) ^ (p + 1) := by positivity
  obtain ⟨hp, _, hi⟩ := finite_moment hvol hK he ht htl
  rw [negPowerIntegral_eq_lintegral_sublevelVolume hK ht] at hi
  let L := fun u => sublevelVolume K w r (exp (-u)) * ofReal (t * exp (t * u))
  let f := fun u : ℝ => u ^ p * exp (-((l - t) * u))
  -- The gamma integral fixes the scale of both comparison functions.
  have hg : (∫ u in Ioi 0, f u) = G / (l - t) ^ (p + 1) := by
    have e := integral_rpow_mul_exp_neg_mul_Ioi (a := ((p + 1 : ℕ) : ℝ)) (by positivity) hb
    rw [show ((p + 1 : ℕ) : ℝ) - 1 = p by simp, rpow_natCast, one_div, inv_pow, mul_comm] at e
    simpa only [rpow_natCast, div_eq_mul_inv] using e
  let H := fun a u => ofReal (a * t * f u)
  have hG (a : ℝ) (ha : 0 < a) :
      (∫⁻ u in Ioi 0, H a u) = ofReal (a * t * (G / (l - t) ^ (p + 1))) := by
    have hf := Integrable.of_integral_ne_zero (hg.trans_ne (by positivity))
    rw [← hg, ← integral_const_mul, ofReal_integral_eq_lintegral_ofReal (hf.const_mul _)]
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
    positivity
  have tail (u : ℝ) (hu : R < u) : H c u ≤ L u ∧ L u ≤ H C u := by
    have e (a : ℝ) : H a u =
        ofReal (a * exp (-u) ^ l * (-log (exp (-u))) ^ p) * ofReal (t * exp (t * u)) := by
      rw [← ENNReal.ofReal_mul' (by positivity), rpow_def_of_pos (exp_pos _), log_exp, neg_neg]
      unfold H f
      rw [show -((l - t) * u) = -u * l + t * u by ring, exp_add]
      ring_nf
    rw [e, e]
    obtain ⟨⟨hlo, hhi⟩, _⟩ := hR u hu.le
    exact ⟨mul_le_mul_left hlo _, mul_le_mul_left hhi _⟩
  -- The missing part of the lower comparison lies between zero and the cutoff.
  have h₁ : (∫⁻ u in Ioi 0, H c u) ≤ (∫⁻ u, L u) + ofReal (c * l * R ^ p * R) := by
    rw [← Ioc_union_Ioi_eq_Ioi hr, lintegral_union measurableSet_Ioi Ioc_disjoint_Ioi_same,
      add_comm, ENNReal.ofReal_mul (by positivity : 0 ≤ c * l * R ^ p),
      show ofReal R = volume (Ioc (0 : ℝ) R) by simp, ← setLIntegral_const]
    refine add_le_add ((setLIntegral_mono' measurableSet_Ioi fun u hu =>
      (tail u hu).1).trans (setLIntegral_le_lintegral _ _)) (setLIntegral_mono measurable_const ?_)
    rintro u ⟨hu, hu'⟩
    have hx := exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hb.le hu.le))
    apply ENNReal.ofReal_le_ofReal
    unfold f
    rw [← mul_one (R ^ p)]
    gcongr
  -- For the upper comparison, integrate the exponential all the way from minus infinity.
  have h₂ : (∫⁻ u, L u) ≤ (∫⁻ u in Ioi 0, H C u) + ofReal (M * exp (l * R)) := by
    rw [← lintegral_add_compl L (measurableSet_Iic (a := R)), compl_Iic, add_comm]
    refine add_le_add ((setLIntegral_mono' measurableSet_Ioi fun u hu =>
      (tail u hu).2).trans (lintegral_mono_set (Ioi_subset_Ioi hr))) ?_
    refine le_trans (b := ∫⁻ u in Iic R, volume (ball w r) * ofReal (t * exp (t * u)))
      (lintegral_mono fun _ => mul_le_mul_left (measure_mono inter_subset_left) _) ?_
    rw [lintegral_const_mul' _ _ hvol, ← ofReal_integral_eq_lintegral_ofReal
      ((integrableOn_exp_mul_Iic ht R).integrable.const_mul t)
      (Filter.Eventually.of_forall fun _ => mul_nonneg ht.le (exp_pos _).le),
      integral_const_mul, integral_exp_mul_Iic ht, mul_div_cancel₀ _ ht.ne',
      ENNReal.ofReal_mul (by positivity : 0 ≤ M), ENNReal.ofReal_toReal hvol]
    exact mul_le_mul_right (ENNReal.ofReal_le_ofReal (by gcongr)) _
  have hn := integral_nonneg_of_ae (hp.mono fun x hx => Real.rpow_nonneg hx.le (-t))
  rw [hG c hc, ← hi, ← ENNReal.ofReal_add hn (by positivity),
    ENNReal.ofReal_le_ofReal_iff (by positivity), ← mul_div_assoc, div_le_iff₀ hm] at h₁
  rw [hG C hC, ← hi, ← ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_le_ofReal_iff (by positivity), ← mul_div_assoc,
    ← sub_le_iff_le_add, le_div_iff₀ hm] at h₂
  dsimp only
  constructor <;> linarith

/-- Two-sided power-log bounds determine the pole order. Agreement with the integral
along the real axis suffices, and no upper bound on the loss is needed. -/
theorem VolumeBounds.zeta_order {p : ℕ} (h : VolumeBounds K w r l p)
    (hvol : volume (ball w r) ≠ ⊤)
    (hK : AEMeasurable K (volume.restrict (ball w r))) (hl : 0 < l)
    {F : ℂ → ℂ} (hm : MeromorphicAt F (-(l : ℂ)))
    (hag : ∀ᶠ t : ℝ in 𝓝[<] l, F (-(t : ℂ)) =
      ∫ x in ball w r, (K x : ℂ) ^ (-(t : ℂ))) :
    meromorphicOrderAt F (-(l : ℂ)) = ↑(-((p + 1 : ℕ) : ℤ)) := by
  obtain ⟨a, b, A, B, ha, ht⟩ := scaled_moment h hvol hK hl
  have hid : Tendsto id (𝓝[<] l) (𝓝 l) := nhdsWithin_le_nhds
  have hd (D : ℝ) : Tendsto (fun t : ℝ => D * (l - t) ^ (p + 1)) (𝓝[<] l) (𝓝 0) := by
    simpa using (((tendsto_const_nhds (x := l)).sub hid).pow (p + 1)).const_mul D
  refine ForMathlib.Complex.meromorphicOrderAt_eq_neg_of_norm_bounds hm (tendsto_neg_real l)
    (half_pos (mul_pos ha hl)) (C := b * l + 1) ?_
  have hp := (finite_moment hvol hK h.volumeExponent_eq.ge (half_pos hl) (half_lt_self hl)).1
  filter_upwards [hag, ht, self_mem_nhdsWithin,
    ((hid.const_mul a).sub (hd A)).eventually_const_lt (by simpa using half_lt_self (mul_pos ha hl)
      : a * l / 2 < a * l - 0),
    ((hid.const_mul b).add (hd B)).eventually_lt_const (by simp : b * l + 0 < b * l + 1)]
    with t he hs (htl : t < l) h₁ h₂
  rw [show -(t : ℂ) - -(l : ℂ) = ((l - t : ℝ) : ℂ) by simp [sub_eq_add_neg, add_comm],
    norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (sub_pos.mpr htl),
    moment_of_real hp he, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg
      (integral_nonneg_of_ae (hp.mono fun x hx => Real.rpow_nonneg hx.le (-t)))]
  exact ⟨h₁.le.trans hs.1, hs.2.trans h₂.le⟩

/-- On sufficiently small balls of finite volume, a function that is meromorphic at the
negative learning coefficient and agrees to its right with the integral of the complex power
of an essentially bounded measurable loss has a pole there whose order is the logarithmic
multiplicity, and is analytic to the right. The order alone needs neither the bound nor
agreement off the real axis. See `VolumeBounds.zeta_order`. -/
theorem HasVolumeOrder.zeta_rightmost {m : ℕ} (h : HasVolumeOrder K w l m)
    (hl : 0 < l) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, volume (ball w r) ≠ ⊤ →
      AEMeasurable K (volume.restrict (ball w r)) →
      (∃ M : ℝ, ∀ᵐ x ∂volume.restrict (ball w r), K x ≤ M) →
      ∀ F : ℂ → ℂ, MeromorphicAt F (-(l : ℂ)) →
      (∀ z : ℂ, -l < z.re → F z = ∫ x in ball w r, (K x : ℂ) ^ z) →
      meromorphicOrderAt F (-(l : ℂ)) = ↑(-(m : ℤ)) ∧
      ∀ z : ℂ, -l < z.re → AnalyticAt ℂ F z := by
  filter_upwards [h.2.2] with r hv
  intro hvol hK hb F hm hag
  refine ⟨?_, (zeta_rightmost_of_negPowerIntegral_eq_top hvol hK hb hl
    hv.volumeExponent_eq.ge (hv.negPowerIntegral_eq_top hK hl) hm hag).2⟩
  have h' := hv.zeta_order hvol hK hl hm (by
    filter_upwards [self_mem_nhdsWithin] with t (ht : t < l)
    exact hag _ (by simpa using ht))
  rwa [Nat.sub_add_cancel h.2.1] at h'

end Cslib.MachineLearning
