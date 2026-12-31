/-
Copyright (c) 2026 Richard Dodson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Richard Dodson
-/

module
-- upstream: candidate

public import CslibFrontier.MachineLearning.SingularLearning.LearningCoefficient
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Sublevel volume near a real analytic zero

## Main definitions

* `IsAbsPowerChart` describes a local coordinate with positive derivative at zero
  in which the absolute value of the loss is a power of the absolute coordinate.

## Main results

* `exists_absPowerChart` constructs the coordinate by inverting a root of the unit
  factor times the displacement from the center.
* `IsAbsPowerChart.sublevel` gives the exact width between the two roots.
* `IsAbsPowerChart.tendsto_sublevel` gives the leading constant in the small-threshold
  volume asymptotic. Dividing the sublevel length by the threshold to the power `1/n`
  gives a limit of twice the derivative of the inverse coordinate at zero.

At such a zero, `hasVolumeOrder_unit_mul_abs_sub_rpow` already gives exponent `1 / n`
and multiplicity one. This file gives the exact sublevel length and its leading constant.
-/

public section

open MeasureTheory Metric Set Filter
open scoped Topology ENNReal
namespace Cslib.MachineLearning

variable {K g v : ℝ → ℝ} {w : ℝ} {n : ℕ}

/-- An increasing analytic coordinate in which the absolute loss is a power. -/
structure IsAbsPowerChart (K : ℝ → ℝ) (w : ℝ) (n : ℕ) (v : ℝ → ℝ) : Prop where
  /-- The power is positive. -/
  pos : 0 < n
  /-- The coordinate is analytic at the origin. -/
  analytic : AnalyticAt ℝ v 0
  /-- The origin maps to the specified center. -/
  center : v 0 = w
  /-- The derivative fixes the orientation and is nonzero. -/
  slope : 0 < deriv v 0
  /-- The power identity is local. -/
  power : ∀ᶠ t in 𝓝 (0 : ℝ), |K (v t)| = |t| ^ n

private theorem inverse {u : ℝ → ℝ} (ha : AnalyticAt ℝ u w) (hd : 0 < deriv u w)
    (hu : u w = 0) :
    ∃ v : ℝ → ℝ, AnalyticAt ℝ v 0 ∧ v 0 = w ∧ deriv v 0 = (deriv u w)⁻¹ ∧
      (∀ᶠ t in 𝓝 (0 : ℝ), u (v t) = t) ∧ (∀ᶠ x in 𝓝 w, v (u x) = x) := by
  have h := ha.hasStrictDerivAt
  have h' := h.hasStrictFDerivAt_equiv hd.ne'
  let e := h'.toOpenPartialHomeomorph u
  have hv : AnalyticAt ℝ e.symm (u w) :=
    e.analyticAt_symm' h'.mem_toOpenPartialHomeomorph_source ha h'.hasFDerivAt.fderiv
  have hl : ∀ᶠ x in 𝓝 w, e.symm (u x) = x := h.eventually_left_inverse hd.ne'
  have hr : ∀ᶠ t in 𝓝 (u w), u (e.symm t) = t := h.eventually_right_inverse hd.ne'
  have he : deriv e.symm (u w) = (deriv u w)⁻¹ :=
    (h.to_localInverse hd.ne').hasDerivAt.deriv
  rw [← hu]
  exact ⟨e.symm, hv, hl.self_of_nhds, he, hr, hl⟩

private theorem unit_analytic (hg : AnalyticAt ℝ g w) (hne : g w ≠ 0) (l : ℝ) :
    AnalyticAt ℝ (fun x => |g x| ^ l) w := by
  have hu : AnalyticAt ℝ (fun x => |g x|) w := by
    rcases lt_or_gt_of_ne hne with hn | hp
    · apply hg.neg.congr
      filter_upwards [hg.continuousAt.eventually (gt_mem_nhds hn)] with x hx
      exact (abs_of_neg hx).symm
    · apply hg.congr
      filter_upwards [hg.continuousAt.eventually (lt_mem_nhds hp)] with x hx
      exact (abs_of_pos hx).symm
  apply ((hu.log (abs_pos.mpr hne)).mul (analyticAt_const (v := l))).rexp.congr
  filter_upwards [hg.continuousAt.eventually_ne hne] with x hx
  exact (Real.rpow_def_of_pos (abs_pos.mpr hx) l).symm

/-- A real analytic germ of finite positive order admits an absolute power chart. -/
theorem exists_absPowerChart (ha : AnalyticAt ℝ K w) (hn : 0 < n)
    (ho : analyticOrderAt K w = n) : ∃ v, IsAbsPowerChart K w n v := by
  obtain ⟨g, hg, hne, hk⟩ := ha.analyticOrderAt_eq_natCast.mp ho
  let B := fun x => |g x| ^ ((n : ℝ)⁻¹)
  let u := fun x => (x - w) * B x
  have hb : AnalyticAt ℝ B w := unit_analytic hg hne _
  have hp : 0 < B w := Real.rpow_pos_of_pos (abs_pos.mpr hne) _
  have hu : AnalyticAt ℝ u w := (analyticAt_id.sub analyticAt_const).mul hb
  have hd : deriv u w = B w := by
    have he := (((hasDerivAt_id' w).sub_const w).mul hb.differentiableAt.hasDerivAt).deriv
    change deriv ((fun x => x - w) * B) w = B w
    simpa using he
  have h0 : u w = 0 := by simp [u]
  obtain ⟨v, hv, hv0, hvd, hr, _⟩ := inverse hu (hd.symm ▸ hp) h0
  rw [hd] at hvd
  have ht : ∀ᶠ t in 𝓝 (0 : ℝ), |K (v t)| = |t| ^ n := by
    have hvt : Tendsto v (𝓝 0) (𝓝 w) := hv0 ▸ hv.continuousAt
    filter_upwards [hr, hvt.eventually hk] with t h1 h2
    conv_rhs => rw [← h1]
    rw [h2, smul_eq_mul, abs_mul, abs_pow]
    simp only [u, B, abs_mul, mul_pow, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
      Real.rpow_inv_natCast_pow (abs_nonneg _) hn.ne']
  exact ⟨v, hn, hv, hv0, hvd.symm ▸ inv_pos.mpr hp, ht⟩

/-- Each small closed ball has chart endpoints on opposite sides of zero.
The derivative stays positive throughout the intervening interval. -/
theorem IsAbsPowerChart.intervals (H : IsAbsPowerChart K w n v) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, ∃ a b : ℝ, 0 < a ∧ 0 < b ∧
      v (-a) = w - r ∧ v b = w + r ∧
      ∀ t ∈ Icc (-a) b, AnalyticAt ℝ v t ∧ 0 < deriv v t ∧ |K (v t)| = |t| ^ n := by
  have hd := H.analytic.deriv.continuousAt.eventually (lt_mem_nhds H.slope)
  obtain ⟨δ, hδ, he⟩ := Metric.mem_nhds_iff.mp
    (H.analytic.eventually_analyticAt.and (hd.and H.power))
  have hc : ContinuousOn v (ball 0 δ) := fun _ hx => (he hx).1.continuousAt.continuousWithinAt
  have hm := strictMonoOn_of_deriv_pos (convex_ball (0:ℝ) δ) hc
    (fun _ hx => (he (interior_subset hx)).2.1)
  have h := H.analytic.hasStrictDerivAt
  let u := HasStrictDerivAt.localInverse v (deriv v 0) 0 h H.slope.ne'
  have hi : ∀ᶠ x in 𝓝 w, v (u x) = x := H.center ▸ h.eventually_right_inverse H.slope.ne'
  have ht : Tendsto u (𝓝 w) (𝓝 0) := by
    have hc' : ContinuousAt u (v 0) := (h.to_localInverse H.slope.ne').hasDerivAt.continuousAt
    have he' : u (v 0) = 0 := (h.eventually_left_inverse H.slope.ne').self_of_nhds
    rw [← H.center]
    have hct := hc'.tendsto
    rw [he'] at hct
    exact hct
  have hs := hi.and (ht.eventually (ball_mem_nhds _ hδ))
  have ht' : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hl : Tendsto (fun r => w - r) (𝓝[>] (0:ℝ)) (𝓝 w) := by
    simpa using (tendsto_const_nhds (x := w)).sub ht'
  have hr : Tendsto (fun r => w + r) (𝓝[>] (0:ℝ)) (𝓝 w) := by
    simpa using (tendsto_const_nhds (x := w)).add ht'
  filter_upwards [self_mem_nhdsWithin, hl.eventually hs, hr.eventually hs] with r
    (hp : 0 < r) ⟨hl',ha⟩ ⟨hr',hb⟩
  refine ⟨-u (w-r), u (w+r), neg_pos.mpr ?_, ?_, by rwa [neg_neg], hr', ?_⟩
  · rw [← hm.lt_iff_lt ha (mem_ball_self hδ), hl', H.center]
    linarith
  · rw [← hm.lt_iff_lt (mem_ball_self hδ) hb, hr', H.center]
    linarith
  rw [neg_neg]
  exact fun _ hx => he ((convex_ball (0:ℝ) δ).ordConnected.out ha hb hx)

variable {a b r : ℝ}

private theorem exact_volume (hn : 0 < n)
    (h₁ : 0 < a) (h₂ : 0 < b) (hl : v (-a) = w - r) (hu : v b = w + r)
    (he : ∀ t ∈ Icc (-a) b, AnalyticAt ℝ v t ∧ 0 < deriv v t ∧ |K (v t)| = |t| ^ n) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0,
      let t := ε ^ ((n : ℝ)⁻¹)
      sublevelVolume (fun x => |K x|) w r ε = ENNReal.ofReal (v t - v (-t)) ∧
      (sublevelVolume (fun x => |K x|) w r ε).toReal = v t - v (-t) := by
  have hab := (neg_nonpos.mpr h₁.le).trans h₂.le
  have hc : ContinuousOn v (Icc (-a) b) :=
    fun t ht => (he t ht).1.continuousAt.continuousWithinAt
  have hm := strictMonoOn_of_deriv_pos (convex_Icc _ _) hc
    (fun t ht => (he t (interior_subset ht)).2.1)
  have ha := hc.image_Icc_of_monotoneOn hab hm.monotoneOn
  rw [hl, hu] at ha
  have hh : 0 < (n : ℝ)⁻¹ := by positivity
  have hs : Tendsto (fun ε => ε ^ ((n : ℝ)⁻¹)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have ht := (Real.continuousAt_rpow_const 0 _ (Or.inr hh.le)).tendsto
    rw [Real.zero_rpow hh.ne'] at ht
    exact ht.mono_left nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin, hs.eventually (gt_mem_nhds h₁),
    hs.eventually (gt_mem_nhds h₂)] with ε hp hs₁ hs₂
  let t := ε ^ ((n : ℝ)⁻¹)
  have hp' : 0 < ε := hp
  have ht : 0 < t := Real.rpow_pos_of_pos hp' _
  have ht' := (neg_lt_neg (show t < a from hs₁))
  have ht'' : t < b := hs₂
  have hle := neg_le_self ht.le
  have hl' := Icc_subset_Icc ht'.le ht''.le
  have ht₁ := hl' (left_mem_Icc.mpr hle)
  have ht₂ := hl' (right_mem_Icc.mpr hle)
  have heq : ball w r ∩ {x | |K x| ≤ ε} = Icc (v (-t)) (v t) := by
    rw [Real.ball_eq_Ioo]
    ext x
    constructor
    · rintro ⟨hx, hx'⟩
      obtain ⟨y, hy, rfl⟩ := (show x ∈ v '' Icc (-a) b by rw [ha]; exact Ioo_subset_Icc_self hx)
      have hpow : |y| ^ n ≤ t ^ n := by
        rw [← (he y hy).2.2, Real.rpow_inv_natCast_pow hp'.le hn.ne']
        exact hx'
      obtain ⟨h₁, h₂⟩ := abs_le.mp ((pow_le_pow_iff_left₀ (abs_nonneg y) ht.le hn.ne').mp hpow)
      exact ⟨hm.monotoneOn ht₁ hy h₁, hm.monotoneOn hy ht₂ h₂⟩
    · intro hx
      have him := (hc.mono hl').image_Icc_of_monotoneOn hle (hm.monotoneOn.mono hl')
      obtain ⟨y, hy, rfl⟩ := (show x ∈ v '' Icc (-t) t by rwa [him])
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · rw [← hl]
        exact hm (left_mem_Icc.mpr hab) (hl' hy) (ht'.trans_le hy.1)
      · rw [← hu]
        exact hm (hl' hy) (right_mem_Icc.mpr hab) (hy.2.trans_lt ht'')
      change |K (v y)| ≤ ε
      rw [(he y (hl' hy)).2.2]
      exact (pow_le_pow_left₀ (abs_nonneg y) (abs_le.mpr hy) n).trans_eq
        (Real.rpow_inv_natCast_pow hp'.le hn.ne')
  dsimp only [sublevelVolume]
  rw [heq, Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr (hm.monotoneOn ht₁ ht₂ hle))]
  exact ⟨rfl, rfl⟩

private theorem widths (H : IsAbsPowerChart K w n v) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ᶠ ε : ℝ in 𝓝[>] 0,
      let t := ε ^ ((n : ℝ)⁻¹)
      sublevelVolume (fun x => |K x|) w r ε = ENNReal.ofReal (v t - v (-t)) ∧
      (sublevelVolume (fun x => |K x|) w r ε).toReal = v t - v (-t) := by
  filter_upwards [H.intervals] with r ⟨a,b,ha,hb,hl,hu,he⟩
  exact exact_volume H.pos ha hb hl hu he

/-- The eventual sublevel volume is the width between the two roots. -/
theorem IsAbsPowerChart.sublevel (H : IsAbsPowerChart K w n v) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ᶠ ε : ℝ in 𝓝[>] 0, sublevelVolume (fun x => |K x|) w r ε =
      ENNReal.ofReal (v (ε ^ ((n : ℝ)⁻¹)) - v (-(ε ^ ((n : ℝ)⁻¹)))) :=
  (widths H).mono fun _ hr => hr.mono fun _ hε => hε.1

/-- By `IsAbsPowerChart.sublevel` the volume is eventually finite. The normalized width tends
to twice the slope of the chart at zero. -/
theorem IsAbsPowerChart.tendsto_sublevel (H : IsAbsPowerChart K w n v) :
    ∀ᶠ r : ℝ in 𝓝[>] 0,
      Tendsto (fun ε : ℝ => (sublevelVolume (fun x => |K x|) w r ε).toReal /
        ε ^ ((n : ℝ)⁻¹)) (𝓝[>] 0) (𝓝 (2 * deriv v 0)) := by
  have hn := H.pos
  let l := (n : ℝ)⁻¹
  have hl : 0 < l := by unfold l; positivity
  have ht : Tendsto (fun ε : ℝ => ε ^ l) (𝓝[>] 0) (𝓝[≠] 0) := by
    have h := (Real.continuousAt_rpow_const 0 _ (Or.inr hl.le)).tendsto
    rw [Real.zero_rpow hl.ne'] at h
    refine tendsto_nhdsWithin_iff.mpr ⟨h.mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact (Real.rpow_pos_of_pos hε l).ne'
  have hd := H.analytic.differentiableAt.hasDerivAt
  have hm : HasDerivAt (fun t => v (-t)) (deriv v 0 * -1) 0 := by
    have hd' : HasDerivAt v (deriv v 0) (-0) := by rwa [neg_zero]
    exact hd'.comp 0 (hasDerivAt_id' (0 : ℝ)).neg
  have hd' : HasDerivAt (fun t => v t - v (-t)) (2 * deriv v 0) 0 := by
    rw [show 2 * deriv v 0 = deriv v 0 - deriv v 0 * -1 by ring]
    exact hd.sub hm
  filter_upwards [widths H] with r he
  apply (hd'.tendsto_slope_zero.comp ht).congr'
  filter_upwards [he] with ε hε
  simp only [Function.comp_apply, smul_eq_mul, zero_add, neg_zero, sub_self, sub_zero,
    div_eq_inv_mul, hε.2, l]

end Cslib.MachineLearning
