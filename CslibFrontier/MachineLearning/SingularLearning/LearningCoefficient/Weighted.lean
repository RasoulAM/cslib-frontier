/-
Copyright (c) 2026 Richard Dodson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Richard Dodson
-/

module
-- upstream: candidate

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import CslibFrontier.MachineLearning.SingularLearning.LearningCoefficient.VolumeOrder
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import CslibFrontier.MachineLearning.SingularLearning.LearningCoefficient.ExactPowerZeta
import Mathlib.LinearAlgebra.Matrix.Diagonal

/-!
# The learning coefficient of a weighted-homogeneous function

A function `f` on `ι → ℝ` is weighted homogeneous of degree `D` for the weights `wt` when
`f (fun i => t ^ wt i * x i) = t ^ D * f x` for all `t > 0`. If such an `f` is continuous and
positive away from the origin, and `D > 0`, then for `ε > 0` its sublevel sets are images of
`{x | f x ≤ 1}` under diagonal dilations, the volume of `{x | f x ≤ ε}` is
`ε ^ ((∑ i, wt i) / D)` times the volume of `{x | f x ≤ 1}`, and the small sublevel sets lie
inside any ball of positive radius about the origin.

The weights are necessarily positive. A nonpositive weight would keep the dilations of the
corresponding unit vector in a compact segment while the function grew without bound.

## Main results

* `tendsto_log_sublevelVolume_of_weightedHomogeneous`: on every ball about the origin the
  ratio `log (sublevelVolume f 0 r ε) / log ε` converges to `(∑ i, wt i) / D`. This is
  the convergence hypothesis that `learningCoeff_add_separate` asks of one summand.
* `eventually_sublevelVolume_eq_of_weightedHomogeneous` gives the exact small sublevel volumes.
* `zeta_of_weightedHomogeneous` gives the entire remainder after removing the simple pole.
* `hasVolumeOrder_of_weightedHomogeneous`: the logarithmic multiplicity is one.
* `learningCoeff_of_weightedHomogeneous`: the coefficient at the origin is `(∑ i, wt i) / D`.

For example `x ^ 2 + y ^ 4` has coefficient `3 / 4`, and `‖x‖ ^ 2` on `ι → ℝ` has
`Fintype.card ι / 2`, in agreement with `learningCoeff_norm_sub_sq`.
-/

public section

namespace Cslib.MachineLearning

open Filter MeasureTheory Metric
open scoped ENNReal Topology

variable {ι : Type*} [Fintype ι] {wt : ι → ℝ} {D r : ℝ} {f : (ι → ℝ) → ℝ}

private theorem sublevel_inside_ball (hw : ∀ i, 0 < wt i) (hd : 0 < D)
    (hc : Continuous f) (hp : ∀ x ≠ 0, 0 < f x)
    (hh : ∀ t : ℝ, 0 < t → ∀ x, f (fun i => t ^ wt i * x i) = t ^ D * f x)
    (hr : 0 < r) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), {x | f x ≤ ε} ⊆ Metric.ball 0 r := by
  obtain ⟨c, hpos, hmin⟩ := (isCompact_sphere (0 : ι → ℝ) r).exists_forall_le'
    hc.continuousOn (a := 0) (fun x hx => hp x (by rintro rfl; simp [hr.ne] at hx))
  filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hpos)] with ε hε
  intro x hx
  by_contra hout
  let g (t : ℝ) := fun i => t ^ wt i * x i
  have hg : Continuous g := continuous_pi fun i =>
    (Real.continuous_rpow_const (hw i).le).mul continuous_const
  have hg0 : g 0 = 0 := by ext i; simp [g, Real.zero_rpow (hw i).ne']
  have hg1 : g 1 = x := by ext i; simp [g]
  obtain ⟨t, ht, he⟩ := intermediate_value_Icc zero_le_one hg.norm.continuousOn
    (show r ∈ Set.Icc ‖g 0‖ ‖g 1‖ by
      rw [hg0, hg1, norm_zero]
      exact ⟨hr.le, by simpa [Metric.mem_ball] using hout⟩)
  change ‖g t‖ = r at he
  have ht0 : 0 < t := ht.1.lt_of_ne (by rintro rfl; rw [hg0, norm_zero] at he; exact hr.ne he)
  have h := hmin (g t) (by simpa [Metric.mem_sphere] using he)
  change c ≤ f (fun i => t ^ wt i * x i) at h
  rw [hh _ ht0] at h
  have hfx : 0 ≤ f x := nonneg_of_mul_nonneg_right (hpos.le.trans h)
    (Real.rpow_pos_of_pos ht0 D)
  exact (not_lt_of_ge (h.trans ((mul_le_of_le_one_left hfx
    (Real.rpow_le_one ht0.le ht.2 hd.le)).trans hx))) hε

private theorem volume_dilate (hd : 0 < D) (hc : Continuous f)
    (hh : ∀ t : ℝ, 0 < t → ∀ x, f (fun i => t ^ wt i * x i) = t ^ D * f x)
    {ε : ℝ} (hε : 0 < ε) :
    volume {x | f x ≤ ε} =
      ENNReal.ofReal (ε ^ ((∑ i, wt i) / D)) * volume {x | f x ≤ 1} := by
  classical
  let t := ε ^ D⁻¹
  have ht : 0 < t := Real.rpow_pos_of_pos hε _
  let A := Matrix.diagonal (fun i => t ^ wt i)
  have hdet : A.det = ε ^ ((∑ i, wt i) / D) := by
    rw [div_eq_inv_mul, Real.rpow_mul hε.le, Real.rpow_sum_of_pos ht]
    exact Matrix.det_diagonal
  have hpos : 0 < A.det := hdet.symm ▸ Real.rpow_pos_of_pos hε _
  have hpre : A.mulVecLin ⁻¹' {x | f x ≤ ε} = {x | f x ≤ 1} := by
    ext x
    simp only [A, Matrix.mulVecLin_diagonal, Set.mem_preimage, Set.mem_ofPred_eq]
    change f (fun i => t ^ wt i * x i) ≤ ε ↔ f x ≤ 1
    rw [hh _ ht, show t ^ D = ε from Real.rpow_inv_rpow hε.le hd.ne']
    simpa using (mul_le_mul_iff_right₀ hε (b := f x) (c := 1))
  have h := congrArg (fun μ : Measure (ι → ℝ) => μ {x | f x ≤ ε})
    (Real.smul_map_diagonal_volume_pi hpos.ne')
  rw [_root_.smul_apply, smul_eq_mul, abs_of_pos hpos, hdet,
    Measure.map_apply (LinearMap.continuous_on_pi _).measurable
      (measurableSet_le hc.measurable measurable_const), hpre] at h
  exact h.symm

omit [Fintype ι] in
private theorem weight_pos (hd : 0 < D) (hc : Continuous f) (hp : ∀ x ≠ 0, 0 < f x)
    (hh : ∀ t : ℝ, 0 < t → ∀ x, f (fun i => t ^ wt i * x i) = t ^ D * f x)
    (i : ι) : 0 < wt i := by
  classical
  by_contra! hn
  let e : ι → ℝ := fun j => if j = i then 1 else 0
  have he := hp e (fun h => by simpa [e] using congrFun h i)
  obtain ⟨u, _, hu⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr (zero_le_one' ℝ))
    (show Continuous (fun a : ℝ => f (a • e)) from hc.comp
      (continuous_id.smul continuous_const)).continuousOn
  obtain ⟨t, ht, ht'⟩ := ((eventually_ge_atTop (1 : ℝ)).and
    ((tendsto_rpow_atTop hd).eventually (eventually_gt_atTop (f (u • e) / f e)))).exists
  have ht0 := zero_lt_one.trans_le ht
  have hm : f ((t ^ wt i) • e) ≤ f (u • e) :=
    hu ⟨(Real.rpow_pos_of_pos ht0 _).le, Real.rpow_le_one_of_one_le_of_nonpos ht hn⟩
  have h : (t ^ wt i) • e = fun j => t ^ wt j * e j := by
    ext j
    by_cases hj : j = i <;> simp [e, hj]
  rw [h, hh t ht0 e] at hm
  exact (not_lt_of_ge hm) ((div_lt_iff₀ he).mp ht')

/-- The exact small-threshold volume law holds on every positive-radius ball. -/
private theorem sublevelVolume_of_weightedHomogeneous
    (hd : 0 < D) (hc : Continuous f) (hp : ∀ x ≠ 0, 0 < f x)
    (hh : ∀ t : ℝ, 0 < t → ∀ x, f (fun i => t ^ wt i * x i) = t ^ D * f x) :
    0 ≤ (∑ i, wt i) / D ∧ 0 < (volume {x | f x ≤ 1}).toReal ∧
      ∀ r : ℝ, 0 < r → ∀ᶠ ε : ℝ in 𝓝[>] 0, sublevelVolume f 0 r ε =
        ENNReal.ofReal (ε ^ ((∑ i, wt i) / D) * (volume {x | f x ≤ 1}).toReal) := by
  have hw := weight_pos hd hc hp hh
  have h0 : f 0 = 0 := by
    have h := hh 2 (by norm_num) 0
    have h2 := Real.one_lt_rpow (show (1 : ℝ) < 2 by norm_num) hd
    simp only [Pi.zero_apply, mul_zero, Pi.zero_def.symm] at h
    have he : (2 ^ D - 1) * f 0 = 0 := by rw [sub_mul, ← h, one_mul, sub_self]
    exact (mul_eq_zero.mp he).resolve_left (sub_ne_zero.mpr h2.ne')
  let V := volume {x | f x ≤ 1}
  have hV : 0 < V := Measure.measure_pos_of_mem_nhds volume
    (hc.continuousAt.preimage_mem_nhds (Iic_mem_nhds (h0 ▸ zero_lt_one)))
  have hf : V ≠ ⊤ := by
    have he : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε := self_mem_nhdsWithin
    obtain ⟨ε, hε, hs⟩ := (he.and (sublevel_inside_ball hw hd hc hp hh zero_lt_one)).exists
    have h := (measure_mono (μ := volume) hs).trans_lt measure_ball_lt_top
    rw [volume_dilate hd hc hh hε] at h
    exact fun ht => h.ne (ENNReal.mul_eq_top.mpr
      (.inl ⟨(ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hε _)).ne', ht⟩))
  refine ⟨div_nonneg (Finset.sum_nonneg fun i _ => (hw i).le) hd.le,
    ENNReal.toReal_pos hV.ne' hf, fun r hr => ?_⟩
  filter_upwards [sublevel_inside_ball hw hd hc hp hh hr, self_mem_nhdsWithin] with ε hs he
  rw [sublevelVolume, Set.inter_eq_right.mpr hs, volume_dilate hd hc hh he,
    ENNReal.ofReal_mul (Real.rpow_pos_of_pos he _).le, ENNReal.ofReal_toReal hf]

/-- The unit sublevel has positive, finite volume. -/
theorem volume_unit_sublevel_pos_of_weightedHomogeneous
    (hd : 0 < D) (hc : Continuous f) (hp : ∀ x ≠ 0, 0 < f x)
    (hh : ∀ t : ℝ, 0 < t → ∀ x, f (fun i => t ^ wt i * x i) = t ^ D * f x) :
    0 < (volume {x | f x ≤ 1}).toReal := by
  exact (sublevelVolume_of_weightedHomogeneous hd hc hp hh).2.1

/-- On every ball around zero the small sublevel volumes are given by the unit sublevel
volume times the threshold raised to the sum of the weights divided by the degree. -/
theorem eventually_sublevelVolume_eq_of_weightedHomogeneous
    (hd : 0 < D) (hc : Continuous f) (hp : ∀ x ≠ 0, 0 < f x)
    (hh : ∀ t : ℝ, 0 < t → ∀ x, f (fun i => t ^ wt i * x i) = t ^ D * f x)
    (hr : 0 < r) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, sublevelVolume f 0 r ε =
      ENNReal.ofReal (ε ^ ((∑ i, wt i) / D) * (volume {x | f x ≤ 1}).toReal) := by
  exact (sublevelVolume_of_weightedHomogeneous hd hc hp hh).2.2 r hr

/-- For a continuous weighted-homogeneous function of positive degree that is positive away from
the origin, the logarithmic volume ratio converges to the sum of the weights divided by the
degree, on every ball about the origin. -/
theorem tendsto_log_sublevelVolume_of_weightedHomogeneous
    (hd : 0 < D) (hc : Continuous f) (hp : ∀ x ≠ 0, 0 < f x)
    (hh : ∀ t : ℝ, 0 < t → ∀ x, f (fun i => t ^ wt i * x i) = t ^ D * f x)
    (hr : 0 < r) :
    Tendsto (fun ε : ℝ => (sublevelVolume f 0 r ε).log / (Real.log ε : EReal))
      (𝓝[>] 0) (𝓝 (((∑ i, wt i) / D : ℝ) : EReal)) := by
  obtain ⟨_, hv, h⟩ := sublevelVolume_of_weightedHomogeneous hd hc hp hh
  let V := volume {x | f x ≤ 1}
  let a := (∑ i, wt i) / D
  have ht := (Real.tendsto_log_nhdsGT_zero.const_div_atBot (Real.log V.toReal)).const_add a
  rw [add_zero] at ht
  apply (EReal.tendsto_coe.mpr ht).congr'
  filter_upwards [h r hr, self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)]
    with ε hvol hε h1
  have he : 0 < ε := hε
  rw [hvol, ENNReal.log_ofReal_of_pos (by positivity), ← EReal.coe_div,
    Real.log_mul (by positivity) hv.ne', Real.log_rpow he, add_div,
    mul_div_cancel_right₀ _ (Real.log_neg he h1).ne]

/-- A weighted-homogeneous loss positive away from zero has volume exponent given by the
sum of the weights divided by the degree and logarithmic multiplicity one. -/
theorem hasVolumeOrder_of_weightedHomogeneous (hd : 0 < D) (hc : Continuous f)
    (hp : ∀ x ≠ 0, 0 < f x)
    (hh : ∀ t : ℝ, 0 < t → ∀ x, f (fun i => t ^ wt i * x i) = t ^ D * f x) :
    HasVolumeOrder f 0 ((∑ i, wt i) / D) 1 := by
  obtain ⟨ha, hv, h⟩ := sublevelVolume_of_weightedHomogeneous hd hc hp hh
  refine ⟨ha, Nat.one_pos, ?_⟩
  filter_upwards [self_mem_nhdsWithin] with r hr
  refine ⟨_, _, hv, le_rfl, ?_⟩
  filter_upwards [h r hr] with ε he
  rw [he, Nat.sub_self, pow_zero, mul_one, mul_comm]
  exact ⟨le_rfl, le_rfl⟩

/-- The local learning coefficient at the origin of a continuous weighted-homogeneous function of
positive degree that is positive away from the origin is the sum of the weights divided by the
degree. -/
theorem learningCoeff_of_weightedHomogeneous (hd : 0 < D)
    (hc : Continuous f) (hp : ∀ x ≠ 0, 0 < f x)
    (hh : ∀ t : ℝ, 0 < t → ∀ x, f (fun i => t ^ wt i * x i) = t ^ D * f x) :
    learningCoeff f 0 = (((∑ i, wt i) / D : ℝ) : EReal) := by
  exact (hasVolumeOrder_of_weightedHomogeneous hd hc hp hh).learningCoeff_eq

/-- In positive dimension the zeta integral has one simple pole at the negative volume
exponent, with residue the exponent times the volume of the unit sublevel. -/
theorem zeta_of_weightedHomogeneous [Nonempty ι]
    (hd : 0 < D) (hc : Continuous f) (hp : ∀ x ≠ 0, 0 < f x)
    (hh : ∀ t : ℝ, 0 < t → ∀ x, f (fun i => t ^ wt i * x i) = t ^ D * f x)
    (hr : 0 < r) :
    ∃ G : ℂ → ℂ, Differentiable ℂ G ∧ ∀ z : ℂ,
      (IntegrableOn (fun x => (f x : ℂ) ^ z) (ball 0 r) ↔ -((∑ i, wt i) / D) < z.re) ∧
      (-((∑ i, wt i) / D) < z.re → (∫ x in ball 0 r, (f x : ℂ) ^ z) =
        G z + ((((∑ i, wt i) / D) * (volume {x | f x ≤ 1}).toReal : ℝ) : ℂ) /
          (z + (((∑ i, wt i) / D : ℝ) : ℂ))) := by
  have hl := div_pos (Finset.sum_pos (fun i _ => weight_pos hd hc hp hh i)
    Finset.univ_nonempty) hd
  have hv := volume_unit_sublevel_pos_of_weightedHomogeneous hd hc hp hh
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ι → ℝ) r).bddAbove_image hc.continuousOn
  have hB := (ae_restrict_mem (μ := volume) (measurableSet_ball (x := (0 : ι → ℝ)) (ε := r))).mono
    (fun x hx => hM ⟨x, ball_subset_closedBall hx, rfl⟩)
  have : IsFiniteMeasure (volume.restrict (ball (0 : ι → ℝ) r)) :=
    isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  apply zeta_of_exact_power_sublevels _ hl hv hc.aemeasurable ⟨M, hB⟩
  filter_upwards [eventually_sublevelVolume_eq_of_weightedHomogeneous hd hc hp hh hr] with ε he
  rwa [Measure.restrict_apply' measurableSet_ball, Set.inter_comm]

end Cslib.MachineLearning
