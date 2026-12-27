/-
Copyright (c) 2026 Richard Dodson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Richard Dodson
-/

module
-- upstream: candidate

public import CslibFrontier.MachineLearning.SingularLearning.LearningCoefficient.VolumeOrder

/-!
# Comparing sublevel volumes near a point

Two-sided comparison of losses by positive constants preserves the power and the
logarithmic multiplicity of their sublevel volumes on sufficiently small balls.
In particular, a continuous factor positive at the center can depend on every
coordinate of an absolute monomial.

## Main results

* `HasVolumeOrder.of_comparable` transfers a volume order under local two-sided bounds.
* `HasVolumeOrder.mul_unit` allows a continuous factor positive at the center.
* `hasVolumeOrder_unit_mul_absMonomial` counts the coordinates tied for the largest power.
* `hasVolumeOrder_unit_mul_abs_sub_rpow` gives multiplicity one for a power at any real center.
-/

public section

open MeasureTheory Metric Set Filter Finset
open scoped Topology ENNReal
namespace Cslib.MachineLearning

section Comparison
variable {E : Type*} [PseudoMetricSpace E] [MeasureSpace E]
  {K L u : E → ℝ} {w : E} {r l : ℝ} {m : ℕ}

private theorem scaled_bounds (h : VolumeBounds K w r l m) {d : ℝ} (hd : 0 < d) :
    ∃ a A : ℝ, 0 < a ∧ 0 < A ∧ ∀ᶠ ε : ℝ in 𝓝[>] 0,
      ENNReal.ofReal (a * ε ^ l * (-Real.log ε) ^ m) ≤ sublevelVolume K w r (d * ε) ∧
      sublevelVolume K w r (d * ε) ≤ ENNReal.ofReal (A * ε ^ l * (-Real.log ε) ^ m) := by
  obtain ⟨c, C, hc, hcC, he⟩ := h
  have hC := hc.trans_le hcC
  have ht : Tendsto (fun ε : ℝ => d * ε) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa using (tendsto_nhdsWithin_of_tendsto_nhds
        (s := Ioi (0 : ℝ)) (tendsto_id (α := ℝ) (x := 𝓝 0) |>.const_mul d))
    · exact eventually_mem_nhdsWithin.mono fun ε hε => mul_pos hd hε
  refine ⟨c * d ^ l * (1 / 2) ^ m, C * d ^ l * 2 ^ m, by positivity, by positivity, ?_⟩
  filter_upwards [ht.eventually he, self_mem_nhdsWithin,
    Real.tendsto_log_nhdsGT_zero.eventually (eventually_lt_atBot (-(2 * |Real.log d|)))]
    with ε hε hp hl
  have hp' : 0 < ε := hp
  have hl' : Real.log ε < -(2 * |Real.log d|) := hl
  have hn : 0 < -Real.log ε := by linarith [abs_nonneg (Real.log d)]
  have lo : 1 / 2 * (-Real.log ε) ≤ -Real.log (d * ε) := by
    rw [Real.log_mul hd.ne' hp'.ne']
    linarith [le_abs_self (Real.log d)]
  have hi : -Real.log (d * ε) ≤ 2 * (-Real.log ε) := by
    rw [Real.log_mul hd.ne' hp'.ne']
    linarith [neg_le_abs (Real.log d)]
  refine ⟨le_trans (ENNReal.ofReal_le_ofReal ?_) hε.1,
    le_trans hε.2 (ENNReal.ofReal_le_ofReal ?_)⟩
  · rw [Real.mul_rpow hd.le hp'.le]
    have := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) lo m)
      (show 0 ≤ c * (d ^ l * ε ^ l) by positivity)
    rw [mul_pow] at this
    convert this using 1
    ring
  · rw [Real.mul_rpow hd.le hp'.le]
    have := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (le_trans (by positivity) lo) hi m)
      (show 0 ≤ C * (d ^ l * ε ^ l) by positivity)
    rw [mul_pow] at this
    convert this using 1
    ring

/-- Local two-sided comparison preserves both the exponent and logarithmic multiplicity. -/
theorem HasVolumeOrder.of_comparable (h : HasVolumeOrder K w l m) {a A : ℝ}
    (ha : 0 < a) (hA : 0 < A) (he : ∀ᶠ x in 𝓝 w, a * K x ≤ L x ∧ L x ≤ A * K x) :
    HasVolumeOrder L w l m := by
  obtain ⟨R, hR, hh⟩ := Metric.mem_nhds_iff.mp he
  refine ⟨h.1, h.2.1, ?_⟩
  filter_upwards [h.2.2, nhdsWithin_le_nhds (Iio_mem_nhds hR)] with r hr hr'
  have hx := (ball_subset_ball (x := w) (show r < R from hr').le).trans hh
  obtain ⟨c, _, hc, _, h₁⟩ := scaled_bounds hr (inv_pos.mpr hA)
  obtain ⟨_, C, _, _, h₂⟩ := scaled_bounds hr (inv_pos.mpr ha)
  refine ⟨c, max c C, hc, le_max_left _ _, ?_⟩
  filter_upwards [h₁, h₂, self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)] with ε hl hu hε hε'
  have hp : 0 < ε := hε
  have hn := neg_pos.mpr (Real.log_neg hp hε')
  constructor
  · apply hl.1.trans
    apply measure_mono
    rintro x ⟨hb, hK⟩
    exact ⟨hb, (hx hb).2.trans ((le_inv_mul_iff₀ hA).mp hK)⟩
  · have hle : sublevelVolume L w r ε ≤ sublevelVolume K w r (a⁻¹ * ε) := by
      apply measure_mono
      rintro x ⟨hb, hL⟩
      exact ⟨hb, (le_inv_mul_iff₀ ha).mpr ((hx hb).1.trans hL)⟩
    exact (hle.trans hu.2).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)) (by positivity)))

private theorem max_zero_order :
    HasVolumeOrder (fun x => max 0 (K x)) w l m ↔ HasVolumeOrder K w l m := by
  have he (r : ℝ) : VolumeBounds (fun x => max 0 (K x)) w r l (m - 1) ↔
      VolumeBounds K w r l (m - 1) := by
    have hv : ∀ᶠ ε : ℝ in 𝓝[>] 0,
        sublevelVolume (fun x => max 0 (K x)) w r ε = sublevelVolume K w r ε := by
      filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      simp [sublevelVolume, max_le_iff, hε.le]
    unfold VolumeBounds
    apply exists_congr
    intro c
    apply exists_congr
    intro C
    refine and_congr_right fun _ => and_congr_right fun _ => eventually_congr ?_
    filter_upwards [hv] with ε hε
    rw [hε]
  simp only [HasVolumeOrder, he]

/-- Multiplication near the center by a function continuous and positive there
preserves both the exponent and logarithmic multiplicity. -/
theorem HasVolumeOrder.mul_unit (h : HasVolumeOrder K w l m)
    (hu : ContinuousAt u w) (hp : 0 < u w) (he : L =ᶠ[𝓝 w] fun x => u x * K x) :
    HasVolumeOrder L w l m := by
  apply max_zero_order.mp
  apply (max_zero_order.mpr h).of_comparable (half_pos hp) (show 0 < 2 * u w by positivity)
  filter_upwards [he, hu.eventually (Ioo_mem_nhds (half_lt_self hp)
    (show u w < 2 * u w by linarith))] with x hx hb
  have hx0 := (half_pos hp).trans hb.1
  have eq : max 0 (L x) = u x * max 0 (K x) := by
    rw [hx, mul_max_of_nonneg _ _ hx0.le, mul_zero]
  rw [eq]
  exact ⟨mul_le_mul_of_nonneg_right hb.1.le (le_max_left _ _),
    mul_le_mul_of_nonneg_right hb.2.le (le_max_left _ _)⟩

end Comparison

/-- For a positive continuous factor times an absolute monomial at the origin,
the exponent is the least reciprocal power. The multiplicity counts its ties. -/
theorem hasVolumeOrder_unit_mul_absMonomial {ι : Type*} [Fintype ι]
    {a : ι → ℝ} {l : ℝ} {L u : (ι → ℝ) → ℝ}
    (ha : ∀ i, 0 < a i) (hl : IsLeast (Set.range fun i => (a i)⁻¹) l)
    (hu : ContinuousAt u 0) (hp : 0 < u 0)
    (he : L =ᶠ[𝓝 0] fun x => u x * ∏ i, |x i| ^ a i) :
    HasVolumeOrder L 0 l #{i | (a i)⁻¹ = l} := by
  apply (hasVolumeOrder_absMonomial ha hl).mul_unit hu hp
  simpa only [absMonomial_eq] using he

/-- At any real center, a positive power of the distance times a factor
continuous and positive there has reciprocal exponent and multiplicity one. -/
theorem hasVolumeOrder_unit_mul_abs_sub_rpow {L u : ℝ → ℝ} {w a : ℝ}
    (ha : 0 < a) (hu : ContinuousAt u w) (hp : 0 < u w)
    (he : L =ᶠ[𝓝 w] fun x => u x * |x - w| ^ a) :
    HasVolumeOrder L w a⁻¹ 1 := by
  refine HasVolumeOrder.mul_unit (K := fun x => |x - w| ^ a) ?_ hu hp he
  refine ⟨(inv_pos.mpr ha).le, Nat.one_pos, ?_⟩
  filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
  refine ⟨2, 2, by norm_num, le_rfl, ?_⟩
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (Real.rpow_pos_of_pos hr a))]
    with ε (hε : 0 < ε) (hεr : ε < r ^ a)
  have ht := (Real.rpow_inv_lt_iff_of_pos hε.le hr.le ha).mpr hεr
  have hs : {x : ℝ | |x - w| ^ a ≤ ε} = closedBall w (ε ^ a⁻¹) := by
    ext x
    rw [mem_ofPred_eq, mem_closedBall, Real.dist_eq,
      Real.le_rpow_inv_iff_of_pos (abs_nonneg _) hε.le ha]
  simp only [sublevelVolume, hs, Set.inter_eq_right.mpr (closedBall_subset_ball ht),
    Real.volume_closedBall, Nat.sub_self, pow_zero, mul_one]
  exact ⟨le_rfl, le_rfl⟩

end Cslib.MachineLearning
