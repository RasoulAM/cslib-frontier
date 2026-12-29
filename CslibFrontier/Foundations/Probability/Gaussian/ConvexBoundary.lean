/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Topology.MetricSpace.Thickening
import CslibFrontier.Foundations.MeasureTheory.Measure.Regular
import CslibFrontier.Foundations.Probability.ConvexTest
import CslibFrontier.Foundations.Probability.Gaussian.PolyhedralShell
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Tactic.Linarith

/-!
# Gaussian probability near a convex boundary

A uniform strip bound for polyhedra controls the Gaussian probability of the
points near both a convex set and its complement. This is a Gaussian boundary
estimate for the convex tests in [O'Donnell, Theorem 5.38][ODonnell2014].

[Bentkus, §1, (1.3)–(1.4), p. 401][Bentkus2004] gives the two one-sided bounds
with coefficient at most `4 d^(1/4)`. [Raič, Proposition 1.1 and Theorem 1.2][Raic2019]
relates finite widths to Gaussian perimeter and improves the coefficient. Enlarging
the widths and passing to the limit includes the closed edges and zero radii.
Here a direct packing and dilation argument gives coefficient `7 d^(1/4)`.

The compact approximation uses finite sets of witnesses on both sides. There is
no measurability or interior assumption on the convex set itself.
-/

public section

open MeasureTheory ProbabilityTheory Real Module Set Metric Filter
open scoped RealInnerProductSpace Topology

namespace Cslib.ForMathlib.ProbabilityTheory

private theorem finite_witnesses {X : Type*} [MetricSpace X] {s K : Set X} {r : ℝ}
    (hK : IsCompact K) (h : K ⊆ thickening r s) :
    ∃ A : Set X, A.Finite ∧ A ⊆ s ∧ K ⊆ thickening r A := by
  have hcov : K ⊆ ⋃ y : s, ball y.val r := by
    intro x hx
    obtain ⟨y, hy, hxy⟩ := mem_thickening_iff.mp (h hx)
    exact mem_iUnion.mpr ⟨⟨y, hy⟩, hxy⟩
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover _ (fun _ => isOpen_ball) hcov
  refine ⟨Subtype.val '' (↑t : Set s), t.finite_toSet.image _,
    image_subset_iff.mpr (fun y _ => y.property), ?_⟩
  intro x hx
  obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.mp (ht hx)
  exact mem_thickening_iff.mpr ⟨y.val, mem_image_of_mem _ hy, hxy⟩

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {s K : Set E} {r t : ℝ}

omit [FiniteDimensional ℝ E] in
private theorem inner_sub_le_dist (v : E) {x y : E}
    (h : dist x y < r) : ⟪v, x⟫ - ⟪v, y⟫ ≤ ‖v‖ * r := by
  rw [← inner_sub_right]
  exact (real_inner_le_norm v (x - y)).trans
    (mul_le_mul_of_nonneg_left (by rw [dist_eq_norm] at h; exact h.le) (norm_nonneg _))

variable [MeasurableSpace E] [BorelSpace E]

private theorem compact_strip (hs : Convex ℝ s) (hK : IsCompact K)
    (hr : 0 ≤ r) (ht : 0 ≤ t) (h : K ⊆ thickening r s ∩ thickening t sᶜ) :
    (stdGaussian E).real K ≤ 7 * √(√(finrank ℝ E)) * (r + t) := by
  obtain ⟨A, hA, ha, hKA⟩ := finite_witnesses hK (h.trans inter_subset_left)
  obtain ⟨B, hB, hb, hKB⟩ := finite_witnesses hK (h.trans inter_subset_right)
  obtain ⟨F, hin, hout⟩ := Probability.exists_finset_halfspaces_of_isCompact
    hA.isCompact hB.isCompact (hb.trans (compl_subset_compl.mpr (convexHull_min ha hs)))
  let v (i : F) := (InnerProductSpace.toDual ℝ E).symm i.val.1
  have hv (i : F) (x : E) : ⟪v i, x⟫ = i.val.1 x := InnerProductSpace.toDual_symm_apply
  refine (measureReal_mono ?_).trans (measureReal_stdGaussian_halfspace_strip_le
    v (fun i => i.val.2 - ‖v i‖ * t) (add_nonneg hr ht))
  intro z hz
  obtain ⟨u, hu, hzu⟩ := mem_thickening_iff.mp (hKA hz)
  obtain ⟨w, hw, hzw⟩ := mem_thickening_iff.mp (hKB hz)
  constructor
  · intro j
    have hu' : ⟪v j, u⟫ ≤ j.val.2 := by rw [hv]; exact hin hu _ j.property
    linarith [inner_sub_le_dist (v j) hzu]
  · have hex : ¬∀ a ∈ F, a.1 w ≤ a.2 := hout hw
    push Not at hex
    obtain ⟨a, haF, hwa⟩ := hex
    let i : F := ⟨a, haF⟩
    have hw' : i.val.2 < ⟪v i, w⟫ := by rw [hv]; exact hwa
    refine ⟨i, ?_⟩
    rw [dist_comm] at hzw
    linarith [inner_sub_le_dist (v i) hzw]

private theorem open_strip (hs : Convex ℝ s) (hr : 0 ≤ r) (ht : 0 ≤ t) :
    (stdGaussian E).real (thickening r s ∩ thickening t sᶜ) ≤
      7 * √(√(finrank ℝ E)) * (r + t) := by
  by_contra! h
  obtain ⟨K, hsub, hK, hl⟩ := MeasureTheory.exists_isCompact_lt_measureReal
    (isOpen_thickening.inter isOpen_thickening).measurableSet h
  exact hl.not_ge (compact_strip hs hK hr ht hsub)

/-- A standard Gaussian is within distance `r` of a convex set and distance `t` of its
complement with probability at most `7 d^(1/4) (r + t)`. Zero radii are allowed,
so either one-sided boundary strip is included. -/
theorem measureReal_stdGaussian_cthickening_inter_compl_le (hs : Convex ℝ s)
    (hr : 0 ≤ r) (ht : 0 ≤ t) :
    (stdGaussian E).real (cthickening r s ∩ cthickening t sᶜ) ≤
      7 * √(√(finrank ℝ E)) * (r + t) := by
  have he : Tendsto (fun δ : ℝ => 7 * √(√(finrank ℝ E)) * (r + δ + (t + δ)))
      (𝓝[>] 0) (𝓝 (7 * √(√(finrank ℝ E)) * (r + t))) := by
    have hδ : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    simpa only [add_zero] using
      (((tendsto_const_nhds (x := r)).add hδ).add
        ((tendsto_const_nhds (x := t)).add hδ)).const_mul (7 * √(√(finrank ℝ E)))
  apply ge_of_tendsto he
  filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
  exact (measureReal_mono (inter_subset_inter
    (cthickening_subset_thickening' (by positivity) (lt_add_of_pos_right r hδ) s)
    (cthickening_subset_thickening' (by positivity) (lt_add_of_pos_right t hδ) sᶜ))).trans
    (open_strip hs (by positivity) (by positivity))

end Cslib.ForMathlib.ProbabilityTheory
