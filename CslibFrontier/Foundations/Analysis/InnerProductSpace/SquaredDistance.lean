/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Analysis.InnerProductSpace.MetricProjection
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Analysis.Calculus.FDeriv.Const
import Mathlib.Tactic.Linarith

/-!
# Derivative of the squared distance to a convex set

The first-order remainder lies between the squared change of the projection
residual and the squared norm of the increment. This gives both differentiability
and the Lipschitz estimate, without differentiating the metric projection.
-/

public section

open Metric Set InnerProductSpace
open scoped RealInnerProductSpace

namespace Cslib

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {s : Set E}

/-- The distance defined using the nearest point agrees with the metric infimum. -/
theorem distToSet_eq_infDist (hne : s.Nonempty) (hc : IsComplete s) (hs : Convex ℝ s) (x : E) :
    distToSet s x = infDist x s := by
  simp only [distToSet, norm_sub_metricProjection hne hc hs, infDist_eq_iInf, dist_eq_norm]

private theorem sq_dist_remainder (hne : s.Nonempty) (hc : IsComplete s) (hs : Convex ℝ s)
    (x h : E) :
    let u := x - metricProjection s x
    let v := x + h - metricProjection s (x + h)
    ‖v - u‖ ^ 2 ≤ infDist (x + h) s ^ 2 - infDist x s ^ 2 - 2 * ⟪u, h⟫ ∧
    infDist (x + h) s ^ 2 - infDist x s ^ 2 - 2 * ⟪u, h⟫ ≤ ‖h‖ ^ 2 := by
  intro u v
  rw [← distToSet_eq_infDist hne hc hs, ← distToSet_eq_infDist hne hc hs x]
  change ‖v - u‖ ^ 2 ≤ ‖v‖ ^ 2 - ‖u‖ ^ 2 - 2 * ⟪u, h⟫ ∧
    ‖v‖ ^ 2 - ‖u‖ ^ 2 - 2 * ⟪u, h⟫ ≤ ‖h‖ ^ 2
  constructor
  · have ht : ⟪u, u + h - v⟫ ≤ 0 := by
      rw [show u + h - v = metricProjection s (x + h) - metricProjection s x by
        unfold u v; abel]
      exact inner_sub_metricProjection_le_zero hc hs x (metricProjection_mem hne hc hs _)
    rw [inner_sub_right, inner_add_right, real_inner_self_eq_norm_sq] at ht
    rw [norm_sub_sq_real, real_inner_comm u v]
    linarith
  · have ht : ‖v‖ ≤ ‖u + h‖ := by
      rw [show u + h = x + h - metricProjection s x by unfold u; abel]
      exact distToSet_le_norm_sub hc hs (metricProjection_mem hne hc hs x) (x + h)
    have ht' := pow_le_pow_left₀ (norm_nonneg _) ht 2
    rw [norm_add_sq_real] at ht'
    linarith

/-- The derivative of the squared distance is twice the residual from the closest point. -/
theorem hasFDerivAt_infDist_sq (hne : s.Nonempty) (hc : IsComplete s) (hs : Convex ℝ s) (x : E) :
    HasFDerivAt (fun y => infDist y s ^ 2)
      ((2 : ℝ) • toDualMap ℝ E (x - metricProjection s x)) x := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc'
  filter_upwards [ball_mem_nhds (0 : E) hc'] with h hh
  obtain ⟨hl, hu⟩ := sq_dist_remainder hne hc hs x h
  change ‖infDist (x + h) s ^ 2 - infDist x s ^ 2 - 2 * ⟪x - metricProjection s x, h⟫‖ ≤ c * ‖h‖
  rw [Real.norm_of_nonneg ((sq_nonneg _).trans hl)]
  rw [sq ‖h‖] at hu
  exact hu.trans (mul_le_mul_of_nonneg_right (mem_ball_zero_iff.mp hh).le (norm_nonneg _))

/-- Squared distance is differentiable everywhere, including on the boundary. -/
theorem differentiable_infDist_sq [CompleteSpace E] (hs : Convex ℝ s) :
    Differentiable ℝ (fun y => infDist y s ^ 2) := by
  rcases s.eq_empty_or_nonempty with rfl | hne
  · simp
  intro x
  simpa only [infDist_closure] using
    (hasFDerivAt_infDist_sq hne.closure isClosed_closure.isComplete hs.closure x).differentiableAt

/-- The squared distance to a convex set in a Hilbert space has a 2-Lipschitz
derivative. The set need not be closed. -/
theorem lipschitzWith_fderiv_infDist_sq [CompleteSpace E] (hs : Convex ℝ s) :
    LipschitzWith 2 (fderiv ℝ (fun y => infDist y s ^ 2)) := by
  rcases s.eq_empty_or_nonempty with rfl | hne
  · simpa using (LipschitzWith.const (0 : E →L[ℝ] ℝ) (X := E)).weaken
      (show (0 : NNReal) ≤ 2 by simp)
  have hc := isClosed_closure (s := s) |>.isComplete
  have hn := hne.closure
  have hd (x : E) := (hasFDerivAt_infDist_sq hn hc hs.closure x).fderiv
  simp only [infDist_closure] at hd
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have h := sq_dist_remainder hn hc hs.closure y (x - y)
  rw [add_sub_cancel] at h
  have hu := (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp
    (h.1.trans h.2)
  rw [hd, hd, dist_eq_norm, dist_eq_norm, ← smul_sub, ← map_sub, norm_smul,
    LinearIsometry.norm_map]
  simpa using mul_le_mul_of_nonneg_left hu (show (0 : ℝ) ≤ 2 by norm_num)

end Cslib
