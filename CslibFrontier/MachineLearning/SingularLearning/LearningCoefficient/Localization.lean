/-
Copyright (c) 2026 Richard Dodson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Richard Dodson
-/

module
-- upstream: candidate

public import CslibFrontier.MachineLearning.SingularLearning.LearningCoefficient
public import Mathlib.Topology.Order.LocalExtr

/-!
# Learning coefficients on a fixed ball

The coefficient at a point is a limit over shrinking balls. A single ball can contain a
different point with smaller coefficient. This file gives a criterion for eventual equality
and a separate formula for an arbitrary fixed ball.

## Main results

* `eventually_volumeExponent_eq_iff_isLocalMin` characterizes stabilization at a local minimum.
* `eventually_volumeExponent_eq_of_finite` uses a finite range near the center.
* `isLeast_volumeExponent_of_eqOn` handles a uniformly positive exterior cutoff.
* `isLeast_volumeExponent_cutoff` uses the constant one outside the ball.

## Scope

These statements concern the lower volume exponent only. They use the existing definition
of `learningCoeff` and require neither a sublevel asymptotic nor an analytic loss.
-/

public section

open Filter MeasureTheory Metric Set
open scoped Topology ENNReal

namespace Cslib.MachineLearning
variable {E : Type*} [PseudoMetricSpace E] [MeasureSpace E]
  {K : E → ℝ} {w : E} {r : ℝ}

private theorem le_volumeExponent_of_isCompact {S : Set E} (hc : IsCompact S) (hcov : ball w r ⊆ S)
    {v : EReal} (h : ∀ x ∈ S, v ≤ learningCoeff K x) :
    v ≤ volumeExponent K w r := by
  classical
  refine EReal.ge_of_forall_gt_iff_ge.1 fun a ha => ?_
  obtain ⟨b, hab, hb⟩ := EReal.lt_iff_exists_real_btwn.1 ha
  have hloc (x : S) : ∃ δ > 0, (b : EReal) < volumeExponent K x.val δ := by
    have ht := hb.trans_le (h x.val x.property)
    rw [← not_le, learningCoeff_le_iff] at ht
    push Not at ht
    exact ht
  choose δ hδ hlt using hloc
  obtain ⟨I, hI⟩ := hc.elim_finite_subcover (fun x : S => ball x.val (δ x))
    (fun _ => isOpen_ball) (fun x hx => mem_iUnion.mpr
      ⟨⟨x, hx⟩, mem_ball_self (hδ _)⟩)
  have hall : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ x ∈ I,
      sublevelVolume K x.val (δ x) t < ENNReal.ofReal (t ^ b) :=
    (eventually_all_finset I).mpr fun x _ =>
      eventually_sublevelVolume_lt_of_lt_volumeExponent (hlt x)
  apply le_volumeExponent_of_eventually_le
  filter_upwards [hall, eventually_const_mul_rpow_lt (ENNReal.natCast_ne_top I.card)
    (EReal.coe_lt_coe_iff.mp hab)] with t ht hsmall
  let U (x : S) := ball x.val (δ x) ∩ {y | K y ≤ t}
  have hs : ball w r ∩ {y | K y ≤ t} ⊆ ⋃ x ∈ I, U x := by
    intro y hy
    obtain ⟨x, hx, hyx⟩ := mem_iUnion₂.mp (hI (hcov hy.1))
    exact mem_iUnion₂.mpr ⟨x, hx, hyx, hy.2⟩
  refine (measure_mono hs).trans ((measure_biUnion_finset_le I U).trans ?_)
  refine (Finset.sum_le_sum fun x hx => (ht x hx).le).trans ?_
  simpa only [Finset.sum_const, nsmul_eq_mul] using hsmall.le

/-- A uniformly positive exterior cutoff makes the ball exponent a minimum on a compact cover. -/
theorem isLeast_volumeExponent_of_eqOn (K : E → ℝ) {S : Set E} (hc : IsCompact S) (hne : S.Nonempty)
    (hsub : ball w r ⊆ S) (L : E → ℝ) (hi : EqOn L K (ball w r))
    {c : ℝ} (hp : 0 < c) (ho : ∀ x ∉ ball w r, c ≤ L x) :
    IsLeast (learningCoeff L '' S) (volumeExponent K w r) := by
  have hle (x : E) : volumeExponent K w r ≤ learningCoeff L x := by
    apply le_trans _ (volumeExponent_le_learningCoeff L x one_pos)
    apply volumeExponent_le_of_subset one_pos
    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hp)] with ε hε
    intro y hy
    have hm : y ∈ ball w r := by
      by_contra hh
      exact (not_le.mpr hε) ((ho y hh).trans hy.2)
    exact ⟨hm, (hi hm).symm.le.trans (by simpa only [one_mul, Set.mem_ofPred_eq] using hy.2)⟩
  obtain ⟨x, hx, hmin⟩ := exists_isMinOn_learningCoeff L hc hne
  have hupper : learningCoeff L x ≤ volumeExponent K w r := by
    apply (le_volumeExponent_of_isCompact hc hsub (K := L) (fun _ hy => hmin hy)).trans
    apply volumeExponent_le_of_subset one_pos
    exact Eventually.of_forall fun t y hy =>
      ⟨hy.1, (hi hy.1).le.trans (by simpa only [one_mul, Set.mem_ofPred_eq] using hy.2)⟩
  exact ⟨⟨x, hx, le_antisymm hupper (hle x)⟩, forall_mem_image.mpr fun y _ => hle y⟩

variable {S : Set E}

/-- With a compact neighborhood, small balls give equality exactly at local minima. -/
theorem eventually_volumeExponent_eq_iff_isLocalMin (K : E → ℝ)
    (hc : IsCompact S) (hn : S ∈ 𝓝 w) :
    (∀ᶠ r in 𝓝[>] (0 : ℝ), volumeExponent K w r = learningCoeff K w) ↔
      IsLocalMin (learningCoeff K) w := by
  constructor
  · intro h
    obtain ⟨r, he, hr⟩ := (h.and self_mem_nhdsWithin).exists
    filter_upwards [ball_mem_nhds w hr] with x hx using
      he.ge.trans (volumeExponent_le_learningCoeff_of_mem_ball K hx)
  · intro h
    obtain ⟨R, hR, hsub⟩ := Metric.mem_nhds_iff.mp
      (inter_mem hn (show {x | learningCoeff K w ≤ learningCoeff K x} ∈ 𝓝 w from h))
    have hsmall : closedBall w (R / 2) ⊆ ball w R := closedBall_subset_ball (half_lt_self hR)
    have hc' : IsCompact (S ∩ closedBall w (R / 2)) := hc.inter_right isClosed_closedBall
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Iio_mem_nhds (half_pos hR))] with r hr hrR
    refine le_antisymm (volumeExponent_le_learningCoeff K w hr)
      (le_volumeExponent_of_isCompact hc' ?_ (fun _ hx => (hsub (hsmall hx.2)).2))
    intro x hx
    have hb : x ∈ closedBall w (R / 2) :=
      ball_subset_closedBall (ball_subset_ball (le_of_lt hrR) hx)
    exact ⟨(hsub (hsmall hb)).1, hb⟩

/-- A finite local range of coefficients forces stabilization at the center. -/
theorem eventually_volumeExponent_eq_of_finite (hc : IsCompact S) (hn : S ∈ 𝓝 w)
    {A : Set EReal} (hf : A.Finite) (h : ∀ᶠ x in 𝓝 w, learningCoeff K x ∈ A) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), volumeExponent K w r = learningCoeff K w := by
  apply (eventually_volumeExponent_eq_iff_isLocalMin K hc hn).mpr
  have hall : ∀ᶠ x in 𝓝 w, ∀ b ∈ A ∩ Iio (learningCoeff K w), b < learningCoeff K x :=
    (eventually_all_finite (hf.inter_of_left _)).mpr fun b hb =>
      lowerSemicontinuous_learningCoeff K w b hb.2
  filter_upwards [h, hall] with x hx hlow
  exact le_of_not_gt fun hlt => (lt_irrefl _) (hlow _ ⟨hx, hlt⟩)

/-- The minimum formula on a compact closure uses the loss cut off outside the open ball. -/
theorem isLeast_volumeExponent_cutoff (K : E → ℝ) (hr : 0 < r)
    (hc : IsCompact (closure (ball w r))) [DecidablePred (· ∈ ball w r)] :
    IsLeast (learningCoeff ((ball w r).piecewise K (fun _ => 1)) ''
      closure (ball w r)) (volumeExponent K w r) := by
  exact isLeast_volumeExponent_of_eqOn K hc ⟨w, subset_closure (mem_ball_self hr)⟩ subset_closure _
    (Set.piecewise_eqOn _ _ _) zero_lt_one (fun _ hx => by simp [hx])

end Cslib.MachineLearning
