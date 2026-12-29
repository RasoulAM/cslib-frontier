/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Topology.MetricSpace.Thickening
import CslibFrontier.Foundations.Analysis.Calculus.LipschitzSmoothing
import CslibFrontier.Foundations.Analysis.InnerProductSpace.SquaredDistance
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# A differentiable cutoff around a convex set

[Bentkus, Lemma 2.2, p. 402][Bentkus2004] gives a differentiable cutoff in
Euclidean space with derivative Lipschitz constant at most `8/ε²`. We use the piecewise
quadratic profile of [Raič, Lemma 2.1, pp. 8–9][Raic2019] for the outer cutoff. The argument
here applies in a real Hilbert space and gives the weaker constant `16/ε²`.

The first smoothed step `Real.stepSmoothing` at half the width decreases
quadratically on either side of the midpoint. Writing
it as a second difference of squared distances to nested closed neighborhoods
gives a Lipschitz derivative without differentiating at the join by hand.
-/

open intervalIntegral

public section

open Metric Set

namespace Cslib

variable {ε : ℝ}

/-- On the sloping part of the ramp the integral is a trapezoid area. -/
private theorem integral_ramp {a b : ℝ} (hε : 0 < ε) (ha : ε / 2 ≤ a)
    (hab : a ≤ b) (hb : b ≤ ε) :
    (∫ t in a..b, max 0 (min 1 ((ε - t) / (ε / 2)))) =
      ((b - a) * ε - (b ^ 2 - a ^ 2) / 2) / (ε / 2) := by
  have he : EqOn (fun t => max 0 (min 1 ((ε - t) / (ε / 2))))
      (fun t => (ε - t) / (ε / 2)) (uIcc a b) := by
    rw [uIcc_of_le hab]
    intro t ht
    dsimp only
    rw [min_eq_right ((div_le_one (half_pos hε)).mpr (by linarith [ht.1])),
      max_eq_right (div_nonneg (sub_nonneg.mpr (ht.2.trans hb)) (half_pos hε).le)]
  rw [integral_congr he, integral_div, integral_sub intervalIntegrable_const
    ((show Continuous (fun x : ℝ => x) from continuous_id).intervalIntegrable _ _),
    integral_const, smul_eq_mul, integral_id]

private theorem step_quadratic (hε : 0 < ε) {d : ℝ} (hd : 0 ≤ d) :
    Real.stepSmoothing 1 0 (ε / 2) d = if d ≤ ε / 2 then 1 - 2 * d ^ 2 / ε ^ 2
      else 2 * max (ε - d) 0 ^ 2 / ε ^ 2 := by
  by_cases he : ε ≤ d
  · rw [Real.stepSmoothing_eq_zero_of_le (half_pos hε) (by norm_num; linarith),
      ite_eq_right (by linarith : ¬d ≤ ε / 2), max_eq_right (sub_nonpos.mpr he)]
    simp
  rw [Cslib.ForMathlib.Real.stepSmoothing_one_eq_integral, zero_add,
    show 2 * (ε / 2) = ε by ring]
  have hi : Continuous (fun t => max 0 (min 1 ((ε - t) / (ε / 2)))) := by fun_prop
  split
  · next h =>
      have hleft : EqOn (fun t => max 0 (min 1 ((ε - t) / (ε / 2))))
          (fun _ => 1) (uIcc d (ε / 2)) := by
        rw [uIcc_of_le h]
        intro t ht
        dsimp only
        rw [min_eq_left ((one_le_div (half_pos hε)).mpr (by linarith [ht.2])),
          max_eq_right zero_le_one]
      rw [← integral_add_adjacent_intervals (hi.intervalIntegrable d (ε / 2))
        (hi.intervalIntegrable _ _), integral_congr hleft, integral_const, smul_eq_mul,
        integral_ramp hε le_rfl (by linarith) (by linarith)]
      field_simp
      ring
  · next h =>
      have hright : EqOn (fun t => max 0 (min 1 ((ε - t) / (ε / 2))))
          (fun _ => 0) (uIcc ε (d + ε / 2)) := by
        rw [uIcc_of_le (by linarith : ε ≤ d + ε / 2)]
        intro t ht
        exact max_eq_left ((min_le_right _ _).trans
          (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht.1) (half_pos hε).le))
      rw [← integral_add_adjacent_intervals (hi.intervalIntegrable d ε)
        (hi.intervalIntegrable _ _), integral_congr hright, integral_const, smul_eq_mul,
        integral_ramp hε (by linarith) (by linarith) le_rfl, max_eq_left (by linarith : 0 ≤ ε - d)]
      field_simp
      ring

variable {X : Type*} [PseudoMetricSpace X] {s : Set X} {x : X}

/-- A quadratic transition from one on the set to zero outside its open
`ε`-neighborhood. Empty sets and nonpositive widths give the zero function. -/
noncomputable def convexCutoff (ε : ℝ) (s : Set X) (x : X) : ℝ :=
  open Classical in
  if 0 < ε ∧ s.Nonempty then Real.stepSmoothing 1 0 (ε / 2) (infDist x s) else 0

theorem convexCutoff_eq (hε : 0 < ε) (hs : s.Nonempty) (x : X) :
    convexCutoff ε s x =
      if infDist x s ≤ ε / 2 then 1 - 2 * infDist x s ^ 2 / ε ^ 2
      else 2 * max (ε - infDist x s) 0 ^ 2 / ε ^ 2 := by
  rw [convexCutoff, ite_eq_left ⟨hε, hs⟩, step_quadratic hε infDist_nonneg]

theorem convexCutoff_eq_one (hε : 0 < ε) (hx : x ∈ s) : convexCutoff ε s x = 1 := by
  rw [convexCutoff, ite_eq_left ⟨hε, x, hx⟩, infDist_zero_of_mem hx]
  exact Real.stepSmoothing_eq_one_of_le (half_pos hε) le_rfl

theorem convexCutoff_eq_zero (hx : x ∉ thickening ε s) : convexCutoff ε s x = 0 := by
  unfold convexCutoff
  split
  · next h =>
      apply Real.stepSmoothing_eq_zero_of_le (half_pos h.1)
      have := not_lt.mp (mt (mem_thickening_iff_infDist_lt h.2).mpr hx)
      norm_num
      linarith
  · rfl

theorem convexCutoff_mem_Icc (ε : ℝ) (s : Set X) (x : X) : convexCutoff ε s x ∈ Icc 0 1 := by
  unfold convexCutoff
  split
  · next h => exact Real.stepSmoothing_mem_Icc _ _ (half_pos h.1) _
  · exact ⟨le_rfl, zero_le_one⟩

/-- The transition has slope at most `2 / ε`, even for a nonconvex set. -/
theorem lipschitzWith_convexCutoff (ε : ℝ) (s : Set X) :
    LipschitzWith (Real.toNNReal (2 / ε)) (convexCutoff ε s) := by
  by_cases h : 0 < ε ∧ s.Nonempty
  · have hl := (Cslib.ForMathlib.Real.antitone_lipschitzWith_stepSmoothing 1 0 (half_pos h.1)).2
    have he : convexCutoff ε s = Real.stepSmoothing 1 0 (ε / 2) ∘ (fun x => infDist x s) := by
      ext x
      simp only [convexCutoff, ite_eq_left h, Function.comp_apply]
    rw [he]
    simpa only [mul_one, inv_div] using hl.comp (lipschitz_infDist_pt s)
  · have he : convexCutoff ε s = fun _ => 0 := by ext; simp [convexCutoff, h]
    rw [he]
    exact (LipschitzWith.const _).weaken bot_le

section Normed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : Set E}

/-- All upper level sets of the cutoff of a convex set are convex. -/
theorem convex_superlevel_convexCutoff (hK : Convex ℝ K) (ε a : ℝ) :
    Convex ℝ {x | a ≤ convexCutoff ε K x} := by
  by_cases h : 0 < ε ∧ K.Nonempty
  · intro x hx y hy b c hb hc hbc
    simp only [mem_ofPred_eq, convexCutoff, ite_eq_left h] at hx hy ⊢
    let t := max (infDist x K) (infDist y K)
    have ht : a ≤ Real.stepSmoothing 1 0 (ε / 2) t := by
      rcases max_choice (infDist x K) (infDist y K) with hxy | hxy
      · exact (show t = _ from hxy).symm ▸ hx
      · exact (show t = _ from hxy).symm ▸ hy
    apply ht.trans
    apply (Cslib.ForMathlib.Real.antitone_lipschitzWith_stepSmoothing 1 0 (half_pos h.1)).1
    by_contra! hlt
    obtain ⟨u, hu, hu'⟩ := exists_between hlt
    have hx' := (mem_thickening_iff_infDist_lt h.2).mpr ((le_max_left _ _).trans_lt hu)
    have hy' := (mem_thickening_iff_infDist_lt h.2).mpr ((le_max_right _ _).trans_lt hu)
    exact hu'.not_ge ((mem_thickening_iff_infDist_lt h.2).mp
      (hK.thickening u hx' hy' hb hc hbc)).le
  · simp only [convexCutoff, ite_eq_right h]
    exact fun _ hx _ _ _ _ _ _ _ => hx

theorem infDist_cthickening_eq_max (x : E) (K : Set E) (hε : 0 ≤ ε) :
    infDist x (cthickening ε K) = max (infDist x K - ε) 0 := by
  rcases K.eq_empty_or_nonempty with rfl | hK
  · simp [max_eq_right (neg_nonpos.mpr hε)]
  have hn := hK.mono (self_subset_cthickening (δ := ε) K)
  apply eq_of_forall_gt_iff
  intro t
  rcases le_or_gt t 0 with ht | ht
  · exact iff_of_false (not_lt.mpr (ht.trans infDist_nonneg))
      (not_lt.mpr (ht.trans (le_max_right _ _)))
  rw [← mem_thickening_iff_infDist_lt hn, thickening_cthickening ht hε,
    mem_thickening_iff_infDist_lt hK, max_lt_iff, and_iff_left ht, sub_lt_iff_lt_add]

private theorem step_eq_diff {d : ℝ} (hε : 0 < ε) (hd : 0 ≤ d) :
    Real.stepSmoothing 1 0 (ε / 2) d = 1 - (2 / ε ^ 2) * (d ^ 2 -
      (max (d - ε / 2) 0 ^ 2 + max (d - ε / 2) 0 ^ 2) + max (d - ε) 0 ^ 2) := by
  rw [step_quadratic hε hd]
  split
  · next h =>
      rw [max_eq_right (sub_nonpos.mpr h), max_eq_right (by linarith : d - ε ≤ 0)]
      ring
  · next h =>
      rw [max_eq_left (by linarith : 0 ≤ d - ε / 2)]
      rcases le_total d ε with he | he
      · rw [max_eq_right (sub_nonpos.mpr he), max_eq_left (sub_nonneg.mpr he)]
        field_simp
        ring
      · rw [max_eq_left (sub_nonneg.mpr he), max_eq_right (sub_nonpos.mpr he)]
        field_simp
        ring

end Normed

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {K : Set E}

private theorem cutoff_deriv (hK : Convex ℝ K) (ε : ℝ) :
    Differentiable ℝ (convexCutoff ε K) ∧
      LipschitzWith (Real.toNNReal (16 / ε ^ 2)) (fderiv ℝ (convexCutoff ε K)) := by
  by_cases h : 0 < ε ∧ K.Nonempty
  · let q (s : Set E) := fun y => infDist y s ^ 2
    let A := cthickening (ε / 2) K
    let B := cthickening ε K
    have hA := hK.cthickening (ε / 2)
    have hB := hK.cthickening ε
    have hd (x : E) := (differentiable_infDist_sq hK x).hasFDerivAt
    have ha (x : E) := (differentiable_infDist_sq hA x).hasFDerivAt
    have hb (x : E) := (differentiable_infDist_sq hB x).hasFDerivAt
    let L (x : E) := fderiv ℝ (q K) x - (fderiv ℝ (q A) x + fderiv ℝ (q A) x) +
      fderiv ℝ (q B) x
    have he : convexCutoff ε K = fun x =>
        1 - (2 / ε ^ 2) • (q K x - (q A x + q A x) + q B x) := by
      ext x
      simp only [convexCutoff, ite_eq_left h, q, A, B, smul_eq_mul,
        infDist_cthickening_eq_max x K h.1.le,
        infDist_cthickening_eq_max x K (half_pos h.1).le, step_eq_diff h.1 infDist_nonneg]
    have hf (x : E) : HasFDerivAt (convexCutoff ε K) (-((2 / ε ^ 2) • L x)) x := by
      rw [he]
      exact ((((hd x).sub ((ha x).add (ha x))).add (hb x)).const_smul (2 / ε ^ 2)).const_sub 1
    refine ⟨fun x => (hf x).differentiableAt, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    have la := lipschitzWith_fderiv_infDist_sq hA
    have hl := ((lipschitzWith_fderiv_infDist_sq hK).sub (la.add la)).add
      (lipschitzWith_fderiv_infDist_sq hB)
    have ht : dist (L x) (L y) ≤ 8 * dist x y := by
      simpa only [L, q, A, B, NNReal.coe_add, NNReal.coe_ofNat,
        show (2 : ℝ) + (2 + 2) + 2 = 8 by norm_num] using hl.dist_le_mul x y
    rw [(hf x).fderiv, (hf y).fderiv, dist_neg_neg, dist_eq_norm, ← smul_sub,
      norm_smul, ← dist_eq_norm, Real.norm_of_nonneg (by positivity),
      Real.coe_toNNReal _ (by positivity)]
    exact (mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ 2 / ε ^ 2)).trans_eq (by ring)
  · have he : convexCutoff ε K = fun _ => 0 := by ext; simp [convexCutoff, h]
    rw [he]
    exact ⟨differentiable_const _, by simpa using
      (LipschitzWith.const (0 : E →L[ℝ] ℝ) (X := E)).weaken (by exact bot_le)⟩

/-- For a convex set the cutoff is Fréchet differentiable everywhere. -/
theorem differentiable_convexCutoff (hK : Convex ℝ K) (ε : ℝ) :
    Differentiable ℝ (convexCutoff ε K) :=
  (cutoff_deriv hK ε).1

/-- A dimension-independent Lipschitz bound on the derivative of the cutoff. -/
theorem lipschitzWith_fderiv_convexCutoff (hK : Convex ℝ K) (ε : ℝ) :
    LipschitzWith (Real.toNNReal (16 / ε ^ 2)) (fderiv ℝ (convexCutoff ε K)) :=
  (cutoff_deriv hK ε).2

end Cslib
