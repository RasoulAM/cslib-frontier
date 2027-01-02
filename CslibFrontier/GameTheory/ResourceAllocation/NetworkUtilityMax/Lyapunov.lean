/-
Copyright (c) 2026 Phillipp Schoppmann, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Topology.Defs.Filter
public import Mathlib.Topology.UniformSpace.Basic
import CslibFrontier.Foundations.Analysis.Calculus.Barbalat
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order.Compact

/-!
# Projected-drift Lyapunov and Barbalat analysis tools

This module provides the domain-independent real-analysis and Carathéodory integral-trajectory
infrastructure shared by wireline and wireless dual congestion control ([OzdaglarSrikant2007],
§22.1, pp. 575–578):

* Uniform inverse continuity of any strictly antitone map on `[0, X]` without assuming continuity
  (`uniform_modulus_of_strictAntiOn`).
* Projected drift `projDrift` and quadratic Lyapunov function `lyapunov`, together with their
  Carathéodory integral differentiation identity (`lyapunov_sub_eq_integral`), monotonicity
  (`antitoneOn_lyapunov_of_pointwise_nonpos`), and integral Barbalat convergence criterion
  (`tendsto_zero_of_lyapunov_pointwise_le_neg`).

## Main definitions

* `Cslib.GameTheory.projDrift`: projected price drift `(a)^+_b = max a 0` when `b ≤ 0` and `a`
  when `b > 0` ([OzdaglarSrikant2007], Eq. (22.13)).
* `Cslib.GameTheory.lyapunov`: quadratic Lyapunov function `V(p) = (1 / 2) ∑_l (p_l - p*_l)^2`.

## References

* [OzdaglarSrikant2007]
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace Cslib.GameTheory

/-! ### Uniform inverse modulus and integral Barbalat lemma -/

/-- Uniform continuity of the inverse of any strictly antitone function on a bounded interval
`[0, X]`: small changes in `f a` force small changes in `a` (without assuming continuity of `f`). -/
theorem uniform_modulus_of_strictAntiOn {f : ℝ → ℝ} (hf : StrictAntiOn f (Ici 0))
    {X : ℝ} (hX : 0 ≤ X) {ε : ℝ} (hε : 0 < ε) :
    ∃ η > 0, ∀ a ∈ Icc 0 X, ∀ b ∈ Icc 0 X, |f a - f b| < η → |a - b| < ε := by
  rcases eq_or_lt_of_le hX with rfl | _
  · refine ⟨1, zero_lt_one, fun a ha b hb _ => ?_⟩
    have ha0 : a = 0 := le_antisymm ha.2 ha.1
    have hb0 : b = 0 := le_antisymm hb.2 hb.1
    simp [ha0, hb0, hε]
  by_contra hnot
  push Not at hnot
  have hpair : ∀ n : ℕ, ∃ p : ℝ × ℝ, p ∈ Icc 0 X ×ˢ Icc 0 X ∧
      |f p.1 - f p.2| < 1 / ((n : ℝ) + 1) ∧ ε ≤ |p.1 - p.2| := fun n => by
    obtain ⟨a, ha, b, hb, hfab, hab⟩ := hnot (1 / ((n : ℝ) + 1)) (by positivity)
    exact ⟨(a, b), ⟨ha, hb⟩, hfab, hab⟩
  choose p hp_mem hp_f hp_d using hpair
  obtain ⟨⟨a₀, b₀⟩, ⟨ha₀, hb₀⟩, φ, hφ_mono, hφ_lim⟩ :=
    (isCompact_Icc.prod isCompact_Icc).tendsto_subseq hp_mem
  have ha_lim : Tendsto (fun n => (p (φ n)).1) atTop (𝓝 a₀) :=
    (continuous_fst.tendsto _).comp hφ_lim
  have hb_lim : Tendsto (fun n => (p (φ n)).2) atTop (𝓝 b₀) :=
    (continuous_snd.tendsto _).comp hφ_lim
  have hdist_ge : ε ≤ |a₀ - b₀| :=
    ge_of_tendsto (ha_lim.sub hb_lim).abs (Eventually.of_forall fun n => hp_d (φ n))
  have hcontra : ∀ {x y : ℝ}, x ∈ Icc 0 X → y ∈ Icc 0 X → x < y →
      ∀ {u v : ℕ → ℝ}, (∀ n, u n ∈ Icc 0 X) → (∀ n, v n ∈ Icc 0 X) →
      Tendsto u atTop (𝓝 x) → Tendsto v atTop (𝓝 y) →
      (∀ n, |f (u n) - f (v n)| < 1 / ((φ n : ℝ) + 1)) → False := by
    intro x y hx hy hxy u v hu hv hu_lim hv_lim hgap
    set c₁ := (2 * x + y) / 3
    set c₂ := (x + 2 * y) / 3
    have hc₁0 : 0 ≤ c₁ := by dsimp only [c₁]; linarith [hx.1, hy.1]
    have hc₂0 : 0 ≤ c₂ := by dsimp only [c₂]; linarith [hx.1, hy.1]
    have hδ : 0 < f c₁ - f c₂ := sub_pos.mpr (hf hc₁0 hc₂0 (by dsimp only [c₁, c₂]; linarith))
    have hev_u : ∀ᶠ n in atTop, u n < c₁ :=
      hu_lim.eventually (Iio_mem_nhds (by dsimp only [c₁]; linarith))
    have hev_v : ∀ᶠ n in atTop, c₂ < v n :=
      hv_lim.eventually (Ioi_mem_nhds (by dsimp only [c₂]; linarith))
    have hev_inv : ∀ᶠ n in atTop, 1 / ((φ n : ℝ) + 1) < f c₁ - f c₂ :=
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ_mono.tendsto_atTop).eventually
        (Iio_mem_nhds hδ)
    obtain ⟨n, hnu, hnv, hninv⟩ := (hev_u.and (hev_v.and hev_inv)).exists
    have hf1 : f c₁ < f (u n) := hf (hu n).1 hc₁0 hnu
    have hf2 : f (v n) < f c₂ := hf hc₂0 (hv n).1 hnv
    linarith [(abs_lt.mp (hgap n)).2]
  rcases lt_or_gt_of_ne (sub_ne_zero.mp (abs_pos.mp (hε.trans_le hdist_ge))) with hlt | hgt
  · exact hcontra ha₀ hb₀ hlt (fun n => (hp_mem (φ n)).1) (fun n => (hp_mem (φ n)).2)
      ha_lim hb_lim fun n => hp_f (φ n)
  · exact hcontra hb₀ ha₀ hgt (fun n => (hp_mem (φ n)).2) (fun n => (hp_mem (φ n)).1)
      hb_lim ha_lim fun n => by
        rw [abs_sub_comm]
        exact hp_f (φ n)

/-! ### Projected drift and quadratic Lyapunov machinery -/

/-- Projected price drift `(a)^+_b = max a 0` when `b ≤ 0` and `a` when `b > 0`
([OzdaglarSrikant2007], §22.1, Eq. (22.13), p. 575). -/
@[expose] noncomputable def projDrift (a b : ℝ) : ℝ :=
  if b ≤ 0 then max a 0 else a

/-- Quadratic Lyapunov function `V(p) = (1 / 2) ∑_l (p_l - p*_l)^2`
([OzdaglarSrikant2007], §22.1, p. 575). -/
@[expose] noncomputable def lyapunov {L : Type*} [Fintype L] (pStar p : L → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ l, (p l - pStar l) ^ 2

theorem lyapunov_nonneg {L : Type*} [Fintype L] (pStar p : L → ℝ) :
    0 ≤ lyapunov pStar p :=
  mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem lyapunov_eq_zero_iff {L : Type*} [Fintype L] {pStar p : L → ℝ} :
    lyapunov pStar p = 0 ↔ p = pStar := by
  constructor
  · intro h
    have hsum : ∑ l, (p l - pStar l) ^ 2 = 0 := by
      unfold lyapunov at h
      linarith
    funext l
    have hl := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg (p i - pStar i)).mp
      hsum l (Finset.mem_univ l)
    linarith [sq_eq_zero_iff.mp hl]
  · rintro rfl
    simp [lyapunov]

theorem mul_projDrift_le {a p pStar : ℝ} (hp : 0 ≤ p) (hpStar : 0 ≤ pStar) :
    (p - pStar) * projDrift a p ≤ (p - pStar) * a := by
  unfold projDrift
  split_ifs with hp0
  · have hpeq : p = 0 := le_antisymm hp0 hp
    rw [hpeq, zero_sub]
    rcases le_total a 0 with ha | ha
    · rw [max_eq_right ha, mul_zero]
      nlinarith
    · rw [max_eq_left ha]
  · exact le_rfl

theorem le_projDrift (a b : ℝ) : a ≤ projDrift a b := by
  unfold projDrift
  split_ifs
  · exact le_max_left a 0
  · exact le_rfl

theorem abs_projDrift_le (a b : ℝ) : |projDrift a b| ≤ |a| := by
  unfold projDrift
  split_ifs
  · rcases le_total a 0 with ha | ha
    · rw [max_eq_right ha, abs_zero]
      exact abs_nonneg a
    · rw [max_eq_left ha]
  · exact le_rfl

theorem integral_traj_sub {p d : ℝ → ℝ}
    (hp : ∀ t ∈ Ici (0 : ℝ), IntervalIntegrable d volume 0 t ∧ p t = p 0 + ∫ s in (0 : ℝ)..t, d s)
    {a b : ℝ} (ha : a ∈ Ici (0 : ℝ)) (hb : b ∈ Ici (0 : ℝ)) :
    IntervalIntegrable d volume a b ∧ p b - p a = ∫ s in a..b, d s := by
  have hd_ab : IntervalIntegrable d volume a b := (hp a ha).1.symm.trans (hp b hb).1
  refine ⟨hd_ab, ?_⟩
  have hadd := intervalIntegral.integral_add_adjacent_intervals (hp a ha).1 hd_ab
  linarith [(hp a ha).2, (hp b hb).2]

theorem continuousOn_of_integral_traj {p d : ℝ → ℝ}
    (hp : ∀ t ∈ Ici (0 : ℝ), IntervalIntegrable d volume 0 t ∧ p t = p 0 + ∫ s in (0 : ℝ)..t, d s)
    {a b : ℝ} (ha : a ∈ Ici (0 : ℝ)) (hb : b ∈ Ici (0 : ℝ)) :
    ContinuousOn p (uIcc a b) := by
  have hsub := integral_traj_sub hp ha hb
  have hcont : ContinuousOn (fun t => p a + ∫ s in a..t, d s) (uIcc a b) :=
    continuousOn_const.add (intervalIntegral.continuousOn_primitive_interval' hsub.1 left_mem_uIcc)
  refine hcont.congr fun t ht => ?_
  have ht0 : t ∈ Ici (0 : ℝ) := (le_min ha hb).trans ht.1
  linarith [(integral_traj_sub hp ha ht0).2]

theorem lyapunov_sub_eq_integral {L : Type*} [Fintype L]
    {p d : ℝ → L → ℝ} {pStar : L → ℝ}
    (hp : ∀ l, ∀ t ∈ Ici (0 : ℝ),
      IntervalIntegrable (fun s => d s l) volume 0 t ∧
        p t l = p 0 l + ∫ s in (0 : ℝ)..t, d s l)
    {a b : ℝ} (ha : a ∈ Ici (0 : ℝ)) (hb : b ∈ Ici (0 : ℝ)) :
    IntervalIntegrable (fun s => ∑ l, (p s l - pStar l) * d s l) volume a b ∧
      lyapunov pStar (p b) - lyapunov pStar (p a) =
        ∫ s in a..b, ∑ l, (p s l - pStar l) * d s l := by
  have hcoord : ∀ l : L,
      IntervalIntegrable (fun s => (p s l - pStar l) * d s l) volume a b ∧
        (p b l - pStar l) ^ 2 - (p a l - pStar l) ^ 2 =
          2 * ∫ s in a..b, (p s l - pStar l) * d s l := by
    intro l
    have hsub := integral_traj_sub (hp l) ha hb
    have hcont : ContinuousOn (fun s => p s l - pStar l) (uIcc a b) :=
      (continuousOn_of_integral_traj (hp l) ha hb).sub continuousOn_const
    have hint : IntervalIntegrable (fun s => (p s l - pStar l) * d s l) volume a b :=
      hsub.1.continuousOn_mul hcont
    refine ⟨hint, ?_⟩
    let q : ℝ → ℝ := fun s => (p a l - pStar l) + ∫ v in a..s, d v l
    have hq_eq : EqOn q (fun s => p s l - pStar l) (uIcc a b) := fun s hs => by
      have hs0 : s ∈ Ici (0 : ℝ) := (le_min ha hb).trans hs.1
      dsimp only [q]
      linarith [(integral_traj_sub (hp l) ha hs0).2]
    have hq_ac : AbsolutelyContinuousOnInterval q a b :=
      (contDiffOn_const.absolutelyContinuousOnInterval).fun_add
        (hsub.1.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc)
    have hq_ae_deriv : ∀ᵐ s, s ∈ uIcc a b → deriv q s = d s l := by
      filter_upwards [hsub.1.ae_hasDerivAt_integral] with s hs hs_mem
      exact ((hs hs_mem a left_mem_uIcc).const_add (p a l - pStar l)).deriv
    have hprod := hq_ac.integral_deriv_mul_eq_sub hq_ac
    have hcongr : ∫ s in a..b, (deriv q s * q s + q s * deriv q s) =
        ∫ s in a..b, 2 * ((p s l - pStar l) * d s l) := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [hq_ae_deriv] with s hs hs_uIoc
      have hs_uIcc : s ∈ uIcc a b := uIoc_subset_uIcc hs_uIoc
      rw [hs hs_uIcc, hq_eq hs_uIcc]
      ring
    rw [hcongr, intervalIntegral.integral_const_mul] at hprod
    rw [hq_eq right_mem_uIcc, hq_eq left_mem_uIcc] at hprod
    linarith [sq (p b l - pStar l), sq (p a l - pStar l)]
  have hint_sum : IntervalIntegrable (fun s => ∑ l, (p s l - pStar l) * d s l) volume a b := by
    simpa only [Finset.sum_fn] using IntervalIntegrable.sum Finset.univ fun l _ => (hcoord l).1
  refine ⟨hint_sum, ?_⟩
  rw [intervalIntegral.integral_finsetSum fun l _ => (hcoord l).1]
  unfold lyapunov
  have hsum : ∑ l, ((p b l - pStar l) ^ 2 - (p a l - pStar l) ^ 2) =
      2 * ∑ l, ∫ s in a..b, (p s l - pStar l) * d s l := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => (hcoord l).2
  rw [Finset.sum_sub_distrib] at hsum
  linarith

/-- Nonincreasing quadratic Lyapunov function from a pointwise nonpositive drift inner product. -/
theorem antitoneOn_lyapunov_of_pointwise_nonpos {L : Type*} [Fintype L]
    {p d : ℝ → L → ℝ} {pStar : L → ℝ}
    (hp : ∀ l, ∀ t ∈ Ici (0 : ℝ),
      IntervalIntegrable (fun s => d s l) volume 0 t ∧
        p t l = p 0 l + ∫ s in (0 : ℝ)..t, d s l)
    (hnonpos : ∀ s ∈ Ici (0 : ℝ), ∑ l, (p s l - pStar l) * d s l ≤ 0) :
    AntitoneOn (fun t => lyapunov pStar (p t)) (Ici 0) := by
  intro a ha b hb hab
  obtain ⟨hint, heq⟩ := lyapunov_sub_eq_integral (pStar := pStar) hp ha hb
  have hle : ∫ s in a..b, ∑ l, (p s l - pStar l) * d s l ≤ ∫ _s in a..b, (0 : ℝ) :=
    intervalIntegral.integral_mono_on hab hint intervalIntegrable_const fun s hs =>
      hnonpos s (ha.trans hs.1)
  rw [intervalIntegral.integral_zero] at hle
  linarith

/-- Integral Barbalat convergence for a nonnegative uniformly continuous dissipation term `φ`
dominated by the pointwise quadratic Lyapunov drift. -/
theorem tendsto_zero_of_lyapunov_pointwise_le_neg {L : Type*} [Fintype L]
    {p d : ℝ → L → ℝ} {pStar : L → ℝ} {φ : ℝ → ℝ}
    (hp : ∀ l, ∀ t ∈ Ici (0 : ℝ),
      IntervalIntegrable (fun s => d s l) volume 0 t ∧
        p t l = p 0 l + ∫ s in (0 : ℝ)..t, d s l)
    (hφ0 : ∀ t ∈ Ici (0 : ℝ), 0 ≤ φ t)
    (hdecay : ∀ s ∈ Ici (0 : ℝ), ∑ l, (p s l - pStar l) * d s l ≤ -φ s)
    (huc : UniformContinuousOn φ (Ici 0)) :
    Tendsto φ atTop (𝓝 0) := by
  have hφ_cont : ContinuousOn φ (Ici 0) := huc.continuousOn
  refine Cslib.ForMathlib.tendsto_zero_of_integral_le_neg
    (fun t _ => lyapunov_nonneg pStar (p t)) hφ0 ?_ huc
  intro a ha b hb hab
  obtain ⟨hint, heq⟩ := lyapunov_sub_eq_integral (pStar := pStar) hp ha hb
  rw [heq]
  have hneg_int : IntervalIntegrable (fun s => -φ s) volume a b :=
    (hφ_cont.mono fun s (hs : s ∈ uIcc a b) => (le_min ha hb).trans hs.1).neg.intervalIntegrable
  exact intervalIntegral.integral_mono_on hab hint hneg_int fun s hs => hdecay s (ha.trans hs.1)

end Cslib.GameTheory
