/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Will Oursler
-/

module
-- upstream: candidate (Mathlib, `Mathlib/Analysis/Calculus/BarrierMonotonicity.lean`)

public import CslibFrontier.Init
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Data.Fintype.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Topology.Order.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Barrier monotonicity for continuous functions with nonnegative active derivatives

Provides a first-crossing affine-barrier comparison principle for continuous functions `f : ℝ → ℝ`:
if `0 < f t₀` and at every first crossing of a strictly decreasing affine barrier
`bar(s) = f(t₀) - ε * (1 + (s - t₀))` with `0 < f(t*)`, `f` is bounded above near `t*` by a
differentiable comparison function `g` with `g(t*) = f(t*)` and `g'(t*) ≥ 0`, then `f(t₀) ≤ f(T)`.
Iterating from `t₀ = 0` gives `MonotoneOn f (Ici 0)`.

This applies directly to pointwise minima `f(t) = min_i g_i(t)` (such as minimum hemisphere
correlation along spherical flows) without requiring differentiability of `f` itself.

## Main results

* `Cslib.ForMathlib.le_of_barrier_deriv_nonneg`: pairwise bound `f t₀ ≤ f T` on `[t₀, T]`.
* `Cslib.ForMathlib.monotoneOn_Ici_of_barrier_deriv_nonneg`: monotonicity of `f` on `[0, ∞)`.
* `Cslib.ForMathlib.fin_inf'_le_of_deriv_nonneg`: monotonicity of `min_i f_i(t)` on `[a, b]`
  whenever every minimizer `i` has `f'_i(s) ≥ 0`.
-/

public section

namespace Cslib.ForMathlib

open Filter Set
open scoped Topology

private theorem le_zero_of_hasDerivAt_barrier_cross {f g bar : ℝ → ℝ} {t₀ tstar d ε : ℝ}
    (htstar_gt : t₀ < tstar) (hg_deriv : HasDerivAt g d tstar)
    (hbar_deriv : HasDerivAt bar (-ε) tstar) (hg_eq : g tstar = bar tstar)
    (hbefore : ∀ s ∈ Ico t₀ tstar, bar s < f s) (hg_ge : ∀ s ∈ Ico t₀ tstar, f s ≤ g s) :
    d - (-ε) ≤ 0 := by
  have hdiff_deriv := hg_deriv.sub hbar_deriv
  refine le_of_tendsto hdiff_deriv.tendsto_slope_zero_left ?_
  filter_upwards [Ioo_mem_nhdsLT (show t₀ - tstar < 0 by linarith)] with δ hδ
  rw [smul_eq_mul]
  have hmem : tstar + δ ∈ Ico t₀ tstar := ⟨by linarith [hδ.left], by linarith [hδ.right]⟩
  have hge_s : bar (tstar + δ) < g (tstar + δ) :=
    (hbefore (tstar + δ) hmem).trans_le (hg_ge (tstar + δ) hmem)
  have hnum_pos : 0 ≤ (g (tstar + δ) - bar (tstar + δ)) - (g tstar - bar tstar) := by
    linarith
  exact mul_nonpos_of_nonpos_of_nonneg (inv_nonpos.mpr hδ.right.le) hnum_pos

/-- First-crossing affine-barrier comparison principle: if `f : ℝ → ℝ` is continuous, `t₀ ≤ T`,
`0 < f t₀`, and at every first crossing `t* ∈ (t₀, T]` of a strictly decreasing affine barrier
`s ↦ f t₀ - ε * (1 + (s - t₀))` with `0 < f t*` there is a differentiable upper comparison
function `g` with `g t* = f t*` and nonnegative derivative at `t*`, then `f t₀ ≤ f T`. -/
theorem le_of_barrier_deriv_nonneg {f : ℝ → ℝ} (hf : Continuous f) {t₀ T : ℝ}
    (ht₀T : t₀ ≤ T) (hf0 : 0 < f t₀)
    (hbar : ∀ tstar ε : ℝ, t₀ < tstar → tstar ≤ T → 0 < ε →
      (∀ s ∈ Ico t₀ tstar, f t₀ - ε * (1 + (s - t₀)) < f s) →
      f tstar = f t₀ - ε * (1 + (tstar - t₀)) →
      0 < f tstar →
      ∃ g : ℝ → ℝ, ∃ d : ℝ, 0 ≤ d ∧ HasDerivAt g d tstar ∧
        g tstar = f tstar ∧ ∀ s ∈ Ico t₀ tstar, f s ≤ g s) :
    f t₀ ≤ f T := by
  by_contra hlt
  have hgt : f T < f t₀ := not_le.mp hlt
  let L : ℝ := 1 + (T - t₀)
  have hL : 0 < L := by
    dsimp only [L]
    linarith
  let ε : ℝ := min (f t₀ / (2 * L)) ((f t₀ - f T) / (2 * L))
  have hε_pos : 0 < ε := lt_min (by positivity) (div_pos (by linarith) (by positivity))
  have hε_le1 : ε * L ≤ f t₀ / 2 :=
    (mul_le_mul_of_nonneg_right (min_le_left _ _) hL.le).trans_eq (by field_simp [hL.ne'])
  have hε_le2 : ε * L ≤ (f t₀ - f T) / 2 :=
    (mul_le_mul_of_nonneg_right (min_le_right _ _) hL.le).trans_eq (by field_simp [hL.ne'])
  let bar : ℝ → ℝ := fun s => f t₀ - ε * (1 + (s - t₀))
  have hbar_cont : Continuous bar := by
    dsimp only [bar]
    fun_prop
  let S : Set ℝ := Icc t₀ T ∩ {s | f s ≤ bar s}
  have hS_closed : IsClosed S := isClosed_Icc.inter (isClosed_le hf hbar_cont)
  have hS_ne : S.Nonempty := ⟨T, ⟨ht₀T, le_rfl⟩, by
    change f T ≤ f t₀ - ε * L
    linarith⟩
  have hS_bdd : BddBelow S := ⟨t₀, fun _ hs => hs.left.left⟩
  let tstar : ℝ := sInf S
  have htstar_mem : tstar ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
  have htstar_gt : t₀ < tstar := by
    rcases lt_or_eq_of_le htstar_mem.left.left with h | h
    · exact h
    · exfalso
      have hle : f tstar ≤ bar tstar := htstar_mem.right
      rw [← h] at hle
      dsimp only [bar] at hle
      linarith
  have hbar_pos : 0 < bar tstar := by
    dsimp only [bar]
    have hbound : ε * (1 + (tstar - t₀)) ≤ ε * L := by
      refine mul_le_mul_of_nonneg_left ?_ hε_pos.le
      dsimp only [L]
      linarith [htstar_mem.left.right]
    linarith
  have hbefore : ∀ s ∈ Ico t₀ tstar, bar s < f s := fun s hs => by
    by_contra hle
    exact not_le_of_gt hs.right (csInf_le hS_bdd
      ⟨⟨hs.left, hs.right.le.trans htstar_mem.left.right⟩, not_lt.mp hle⟩)
  have hftstar_eq : f tstar = bar tstar := by
    apply le_antisymm htstar_mem.right
    have hlim : Tendsto (fun s => f s - bar s) (𝓝[<] tstar) (𝓝 (f tstar - bar tstar)) :=
      ((hf.sub hbar_cont).tendsto tstar).mono_left nhdsWithin_le_nhds
    have hnn : 0 ≤ f tstar - bar tstar := by
      refine ge_of_tendsto hlim ?_
      filter_upwards [Ioo_mem_nhdsLT htstar_gt] with s hs
      linarith [hbefore s ⟨hs.left.le, hs.right⟩]
    linarith
  obtain ⟨g, d, hd_nn, hg_deriv, hg_eq, hg_ge⟩ :=
    hbar tstar ε htstar_gt htstar_mem.left.right hε_pos hbefore hftstar_eq (hftstar_eq ▸ hbar_pos)
  have hbar_deriv : HasDerivAt bar (-ε) tstar := by
    simpa using ((((hasDerivAt_id tstar).sub_const t₀).const_add 1).const_mul ε).const_sub (f t₀)
  have hslope := le_zero_of_hasDerivAt_barrier_cross htstar_gt hg_deriv hbar_deriv
    (hg_eq.trans hftstar_eq) hbefore hg_ge
  linarith

/-- Monotonicity on `[0, ∞)` from the first-crossing affine-barrier derivative condition:
if `f : ℝ → ℝ` is continuous with `0 < f 0` and every positive first crossing of a strictly
decreasing affine barrier admits a differentiable upper comparison function with nonnegative
derivative, then `f` is monotone nondecreasing on `Ici 0`. -/
theorem monotoneOn_Ici_of_barrier_deriv_nonneg {f : ℝ → ℝ} (hf : Continuous f) (hf0 : 0 < f 0)
    (hbar : ∀ t₀ tstar ε : ℝ, 0 ≤ t₀ → t₀ < tstar → 0 < ε →
      (∀ s ∈ Ico t₀ tstar, f t₀ - ε * (1 + (s - t₀)) < f s) →
      f tstar = f t₀ - ε * (1 + (tstar - t₀)) →
      0 < f tstar →
      ∃ g : ℝ → ℝ, ∃ d : ℝ, 0 ≤ d ∧ HasDerivAt g d tstar ∧
        g tstar = f tstar ∧ ∀ s ∈ Ico t₀ tstar, f s ≤ g s) :
    MonotoneOn f (Ici 0) := by
  intro t₁ ht₁ t₂ _ ht₁₂
  have hf1 : 0 < f t₁ := lt_of_lt_of_le hf0
    (le_of_barrier_deriv_nonneg hf ht₁ hf0 fun tstar ε ht _ => hbar 0 tstar ε le_rfl ht)
  exact le_of_barrier_deriv_nonneg hf ht₁₂ hf1 fun tstar ε ht _ => hbar t₁ tstar ε ht₁ ht

private theorem exists_global_min_finset {ι : Type*} [Finite ι] [Nonempty ι]
    {g : ι → ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hc : ∀ i, ContinuousOn (g i) (Icc a b)) :
    ∃ i₀ : ι, ∃ s₀ ∈ Icc a b, ∀ j : ι, ∀ t ∈ Icc a b, g i₀ s₀ ≤ g j t := by
  cases nonempty_fintype ι
  have hex (i : ι) : ∃ s ∈ Icc a b, ∀ t ∈ Icc a b, g i s ≤ g i t := by
    obtain ⟨s, hs, hsm⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hab) (hc i)
    exact ⟨s, hs, fun t ht => hsm ht⟩
  choose sm hsm_mem hsm_le using hex
  obtain ⟨i₀, _, hi₀⟩ :=
    Finset.exists_min_image Finset.univ (fun i => g i (sm i)) Finset.univ_nonempty
  exact ⟨i₀, sm i₀, hsm_mem i₀, fun j t ht =>
    (hi₀ j (Finset.mem_univ j)).trans (hsm_le j t ht)⟩

private theorem not_isMinOn_of_pos_deriv {g : ℝ → ℝ} {g' a b s₀ : ℝ}
    (hs₀ : s₀ ∈ Icc a b) (hs₀_gt : a < s₀) (hd : HasDerivAt g g' s₀) (hg' : 0 < g')
    (hmin : ∀ t ∈ Icc a b, g s₀ ≤ g t) : False := by
  obtain ⟨δ, hδ, hδ_spec⟩ :=
    Metric.tendsto_nhdsWithin_nhds.mp (hasDerivAt_iff_tendsto_slope_zero.mp hd) g' hg'
  let t : ℝ := -min (δ / 2) (s₀ - a)
  have ht_neg : t < 0 := neg_lt_zero.mpr (lt_min (half_pos hδ) (sub_pos.mpr hs₀_gt))
  have ht_dist : dist t 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_neg ht_neg]
    dsimp only [t]
    rw [neg_neg]
    exact (min_le_left _ _).trans_lt (half_lt_self hδ)
  have hclose := hδ_spec ht_neg.ne ht_dist
  rw [Real.dist_eq, smul_eq_mul] at hclose
  have hquot_pos : 0 < t⁻¹ * (g (s₀ + t) - g s₀) := by linarith [(abs_lt.mp hclose).1]
  have hmem : s₀ + t ∈ Icc a b := by
    refine ⟨?_, by linarith [hs₀.2]⟩
    dsimp only [t]
    linarith [min_le_right (δ / 2) (s₀ - a)]
  have hge : 0 ≤ g (s₀ + t) - g s₀ := sub_nonneg.mpr (hmin (s₀ + t) hmem)
  linarith [mul_nonpos_of_nonpos_of_nonneg (inv_lt_zero.mpr ht_neg).le hge]

/-- Monotonicity of a finite pointwise minimum `s ↦ min_i f i s` on `[a, b]`: if each `f i` is
differentiable on `[a, b]` and every active minimizer `i` at `s ∈ [a, b]` has nonnegative
derivative `0 ≤ f' i s`, then `min_i f i a ≤ min_i f i b`. -/
theorem fin_inf'_le_of_deriv_nonneg {ι : Type*} [Fintype ι] [Nonempty ι]
    {f f' : ι → ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hd : ∀ i s, s ∈ Icc a b → HasDerivAt (f i) (f' i s) s)
    (hmin : ∀ s ∈ Icc a b, ∀ i : ι, (∀ j, f i s ≤ f j s) → 0 ≤ f' i s) :
    Finset.univ.inf' Finset.univ_nonempty (fun i => f i a) ≤
      Finset.univ.inf' Finset.univ_nonempty (fun i => f i b) := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · exact le_rfl
  set ma := Finset.univ.inf' Finset.univ_nonempty (fun i => f i a)
  set mb := Finset.univ.inf' Finset.univ_nonempty (fun i => f i b)
  by_contra hgt
  push Not at hgt
  let ε : ℝ := (ma - mb) / (2 * (b - a))
  have hε : 0 < ε := div_pos (sub_pos.mpr hgt) (by linarith)
  have hmb_lt : mb + ε * (b - a) < ma := by
    have hmul : ε * (b - a) = (ma - mb) / 2 := by
      dsimp only [ε]
      field_simp [sub_ne_zero.mpr hlt.ne']
    linarith
  let g : ι → ℝ → ℝ := fun i s => f i s + ε * (s - a)
  obtain ⟨i₀, s₀, hs₀, hglob⟩ := exists_global_min_finset (g := g) hab fun i =>
    ContinuousOn.add (fun s hs => (hd i s hs).continuousAt.continuousWithinAt)
      (continuousOn_const.mul (continuousOn_id.sub continuousOn_const))
  have hi₀_min (j : ι) : f i₀ s₀ ≤ f j s₀ := by
    have := hglob j s₀ hs₀
    dsimp only [g] at this
    linarith
  have hs₀_gt : a < s₀ := by
    rcases eq_or_lt_of_le hs₀.1 with heq | h
    · exfalso
      obtain ⟨jb, _, hjb⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun i => f i b)
      have h1 : g i₀ s₀ ≤ g jb b := hglob jb b ⟨hab, le_rfl⟩
      have h2 : ma ≤ f i₀ a := Finset.inf'_le (fun i => f i a) (Finset.mem_univ i₀)
      dsimp only [g] at h1
      rw [← heq, sub_self, mul_zero, add_zero] at h1
      change mb = f jb b at hjb
      linarith
    · exact h
  have hdg : HasDerivAt (g i₀) (f' i₀ s₀ + ε) s₀ :=
    ((hd i₀ s₀ hs₀).add (((hasDerivAt_id s₀).sub_const a).const_mul ε)).congr_deriv
      (by rw [mul_one])
  exact not_isMinOn_of_pos_deriv hs₀ hs₀_gt hdg (by linarith [hmin s₀ hs₀ i₀ hi₀_min])
    fun t ht => hglob i₀ t ht

end Cslib.ForMathlib
