/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Will Oursler
-/

module
-- upstream: candidate (Mathlib, `Mathlib/Analysis/Calculus/BarrierMonotonicity.lean`)

public import CslibFrontier.Init
public import Mathlib.Analysis.Calculus.Deriv.Basic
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

end Cslib.ForMathlib
