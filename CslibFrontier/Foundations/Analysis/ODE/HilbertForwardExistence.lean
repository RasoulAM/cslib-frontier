/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Will Oursler
-/

module
-- upstream: candidate (Mathlib, `Mathlib/Analysis/ODE/HilbertForwardExistence.lean`)

public import CslibFrontier.Init
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Topology.MetricSpace.Lipschitz
import CslibFrontier.Foundations.Analysis.InnerProductSpace.MetricProjection
import CslibFrontier.Foundations.Analysis.ODE.Autonomous
import CslibFrontier.Foundations.Topology.FirstContact
import Mathlib.Tactic.Linarith

/-!
# Forward existence and gluing for autonomous ODEs on real Hilbert spaces

Provides a dimension-free forward existence theorem on `[0, T]` for an autonomous ODE `x' = G(x)`
on a real Hilbert space when `G` is Lipschitz on a closed ball `closedBall w₀ r` and every
solution on `[0, s]` (`s ≤ T`) obeys the strict a priori confinement `‖w s - w₀‖ < r`
(`exists_hasDerivWithinAt_Icc_of_lipschitzOn_closedBall`), using metric projection onto
`closedBall w₀ r` and first-exit-time confinement. Also provides a general gluing lemma from
unique `[0, T]` solutions to `[0, ∞)` (`existsUnique_hasDerivWithinAt_Ici_of_Icc`).

## Main results

* `Cslib.ForMathlib.exists_hasDerivWithinAt_Icc_of_lipschitzOn_closedBall`: forward existence on
  `[0, T]` on any real Hilbert space from ball-local Lipschitzness and strict a priori confinement.
* `Cslib.ForMathlib.existsUnique_hasDerivWithinAt_Ici_of_Icc`: glues unique `[0, T]` ODE solutions
  onto `[0, ∞)`.
-/

public section

open Filter Metric Set
open scoped NNReal Topology

namespace Cslib.ForMathlib

/-- Forward existence on `[0, T]` for an autonomous ODE `w' = G (w)` on a real Hilbert space `E`
when `G` is Lipschitz on `closedBall w₀ r` and every solution on `[0, s]` (`s ∈ [0, T]`) obeys
the strict a priori confinement `‖w s - w₀‖ < r`. -/
theorem exists_hasDerivWithinAt_Icc_of_lipschitzOn_closedBall {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {G : E → E} {w₀ : E} {r T : ℝ} {K : ℝ≥0}
    (hr : 0 < r) (hT : 0 ≤ T) (hGlip : LipschitzOnWith K G (closedBall w₀ r))
    (hbound : ∀ s ∈ Icc (0 : ℝ) T, ∀ w : ℝ → E, w 0 = w₀ →
      (∀ u ∈ Icc 0 s, HasDerivWithinAt w (G (w u)) (Icc 0 s) u) → ‖w s - w₀‖ < r) :
    ∃ w : ℝ → E, w 0 = w₀ ∧ ∀ t ∈ Icc (0 : ℝ) T, HasDerivWithinAt w (G (w t)) (Icc 0 T) t := by
  have hne : (closedBall w₀ r).Nonempty := ⟨w₀, mem_closedBall_self hr.le⟩
  have hcomp : IsComplete (closedBall w₀ r) := isClosed_closedBall.isComplete
  have hconv : Convex ℝ (closedBall w₀ r) := convex_closedBall w₀ r
  let P : E → E := Cslib.metricProjection (closedBall w₀ r)
  let Gc : E → E := fun x => G (P x)
  have hGc_lip : LipschitzWith K Gc := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    have h1 := hGlip.dist_le_mul (P x) (Cslib.metricProjection_mem hne hcomp hconv x)
      (P y) (Cslib.metricProjection_mem hne hcomp hconv y)
    have h2 := (Cslib.lipschitzWith_metricProjection hne hcomp hconv).dist_le_mul x y
    rw [NNReal.coe_one, one_mul] at h2
    exact h1.trans (mul_le_mul_of_nonneg_left h2 K.coe_nonneg)
  let L : ℝ≥0 := ⟨‖G w₀‖ + (K : ℝ) * r, by positivity⟩
  have hGc_bdd : ∀ x : E, ‖Gc x‖ ≤ L := fun x => by
    have hPx : P x ∈ closedBall w₀ r := Cslib.metricProjection_mem hne hcomp hconv x
    have h1 := hGlip.dist_le_mul (P x) hPx w₀ (mem_closedBall_self hr.le)
    rw [dist_eq_norm] at h1
    have hmul : (K : ℝ) * dist (P x) w₀ ≤ (K : ℝ) * r :=
      mul_le_mul_of_nonneg_left (mem_closedBall.mp hPx) K.coe_nonneg
    have hL : (L : ℝ) = ‖G w₀‖ + (K : ℝ) * r := rfl
    change ‖G (P x)‖ ≤ (L : ℝ)
    linarith [norm_le_norm_sub_add (G (P x)) (G w₀)]
  obtain ⟨w, hw0, hwd⟩ := exists_isIntegralCurve_of_norm_le_of_lipschitzWith hGc_bdd hGc_lip w₀
  have hwc : Continuous w := continuous_iff_continuousAt.mpr fun t => (hwd t).continuousAt
  have hlt : ∀ t ∈ Icc (0 : ℝ) T, ‖w t - w₀‖ < r := fun t ht => by
    have h := ContinuousOn.lt_of_firstExit (f := fun s => ‖w (min s T) - w₀‖) (δ := r)
      ((hwc.comp (continuous_id.min continuous_const)).sub continuous_const).norm.continuousOn
      (by simpa [min_eq_left hT, hw0] using hr.le)
      (fun u hu hle => by
        refine hbound (min u T) ⟨le_min hu hT, min_le_right _ _⟩ w hw0 fun s hs => ?_
        have hs' : ‖w s - w₀‖ ≤ r := by
          have := hle s ⟨hs.1, hs.2.trans (min_le_left _ _)⟩
          rwa [min_eq_left (hs.2.trans (min_le_right _ _))] at this
        have hmem : w s ∈ closedBall w₀ r := by
          rwa [mem_closedBall, dist_eq_norm]
        simpa only [Gc, P, Cslib.metricProjection_eq_self hcomp hconv hmem] using
          (hwd s).hasDerivWithinAt) ht.1
    simpa [min_eq_left ht.2] using h
  refine ⟨w, hw0, fun t ht => ?_⟩
  have hmem : w t ∈ closedBall w₀ r := by
    rw [mem_closedBall, dist_eq_norm]
    exact (hlt t ht).le
  simpa only [Gc, P, Cslib.metricProjection_eq_self hcomp hconv hmem] using
    (hwd t).hasDerivWithinAt

/-- Glues unique `[0, T]` autonomous ODE solutions onto `[0, ∞)`. -/
theorem existsUnique_hasDerivWithinAt_Ici_of_Icc {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {G : E → E} {w₀ : E}
    (hIcc : ∀ T : ℝ, 0 ≤ T →
      (∃ w : ℝ → E, w 0 = w₀ ∧ ∀ t ∈ Icc (0 : ℝ) T, HasDerivWithinAt w (G (w t)) (Icc 0 T) t) ∧
      (∀ w₁ w₂ : ℝ → E,
        (w₁ 0 = w₀ ∧ ∀ t ∈ Icc (0 : ℝ) T, HasDerivWithinAt w₁ (G (w₁ t)) (Icc 0 T) t) →
        (w₂ 0 = w₀ ∧ ∀ t ∈ Icc (0 : ℝ) T, HasDerivWithinAt w₂ (G (w₂ t)) (Icc 0 T) t) →
        ∀ t ∈ Icc (0 : ℝ) T, w₁ t = w₂ t)) :
    (∃ w : ℝ → E, w 0 = w₀ ∧ ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt w (G (w t)) (Ici 0) t) ∧
    (∀ w₁ w₂ : ℝ → E,
      (w₁ 0 = w₀ ∧ ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt w₁ (G (w₁ t)) (Ici 0) t) →
      (w₂ 0 = w₀ ∧ ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt w₂ (G (w₂ t)) (Ici 0) t) →
      ∀ t ∈ Ici (0 : ℝ), w₁ t = w₂ t) := by
  choose wn hwn using fun n : ℕ => (hIcc n (Nat.cast_nonneg n)).1
  have hagree : ∀ m n : ℕ, m ≤ n → ∀ t ∈ Icc (0 : ℝ) m, wn m t = wn n t := fun m n hmn =>
    (hIcc m (Nat.cast_nonneg m)).2 (wn m) (wn n) (hwn m)
      ⟨(hwn n).1, fun s hs => ((hwn n).2 s ⟨hs.1, hs.2.trans (Nat.cast_le.mpr hmn)⟩).mono
        (Icc_subset_Icc_right (Nat.cast_le.mpr hmn))⟩
  let w : ℝ → E := fun t => wn (Nat.ceil t + 1) t
  have hw_eq : ∀ (n : ℕ) {t : ℝ}, t ∈ Icc (0 : ℝ) n → w t = wn n t := fun n t ht => by
    let k := max (Nat.ceil t + 1) n
    have h1 : t ≤ (Nat.ceil t + 1 : ℕ) := by
      push_cast
      linarith [Nat.le_ceil t]
    exact (hagree _ k (le_max_left _ _) t ⟨ht.1, h1⟩).trans
      (hagree _ k (le_max_right _ _) t ht).symm
  refine ⟨⟨w, ?_, fun t ht => ?_⟩, fun w₁ w₂ hw₁ hw₂ t ht => ?_⟩
  · rw [hw_eq 1 ⟨le_rfl, by norm_num⟩, (hwn 1).1]
  · let n : ℕ := Nat.ceil t + 1
    have htn : t < (n : ℝ) := by
      dsimp only [n]
      push_cast
      linarith [Nat.le_ceil t]
    have htmem : t ∈ Icc (0 : ℝ) n := ⟨ht, htn.le⟩
    have hd : HasDerivWithinAt w (G (w t)) (Icc 0 (n : ℝ)) t := by
      rw [hw_eq n htmem]
      exact ((hwn n).2 t htmem).congr (fun s hs => hw_eq n hs) (hw_eq n htmem)
    have hnhds : Icc (0 : ℝ) n =ᶠ[𝓝 t] Ici 0 := by
      filter_upwards [Iio_mem_nhds htn] with s hs
      exact ⟨fun h => h.1, fun h => ⟨h, le_of_lt hs⟩⟩
    exact hd.congr_set hnhds
  · exact (hIcc t ht).2 w₁ w₂
      ⟨hw₁.1, fun s hs => (hw₁.2 s hs.1).mono Icc_subset_Ici_self⟩
      ⟨hw₂.1, fun s hs => (hw₂.2 s hs.1).mono Icc_subset_Ici_self⟩ t (right_mem_Icc.mpr ht)

end Cslib.ForMathlib
