/-
Copyright (c) 2026 Phillipp Schoppmann, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann, Samuel Schlesinger, Will Oursler
-/

module
-- upstream: candidate (Mathlib)

public import CslibFrontier.Init
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Topology.Defs.Filter
public import Mathlib.Topology.UniformSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Integral Barbalat lemma

Hoists the integral Barbalat convergence criterion for nonnegative uniformly continuous functions
on `[0, ∞)`:

* `Cslib.ForMathlib.tendsto_zero_of_integral_le_neg`: if a nonnegative Lyapunov function `V` on
  `[0, ∞)` satisfies `V b - V a ≤ ∫ s in a..b, -φ s` for all `0 ≤ a ≤ b`, with `φ ≥ 0` uniformly
  continuous on `[0, ∞)`, then `φ t → 0` as `t → ∞`.
* `Cslib.ForMathlib.tendsto_zero_of_integral_le`: standard bounded-integral corollary — if
  `φ ≥ 0` is uniformly continuous on `[0, ∞)` and `∫ s in (0 : ℝ)..T, φ s ≤ B` for all `T ≥ 0`,
  then `φ t → 0` as `t → ∞`.
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace Cslib.ForMathlib

/-- **Integral Barbalat lemma (Lyapunov form):** if `V ≥ 0` on `[0, ∞)` satisfies
`V b - V a ≤ ∫ s in a..b, -φ s` for all `0 ≤ a ≤ b` with `φ ≥ 0` uniformly continuous on `[0, ∞)`,
then `φ t → 0` as `t → ∞`. -/
theorem tendsto_zero_of_integral_le_neg {V φ : ℝ → ℝ}
    (hV0 : ∀ t ∈ Ici (0 : ℝ), 0 ≤ V t)
    (hφ0 : ∀ t ∈ Ici (0 : ℝ), 0 ≤ φ t)
    (hdecay : ∀ a ∈ Ici (0 : ℝ), ∀ b ∈ Ici (0 : ℝ), a ≤ b →
      V b - V a ≤ ∫ s in a..b, -φ s)
    (huc : UniformContinuousOn φ (Ici 0)) :
    Tendsto φ atTop (𝓝 0) := by
  have hφ_cont : ContinuousOn φ (Ici 0) := huc.continuousOn
  have hanti : AntitoneOn V (Ici 0) := fun a ha b hb hab => by
    have hneg_cont : ContinuousOn (fun s => -φ s) (uIcc a b) :=
      (hφ_cont.mono fun s (hs : s ∈ uIcc a b) => (le_min ha hb).trans hs.1).neg
    have hle0 : ∫ s in a..b, -φ s ≤ ∫ _s in a..b, (0 : ℝ) :=
      intervalIntegral.integral_mono_on hab hneg_cont.intervalIntegrable
        intervalIntegrable_const fun s hs => neg_nonpos.mpr (hφ0 s (ha.trans hs.1))
    rw [intervalIntegral.integral_zero] at hle0
    linarith [hdecay a ha b hb hab]
  rw [Metric.tendsto_atTop]
  intro ε hε
  by_contra hnot
  push Not at hnot
  obtain ⟨δ, hδ, hδ_uc⟩ := Metric.uniformContinuousOn_iff_le.mp huc (ε / 2) (half_pos hε)
  have hdrop : ∀ u : ℝ, 0 ≤ u → ε ≤ φ u → V (u + δ) ≤ V u - (ε / 2) * δ := fun u hu hφu => by
    have hneg_cont : ContinuousOn (fun s => -φ s) (uIcc u (u + δ)) :=
      (hφ_cont.mono fun s (hs : s ∈ uIcc u (u + δ)) =>
        (le_min hu (by linarith)).trans hs.1).neg
    have hint_le : ∫ s in u..(u + δ), -φ s ≤ ∫ _s in u..(u + δ), -(ε / 2) :=
      intervalIntegral.integral_mono_on (by linarith) hneg_cont.intervalIntegrable
        intervalIntegrable_const fun s hs => by
          have h1 := hδ_uc s (hu.trans hs.1) u hu (by
            rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hs.1)]
            linarith [hs.2])
          rw [Real.dist_eq, abs_le] at h1
          linarith
    rw [intervalIntegral.integral_const, smul_eq_mul] at hint_le
    have hmul : (u + δ - u) * -(ε / 2) = -((ε / 2) * δ) := by ring
    linarith [hdecay u hu (u + δ) (mem_Ici.mpr (by linarith)) (by linarith)]
  have hstep_exists : ∀ T : ℝ, 0 ≤ T → ∃ t ≥ T, ε ≤ φ t := fun T hT => by
    obtain ⟨t, htT, hdist⟩ := hnot T
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hφ0 t (hT.trans htT))] at hdist
    exact ⟨t, htT, hdist⟩
  have hseq : ∀ n : ℕ, ∃ t : ℝ, 0 ≤ t ∧ V (t + δ) ≤ V 0 - ((n + 1 : ℕ) : ℝ) * ((ε / 2) * δ) := by
    intro n
    induction n with
    | zero =>
      obtain ⟨t₀, ht₀, hφ₀⟩ := hstep_exists 0 le_rfl
      refine ⟨t₀, ht₀, ?_⟩
      have h1 := hdrop t₀ ht₀ hφ₀
      have h2 := hanti le_rfl ht₀ ht₀
      push_cast
      linarith
    | succ n ih =>
      obtain ⟨tn, htn0, hVn⟩ := ih
      obtain ⟨t', ht', hφ'⟩ := hstep_exists (tn + δ) (by linarith)
      refine ⟨t', by linarith, ?_⟩
      have h1 := hdrop t' (by linarith) hφ'
      have h2 := hanti (by linarith : (0 : ℝ) ≤ tn + δ) (by linarith : (0 : ℝ) ≤ t') ht'
      push_cast at hVn ⊢
      linarith
  have hstep_pos : 0 < (ε / 2) * δ := mul_pos (half_pos hε) hδ
  obtain ⟨N, hN⟩ := exists_nat_gt (V 0 / ((ε / 2) * δ))
  obtain ⟨tN, htN0, hVN⟩ := hseq N
  have hVN_nonneg : 0 ≤ V (tN + δ) := hV0 (tN + δ) (mem_Ici.mpr (by linarith))
  have hN_mul : V 0 < (N : ℝ) * ((ε / 2) * δ) := (div_lt_iff₀ hstep_pos).mp hN
  push_cast at hVN
  linarith

/-- **Barbalat's lemma (bounded-integral form):** if `φ ≥ 0` is uniformly continuous on `[0, ∞)`
and has uniformly bounded integrals `∫ s in (0 : ℝ)..T, φ s ≤ B` for all `T ≥ 0`, then
`φ t → 0` as `t → ∞`. -/
theorem tendsto_zero_of_integral_le {φ : ℝ → ℝ} {B : ℝ}
    (hφ0 : ∀ t ∈ Ici (0 : ℝ), 0 ≤ φ t)
    (hint : ∀ T ∈ Ici (0 : ℝ), ∫ s in (0 : ℝ)..T, φ s ≤ B)
    (huc : UniformContinuousOn φ (Ici 0)) :
    Tendsto φ atTop (𝓝 0) := by
  refine tendsto_zero_of_integral_le_neg (V := fun t => B - ∫ s in (0 : ℝ)..t, φ s)
    (fun t ht => sub_nonneg.mpr (hint t ht)) hφ0 ?_ huc
  intro a ha b hb hab
  have hφ_cont : ContinuousOn φ (Ici 0) := huc.continuousOn
  have h0a : IntervalIntegrable φ volume 0 a :=
    (hφ_cont.mono fun s (hs : s ∈ uIcc 0 a) => (le_min le_rfl ha).trans hs.1).intervalIntegrable
  have hab_int : IntervalIntegrable φ volume a b :=
    (hφ_cont.mono fun s (hs : s ∈ uIcc a b) => (le_min ha hb).trans hs.1).intervalIntegrable
  have hadd := intervalIntegral.integral_add_adjacent_intervals h0a hab_int
  rw [intervalIntegral.integral_neg]
  linarith

end Cslib.ForMathlib
