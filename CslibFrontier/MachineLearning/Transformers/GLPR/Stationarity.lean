/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Will Oursler
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.MachineLearning.Transformers.GLPR.Energy
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import CslibFrontier.Foundations.Analysis.Calculus.Barbalat
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Asymptotic stationarity of spherical self-attention (USA and SA)

Establishes uniform Lipschitz estimates on the unit sphere, integrated energy-dissipation bounds,
and asymptotic stationarity (`‖x_i'(t)‖ → 0` as `t → ∞`) via Barbalat's lemma
(`Cslib.ForMathlib.tendsto_zero_of_integral_le`) for both unnormalized self-attention (USA) and
normalized softmax self-attention (SA) in any real inner product space `E` and finite token index
type `ι`, following Geshkovski, Letrouit, Polyanskiy, and Rigollet [Geshkovski2025].

## Main results

* `Cslib.MachineLearning.Transformers.GLPR.usa_dissipation_integral_eq`,
  `Cslib.MachineLearning.Transformers.GLPR.usa_dissipation_integral_le`: integrated USA
  dissipation identity and uniform upper bound.
* `Cslib.MachineLearning.Transformers.GLPR.usaVel_norm_le`,
  `Cslib.MachineLearning.Transformers.GLPR.usaVel_norm_sub_le`: uniform norm and Lipschitz bounds
  for `usaVel` on unit-sphere configurations.
* `Cslib.MachineLearning.Transformers.GLPR.usa_asymptotic_stationarity`: `‖usaVel g' (x t) i‖ → 0`
  as `t → ∞` for every spherical USA trajectory.
* `Cslib.MachineLearning.Transformers.GLPR.sa_dissipation_integral_eq`,
  `Cslib.MachineLearning.Transformers.GLPR.sa_dissipation_integral_le`: integrated SA
  dissipation identity and uniform upper bound for `β ≠ 0`.
* `Cslib.MachineLearning.Transformers.GLPR.saVel_norm_sub_le`,
  `Cslib.MachineLearning.Transformers.GLPR.saVel_zero_eq_usaVel`,
  `Cslib.MachineLearning.Transformers.GLPR.consensus_is_sa_solution`,
  `Cslib.MachineLearning.Transformers.GLPR.sa_asymptotic_stationarity`: explicit Lipschitz bound
  for `saVel β`, the `β = 0` reduction, consensus equilibria, and `‖saVel β (x t) i‖ → 0` as
  `t → ∞` for every spherical SA trajectory and every `β : ℝ` ([Geshkovski2025]).

## References

* [B. Geshkovski, C. Letrouit, Y. Polyanskiy, and P. Rigollet, *A mathematical perspective on
  Transformers*][Geshkovski2025], Bull. AMS 62(3), 427–479.
-/

public noncomputable section

namespace Cslib.MachineLearning.Transformers.GLPR

open Cslib.ForMathlib Filter MeasureTheory Set
open scoped RealInnerProductSpace BigOperators Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type*} [Fintype ι]

/-! ### Auxiliary unit-sphere Lipschitz and Barbalat helpers -/

private theorem mul_le_abs_of_mem_Icc (β : ℝ) {s : ℝ} (hs : s ∈ Icc (-1 : ℝ) 1) :
    β * s ≤ |β| :=
  calc β * s ≤ |β * s| := le_abs_self _
    _ = |β| * |s| := abs_mul β s
    _ ≤ |β| * 1 := mul_le_mul_of_nonneg_left (abs_le.mpr hs) (abs_nonneg β)
    _ = |β| := mul_one _

private theorem abs_inner_sub_inner_le_two_mul_norm {x y : ι → E}
    (hx : ∀ j, ‖x j‖ = 1) (hy : ∀ j, ‖y j‖ = 1) (i j : ι) :
    |⟪x i, x j⟫ - ⟪y i, y j⟫| ≤ 2 * ‖x - y‖ := by
  have hin := abs_inner_sub_inner_le_of_unit (x₁ := x i) (y₂ := y j) (hx j) (hy i)
  have hi : ‖x i - y i‖ ≤ ‖x - y‖ := norm_le_pi_norm (x - y) i
  have hj : ‖x j - y j‖ ≤ ‖x - y‖ := norm_le_pi_norm (x - y) j
  linarith

private theorem sum_abs_comp_inner_sub_le {f : ℝ → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hf : ∀ a ∈ Icc (-1 : ℝ) 1, ∀ b ∈ Icc (-1 : ℝ) 1, |f a - f b| ≤ L * |a - b|)
    {x y : ι → E} (hx : ∀ j, ‖x j‖ = 1) (hy : ∀ j, ‖y j‖ = 1) (i : ι) :
    ∑ j : ι, |f ⟪x i, x j⟫ - f ⟪y i, y j⟫| ≤ (Fintype.card ι : ℝ) * (2 * L * ‖x - y‖) := by
  refine (Finset.sum_le_sum (g := fun _ => 2 * L * ‖x - y‖) fun j _ => ?_).trans_eq
    (by simp [Finset.sum_const, nsmul_eq_mul])
  have h1 := hf _ (real_inner_mem_Icc_of_norm_eq_one (hx i) (hx j)) _
    (real_inner_mem_Icc_of_norm_eq_one (hy i) (hy j))
  have h2 := abs_inner_sub_inner_le_two_mul_norm hx hy i j
  nlinarith

private theorem norm_sphereProj_sub_le_of_norm_le {x y : ι → E} {wx wy : E} {M : ℝ}
    (hx : ∀ j, ‖x j‖ = 1) (hy : ∀ j, ‖y j‖ = 1) (hwx : ‖wx‖ ≤ M) (hwy : ‖wy‖ ≤ M) (i : ι) :
    ‖sphereProj (x i) wx - sphereProj (y i) wy‖ ≤ 2 * ‖wx - wy‖ + 2 * M * ‖x - y‖ := by
  have hproj := norm_sphereProj_sub_le (hx i) (hy i) wx wy
  have hxy : (‖wx‖ + ‖wy‖) * ‖x i - y i‖ ≤ (2 * M) * ‖x - y‖ :=
    mul_le_mul (by linarith) (norm_le_pi_norm (x - y) i) (norm_nonneg _)
      (by linarith [norm_nonneg wx, norm_nonneg wy])
  linarith

private theorem norm_sum_smul_sub_sum_smul_le {a b : ι → ℝ} {x y : ι → E}
    (hx : ∀ j, ‖x j‖ = 1) :
    ‖(∑ j : ι, a j • x j) - (∑ j : ι, b j • y j)‖ ≤
      (∑ j : ι, |a j - b j|) + (∑ j : ι, |b j|) * ‖x - y‖ := by
  rw [← Finset.sum_sub_distrib, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  have hd : a j • x j - b j • y j = (a j - b j) • x j + b j • (x j - y j) := by
    simp only [sub_smul, smul_sub]
    abel
  rw [hd]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_smul, Real.norm_eq_abs, hx j, mul_one]
  · rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (norm_le_pi_norm (x - y) j) (abs_nonneg _)

private theorem saWeightedSum_norm_le (β : ℝ) {x : ι → E} (hx : ∀ j, ‖x j‖ = 1) (i : ι) :
    ‖∑ j : ι, Real.exp (β * ⟪x i, x j⟫) • x j‖ ≤ saPartition β x i := by
  refine (norm_sum_le _ _).trans_eq ?_
  rw [saPartition_def]
  exact Finset.sum_congr rfl fun j _ => by
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, hx j, mul_one]

private theorem pi_lip_of_hasDerivAt {x : ℝ → ι → E} {v : ℝ → ι → E} {M : ℝ} (hM : 0 ≤ M)
    (hx : ∀ t i, HasDerivAt (fun s => x s i) (v t i) t) (hv : ∀ t i, ‖v t i‖ ≤ M) (s t : ℝ) :
    ‖x s - x t‖ ≤ M * |s - t| := by
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg hM (abs_nonneg _))]
  intro j
  simpa [Real.norm_eq_abs] using convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun τ _ => (hx τ j).hasDerivWithinAt) (fun τ _ => hv τ j) (mem_univ t) (mem_univ s)

omit [InnerProductSpace ℝ E] in
private theorem tendsto_norm_zero_of_weighted_integral_le {v : ℝ → E} {total : ℝ → ℝ}
    {M c C : ℝ} (hc : 0 < c) (hv_cont : Continuous v) (htot_cont : Continuous total)
    (hv : ∀ t ∈ Ici (0 : ℝ), ‖v t‖ ≤ M)
    (hle : ∀ t : ℝ, c * ‖v t‖ ^ 2 ≤ total t)
    (hint : ∀ T ∈ Ici (0 : ℝ), ∫ t in (0 : ℝ)..T, total t ≤ C)
    (huc : UniformContinuousOn v (Ici 0)) :
    Tendsto (fun t => ‖v t‖) atTop (𝓝 0) := by
  have hint_sq (T : ℝ) (hT : T ∈ Ici (0 : ℝ)) : ∫ t in (0 : ℝ)..T, ‖v t‖ ^ 2 ≤ c⁻¹ * C := by
    have hmono : ∫ t in (0 : ℝ)..T, c * ‖v t‖ ^ 2 ≤ ∫ t in (0 : ℝ)..T, total t :=
      intervalIntegral.integral_mono_on hT
        ((continuous_const.mul (hv_cont.norm.pow 2)).intervalIntegrable 0 T)
        (htot_cont.intervalIntegrable 0 T) fun t _ => hle t
    rw [intervalIntegral.integral_const_mul] at hmono
    calc ∫ t in (0 : ℝ)..T, ‖v t‖ ^ 2
        = c⁻¹ * (c * ∫ t in (0 : ℝ)..T, ‖v t‖ ^ 2) := by field_simp [hc.ne']
      _ ≤ c⁻¹ * C := mul_le_mul_of_nonneg_left (hmono.trans (hint T hT)) (inv_nonneg.mpr hc.le)
  have hsq_uc : UniformContinuousOn (fun t => ‖v t‖ ^ 2) (Ici 0) :=
    (isCompact_Icc.uniformContinuousOn_of_continuous (continuous_pow 2).continuousOn).comp
      (uniformContinuous_norm.comp_uniformContinuousOn huc)
      fun t ht => ⟨norm_nonneg _, hv t ht⟩
  have hlim := tendsto_zero_of_integral_le (fun _ _ => sq_nonneg _) hint_sq hsq_uc
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hlim
  rw [Real.sqrt_zero] at hsqrt
  exact hsqrt.congr fun t => Real.sqrt_sq (norm_nonneg _)

private theorem usaVel_continuous {g' : ℝ → ℝ} (hg'_cont : Continuous g') {x : ℝ → ι → E}
    (hx : ∀ t i, HasDerivAt (fun s => x s i) (usaVel g' (x t) i) t) (i : ι) :
    Continuous (fun s => usaVel g' (x s) i) := by
  have hc (j : ι) : Continuous (fun s => x s j) :=
    Differentiable.continuous fun s => (hx s j).differentiableAt
  simp only [usaVel_def, sphereProj]
  fun_prop

private theorem usaWeightedAvg_norm_le {g' : ℝ → ℝ} {M : ℝ}
    (hg' : ∀ s ∈ Icc (-1 : ℝ) 1, |g' s| ≤ M)
    {x : ι → E} (hx : ∀ j, ‖x j‖ = 1) (i : ι) :
    ‖(Fintype.card ι : ℝ)⁻¹ • ∑ j : ι, g' ⟪x i, x j⟫ • x j‖ ≤ M := by
  have : Nonempty ι := ⟨i⟩
  have hNpos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hNpos.le)]
  have hsum : ‖∑ j : ι, g' ⟪x i, x j⟫ • x j‖ ≤ (Fintype.card ι : ℝ) * M :=
    (norm_sum_le _ _).trans <|
      (Finset.sum_le_sum (g := fun _ => M) fun j _ => by
        rw [norm_smul, Real.norm_eq_abs, hx j, mul_one]
        exact hg' _ (real_inner_mem_Icc_of_norm_eq_one (hx i) (hx j))).trans_eq
        (by simp [Finset.sum_const, nsmul_eq_mul])
  exact (mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hNpos.le)).trans_eq
    (by field_simp [hNpos.ne'])

/-! ### USA dissipation integral and asymptotic stationarity -/

/-- Exact integrated USA dissipation identity on `[0, T]`. -/
theorem usa_dissipation_integral_eq {g g' : ℝ → ℝ}
    (hg : ∀ s, HasDerivAt g (g' s) s) (hg'_cont : Continuous g')
    {x : ℝ → ι → E} (h0 : ∀ i, ‖x 0 i‖ = 1)
    (hx : ∀ t i, HasDerivAt (fun s => x s i) (usaVel g' (x t) i) t) (T : ℝ) :
    ∫ t in (0 : ℝ)..T, ((Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, ‖usaVel g' (x t) i‖ ^ 2) =
      interactionEnergy g (x T) - interactionEnergy g (x 0) := by
  have hvel_cont := usaVel_continuous hg'_cont hx
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => usa_energy_deriv hg (usa_sphere_invariant hg'_cont hx h0 t) (hx t))
    ((by fun_prop : Continuous fun s =>
      (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, ‖usaVel g' (x s) i‖ ^ 2).intervalIntegrable 0 T)

/-- **USA dissipation integral bound:** if `g ≤ M` on `[-1, 1]`, then for all `T : ℝ`,
`∫_0^T (|ι|⁻¹ ∑_i ‖usaVel g' (x t) i‖²) dt ≤ M / 2 - interactionEnergy g (x 0)`. -/
theorem usa_dissipation_integral_le [Nonempty ι] {g g' : ℝ → ℝ} {M : ℝ}
    (hg : ∀ s, HasDerivAt g (g' s) s) (hg'_cont : Continuous g')
    (hg_le : ∀ s ∈ Icc (-1 : ℝ) 1, g s ≤ M)
    {x : ℝ → ι → E} (h0 : ∀ i, ‖x 0 i‖ = 1)
    (hx : ∀ t i, HasDerivAt (fun s => x s i) (usaVel g' (x t) i) t) (T : ℝ) :
    ∫ t in (0 : ℝ)..T, ((Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, ‖usaVel g' (x t) i‖ ^ 2) ≤
      M / 2 - interactionEnergy g (x 0) := by
  rw [usa_dissipation_integral_eq hg hg'_cont h0 hx T]
  linarith [interactionEnergy_le_of_bound hg_le (usa_sphere_invariant hg'_cont hx h0 T)]

/-- Uniform norm bound on `usaVel g' x i` for unit-sphere configurations. -/
theorem usaVel_norm_le {g' : ℝ → ℝ} {M : ℝ}
    (hg' : ∀ s ∈ Icc (-1 : ℝ) 1, |g' s| ≤ M)
    {x : ι → E} (hx : ∀ j, ‖x j‖ = 1) (i : ι) :
    ‖usaVel g' x i‖ ≤ M := by
  rw [usaVel_def]
  exact (norm_sphereProj_le (hx i) _).trans (usaWeightedAvg_norm_le hg' hx i)

private theorem usaVel_norm_sub_le_sum {g' : ℝ → ℝ} {M : ℝ}
    (hg'_bdd : ∀ s ∈ Icc (-1 : ℝ) 1, |g' s| ≤ M)
    {x y : ι → E} (hx : ∀ j, ‖x j‖ = 1) (hy : ∀ j, ‖y j‖ = 1) (i : ι) :
    ‖usaVel g' x i - usaVel g' y i‖ ≤
      2 * (Fintype.card ι : ℝ)⁻¹ * ∑ j : ι, |g' ⟪x i, x j⟫ - g' ⟪y i, y j⟫| +
        4 * M * ‖x - y‖ := by
  have : Nonempty ι := ⟨i⟩
  have hNpos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  let wx : E := (Fintype.card ι : ℝ)⁻¹ • ∑ j : ι, g' ⟪x i, x j⟫ • x j
  let wy : E := (Fintype.card ι : ℝ)⁻¹ • ∑ j : ι, g' ⟪y i, y j⟫ • y j
  have hw_sub : ‖wx - wy‖ ≤
      (Fintype.card ι : ℝ)⁻¹ * (∑ j : ι, |g' ⟪x i, x j⟫ - g' ⟪y i, y j⟫|) + M * ‖x - y‖ := by
    dsimp [wx, wy]
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hNpos.le)]
    have hbdd : ∑ j : ι, |g' ⟪y i, y j⟫| ≤ (Fintype.card ι : ℝ) * M :=
      (Finset.sum_le_sum fun j _ =>
        hg'_bdd _ (real_inner_mem_Icc_of_norm_eq_one (hy i) (hy j))).trans_eq
        (by simp [Finset.sum_const, nsmul_eq_mul])
    have hsum := (norm_sum_smul_sub_sum_smul_le (a := fun j => g' ⟪x i, x j⟫)
      (b := fun j => g' ⟪y i, y j⟫) (y := y) hx).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right hbdd (norm_nonneg _)))
    have hmul := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hNpos.le)
    rwa [mul_add, ← mul_assoc, inv_mul_cancel_left₀ hNpos.ne'] at hmul
  rw [usaVel_def, usaVel_def]
  linarith [norm_sphereProj_sub_le_of_norm_le hx hy
    (usaWeightedAvg_norm_le hg'_bdd hx i) (usaWeightedAvg_norm_le hg'_bdd hy i) i]

/-- Explicit Lipschitz estimate for `usaVel` between two unit-sphere configurations. -/
theorem usaVel_norm_sub_le {g' : ℝ → ℝ} {M Lg : ℝ}
    (hg'_bdd : ∀ s ∈ Icc (-1 : ℝ) 1, |g' s| ≤ M)
    (hg'_lip : ∀ a ∈ Icc (-1 : ℝ) 1, ∀ b ∈ Icc (-1 : ℝ) 1, |g' a - g' b| ≤ Lg * |a - b|)
    {x y : ι → E} (hx : ∀ j, ‖x j‖ = 1) (hy : ∀ j, ‖y j‖ = 1) (i : ι) :
    ‖usaVel g' x i - usaVel g' y i‖ ≤ (4 * M + 4 * Lg) * ‖x - y‖ := by
  have : Nonempty ι := ⟨i⟩
  have hNpos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hLg : 0 ≤ Lg := by
    have h := hg'_lip 1 (by norm_num) 0 (by norm_num)
    norm_num at h
    exact (abs_nonneg _).trans h
  have hscaled : 2 * (Fintype.card ι : ℝ)⁻¹ * ∑ j : ι, |g' ⟪x i, x j⟫ - g' ⟪y i, y j⟫| ≤
      4 * Lg * ‖x - y‖ := by
    refine (mul_le_mul_of_nonneg_left (sum_abs_comp_inner_sub_le hLg hg'_lip hx hy i)
      (by positivity : (0 : ℝ) ≤ 2 * (Fintype.card ι : ℝ)⁻¹)).trans_eq ?_
    field_simp [hNpos.ne']
    ring
  linarith [usaVel_norm_sub_le_sum hg'_bdd hx hy i]

/-- **Asymptotic stationarity of USA:** if `g'` is continuous, then every spherical USA trajectory
satisfies `‖usaVel g' (x t) i‖ → 0` as `t → ∞`. -/
theorem usa_asymptotic_stationarity {g' : ℝ → ℝ} (hg'_cont : Continuous g')
    {x : ℝ → ι → E} (h0 : ∀ i, ‖x 0 i‖ = 1)
    (hx : ∀ t i, HasDerivAt (fun s => x s i) (usaVel g' (x t) i) t) (i : ι) :
    Tendsto (fun t => ‖usaVel g' (x t) i‖) atTop (𝓝 0) := by
  have : Nonempty ι := ⟨i⟩
  let g : ℝ → ℝ := fun s => ∫ u in (0 : ℝ)..s, g' u
  have hg (s : ℝ) : HasDerivAt g (g' s) s :=
    intervalIntegral.integral_hasDerivAt_right (hg'_cont.intervalIntegrable 0 s)
      (hg'_cont.stronglyMeasurableAtFilter _ _) hg'_cont.continuousAt
  have hNpos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hunit : ∀ t j, ‖x t j‖ = 1 := usa_sphere_invariant hg'_cont hx h0
  obtain ⟨M, hM_bdd⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hg'_cont.continuousOn (s := Icc (-1 : ℝ) 1))
  have hM : 0 ≤ M := (norm_nonneg (g' 0)).trans (hM_bdd 0 (by norm_num))
  have hM_abs : ∀ s ∈ Icc (-1 : ℝ) 1, |g' s| ≤ M := fun s hs => by
    simpa [Real.norm_eq_abs] using hM_bdd s hs
  have hvel_le (t : ℝ) (j : ι) := usaVel_norm_le hM_abs (hunit t) j
  have hx_lip := pi_lip_of_hasDerivAt hM hx hvel_le
  have hg_cont : Continuous g := Differentiable.continuous fun s => (hg s).differentiableAt
  obtain ⟨Mg, hMg⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hg_cont.continuousOn (s := Icc (-1 : ℝ) 1))
  have hv := usaVel_continuous hg'_cont hx
  refine tendsto_norm_zero_of_weighted_integral_le (c := (Fintype.card ι : ℝ)⁻¹)
    (total := fun t => (Fintype.card ι : ℝ)⁻¹ * ∑ j : ι, ‖usaVel g' (x t) j‖ ^ 2)
    (by positivity) (hv i) (by fun_prop) (fun t _ => hvel_le t i)
    (fun t => mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (f := fun j => ‖usaVel g' (x t) j‖ ^ 2)
        (fun j _ => sq_nonneg _) (Finset.mem_univ i))
      (inv_nonneg.mpr hNpos.le))
    (fun T _ => usa_dissipation_integral_le hg hg'_cont
      (fun s hs => (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hMg s hs)) h0 hx T)
    ?_
  rw [Metric.uniformContinuousOn_iff]
  intro ε hε
  obtain ⟨δ₁, hδ₁, hδ₁_uc⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hg'_cont.continuousOn) (ε / 4) (by linarith)
  refine ⟨min (δ₁ / (2 * (M + 1))) (ε / (8 * (M + 1) ^ 2)), by positivity,
    fun s _ t _ hst => ?_⟩
  rw [dist_eq_norm]
  rw [Real.dist_eq] at hst
  have hst1 : |s - t| * (2 * (M + 1)) < δ₁ :=
    (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * (M + 1))).mp (hst.trans_le (min_le_left _ _))
  have hst2 : |s - t| * (8 * (M + 1) ^ 2) < ε :=
    (lt_div_iff₀ (by positivity : (0 : ℝ) < 8 * (M + 1) ^ 2)).mp (hst.trans_le (min_le_right _ _))
  have hsum : ∑ j : ι, |g' ⟪x s i, x s j⟫ - g' ⟪x t i, x t j⟫| ≤
      (Fintype.card ι : ℝ) * (ε / 4) := by
    refine (Finset.sum_le_sum (g := fun _ => ε / 4) fun j _ => ?_).trans_eq
      (by simp [Finset.sum_const, nsmul_eq_mul])
    rw [← Real.dist_eq]
    refine (hδ₁_uc _ (real_inner_mem_Icc_of_norm_eq_one (hunit s i) (hunit s j)) _
      (real_inner_mem_Icc_of_norm_eq_one (hunit t i) (hunit t j)) ?_).le
    rw [Real.dist_eq]
    nlinarith [abs_inner_sub_inner_le_two_mul_norm (hunit s) (hunit t) i j, hx_lip s t,
      abs_nonneg (s - t)]
  have h1 : 2 * (Fintype.card ι : ℝ)⁻¹ * ∑ j : ι, |g' ⟪x s i, x s j⟫ - g' ⟪x t i, x t j⟫| ≤
      ε / 2 := by
    refine (mul_le_mul_of_nonneg_left hsum
      (by positivity : (0 : ℝ) ≤ 2 * (Fintype.card ι : ℝ)⁻¹)).trans_eq ?_
    field_simp [hNpos.ne']
    ring
  have hbase := usaVel_norm_sub_le_sum hM_abs (hunit s) (hunit t) i
  nlinarith [mul_le_mul_of_nonneg_left (hx_lip s t) (by positivity : (0 : ℝ) ≤ 4 * M),
    abs_nonneg (s - t)]

/-! ### SA dissipation integral, Lipschitz estimate, and asymptotic stationarity -/

private theorem saVel_continuous (β : ℝ) {x : ℝ → ι → E}
    (hx : ∀ t i, HasDerivAt (fun s => x s i) (saVel β (x t) i) t) (i : ι) :
    Continuous (fun s => saPartition β (x s) i) ∧ Continuous (fun s => saVel β (x s) i) := by
  have hxc (j : ι) : Continuous (fun s => x s j) :=
    Differentiable.continuous fun s => (hx s j).differentiableAt
  have hZc : Continuous (fun s => saPartition β (x s) i) := by
    simp only [saPartition_def]
    fun_prop
  refine ⟨hZc, ?_⟩
  simp only [saVel_def, sphereProj]
  exact (hZc.inv₀ fun s => (saPartition_pos β (x s) i).ne').smul (by fun_prop)

/-- Exact integrated SA dissipation identity on `[0, T]` for `β ≠ 0`. -/
theorem sa_dissipation_integral_eq {β : ℝ} (hβ : β ≠ 0) {x : ℝ → ι → E}
    (h0 : ∀ i, ‖x 0 i‖ = 1)
    (hx : ∀ t i, HasDerivAt (fun s => x s i) (saVel β (x t) i) t) (T : ℝ) :
    ∫ t in (0 : ℝ)..T, (((Fintype.card ι : ℝ) ^ 2)⁻¹ *
        ∑ j : ι, saPartition β (x t) j * ‖saVel β (x t) j‖ ^ 2) =
      saEnergy β (x T) - saEnergy β (x 0) := by
  have hZc (j : ι) := (saVel_continuous β hx j).1
  have hvc (j : ι) := (saVel_continuous β hx j).2
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => sa_energy_deriv hβ (sa_sphere_invariant β hx h0 t) (hx t))
    ((by fun_prop : Continuous fun s => ((Fintype.card ι : ℝ) ^ 2)⁻¹ *
      ∑ j : ι, saPartition β (x s) j * ‖saVel β (x s) j‖ ^ 2).intervalIntegrable 0 T)

/-- **SA dissipation integral bound (`β ≠ 0`):** for every spherical SA trajectory and all `T : ℝ`,
`∫_0^T (|ι|⁻² ∑_j Z_j(t) ‖saVel β (x t) j‖²) dt ≤ |β|⁻¹ exp(|β|) / 2 - saEnergy β (x 0)`. -/
theorem sa_dissipation_integral_le {β : ℝ} (hβ : β ≠ 0) {x : ℝ → ι → E}
    (h0 : ∀ i, ‖x 0 i‖ = 1)
    (hx : ∀ t i, HasDerivAt (fun s => x s i) (saVel β (x t) i) t) (T : ℝ) :
    ∫ t in (0 : ℝ)..T, (((Fintype.card ι : ℝ) ^ 2)⁻¹ *
        ∑ j : ι, saPartition β (x t) j * ‖saVel β (x t) j‖ ^ 2) ≤
      |β|⁻¹ * Real.exp |β| / 2 - saEnergy β (x 0) := by
  by_cases hne : Nonempty ι
  · rw [sa_dissipation_integral_eq hβ h0 hx T]
    have hE_le : saEnergy β (x T) ≤ |β|⁻¹ * Real.exp |β| / 2 := by
      rw [saEnergy_eq_interactionEnergy]
      refine interactionEnergy_le_of_bound (fun s hs => ?_) (sa_sphere_invariant β hx h0 T)
      calc β⁻¹ * Real.exp (β * s)
          ≤ |β⁻¹ * Real.exp (β * s)| := le_abs_self _
        _ = |β|⁻¹ * Real.exp (β * s) := by rw [abs_mul, abs_inv, abs_of_pos (Real.exp_pos _)]
        _ ≤ |β|⁻¹ * Real.exp |β| :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_abs_of_mem_Icc β hs))
              (inv_nonneg.mpr (abs_nonneg β))
    linarith
  · have : IsEmpty ι := not_nonempty_iff.mp hne
    simp only [Finset.univ_eq_empty, Finset.sum_empty, mul_zero, intervalIntegral.integral_zero,
      saEnergy_def, sub_zero]
    positivity

/-- Explicit Lipschitz bound for `saVel β` on unit-sphere configurations. -/
theorem saVel_norm_sub_le (β : ℝ) {x y : ι → E}
    (hx : ∀ j, ‖x j‖ = 1) (hy : ∀ j, ‖y j‖ = 1) (i : ι) :
    ‖saVel β x i - saVel β y i‖ ≤ (4 + 8 * |β| * Real.exp (2 * |β|)) * ‖x - y‖ := by
  set Zx := saPartition β x i
  set Zy := saPartition β y i
  have hZx_pos : 0 < Zx := saPartition_pos β x i
  have hZy_pos : 0 < Zy := saPartition_pos β y i
  let ux : E := ∑ j : ι, Real.exp (β * ⟪x i, x j⟫) • x j
  let uy : E := ∑ j : ι, Real.exp (β * ⟪y i, y j⟫) • y j
  set S := ∑ j : ι, |Real.exp (β * ⟪x i, x j⟫) - Real.exp (β * ⟪y i, y j⟫)|
  have hexp_lip (a : ℝ) (ha : a ∈ Icc (-1 : ℝ) 1) (b : ℝ) (hb : b ∈ Icc (-1 : ℝ) 1) :
      |Real.exp (β * a) - Real.exp (β * b)| ≤ (|β| * Real.exp |β|) * |a - b| := by
    simpa [Real.norm_eq_abs] using
      (convex_Icc (-1 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := fun s => Real.exp (β * s)) (f' := fun s => Real.exp (β * s) * β)
        (fun s _ => by simpa [mul_one] using ((hasDerivAt_id s).const_mul β).exp.hasDerivWithinAt)
        (fun s hs => by
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), mul_comm]
          exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_abs_of_mem_Icc β hs))
            (abs_nonneg β))
        hb ha
  have hZ_diff : |Zx - Zy| ≤ S := by
    simpa only [Zx, Zy, S, saPartition_def, ← Finset.sum_sub_distrib] using
      Finset.abs_sum_le_sum_abs
        (fun j => Real.exp (β * ⟪x i, x j⟫) - Real.exp (β * ⟪y i, y j⟫)) Finset.univ
  have hu_diff : ‖ux - uy‖ ≤ S + Zy * ‖x - y‖ := by
    simpa [Zy, S, saPartition_def, abs_of_pos (Real.exp_pos _)] using
      norm_sum_smul_sub_sum_smul_le (a := fun j => Real.exp (β * ⟪x i, x j⟫))
        (b := fun j => Real.exp (β * ⟪y i, y j⟫)) (y := y) hx
  have hZy_inv : Zy⁻¹ * (Fintype.card ι : ℝ) ≤ Real.exp |β| := by
    rw [inv_mul_le_iff₀ hZy_pos]
    have h := mul_le_mul_of_nonneg_right (saPartition_ge β hy i) (Real.exp_pos |β|).le
    rwa [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at h
  have hw_sub : ‖Zx⁻¹ • ux - Zy⁻¹ • uy‖ ≤ (1 + 4 * |β| * Real.exp (2 * |β|)) * ‖x - y‖ := by
    have hd : Zx⁻¹ • ux - Zy⁻¹ • uy = (Zx⁻¹ - Zy⁻¹) • ux + Zy⁻¹ • (ux - uy) := by
      simp only [sub_smul, smul_sub]
      abel
    have hterm1 : ‖(Zx⁻¹ - Zy⁻¹) • ux‖ ≤ Zy⁻¹ * |Zx - Zy| := by
      rw [norm_smul, Real.norm_eq_abs,
        show Zx⁻¹ - Zy⁻¹ = (Zy - Zx) / (Zx * Zy) by field_simp [hZx_pos.ne', hZy_pos.ne'],
        abs_div, abs_sub_comm, abs_of_pos (mul_pos hZx_pos hZy_pos)]
      calc |Zx - Zy| / (Zx * Zy) * ‖ux‖ ≤ |Zx - Zy| / (Zx * Zy) * Zx :=
            mul_le_mul_of_nonneg_left (saWeightedSum_norm_le β hx i) (by positivity)
        _ = Zy⁻¹ * |Zx - Zy| := by field_simp [hZx_pos.ne', hZy_pos.ne']
    have hterm2 : ‖Zy⁻¹ • (ux - uy)‖ ≤ Zy⁻¹ * S + ‖x - y‖ := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hZy_pos.le)]
      have hmul := mul_le_mul_of_nonneg_left hu_diff (inv_nonneg.mpr hZy_pos.le)
      rwa [mul_add, inv_mul_cancel_left₀ hZy_pos.ne'] at hmul
    have hscaled : 2 * Zy⁻¹ * S ≤ 4 * |β| * Real.exp (2 * |β|) * ‖x - y‖ := by
      have h1 := mul_le_mul_of_nonneg_left
        (sum_abs_comp_inner_sub_le (by positivity) hexp_lip hx hy i)
        (by positivity : 0 ≤ 2 * Zy⁻¹)
      have h2 := mul_le_mul_of_nonneg_right hZy_inv
        (by positivity : 0 ≤ 2 * (2 * (|β| * Real.exp |β|) * ‖x - y‖))
      rw [show 2 * |β| = |β| + |β| by ring, Real.exp_add]
      linarith
    rw [hd]
    linarith [norm_add_le ((Zx⁻¹ - Zy⁻¹) • ux) (Zy⁻¹ • (ux - uy)),
      mul_le_mul_of_nonneg_left hZ_diff (inv_nonneg.mpr hZy_pos.le)]
  have hwnorm (z : ι → E) (hz : ∀ j, ‖z j‖ = 1) :
      ‖(saPartition β z i)⁻¹ • ∑ j : ι, Real.exp (β * ⟪z i, z j⟫) • z j‖ ≤ 1 := by
    have hZ := saPartition_pos β z i
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hZ.le)]
    exact (mul_le_mul_of_nonneg_left (saWeightedSum_norm_le β hz i) (inv_nonneg.mpr hZ.le)).trans_eq
      (inv_mul_cancel₀ hZ.ne')
  rw [saVel_def, ← sphereProj_smul, saVel_def, ← sphereProj_smul]
  linarith [norm_sphereProj_sub_le_of_norm_le hx hy (hwnorm x hx) (hwnorm y hy) i]

/-- At `β = 0`, normalized self-attention coincides with unnormalized self-attention for the
constant kernel `g' ≡ 1`. -/
theorem saVel_zero_eq_usaVel (x : ι → E) (i : ι) :
    saVel 0 x i = usaVel (fun _ => 1) x i := by
  simp [saVel_def, saPartition_def, usaVel_def, sphereProj_smul, Finset.sum_const]

/-- Every constant single-cluster configuration `x_i(t) ≡ u` (`‖u‖ = 1`) is an exact equilibrium
solution of the SA flow. -/
theorem consensus_is_sa_solution (β : ℝ) {u : E} (hu : ‖u‖ = 1) (t : ℝ) (i : ι) :
    HasDerivAt (fun _ : ℝ => u) (saVel β (fun _ : ι => u) i) t := by
  have hzero : saVel β (fun _ : ι => u) i = 0 := by
    simp only [saVel_def, ← Finset.sum_smul, sphereProj_self_smul hu, smul_zero]
  rw [hzero]
  exact hasDerivAt_const t u

/-- **Asymptotic stationarity of SA ([Geshkovski2025]):** for every `β : ℝ`, every spherical SA
trajectory satisfies `‖saVel β (x t) i‖ → 0` as `t → ∞`. -/
theorem sa_asymptotic_stationarity (β : ℝ) {x : ℝ → ι → E}
    (h0 : ∀ i, ‖x 0 i‖ = 1)
    (hx : ∀ t i, HasDerivAt (fun s => x s i) (saVel β (x t) i) t) (i : ι) :
    Tendsto (fun t => ‖saVel β (x t) i‖) atTop (𝓝 0) := by
  by_cases hβ : β = 0
  · subst hβ
    have hx' (t : ℝ) (j : ι) : HasDerivAt (fun s => x s j) (usaVel (fun _ => 1) (x t) j) t := by
      simpa [saVel_zero_eq_usaVel] using hx t j
    exact (usa_asymptotic_stationarity (g' := fun _ => 1) continuous_const h0 hx' i).congr
      fun t => by rw [saVel_zero_eq_usaVel]
  · have : Nonempty ι := ⟨i⟩
    have hNpos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
    have hunit : ∀ t j, ‖x t j‖ = 1 := sa_sphere_invariant β hx h0
    have hvel_le (t : ℝ) (j : ι) : ‖saVel β (x t) j‖ ≤ 1 := saVel_norm_le β (hunit t) j
    have hx_lip := pi_lip_of_hasDerivAt zero_le_one hx hvel_le
    have hZc (j : ι) := (saVel_continuous β hx j).1
    have hvc (j : ι) := (saVel_continuous β hx j).2
    refine tendsto_norm_zero_of_weighted_integral_le
      (c := (Fintype.card ι : ℝ)⁻¹ * Real.exp (-|β|))
      (total := fun t => ((Fintype.card ι : ℝ) ^ 2)⁻¹ *
        ∑ j : ι, saPartition β (x t) j * ‖saVel β (x t) j‖ ^ 2)
      (by positivity) (hvc i) (by fun_prop) (fun t _ => hvel_le t i)
      (fun t => by
        calc (Fintype.card ι : ℝ)⁻¹ * Real.exp (-|β|) * ‖saVel β (x t) i‖ ^ 2
            = ((Fintype.card ι : ℝ) ^ 2)⁻¹ *
                (((Fintype.card ι : ℝ) * Real.exp (-|β|)) * ‖saVel β (x t) i‖ ^ 2) := by
              field_simp [hNpos.ne']
          _ ≤ ((Fintype.card ι : ℝ) ^ 2)⁻¹ * (saPartition β (x t) i * ‖saVel β (x t) i‖ ^ 2) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right (saPartition_ge β (hunit t) i) (sq_nonneg _))
                (by positivity)
          _ ≤ _ := mul_le_mul_of_nonneg_left
              (Finset.single_le_sum (f := fun j => saPartition β (x t) j * ‖saVel β (x t) j‖ ^ 2)
                (fun j _ => mul_nonneg (saPartition_pos β (x t) j).le (sq_nonneg _))
                (Finset.mem_univ i))
              (by positivity))
      (fun T _ => sa_dissipation_integral_le hβ h0 hx T) ?_
    refine (LipschitzOnWith.of_dist_le_mul (K := ⟨4 + 8 * |β| * Real.exp (2 * |β|),
      by positivity⟩) fun s _ t _ => ?_).uniformContinuousOn
    rw [dist_eq_norm, Real.dist_eq]
    exact (saVel_norm_sub_le β (hunit s) (hunit t) i).trans
      (mul_le_mul_of_nonneg_left (by simpa using hx_lip s t) (by positivity))

/-! ### Non-vacuity witness -/

/-- Witness: a constant unit-vector configuration `x_i(t) ≡ u` on `Fin 2` in `ℝ` satisfies
`‖saVel β (x t) 0‖ → 0`. -/
private example (β : ℝ) :
    Tendsto (fun _ : ℝ => ‖saVel β (fun _ : Fin 2 => (1 : ℝ)) 0‖) atTop (𝓝 0) :=
  sa_asymptotic_stationarity (ι := Fin 2) (E := ℝ) β (x := fun _ _ => (1 : ℝ))
    (fun _ => by norm_num)
    (fun t i => consensus_is_sa_solution β (by norm_num) t i) 0

end Cslib.MachineLearning.Transformers.GLPR
