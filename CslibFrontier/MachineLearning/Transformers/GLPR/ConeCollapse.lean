/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Will Oursler
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.MachineLearning.Transformers.GLPR.Consensus
public import CslibFrontier.Foundations.Probability.Wendel
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import CslibFrontier.Foundations.Analysis.BarrierMonotonicity
import CslibFrontier.MachineLearning.Transformers.GLPR.Stationarity
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exponential cone collapse and supplied-flow clustering bounds for spherical self-attention

Establishes deterministic exponential cone-collapse estimates and conditional outer-measure
clustering bounds for caller-supplied all-real-time trajectories of identity-matrix
(`Q = K = V = I`) spherical self-attention (SA and USA), motivated by Geshkovski, Letrouit,
Polyanskiy, and Rigollet [Geshkovski2025] and Wendel [Wendel1962] (background framing only; no
locators claimed). Forward Cauchy-problem existence/uniqueness, arbitrary query/key matrices, and
measurability of the clustering event are not established here and remain open in the tracking
issue.

* **Deterministic exponential cone collapse:** `weighted_sphere_pairwise_tendsto_zero`,
  `weighted_sphere_cone_collapse_tendsto`, `weighted_sphere_limit_mem_cone`,
  `weighted_sphere_exp_rate_of_pos_minCorr`, and `weighted_sphere_cone_collapse` prove exponential
  convergence of a supplied all-real-time spherical trajectory to a single unit vector in the
  closed convex cone of the tokens (building on `minCorr` and `hemisphere_minCorr_monotoneOn` from
  `CslibFrontier/MachineLearning/Transformers/GLPR/Consensus.lean`), with specializations
  `sa_cone_collapse` and `usa_cone_collapse` for supplied identity-matrix SA and USA trajectories.
* **Conditional supplied-flow clustering & Wendel outer-measure bounds:**
  `sa_flow_ae_expClustering_of_le` and `usa_flow_ae_expClustering_of_le` establish a.e.
  exponential clustering for `1 ≤ n ≤ d` conditional on a caller-supplied all-real-time SA/USA
  flow family, while `wendelProb_le_sa_flow_outerMeasure_expClustering` and
  `wendelProb_le_usa_flow_outerMeasure_expClustering` lower-bound the product outer measure of
  `expClusteringSet x` by `wendelProb n d` for all `d, n ≥ 1` without establishing measurability
  of `expClusteringSet x`.

## References

* [B. Geshkovski, C. Letrouit, Y. Polyanskiy, and P. Rigollet, *A mathematical perspective on
  Transformers*][Geshkovski2025], Bull. AMS 62(3), 427–479.
* [J. G. Wendel, *A problem in geometric probability*][Wendel1962], Math. Scand. 11(1), 109–111.
-/

public noncomputable section

namespace Cslib.MachineLearning.Transformers.GLPR

open Cslib.ForMathlib Cslib.ForMathlib.ProbabilityTheory Filter MeasureTheory Metric Set
open scoped ENNReal RealInnerProductSpace BigOperators Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type*} [Fintype ι]

/-! ### Hemisphere helpers -/

private theorem minCorr_le_one [Nonempty ι] {u : E} (hu : ‖u‖ = 1)
    {x : ι → E} (hx : ∀ i, ‖x i‖ = 1) :
    minCorr u x ≤ 1 := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  exact (minCorr_le u x i₀).trans (real_inner_mem_Icc_of_norm_eq_one (hx i₀) hu).2

omit [Fintype ι] in
private theorem unit_witness_of_pos_inner [Nonempty ι] {v : ι → E} {w : E}
    (hpos : ∀ i, 0 < ⟪v i, w⟫) :
    ∃ u : E, ‖u‖ = 1 ∧ ∀ i, 0 < ⟪v i, u⟫ := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hw0 : w ≠ 0 := fun h => by simpa [h] using hpos i₀
  have hwn : 0 < ‖w‖ := norm_pos_iff.mpr hw0
  refine ⟨‖w‖⁻¹ • w, by rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hwn.le),
    inv_mul_cancel₀ hwn.ne'], fun i => ?_⟩
  rw [real_inner_smul_right]
  exact mul_pos (inv_pos.mpr hwn) (hpos i)

omit [InnerProductSpace ℝ E] [Fintype ι] in
private theorem norm_eq_one_of_tendsto_unit [Nonempty ι] {x : ℝ → ι → E} {xstar : E}
    (hunit : ∀ t i, ‖x t i‖ = 1) (htend : ∀ i, Tendsto (fun t => x t i) atTop (𝓝 xstar)) :
    ‖xstar‖ = 1 := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have h1 : Tendsto (fun t => ‖x t i₀‖) atTop (𝓝 ‖xstar‖) := (htend i₀).norm
  have h2 : Tendsto (fun t => ‖x t i₀‖) atTop (𝓝 (1 : ℝ)) := by simp [hunit]
  exact tendsto_nhds_unique h1 h2

private theorem norm_sub_sq_of_unit {u v : E} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    ‖u - v‖ ^ 2 = 2 * (1 - ⟪u, v⟫) := by
  rw [norm_sub_sq_real, hu, hv]
  ring

private theorem shifted_minCorr_monotoneOn [Nonempty ι] {u : E}
    {x : ℝ → ι → E} {a : ℝ → ι → ι → ℝ}
    (hunit : ∀ t i, ‖x t i‖ = 1) (ha : ∀ t i j, 0 ≤ a t i j)
    (hx : ∀ t i, HasDerivAt (fun s => x s i)
      (sphereProj (x t i) (∑ j : ι, a t i j • x t j)) t)
    {t₀ : ℝ} (hpos : ∀ i, 0 < ⟪x t₀ i, u⟫) :
    MonotoneOn (fun s => minCorr u (x (t₀ + s))) (Ici 0) := by
  refine hemisphere_minCorr_monotoneOn (x := fun s => x (t₀ + s))
    (a := fun s => a (t₀ + s)) (fun s i => hunit _ i) (fun s i j => ha _ i j)
    (fun s i => ?_) (by simpa only [add_zero] using hpos)
  have h1 := (hx (t₀ + s) i).scomp s ((hasDerivAt_id s).const_add t₀)
  simpa only [one_smul, Function.comp_def] using h1

/-! ### General weighted spherical cone collapse -/

private theorem weighted_sphere_lip
    {x : ℝ → ι → E} {a : ℝ → ι → ι → ℝ} {a_max : ℝ}
    (ha_nn : ∀ t i j, 0 ≤ a t i j) (ha_hi : ∀ t i j, a t i j ≤ a_max)
    (hunit : ∀ t i, ‖x t i‖ = 1)
    (hx : ∀ t i, HasDerivAt (fun s => x s i)
      (sphereProj (x t i) (∑ j : ι, a t i j • x t j)) t)
    (i : ι) (s t : ℝ) :
    ‖x s i - x t i‖ ≤ ((Fintype.card ι : ℝ) * a_max) * |s - t| := by
  have hvel (u : ℝ) :
      ‖sphereProj (x u i) (∑ j : ι, a u i j • x u j)‖ ≤ (Fintype.card ι : ℝ) * a_max := by
    refine (norm_sphereProj_le (hunit u i) _).trans ?_
    calc ‖∑ j : ι, a u i j • x u j‖
        ≤ ∑ j : ι, ‖a u i j • x u j‖ := norm_sum_le _ _
      _ ≤ ∑ _j : ι, a_max := Finset.sum_le_sum fun j _ => by
          rw [norm_smul, Real.norm_of_nonneg (ha_nn u i j), hunit u j, mul_one]
          exact ha_hi u i j
      _ = (Fintype.card ι : ℝ) * a_max := by simp [Finset.sum_const, nsmul_eq_mul]
  have h := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun u _ => (hx u i).hasDerivWithinAt) (fun u _ => hvel u) (mem_univ t) (mem_univ s)
  simpa only [Real.norm_eq_abs] using h

private theorem weighted_sphere_barrier_deriv_nonneg [Nonempty ι]
    {x : ℝ → ι → E} {a : ℝ → ι → ι → ℝ} {a_min M η h t₀ s : ℝ} {w : E} {p q i : ι}
    (ha_min : 0 < a_min) (ha_lo : ∀ t i j, a_min ≤ a t i j) (hunit : ∀ t i, ‖x t i‖ = 1)
    (hr0_pos : 0 < minCorr w (x 0)) (hr0_le : minCorr w (x 0) ≤ ⟪x s i, w⟫)
    (hmin_i : ∀ j, ⟪x s i, w⟫ ≤ ⟪x s j, w⟫)
    (hxlip : ∀ j u v, ‖x u j - x v j‖ ≤ M * |u - v|)
    (hMh : M * h = η / 4) (hM : 0 < M) (hη : 0 < η) (hs : s ∈ Icc t₀ (t₀ + h))
    (hge : η ≤ ‖x t₀ p - x t₀ q‖) :
    a_min * (minCorr w (x 0) / 2) * (η / 4) ^ 2 ≤
      ⟪sphereProj (x s i) (∑ j : ι, a s i j • x s j), w⟫ := by
  have hdp : ‖x s p - x t₀ p‖ ≤ η / 4 := by
    refine (hxlip p s t₀).trans ?_
    rw [abs_of_nonneg (sub_nonneg.mpr hs.1)]
    nlinarith [hs.2]
  have hdq : ‖x s q - x t₀ q‖ ≤ η / 4 := by
    refine (hxlip q s t₀).trans ?_
    rw [abs_of_nonneg (sub_nonneg.mpr hs.1)]
    nlinarith [hs.2]
  have hpq : η / 2 ≤ ‖x s p - x s q‖ := by
    have h1 := norm_sub_le_norm_sub_add_norm_sub (x t₀ p) (x s p) (x t₀ q)
    have h2 := norm_sub_le_norm_sub_add_norm_sub (x s p) (x s q) (x t₀ q)
    rw [norm_sub_rev (x t₀ p) (x s p)] at h1
    linarith
  have htri2 : ‖x s p - x s q‖ ≤ ‖x s i - x s p‖ + ‖x s i - x s q‖ := by
    have h := norm_sub_le_norm_sub_add_norm_sub (x s p) (x s i) (x s q)
    rw [norm_sub_rev (x s p) (x s i)] at h
    exact h
  obtain ⟨k, hk⟩ : ∃ k : ι, η / 4 ≤ ‖x s i - x s k‖ := by
    by_cases hkp : η / 4 ≤ ‖x s i - x s p‖
    · exact ⟨p, hkp⟩
    · exact ⟨q, by linarith⟩
  have hlb := hemisphere_minimizer_inner_ge (hunit s) ha_min.le (ha_lo s i) hmin_i
    hr0_pos.le hr0_le k
  have hsq : (η / 4) ^ 2 ≤ ‖x s i - x s k‖ ^ 2 := by nlinarith
  exact (mul_le_mul_of_nonneg_left hsq (by positivity)).trans hlb

/-- **Pairwise diameter collapse:** for any spherical trajectory
`x_i'(t) = P_{x_i}(∑_j a_{ij}(t) x_j)` with uniformly positive bounded weights
`0 < a_min ≤ a t i j ≤ a_max` starting in an open hemisphere `{z | 0 < ⟪z, w⟫}`,
every pairwise distance `‖x t p - x t q‖` vanishes as `t → ∞`. -/
theorem weighted_sphere_pairwise_tendsto_zero
    {x : ℝ → ι → E} {a : ℝ → ι → ι → ℝ} {a_min a_max : ℝ}
    (ha_min : 0 < a_min) (ha_lo : ∀ t i j, a_min ≤ a t i j) (ha_hi : ∀ t i j, a t i j ≤ a_max)
    (hunit : ∀ t i, ‖x t i‖ = 1)
    (hx : ∀ t i, HasDerivAt (fun s => x s i)
      (sphereProj (x t i) (∑ j : ι, a t i j • x t j)) t)
    {w : E} (hpos0 : ∀ i, 0 < ⟪x 0 i, w⟫) (p q : ι) :
    Tendsto (fun t => ‖x t p - x t q‖) atTop (𝓝 0) := by
  have : Nonempty ι := ⟨p⟩
  obtain ⟨w, hw, hpos0⟩ := unit_witness_of_pos_inner hpos0
  have ha_nn (t : ℝ) (i j : ι) : 0 ≤ a t i j := ha_min.le.trans (ha_lo t i j)
  have ha_max_pos : 0 < a_max := ha_min.trans_le ((ha_lo 0 p p).trans (ha_hi 0 p p))
  let r : ℝ → ℝ := fun t => minCorr w (x t)
  have hr_mono : MonotoneOn r (Ici 0) := hemisphere_minCorr_monotoneOn hunit ha_nn hx hpos0
  have hr0 : 0 < r 0 := (lt_minCorr_iff w (x 0) 0).mpr hpos0
  have hr_bdd : BddAbove (r '' Ici 0) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨t, _, rfl⟩
    exact minCorr_le_one hw (hunit t)
  let rInf : ℝ := sSup (r '' Ici 0)
  let M : ℝ := (Fintype.card ι : ℝ) * a_max
  have hM : 0 < M := mul_pos (Nat.cast_pos.mpr Fintype.card_pos) ha_max_pos
  have hxlip := weighted_sphere_lip ha_nn ha_hi hunit hx
  rw [Metric.tendsto_atTop]
  intro η hη
  let h : ℝ := η / (4 * M)
  have hh : 0 < h := div_pos hη (by linarith)
  let δ : ℝ := a_min * (r 0 / 2) * (η / 4) ^ 2
  have hδ : 0 < δ := by positivity
  obtain ⟨_, ⟨T, hT, rfl⟩, hT_lt⟩ :=
    exists_lt_of_lt_csSup (s := r '' Ici 0) ⟨r 0, 0, mem_Ici.mpr le_rfl, rfl⟩
      (sub_lt_self rInf (mul_pos hδ hh))
  refine ⟨T, fun t₀ ht₀ => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
  by_contra hge
  push Not at hge
  have ht₀_nn : 0 ≤ t₀ := (mem_Ici.mp hT).trans ht₀
  have hMh : M * h = η / 4 := by
    dsimp only [h]
    field_simp [hM.ne']
  have hstep := fin_inf'_le_of_deriv_nonneg
    (f := fun i s => ⟪x s i, w⟫ - δ * s)
    (f' := fun i s => ⟪sphereProj (x s i) (∑ j : ι, a s i j • x s j), w⟫ - δ)
    (a := t₀) (b := t₀ + h) (by linarith)
    (fun i s _ => by
      have h1 : HasDerivAt (fun u => ⟪x u i, w⟫)
          ⟪sphereProj (x s i) (∑ j : ι, a s i j • x s j), w⟫ s := by
        simpa only [inner_zero_right, zero_add] using (hx s i).inner ℝ (hasDerivAt_const s w)
      exact h1.sub (((hasDerivAt_id' s).const_mul δ).congr_deriv (mul_one δ)))
    (fun s hs i hi => sub_nonneg.mpr <| weighted_sphere_barrier_deriv_nonneg ha_min ha_lo hunit
      hr0 ((hr_mono (mem_Ici.mpr le_rfl) (ht₀_nn.trans hs.1) (ht₀_nn.trans hs.1)).trans
        (minCorr_le w (x s) i))
      (fun j => by linarith [hi j]) hxlip hMh hM hη hs hge)
  have hinf_sub (u : ℝ) :
      Finset.univ.inf' Finset.univ_nonempty (fun i => ⟪x u i, w⟫ - δ * u) = r u - δ * u := by
    apply le_antisymm
    · obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun j => ⟪x u j, w⟫)
      calc Finset.univ.inf' Finset.univ_nonempty (fun j => ⟪x u j, w⟫ - δ * u)
          ≤ ⟪x u i, w⟫ - δ * u :=
            Finset.inf'_le (fun j => ⟪x u j, w⟫ - δ * u) (Finset.mem_univ i)
        _ = r u - δ * u := by
            dsimp only [r]
            rw [minCorr_def, hi]
    · refine (Finset.le_inf'_iff Finset.univ_nonempty _).mpr fun i _ => ?_
      linarith [minCorr_le w (x u) i]
  rw [hinf_sub t₀, hinf_sub (t₀ + h)] at hstep
  have h1 : r T ≤ r t₀ := hr_mono hT ht₀_nn ht₀
  have h2 : r (t₀ + h) ≤ rInf := le_csSup hr_bdd ⟨t₀ + h, mem_Ici.mpr (by linarith), rfl⟩
  linarith

/-- **Cone collapse, Step 1 (convergence to a common unit vector):** in a finite-dimensional real
inner product space `E`, for any spherical trajectory `x_i'(t) = P_{x_i}(∑_j a_{ij}(t) x_j)` with
uniformly positive bounded weights `0 < a_min ≤ a t i j ≤ a_max`, if `x 0` lies in an open
hemisphere `{z | 0 < ⟪z, w⟫}`, then all tokens converge to a single `xstar` with `‖xstar‖ = 1`. -/
theorem weighted_sphere_cone_collapse_tendsto [FiniteDimensional ℝ E] [Nonempty ι]
    {x : ℝ → ι → E} {a : ℝ → ι → ι → ℝ} {a_min a_max : ℝ}
    (ha_min : 0 < a_min) (ha_lo : ∀ t i j, a_min ≤ a t i j) (ha_hi : ∀ t i j, a t i j ≤ a_max)
    (hunit : ∀ t i, ‖x t i‖ = 1)
    (hx : ∀ t i, HasDerivAt (fun s => x s i)
      (sphereProj (x t i) (∑ j : ι, a t i j • x t j)) t)
    {w : E} (hpos0 : ∀ i, 0 < ⟪x 0 i, w⟫) :
    ∃ xstar : E, ‖xstar‖ = 1 ∧ ∀ i : ι, Tendsto (fun t => x t i) atTop (𝓝 xstar) := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have ha_nn (t : ℝ) (i j : ι) : 0 ≤ a t i j := ha_min.le.trans (ha_lo t i j)
  have hpair (p q : ι) :=
    weighted_sphere_pairwise_tendsto_zero ha_min ha_lo ha_hi hunit hx hpos0 p q
  obtain ⟨xstar, hxstar_mem, φ, hφ_mono, hφ_tend⟩ :=
    (isCompact_sphere (0 : E) 1).tendsto_subseq fun k : ℕ =>
      mem_sphere_zero_iff_norm.mpr (hunit (k : ℝ) i₀)
  have hxstar : ‖xstar‖ = 1 := mem_sphere_zero_iff_norm.mp hxstar_mem
  have hφ_top : Tendsto (fun k : ℕ => (φ k : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hφ_mono.tendsto_atTop
  have hsub_all (i : ι) : Tendsto (fun k : ℕ => x (φ k : ℝ) i) atTop (𝓝 xstar) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have h0 := (hpair i i₀).comp hφ_top
    have h1 := tendsto_iff_norm_sub_tendsto_zero.mp hφ_tend
    refine squeeze_zero (fun _ => norm_nonneg _) (fun k => ?_)
      (by simpa only [add_zero] using h0.add h1)
    calc ‖x (φ k : ℝ) i - xstar‖
        = ‖(x (φ k : ℝ) i - x (φ k : ℝ) i₀) + (x (φ k : ℝ) i₀ - xstar)‖ := by
          congr 1
          abel
      _ ≤ ‖x (φ k : ℝ) i - x (φ k : ℝ) i₀‖ + ‖x (φ k : ℝ) i₀ - xstar‖ := norm_add_le _ _
  refine ⟨xstar, hxstar, fun i => ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  let c : ℝ := max (1 / 2) (1 - ε ^ 2 / 4)
  have hc_pos : 0 < c := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hc_lt : c < 1 := max_lt (by norm_num) (by nlinarith)
  have hev : ∀ᶠ k : ℕ in atTop, ∀ j : ι, c < ⟪x (φ k : ℝ) j, xstar⟫ := by
    rw [eventually_all]
    intro j
    have ht : Tendsto (fun k : ℕ => ⟪x (φ k : ℝ) j, xstar⟫) atTop (𝓝 1) := by
      have h := (hsub_all j).inner (𝕜 := ℝ) (tendsto_const_nhds (x := xstar))
      rwa [real_inner_self_eq_norm_sq, hxstar, one_pow] at h
    exact ht.eventually (lt_mem_nhds hc_lt)
  obtain ⟨k, hk⟩ := hev.exists
  let t₀ : ℝ := (φ k : ℝ)
  have hmono_star := shifted_minCorr_monotoneOn hunit ha_nn hx
    (t₀ := t₀) (u := xstar) (fun j => hc_pos.trans (hk j))
  refine ⟨t₀, fun t ht => ?_⟩
  rw [dist_eq_norm]
  have hmc : c < ⟪x t i, xstar⟫ := by
    have h0 : c < minCorr xstar (x (t₀ + 0)) := by
      rw [add_zero]
      exact (lt_minCorr_iff xstar (x t₀) c).mpr hk
    have h1 := hmono_star (mem_Ici.mpr le_rfl) (mem_Ici.mpr (sub_nonneg.mpr ht))
      (sub_nonneg.mpr ht)
    dsimp only at h1
    rw [add_sub_cancel] at h1
    exact h0.trans_le (h1.trans (minCorr_le xstar (x t) i))
  have hsq : ‖x t i - xstar‖ ^ 2 < ε ^ 2 := by
    rw [norm_sub_sq_of_unit (hunit t i) hxstar]
    have : 1 - ε ^ 2 / 4 ≤ c := le_max_right _ _
    nlinarith
  nlinarith [norm_nonneg (x t i - xstar)]

private theorem isClosed_positiveCone_of_openHemisphere [Nonempty ι]
    {v : ι → E} {w : E} (hw : ‖w‖ = 1) (hpos : ∀ i, 0 < ⟪v i, w⟫) :
    IsClosed {z : E | ∃ θ : ι → ℝ, (∀ k, 0 ≤ θ k) ∧ z = ∑ k : ι, θ k • v k} := by
  have hc_pos : 0 < minCorr w v := (lt_minCorr_iff w v 0).mpr hpos
  set c := minCorr w v
  refine IsSeqClosed.isClosed fun z zInf hz hz_tend => ?_
  choose θ hθ_nn hθ_eq using hz
  obtain ⟨B, hB⟩ := (isBounded_range_of_tendsto z hz_tend).subset_closedBall 0
  let R : ℝ := max B 0 / c
  have hθ_box (m : ℕ) : θ m ∈ Set.univ.pi (fun _ : ι => Icc (0 : ℝ) R) := by
    intro k _
    refine ⟨hθ_nn m k, ?_⟩
    have hzm : ‖z m‖ ≤ max B 0 :=
      (mem_closedBall_zero_iff.mp (hB ⟨m, rfl⟩)).trans (le_max_left _ _)
    have hsum_le : c * ∑ j : ι, θ m j ≤ max B 0 := by
      calc c * ∑ j : ι, θ m j
          = ∑ j : ι, θ m j * c := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun j _ => mul_comm _ _
        _ ≤ ∑ j : ι, θ m j * ⟪v j, w⟫ :=
            Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (minCorr_le w v j) (hθ_nn m j)
        _ = ⟪z m, w⟫ := by
            rw [hθ_eq m, sum_inner]
            exact Finset.sum_congr rfl fun j _ => (real_inner_smul_left _ _ _).symm
        _ ≤ ‖z m‖ * ‖w‖ := real_inner_le_norm _ _
        _ ≤ max B 0 := by
            rw [hw, mul_one]
            exact hzm
    exact (le_div_iff₀ hc_pos).mpr (by
      nlinarith [Finset.single_le_sum (fun j _ => hθ_nn m j) (Finset.mem_univ k)])
  obtain ⟨θInf, hθInf_mem, ψ, hψ_mono, hψ_tend⟩ :=
    (isCompact_univ_pi fun _ : ι => isCompact_Icc).tendsto_subseq hθ_box
  have hcont : Continuous (fun η : ι → ℝ => ∑ k : ι, η k • v k) :=
    continuous_finsetSum _ fun k _ => (continuous_apply k).smul continuous_const
  have ht1 : Tendsto (fun m => z (ψ m)) atTop (𝓝 (∑ k : ι, θInf k • v k)) := by
    simpa only [Function.comp_def, ← hθ_eq] using (hcont.tendsto θInf).comp hψ_tend
  exact ⟨θInf, fun k => (hθInf_mem k (mem_univ k)).1,
    tendsto_nhds_unique (hz_tend.comp hψ_mono.tendsto_atTop) ht1⟩

private theorem exists_separating_dual_of_notMem_cone [CompleteSpace E] [Nonempty ι]
    {v : ι → E} {xstar w : E} (hxstar : ‖xstar‖ = 1) (hw : ‖w‖ = 1)
    (hpos : ∀ i, 0 < ⟪v i, w⟫)
    (hnot : xstar ∉ {z : E | ∃ θ : ι → ℝ, (∀ k, 0 ≤ θ k) ∧ z = ∑ k : ι, θ k • v k}) :
    ∃ v' : E, (∀ k : ι, 0 < ⟪v k, v'⟫) ∧ ⟪xstar, v'⟫ < 0 := by
  let K : Set E := {z | ∃ θ : ι → ℝ, (∀ k, 0 ≤ θ k) ∧ z = ∑ k : ι, θ k • v k}
  have hK_zero : (0 : E) ∈ K := ⟨fun _ => 0, fun _ => le_rfl, by simp⟩
  have hK_conv : Convex ℝ K := by
    rintro _ ⟨θ₁, hθ₁, rfl⟩ _ ⟨θ₂, hθ₂, rfl⟩ p q hp hq _
    refine ⟨fun k => p * θ₁ k + q * θ₂ k, fun k => by nlinarith [hθ₁ k, hθ₂ k], ?_⟩
    simp only [Finset.smul_sum, ← Finset.sum_add_distrib, add_smul, mul_smul]
  have hK_closed : IsClosed K := isClosed_positiveCone_of_openHemisphere hw hpos
  obtain ⟨f, u, hfu, hfK⟩ := geometric_hahn_banach_point_closed hK_conv hK_closed hnot
  have hu_neg : u < 0 := by simpa only [map_zero] using hfK 0 hK_zero
  have hfk_nn (k : ι) : 0 ≤ f (v k) := by
    classical
    by_contra hlt
    push Not at hlt
    let R : ℝ := (u - 1) / f (v k)
    have hR_pos : 0 < R := div_pos_of_neg_of_neg (by linarith) hlt
    have hRk : R • v k ∈ K := by
      refine ⟨fun j => if j = k then R else 0, fun j => ?_, by simp⟩
      dsimp only
      split_ifs
      · exact hR_pos.le
      · exact le_rfl
    have hgt := hfK (R • v k) hRk
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ (u - 1) hlt.ne] at hgt
    linarith
  let dvec : E := (InnerProductSpace.toDual ℝ E).symm f
  have hd_eq (z : E) : ⟪z, dvec⟫ = f z := by
    rw [real_inner_comm]
    change (InnerProductSpace.toDual ℝ E dvec) z = f z
    simp only [dvec, LinearIsometryEquiv.apply_symm_apply]
  refine ⟨dvec + ((-f xstar) / 2) • w, fun k => ?_, ?_⟩
  · rw [inner_add_right, real_inner_smul_right, hd_eq]
    nlinarith [hfk_nn k, hpos k, hfu.trans hu_neg]
  · rw [inner_add_right, real_inner_smul_right, hd_eq]
    nlinarith [(real_inner_mem_Icc_of_norm_eq_one hxstar hw).2, hfu.trans hu_neg]

/-- **Cone membership of the consensus limit:** in any complete real inner product space `E`, for
any nonnegative-weight spherical flow converging to `xstar`, if `x t₀` lies in an open hemisphere
`{z | 0 < ⟪z, w⟫}`, then `xstar` lies in the convex cone generated by `{x t₀ k}` with coefficients
summing to at least `1`. -/
theorem weighted_sphere_limit_mem_cone [CompleteSpace E] [Nonempty ι]
    {x : ℝ → ι → E} {a : ℝ → ι → ι → ℝ}
    (hunit : ∀ t i, ‖x t i‖ = 1) (ha : ∀ t i j, 0 ≤ a t i j)
    (hx : ∀ t i, HasDerivAt (fun s => x s i)
      (sphereProj (x t i) (∑ j : ι, a t i j • x t j)) t)
    {xstar w : E}
    (htend : ∀ i : ι, Tendsto (fun t => x t i) atTop (𝓝 xstar))
    {t₀ : ℝ} (hpos : ∀ i, 0 < ⟪x t₀ i, w⟫) :
    ∃ θ : ι → ℝ, (∀ k, 0 ≤ θ k) ∧ 1 ≤ (∑ k : ι, θ k) ∧
      xstar = ∑ k : ι, θ k • x t₀ k := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hxstar : ‖xstar‖ = 1 := norm_eq_one_of_tendsto_unit hunit htend
  obtain ⟨w, hw, hpos⟩ := unit_witness_of_pos_inner hpos
  have hmem : xstar ∈ {z : E | ∃ θ : ι → ℝ, (∀ k, 0 ≤ θ k) ∧ z = ∑ k : ι, θ k • x t₀ k} := by
    by_contra hnot
    obtain ⟨v', hv'_pos, hv'_star⟩ :=
      exists_separating_dual_of_notMem_cone hxstar hw hpos hnot
    have hmono := shifted_minCorr_monotoneOn hunit ha hx (t₀ := t₀) (u := v') hv'_pos
    have h0_pos : 0 < minCorr v' (x t₀) := (lt_minCorr_iff v' (x t₀) 0).mpr hv'_pos
    have hge_all (s : ℝ) (hs : 0 ≤ s) : 0 ≤ ⟪x (t₀ + s) i₀, v'⟫ := by
      have h1 := hmono (mem_Ici.mpr le_rfl) hs hs
      dsimp only at h1
      rw [add_zero] at h1
      exact h0_pos.le.trans (h1.trans (minCorr_le v' (x (t₀ + s)) i₀))
    have ht_in : Tendsto (fun s : ℝ => ⟪x (t₀ + s) i₀, v'⟫) atTop (𝓝 ⟪xstar, v'⟫) :=
      ((htend i₀).comp (tendsto_atTop_add_const_left atTop t₀ tendsto_id)).inner (𝕜 := ℝ)
        tendsto_const_nhds
    linarith [ge_of_tendsto ht_in (eventually_atTop.mpr ⟨0, hge_all⟩)]
  obtain ⟨θ, hθ_nn, hθ_eq⟩ := hmem
  refine ⟨θ, hθ_nn, ?_, hθ_eq⟩
  calc (1 : ℝ) = ‖xstar‖ := hxstar.symm
    _ = ‖∑ k : ι, θ k • x t₀ k‖ := by rw [hθ_eq]
    _ ≤ ∑ k : ι, ‖θ k • x t₀ k‖ := norm_sum_le _ _
    _ = ∑ k : ι, θ k := Finset.sum_congr rfl fun k _ => by
        rw [norm_smul, Real.norm_of_nonneg (hθ_nn k), hunit t₀ k, mul_one]

private theorem weighted_sphere_exp_rate_deriv_nonneg [CompleteSpace E] [Nonempty ι]
    {x : ℝ → ι → E} {a : ℝ → ι → ι → ℝ} {a_min t₀ s : ℝ} {xstar : E} {i : ι}
    (ha_min : 0 ≤ a_min) (ha_lo : ∀ t i j, a_min ≤ a t i j) (hunit : ∀ t i, ‖x t i‖ = 1)
    (hx : ∀ t i, HasDerivAt (fun u => x u i)
      (sphereProj (x t i) (∑ j : ι, a t i j • x t j)) t)
    (htend : ∀ j : ι, Tendsto (fun t => x t j) atTop (𝓝 xstar))
    (hα₀ : 0 < minCorr xstar (x t₀)) (hα_ge : minCorr xstar (x t₀) ≤ minCorr xstar (x s))
    (hmin_i : ∀ j, ⟪x s i, xstar⟫ ≤ ⟪x s j, xstar⟫) :
    (a_min * minCorr xstar (x t₀)) * (1 - ⟪x s i, xstar⟫) ≤
      ⟪sphereProj (x s i) (∑ j : ι, a s i j • x s j), xstar⟫ := by
  have ha_nn (u : ℝ) (p q : ι) : 0 ≤ a u p q := ha_min.trans (ha_lo u p q)
  set α₀ := minCorr xstar (x t₀)
  set αs := ⟪x s i, xstar⟫
  have hαs_ge : α₀ ≤ αs := hα_ge.trans (minCorr_le xstar (x s) i)
  have hαs_pos : 0 < αs := hα₀.trans_le hαs_ge
  have hpos_s (j : ι) : 0 < ⟪x s j, xstar⟫ := hαs_pos.trans_le (hmin_i j)
  obtain ⟨θ, hθ_nn, hθ_sum, hθ_eq⟩ :=
    weighted_sphere_limit_mem_cone hunit ha_nn hx htend hpos_s
  obtain ⟨j₀, _, hj₀⟩ :=
    Finset.exists_min_image Finset.univ (fun j => ⟪x s i, x s j⟫) Finset.univ_nonempty
  have hm_le : ⟪x s i, x s j₀⟫ ≤ αs := by
    rcases le_or_gt ⟪x s i, x s j₀⟫ 0 with hm0 | hm0
    · exact hm0.trans hαs_pos.le
    · calc ⟪x s i, x s j₀⟫
          ≤ (∑ k : ι, θ k) * ⟪x s i, x s j₀⟫ := by nlinarith
        _ = ∑ k : ι, θ k * ⟪x s i, x s j₀⟫ := Finset.sum_mul _ _ _
        _ ≤ ∑ k : ι, θ k * ⟪x s i, x s k⟫ :=
            Finset.sum_le_sum fun k _ =>
              mul_le_mul_of_nonneg_left (hj₀ k (Finset.mem_univ k)) (hθ_nn k)
        _ = αs := by
            dsimp only [αs]
            rw [hθ_eq, inner_sum]
            exact Finset.sum_congr rfl fun k _ => (real_inner_smul_right _ _ _).symm
  have hlb := hemisphere_minimizer_inner_ge (hunit s) ha_min (ha_lo s i)
    hmin_i hα₀.le hαs_ge j₀
  rw [norm_sub_sq_of_unit (hunit s i) (hunit s j₀)] at hlb
  have hκ_nn : 0 ≤ a_min * α₀ := mul_nonneg ha_min hα₀.le
  have heq : a_min * (α₀ / 2) * (2 * (1 - ⟪x s i, x s j₀⟫)) =
      (a_min * α₀) * (1 - ⟪x s i, x s j₀⟫) := by ring
  nlinarith

private theorem inf'_neg_mul_one_sub [Nonempty ι] {c : ℝ} (hc : 0 < c) (u : E) (x : ι → E) :
    Finset.univ.inf' Finset.univ_nonempty (fun i => -c * (1 - ⟪x i, u⟫)) =
      -c * (1 - minCorr u x) := by
  apply le_antisymm
  · obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun j => ⟪x j, u⟫)
    calc Finset.univ.inf' Finset.univ_nonempty (fun j => -c * (1 - ⟪x j, u⟫))
        ≤ -c * (1 - ⟪x i, u⟫) :=
          Finset.inf'_le (fun j => -c * (1 - ⟪x j, u⟫)) (Finset.mem_univ i)
      _ = -c * (1 - minCorr u x) := by rw [minCorr_def, hi]
  · refine (Finset.le_inf'_iff Finset.univ_nonempty _).mpr fun i _ => ?_
    have := minCorr_le u x i
    nlinarith

/-- **Cone collapse, quantitative Step 2:** in any complete real inner product space `E`, for a
spherical trajectory `x_i'(t) = P_{x_i}(∑_j a_{ij}(t) x_j)` with `0 ≤ a_min ≤ a t i j` converging
to `xstar`, if `α₀ := minCorr xstar (x t₀) > 0`, then for all `t ≥ t₀`,
`1 - minCorr xstar (x t) ≤ (1 - α₀) * exp (-(a_min * α₀) * (t - t₀))`. -/
theorem weighted_sphere_exp_rate_of_pos_minCorr [CompleteSpace E] [Nonempty ι]
    {x : ℝ → ι → E} {a : ℝ → ι → ι → ℝ} {a_min : ℝ}
    (ha_min : 0 ≤ a_min) (ha_lo : ∀ t i j, a_min ≤ a t i j) (hunit : ∀ t i, ‖x t i‖ = 1)
    (hx : ∀ t i, HasDerivAt (fun s => x s i)
      (sphereProj (x t i) (∑ j : ι, a t i j • x t j)) t)
    {xstar : E}
    (htend : ∀ i : ι, Tendsto (fun t => x t i) atTop (𝓝 xstar))
    {t₀ : ℝ} (hα₀ : 0 < minCorr xstar (x t₀)) {t : ℝ} (ht : t₀ ≤ t) :
    1 - minCorr xstar (x t) ≤
      (1 - minCorr xstar (x t₀)) *
        Real.exp (-(a_min * minCorr xstar (x t₀)) * (t - t₀)) := by
  have ha_nn (s : ℝ) (i j : ι) : 0 ≤ a s i j := ha_min.trans (ha_lo s i j)
  set α₀ := minCorr xstar (x t₀)
  let κ : ℝ := a_min * α₀
  have hpos0 (i : ι) : 0 < ⟪x t₀ i, xstar⟫ := (lt_minCorr_iff xstar (x t₀) 0).mp hα₀ i
  have hmono := shifted_minCorr_monotoneOn hunit ha_nn hx (t₀ := t₀) (u := xstar) hpos0
  have hstep := fin_inf'_le_of_deriv_nonneg
    (f := fun i s => -Real.exp (κ * (s - t₀)) * (1 - ⟪x s i, xstar⟫))
    (f' := fun i s => Real.exp (κ * (s - t₀)) *
      (⟪sphereProj (x s i) (∑ j : ι, a s i j • x s j), xstar⟫ - κ * (1 - ⟪x s i, xstar⟫)))
    (a := t₀) (b := t) ht
    (fun i s _ => by
      have he : HasDerivAt (fun u => -Real.exp (κ * (u - t₀)))
          (-(Real.exp (κ * (s - t₀)) * κ)) s :=
        ((((hasDerivAt_id' s).sub_const t₀).const_mul κ).congr_deriv (mul_one κ)).exp.neg
      have hi : HasDerivAt (fun u => 1 - ⟪x u i, xstar⟫)
          (-⟪sphereProj (x s i) (∑ j : ι, a s i j • x s j), xstar⟫) s := by
        have h1 : HasDerivAt (fun u => ⟪x u i, xstar⟫)
            ⟪sphereProj (x s i) (∑ j : ι, a s i j • x s j), xstar⟫ s := by
          simpa only [inner_zero_right, zero_add] using (hx s i).inner ℝ (hasDerivAt_const s xstar)
        exact h1.const_sub 1
      refine (he.mul hi).congr_deriv ?_
      ring)
    (fun s hs i hi => by
      have hexp : 0 < Real.exp (κ * (s - t₀)) := Real.exp_pos _
      have hmin_i (j : ι) : ⟪x s i, xstar⟫ ≤ ⟪x s j, xstar⟫ := by
        have := hi j
        nlinarith
      have hα_ge : α₀ ≤ minCorr xstar (x s) := by
        have h1 := hmono (mem_Ici.mpr le_rfl) (mem_Ici.mpr (sub_nonneg.mpr hs.1))
          (sub_nonneg.mpr hs.1)
        dsimp only at h1
        rwa [add_zero, add_sub_cancel] at h1
      exact mul_nonneg hexp.le (sub_nonneg.mpr <|
        weighted_sphere_exp_rate_deriv_nonneg ha_min ha_lo hunit hx htend hα₀ hα_ge hmin_i))
  rw [inf'_neg_mul_one_sub (Real.exp_pos _) xstar (x t₀),
    inf'_neg_mul_one_sub (Real.exp_pos _) xstar (x t), sub_self, mul_zero, Real.exp_zero] at hstep
  have hmul : Real.exp (κ * (t - t₀)) * (1 - minCorr xstar (x t)) ≤ 1 - α₀ := by linarith
  have hinv : Real.exp (-κ * (t - t₀)) * Real.exp (κ * (t - t₀)) = 1 := by
    rw [← Real.exp_add]
    ring_nf
    exact Real.exp_zero
  calc 1 - minCorr xstar (x t)
      = Real.exp (-κ * (t - t₀)) * (Real.exp (κ * (t - t₀)) * (1 - minCorr xstar (x t))) := by
        rw [← mul_assoc, hinv, one_mul]
    _ ≤ Real.exp (-κ * (t - t₀)) * (1 - α₀) :=
        mul_le_mul_of_nonneg_left hmul (Real.exp_pos _).le
    _ = (1 - α₀) * Real.exp (-κ * (t - t₀)) := mul_comm _ _

/-- **Unified cone collapse with exponential rate** (following [Geshkovski2025]): under the
hypotheses of `weighted_sphere_cone_collapse_tendsto`, there exist `xstar` with `‖xstar‖ = 1`,
`C > 0`, and `lam > 0` such that `‖x t i - xstar‖ ≤ C * exp (-lam * t)` for all `t ≥ 0` and
`i : ι`. -/
theorem weighted_sphere_cone_collapse [FiniteDimensional ℝ E] [Nonempty ι]
    {x : ℝ → ι → E} {a : ℝ → ι → ι → ℝ} {a_min a_max : ℝ}
    (ha_min : 0 < a_min) (ha_lo : ∀ t i j, a_min ≤ a t i j) (ha_hi : ∀ t i j, a t i j ≤ a_max)
    (hunit : ∀ t i, ‖x t i‖ = 1)
    (hx : ∀ t i, HasDerivAt (fun s => x s i)
      (sphereProj (x t i) (∑ j : ι, a t i j • x t j)) t)
    {w : E} (hpos0 : ∀ i, 0 < ⟪x 0 i, w⟫) :
    ∃ xstar : E, ‖xstar‖ = 1 ∧ ∃ C > 0, ∃ lam > 0, ∀ t ≥ 0, ∀ i : ι,
      ‖x t i - xstar‖ ≤ C * Real.exp (-lam * t) := by
  obtain ⟨xstar, hxstar, htend⟩ :=
    weighted_sphere_cone_collapse_tendsto ha_min ha_lo ha_hi hunit hx hpos0
  have hev : ∀ᶠ t : ℝ in atTop, ∀ i : ι, (1 / 2 : ℝ) < ⟪x t i, xstar⟫ := by
    rw [eventually_all]
    intro i
    have h1 : Tendsto (fun t => ⟪x t i, xstar⟫) atTop (𝓝 1) := by
      have h := (htend i).inner (𝕜 := ℝ) (tendsto_const_nhds (x := xstar))
      rwa [real_inner_self_eq_norm_sq, hxstar, one_pow] at h
    exact h1.eventually (lt_mem_nhds (by norm_num))
  obtain ⟨T, hT⟩ := eventually_atTop.mp hev
  let t₀ : ℝ := max T 0
  have hhalf : (1 / 2 : ℝ) < minCorr xstar (x t₀) :=
    (lt_minCorr_iff xstar (x t₀) (1 / 2)).mpr (hT t₀ (le_max_left _ _))
  have hα₀_pos : 0 < minCorr xstar (x t₀) := lt_trans (by norm_num) hhalf
  let lam : ℝ := a_min / 4
  have hlam : 0 < lam := by positivity
  let C : ℝ := 2 * Real.exp (lam * t₀)
  refine ⟨xstar, hxstar, C, by positivity, lam, hlam, fun t ht i => ?_⟩
  rcases le_total t t₀ with hle | hge
  · have hnorm : ‖x t i - xstar‖ ≤ 2 := by
      refine (norm_sub_le _ _).trans ?_
      rw [hunit t i, hxstar]
      norm_num
    have hexp : 1 ≤ Real.exp (lam * t₀) * Real.exp (-lam * t) := by
      rw [← Real.exp_add]
      exact Real.one_le_exp (by nlinarith)
    dsimp only [C]
    nlinarith
  · have hrate := weighted_sphere_exp_rate_of_pos_minCorr ha_min.le ha_lo hunit hx
      htend hα₀_pos hge
    have h1 : 1 - ⟪x t i, xstar⟫ ≤ 1 - minCorr xstar (x t) := by
      linarith [minCorr_le xstar (x t) i]
    have h3 : Real.exp (-(a_min * minCorr xstar (x t₀)) * (t - t₀)) ≤
        Real.exp (-(2 * lam) * (t - t₀)) := by
      refine Real.exp_le_exp.mpr ?_
      have h2l : 2 * lam ≤ a_min * minCorr xstar (x t₀) := by
        dsimp only [lam]
        nlinarith
      nlinarith
    have hsq : ‖x t i - xstar‖ ^ 2 ≤ (Real.exp (-lam * (t - t₀))) ^ 2 := by
      rw [norm_sub_sq_of_unit (hunit t i) hxstar, ← Real.exp_natCast_mul]
      have hpos_e := (Real.exp_pos (-(a_min * minCorr xstar (x t₀)) * (t - t₀))).le
      have hle2 : 2 * (1 - ⟪x t i, xstar⟫) ≤ Real.exp (-(2 * lam) * (t - t₀)) := by
        calc 2 * (1 - ⟪x t i, xstar⟫)
            ≤ 2 * (1 - minCorr xstar (x t₀)) *
                Real.exp (-(a_min * minCorr xstar (x t₀)) * (t - t₀)) := by linarith
          _ ≤ 1 * Real.exp (-(a_min * minCorr xstar (x t₀)) * (t - t₀)) :=
              mul_le_mul_of_nonneg_right (by linarith) hpos_e
          _ ≤ Real.exp (-(2 * lam) * (t - t₀)) := by
              rw [one_mul]
              exact h3
      refine hle2.trans_eq ?_
      congr 1
      push_cast
      ring
    have hle_e : ‖x t i - xstar‖ ≤ Real.exp (-lam * (t - t₀)) := by
      nlinarith [Real.exp_pos (-lam * (t - t₀)), norm_nonneg (x t i - xstar)]
    calc ‖x t i - xstar‖
        ≤ Real.exp (-lam * (t - t₀)) := hle_e
      _ = Real.exp (lam * t₀) * Real.exp (-lam * t) := by
          rw [← Real.exp_add]
          congr 1
          ring
      _ ≤ C * Real.exp (-lam * t) := by
          dsimp only [C]
          nlinarith [Real.exp_pos (lam * t₀), Real.exp_pos (-lam * t)]

/-! ### SA and USA specializations -/

private theorem abs_beta_inner_le (β : ℝ) {u v : E} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    |β * ⟪u, v⟫| ≤ |β| := by
  have hin : |⟪u, v⟫| ≤ 1 := abs_le.mpr (real_inner_mem_Icc_of_norm_eq_one hu hv)
  rw [abs_mul]
  nlinarith [abs_nonneg β]

/-- Exponential cone collapse for a supplied all-real-time trajectory of identity-matrix
(`Q = K = V = I`) normalized softmax self-attention (SA) (motivated by [Geshkovski2025]; does not
construct the forward Cauchy solution or cover general `Q, K` matrices): in any finite-dimensional
real inner product space `E`, if `x` starts in an open hemisphere `{z | 0 < ⟪z, w⟫}`, then all
tokens converge exponentially to a common unit vector `xstar`. -/
theorem sa_cone_collapse [FiniteDimensional ℝ E] [Nonempty ι] (β : ℝ)
    {x : ℝ → ι → E} (h0 : ∀ i, ‖x 0 i‖ = 1)
    (hx : ∀ t i, HasDerivAt (fun s => x s i) (saVel β (x t) i) t)
    {w : E} (hpos0 : ∀ i, 0 < ⟪x 0 i, w⟫) :
    ∃ xstar : E, ‖xstar‖ = 1 ∧ ∃ C > 0, ∃ lam > 0, ∀ t ≥ 0, ∀ i : ι,
      ‖x t i - xstar‖ ≤ C * Real.exp (-lam * t) := by
  have hunit : ∀ t i, ‖x t i‖ = 1 := sa_sphere_invariant β hx h0
  have hNpos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  let a : ℝ → ι → ι → ℝ := fun t i j =>
    (saPartition β (x t) i)⁻¹ * Real.exp (β * ⟪x t i, x t j⟫)
  refine weighted_sphere_cone_collapse (a := a)
    (a_min := (Fintype.card ι : ℝ)⁻¹ * Real.exp (-(2 * |β|))) (a_max := 1)
    (by positivity)
    (fun t i j => by
      dsimp only [a]
      have hnum : Real.exp (-|β|) ≤ Real.exp (β * ⟪x t i, x t j⟫) :=
        Real.exp_le_exp.mpr (abs_le.mp (abs_beta_inner_le β (hunit t i) (hunit t j))).1
      have hden := saPartition_le β (hunit t) i
      have hZ_pos := saPartition_pos β (x t) i
      calc (Fintype.card ι : ℝ)⁻¹ * Real.exp (-(2 * |β|))
          = Real.exp (-|β|) / ((Fintype.card ι : ℝ) * Real.exp |β|) := by
            rw [div_eq_mul_inv, mul_inv, ← Real.exp_neg, mul_left_comm (Real.exp _),
              ← Real.exp_add]
            congr 2
            ring
        _ ≤ Real.exp (β * ⟪x t i, x t j⟫) / saPartition β (x t) i :=
            div_le_div₀ (Real.exp_pos _).le hnum hZ_pos hden
        _ = (saPartition β (x t) i)⁻¹ * Real.exp (β * ⟪x t i, x t j⟫) := by
            rw [div_eq_inv_mul])
    (fun t i j => by
      dsimp only [a]
      have hZ_pos := saPartition_pos β (x t) i
      rw [inv_mul_le_iff₀ hZ_pos, mul_one, saPartition_def]
      exact Finset.single_le_sum (f := fun k => Real.exp (β * ⟪x t i, x t k⟫))
        (fun _ _ => (Real.exp_pos _).le) (Finset.mem_univ j))
    hunit
    (fun t i => by
      have hrew : saVel β (x t) i = sphereProj (x t i) (∑ j : ι, a t i j • x t j) := by
        simp only [saVel_def, a, ← sphereProj_smul, Finset.smul_sum, mul_smul]
      rw [← hrew]
      exact hx t i)
    hpos0

/-- Exponential cone collapse for a supplied all-real-time trajectory of identity-matrix
(`Q = K = V = I`) unnormalized exponential self-attention (USA) (motivated by [Geshkovski2025];
does not construct the forward Cauchy solution or cover general `Q, K` matrices): in any
finite-dimensional real inner product space `E`, if `x` starts in an open hemisphere
`{z | 0 < ⟪z, w⟫}`, then all tokens converge exponentially to a common unit vector `xstar`. -/
theorem usa_cone_collapse [FiniteDimensional ℝ E] [Nonempty ι] (β : ℝ)
    {x : ℝ → ι → E} (h0 : ∀ i, ‖x 0 i‖ = 1)
    (hx : ∀ t i, HasDerivAt (fun s => x s i)
      (usaVel (fun s => Real.exp (β * s)) (x t) i) t)
    {w : E} (hpos0 : ∀ i, 0 < ⟪x 0 i, w⟫) :
    ∃ xstar : E, ‖xstar‖ = 1 ∧ ∃ C > 0, ∃ lam > 0, ∀ t ≥ 0, ∀ i : ι,
      ‖x t i - xstar‖ ≤ C * Real.exp (-lam * t) := by
  have hg'_cont : Continuous (fun s : ℝ => Real.exp (β * s)) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_id)
  have hunit : ∀ t i, ‖x t i‖ = 1 := usa_sphere_invariant hg'_cont hx h0
  have hNpos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  let a : ℝ → ι → ι → ℝ := fun t i j =>
    (Fintype.card ι : ℝ)⁻¹ * Real.exp (β * ⟪x t i, x t j⟫)
  refine weighted_sphere_cone_collapse (a := a)
    (a_min := (Fintype.card ι : ℝ)⁻¹ * Real.exp (-|β|))
    (a_max := (Fintype.card ι : ℝ)⁻¹ * Real.exp |β|)
    (by positivity)
    (fun t i j => mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (abs_le.mp (abs_beta_inner_le β (hunit t i) (hunit t j))).1)
      (inv_nonneg.mpr hNpos.le))
    (fun t i j => mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (abs_le.mp (abs_beta_inner_le β (hunit t i) (hunit t j))).2)
      (inv_nonneg.mpr hNpos.le))
    hunit
    (fun t i => by
      have hrew : usaVel (fun s => Real.exp (β * s)) (x t) i =
          sphereProj (x t i) (∑ j : ι, a t i j • x t j) := by
        simp only [usaVel_def, a, Finset.smul_sum, mul_smul]
      rw [← hrew]
      exact hx t i)
    hpos0

/-! ### High-dimensional a.s. clustering and Wendel lower bound -/

/-- Set of initial configurations `x₀ ∈ (ℝ^d)^n` for which the trajectory `x x₀` converges
exponentially to a common unit vector `xstar ∈ S^{d - 1}`. -/
def expClusteringSet {d n : ℕ}
    (x : (Fin n → EuclideanSpace ℝ (Fin d)) → ℝ → Fin n → EuclideanSpace ℝ (Fin d)) :
    Set (Fin n → EuclideanSpace ℝ (Fin d)) :=
  {x₀ | ∃ xstar : EuclideanSpace ℝ (Fin d), ‖xstar‖ = 1 ∧ ∃ C > 0, ∃ lam > 0,
    ∀ t ≥ 0, ∀ i : Fin n, ‖x x₀ t i - xstar‖ ≤ C * Real.exp (-lam * t)}

/-- Defining formula for `expClusteringSet`. -/
theorem expClusteringSet_def {d n : ℕ}
    (x : (Fin n → EuclideanSpace ℝ (Fin d)) → ℝ → Fin n → EuclideanSpace ℝ (Fin d)) :
    expClusteringSet x =
      {x₀ | ∃ xstar : EuclideanSpace ℝ (Fin d), ‖xstar‖ = 1 ∧ ∃ C > 0, ∃ lam > 0,
        ∀ t ≥ 0, ∀ i : Fin n, ‖x x₀ t i - xstar‖ ≤ C * Real.exp (-lam * t)} := by
  rw [expClusteringSet]

private theorem sphereMeasure_pi_ae_norm_eq_one {d : ℕ} (hd : 1 ≤ d) (n : ℕ) :
    ∀ᵐ x ∂(Measure.pi fun _ : Fin n => sphereMeasure d), ∀ i : Fin n, ‖x i‖ = 1 := by
  rw [ae_all_iff]
  intro i
  exact (MeasureTheory.measurePreserving_eval
    (fun _ : Fin n => sphereMeasure d) i).quasiMeasurePreserving.ae
    (ae_norm_eq_one_sphereMeasure hd)

private theorem ae_expClustering_of_hemisphere {d n : ℕ} (hn : 1 ≤ n) (hnd : n ≤ d)
    {x : (Fin n → EuclideanSpace ℝ (Fin d)) → ℝ → Fin n → EuclideanSpace ℝ (Fin d)}
    (hcone : ∀ x₀, (∀ i, ‖x₀ i‖ = 1) → x₀ ∈ openHemisphereSet d n → x₀ ∈ expClusteringSet x) :
    ∀ᵐ x₀ ∂(Measure.pi fun _ : Fin n => sphereMeasure d), x₀ ∈ expClusteringSet x := by
  filter_upwards [sphereMeasure_pi_ae_norm_eq_one (hn.trans hnd) n,
    sphereMeasure_pi_ae_openHemisphere hn hnd] with x₀ hx₀ hhemi
  exact hcone x₀ hx₀ hhemi

private theorem wendelProb_le_expClustering_of_hemisphere {d n : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n)
    {x : (Fin n → EuclideanSpace ℝ (Fin d)) → ℝ → Fin n → EuclideanSpace ℝ (Fin d)}
    (hcone : ∀ x₀, (∀ i, ‖x₀ i‖ = 1) → x₀ ∈ openHemisphereSet d n → x₀ ∈ expClusteringSet x) :
    wendelProb n d ≤
      ((Measure.pi fun _ : Fin n => sphereMeasure d) (expClusteringSet x)).toReal := by
  let μ := Measure.pi fun _ : Fin n => sphereMeasure d
  rw [← wendel_theorem hd hn]
  refine ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono_ae ?_)
  filter_upwards [sphereMeasure_pi_ae_norm_eq_one hd n] with x₀ hx₀ hhemi
  exact hcone x₀ hx₀ hhemi

/-- Conditional almost-everywhere exponential clustering for a caller-supplied all-real-time
identity-matrix SA flow family `x` (motivated by [Geshkovski2025]): for `1 ≤ n ≤ d` and `β : ℝ`,
given `hinit` and `hx` on unit initial configurations, `x₀ ∈ expClusteringSet x` holds for
product-sphere-almost-every `x₀`. -/
theorem sa_flow_ae_expClustering_of_le {d n : ℕ} (hn : 1 ≤ n) (hnd : n ≤ d) (β : ℝ)
    {x : (Fin n → EuclideanSpace ℝ (Fin d)) → ℝ → Fin n → EuclideanSpace ℝ (Fin d)}
    (hinit : ∀ x₀, (∀ i, ‖x₀ i‖ = 1) → x x₀ 0 = x₀)
    (hx : ∀ x₀, (∀ i, ‖x₀ i‖ = 1) →
      ∀ t i, HasDerivAt (fun s => x x₀ s i) (saVel β (x x₀ t) i) t) :
    ∀ᵐ x₀ ∂(Measure.pi fun _ : Fin n => sphereMeasure d), x₀ ∈ expClusteringSet x := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  refine ae_expClustering_of_hemisphere hn hnd fun x₀ hx₀ hhemi => ?_
  rw [openHemisphereSet_def] at hhemi
  obtain ⟨w, _, hpos⟩ := hhemi
  rw [expClusteringSet_def]
  exact sa_cone_collapse β (by simpa only [hinit x₀ hx₀] using hx₀) (hx x₀ hx₀)
    (by simpa only [hinit x₀ hx₀] using hpos)

/-- Conditional almost-everywhere exponential clustering for a caller-supplied all-real-time
identity-matrix exponential USA flow family `x` (motivated by [Geshkovski2025]): for `1 ≤ n ≤ d`
and `β : ℝ`, given `hinit` and `hx` on unit initial configurations, `x₀ ∈ expClusteringSet x`
holds for product-sphere-almost-every `x₀`. -/
theorem usa_flow_ae_expClustering_of_le {d n : ℕ} (hn : 1 ≤ n) (hnd : n ≤ d) (β : ℝ)
    {x : (Fin n → EuclideanSpace ℝ (Fin d)) → ℝ → Fin n → EuclideanSpace ℝ (Fin d)}
    (hinit : ∀ x₀, (∀ i, ‖x₀ i‖ = 1) → x x₀ 0 = x₀)
    (hx : ∀ x₀, (∀ i, ‖x₀ i‖ = 1) →
      ∀ t i, HasDerivAt (fun s => x x₀ s i)
        (usaVel (fun s => Real.exp (β * s)) (x x₀ t) i) t) :
    ∀ᵐ x₀ ∂(Measure.pi fun _ : Fin n => sphereMeasure d), x₀ ∈ expClusteringSet x := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  refine ae_expClustering_of_hemisphere hn hnd fun x₀ hx₀ hhemi => ?_
  rw [openHemisphereSet_def] at hhemi
  obtain ⟨w, _, hpos⟩ := hhemi
  rw [expClusteringSet_def]
  exact usa_cone_collapse β (by simpa only [hinit x₀ hx₀] using hx₀) (hx x₀ hx₀)
    (by simpa only [hinit x₀ hx₀] using hpos)

/-- Conditional Wendel outer-measure lower bound for a caller-supplied all-real-time
identity-matrix SA flow family `x` (motivated by [Geshkovski2025], [Wendel1962]): for `d, n ≥ 1`
and `β : ℝ`, the product-sphere outer measure of `expClusteringSet x` is at least
`wendelProb n d` (measurability of `expClusteringSet x` is not established). -/
theorem wendelProb_le_sa_flow_outerMeasure_expClustering {d n : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n)
    (β : ℝ) {x : (Fin n → EuclideanSpace ℝ (Fin d)) → ℝ → Fin n → EuclideanSpace ℝ (Fin d)}
    (hinit : ∀ x₀, (∀ i, ‖x₀ i‖ = 1) → x x₀ 0 = x₀)
    (hx : ∀ x₀, (∀ i, ‖x₀ i‖ = 1) →
      ∀ t i, HasDerivAt (fun s => x x₀ s i) (saVel β (x x₀ t) i) t) :
    wendelProb n d ≤
      ((Measure.pi fun _ : Fin n => sphereMeasure d) (expClusteringSet x)).toReal := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  refine wendelProb_le_expClustering_of_hemisphere hd hn fun x₀ hx₀ hhemi => ?_
  rw [openHemisphereSet_def] at hhemi
  obtain ⟨w, _, hpos⟩ := hhemi
  rw [expClusteringSet_def]
  exact sa_cone_collapse β (by simpa only [hinit x₀ hx₀] using hx₀) (hx x₀ hx₀)
    (by simpa only [hinit x₀ hx₀] using hpos)

/-- Conditional Wendel outer-measure lower bound for a caller-supplied all-real-time
identity-matrix exponential USA flow family `x` (motivated by [Geshkovski2025], [Wendel1962]):
for `d, n ≥ 1` and `β : ℝ`, the product-sphere outer measure of `expClusteringSet x` is at least
`wendelProb n d` (measurability of `expClusteringSet x` is not established). -/
theorem wendelProb_le_usa_flow_outerMeasure_expClustering {d n : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n)
    (β : ℝ) {x : (Fin n → EuclideanSpace ℝ (Fin d)) → ℝ → Fin n → EuclideanSpace ℝ (Fin d)}
    (hinit : ∀ x₀, (∀ i, ‖x₀ i‖ = 1) → x x₀ 0 = x₀)
    (hx : ∀ x₀, (∀ i, ‖x₀ i‖ = 1) →
      ∀ t i, HasDerivAt (fun s => x x₀ s i)
        (usaVel (fun s => Real.exp (β * s)) (x x₀ t) i) t) :
    wendelProb n d ≤
      ((Measure.pi fun _ : Fin n => sphereMeasure d) (expClusteringSet x)).toReal := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  refine wendelProb_le_expClustering_of_hemisphere hd hn fun x₀ hx₀ hhemi => ?_
  rw [openHemisphereSet_def] at hhemi
  obtain ⟨w, _, hpos⟩ := hhemi
  rw [expClusteringSet_def]
  exact usa_cone_collapse β (by simpa only [hinit x₀ hx₀] using hx₀) (hx x₀ hx₀)
    (by simpa only [hinit x₀ hx₀] using hpos)

/-! ### Non-vacuity witness -/

/-- Witness: a constant unit-vector configuration on `Fin 2` in `ℝ` satisfies the hypotheses and
conclusion of `sa_cone_collapse`. -/
private example (β : ℝ) :
    ∃ xstar : ℝ, ‖xstar‖ = 1 ∧ ∃ C > 0, ∃ lam > 0, ∀ t ≥ 0, ∀ _i : Fin 2,
      ‖(1 : ℝ) - xstar‖ ≤ C * Real.exp (-lam * t) :=
  sa_cone_collapse (ι := Fin 2) (E := ℝ) β (x := fun _ _ => (1 : ℝ))
    (fun _ => by norm_num)
    (fun t i => consensus_is_sa_solution β (by norm_num) t i)
    (w := (1 : ℝ)) (fun _ => by norm_num)

end Cslib.MachineLearning.Transformers.GLPR
