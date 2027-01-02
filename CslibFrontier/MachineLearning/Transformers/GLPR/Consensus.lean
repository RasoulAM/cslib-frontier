/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Will Oursler
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Geometry.SphereProjection
public import CslibFrontier.MachineLearning.Transformers.GLPR.Energy
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Order.Filter.AtTopBot.Basic
import CslibFrontier.Foundations.Analysis.BarrierMonotonicity
import CslibFrontier.MachineLearning.Transformers.GLPR.Stationarity
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Open-hemisphere consensus and Kuramoto–Lohe synchronization for spherical self-attention

Independent formulation of open-hemisphere cone invariance, pairwise consensus, and
Kuramoto–Lohe (`β = 0`) equilibrium classification and synchronization for unnormalized (USA) and
normalized softmax (SA) self-attention on the unit sphere of any real inner product space `E`,
following the setting of Geshkovski, Letrouit, Polyanskiy, and Rigollet [Geshkovski2025]
(no specific theorem number or locator from [Geshkovski2025] is claimed):

* **Minimum hemisphere correlation (`minCorr`):** `minCorr u x = min_i ⟪x i, u⟫`, the algebraic
  minimizer lower bound `hemisphere_minimizer_inner_ge`, and positive invariance / monotonicity
  `hemisphere_minCorr_monotoneOn` along any nonnegative-weight spherical flow starting in an open
  hemisphere `{z | 0 < ⟪z, u⟫}`.
* **Open-hemisphere consensus:** open-hemisphere pairwise consensus for exponential USA
  (`usa_hemisphere_consensus`) and normalized softmax SA (`sa_hemisphere_consensus`).
* **Kuramoto–Lohe (`β = 0`) dynamics:** empirical centroid `meanToken`, velocity field `loheVel`,
  identifications `loheVel_eq_usaVel` and `loheVel_eq_saVel_zero`, order-parameter energy identity
  `loheEnergy_eq_half_norm_meanToken_sq` and dissipation `lohe_energy_deriv`, open-hemisphere
  equilibrium classification `lohe_equilibrium_hemisphere`, and full synchronization with
  `‖meanToken (x t)‖ → 1` (`lohe_hemisphere_consensus`).

## Main definitions

* `Cslib.MachineLearning.Transformers.GLPR.minCorr`: minimum correlation `min_i ⟪x i, u⟫`.
* `Cslib.MachineLearning.Transformers.GLPR.meanToken`: empirical centroid `|ι|⁻¹ • ∑ i, x i`.
* `Cslib.MachineLearning.Transformers.GLPR.loheVel`: Kuramoto–Lohe (`β = 0`) velocity field.

## Main results

* `Cslib.MachineLearning.Transformers.GLPR.hemisphere_minCorr_monotoneOn`: monotonicity of
  `min_i ⟪x_i(t), u⟫` (and hence positive invariance of open hemispheres) for spherical flows.
* `Cslib.MachineLearning.Transformers.GLPR.usa_hemisphere_consensus`,
  `Cslib.MachineLearning.Transformers.GLPR.sa_hemisphere_consensus`: open-hemisphere pairwise
  consensus for USA and SA.
* `Cslib.MachineLearning.Transformers.GLPR.lohe_equilibrium_hemisphere`,
  `Cslib.MachineLearning.Transformers.GLPR.lohe_hemisphere_consensus`: classification of
  open-hemisphere Lohe equilibria and synchronization with `‖meanToken (x t)‖ → 1`.

## References

* [B. Geshkovski, C. Letrouit, Y. Polyanskiy, and P. Rigollet, *A mathematical perspective on
  Transformers*][Geshkovski2025], Bull. AMS 62(3), 427–479.
-/

public noncomputable section

namespace Cslib.MachineLearning.Transformers.GLPR

open Cslib.ForMathlib Filter Set
open scoped RealInnerProductSpace BigOperators Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type*} [Fintype ι]

section Helpers

private lemma tendsto_finset_sum_zero {α κ : Type*} {l : Filter α}
    (s : Finset κ) {f : κ → α → ℝ} (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 0)) :
    Tendsto (fun a => ∑ i ∈ s, f i a) l (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | insert j t hjt ih =>
    simp only [Finset.sum_insert hjt]
    have h := (hf j (Finset.mem_insert_self j t)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))
    simpa using h

private lemma cont_finset_inf' {α κ : Type*} [TopologicalSpace α]
    {s : Finset κ} (hs : s.Nonempty) {f : κ → α → ℝ}
    (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun a => s.inf' hs (fun i => f i a)) := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton j =>
    simp only [Finset.inf'_singleton]
    exact hf j (Finset.mem_singleton_self j)
  | cons j t hjt ht ih =>
    simp only [Finset.inf'_cons ht]
    exact (hf j (Finset.mem_cons_self j t)).min
      (ih fun i hi => hf i (Finset.mem_cons_of_mem hi))

end Helpers

/-! ### Open-hemisphere correlation and consensus -/

/-- Minimum correlation `min_i ⟪x i, u⟫` of a token configuration `x : ι → E` with a direction
`u : E`. -/
def minCorr [Nonempty ι] (u : E) (x : ι → E) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun i => ⟪x i, u⟫)

/-- Defining formula for `minCorr`. -/
theorem minCorr_def [Nonempty ι] (u : E) (x : ι → E) :
    minCorr u x = Finset.univ.inf' Finset.univ_nonempty (fun i => ⟪x i, u⟫) := by
  rw [minCorr]

/-- Every token has correlation at least `minCorr u x` with `u`. -/
theorem minCorr_le [Nonempty ι] (u : E) (x : ι → E) (i : ι) :
    minCorr u x ≤ ⟪x i, u⟫ := by
  rw [minCorr_def]
  exact Finset.inf'_le (fun j => ⟪x j, u⟫) (Finset.mem_univ i)

/-- Characterization of lower bounds on `minCorr u x`. -/
theorem le_minCorr_iff [Nonempty ι] (u : E) (x : ι → E) (c : ℝ) :
    c ≤ minCorr u x ↔ ∀ i : ι, c ≤ ⟪x i, u⟫ := by
  rw [minCorr_def, Finset.le_inf'_iff]
  simp

/-- Characterization of strict lower bounds on `minCorr u x`. -/
theorem lt_minCorr_iff [Nonempty ι] (u : E) (x : ι → E) (c : ℝ) :
    c < minCorr u x ↔ ∀ i : ι, c < ⟪x i, u⟫ := by
  rw [minCorr_def, Finset.lt_inf'_iff]
  simp

/-- Key algebraic lower bound for any positive-weight spherical flow at a token `i` minimizing
`⟪x j, u⟫`: `⟪sphereProj (x i) (∑ j, a j • x j), u⟫ ≥ a_min * (c₀ / 2) * ‖x i - x k‖²` for every
token `k`. -/
theorem hemisphere_minimizer_inner_ge {x : ι → E} (hx : ∀ j, ‖x j‖ = 1)
    {u : E} {a : ι → ℝ} {a_min c₀ : ℝ}
    (ha_nn : 0 ≤ a_min) (ha : ∀ j, a_min ≤ a j)
    {i : ι} (hmin : ∀ j, ⟪x i, u⟫ ≤ ⟪x j, u⟫)
    (hc₀_nn : 0 ≤ c₀) (hc₀ : c₀ ≤ ⟪x i, u⟫) (k : ι) :
    a_min * (c₀ / 2) * ‖x i - x k‖ ^ 2 ≤
      ⟪sphereProj (x i) (∑ j : ι, a j • x j), u⟫ := by
  have hexpand :
      ⟪sphereProj (x i) (∑ j : ι, a j • x j), u⟫ =
        ∑ j : ι, a j * ((⟪x j, u⟫ - ⟪x i, u⟫) + (1 - ⟪x i, x j⟫) * ⟪x i, u⟫) := by
    simp only [sphereProj, inner_sub_left, real_inner_smul_left, sum_inner, inner_sum,
      real_inner_smul_right, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  have hterm_nn (j : ι) :
      a_min * (c₀ / 2) * ‖x i - x j‖ ^ 2 ≤
        a j * ((⟪x j, u⟫ - ⟪x i, u⟫) + (1 - ⟪x i, x j⟫) * ⟪x i, u⟫) := by
    have hdist_sq : 1 - ⟪x i, x j⟫ = ‖x i - x j‖ ^ 2 / 2 := by
      have hsq := norm_sub_sq_real (x i) (x j)
      rw [hx i, hx j] at hsq
      linarith
    rw [hdist_sq]
    have hdiff_nn : 0 ≤ ⟪x j, u⟫ - ⟪x i, u⟫ := sub_nonneg.mpr (hmin j)
    have hsq_nn : 0 ≤ ‖x i - x j‖ ^ 2 / 2 := by positivity
    have hinner_ge : (c₀ / 2) * ‖x i - x j‖ ^ 2 ≤
        (⟪x j, u⟫ - ⟪x i, u⟫) + ‖x i - x j‖ ^ 2 / 2 * ⟪x i, u⟫ := by
      nlinarith
    have hmul : a_min * ((c₀ / 2) * ‖x i - x j‖ ^ 2) ≤
        a j * ((⟪x j, u⟫ - ⟪x i, u⟫) + ‖x i - x j‖ ^ 2 / 2 * ⟪x i, u⟫) :=
      mul_le_mul (ha j) hinner_ge (by positivity) (ha_nn.trans (ha j))
    linarith
  rw [hexpand]
  refine (hterm_nn k).trans ?_
  exact Finset.single_le_sum
    (fun j _ => (by positivity : 0 ≤ a_min * (c₀ / 2) * ‖x i - x j‖ ^ 2).trans (hterm_nn j))
    (Finset.mem_univ k)

/-- Monotonicity of the minimum hemisphere correlation (following [Geshkovski2025]): for any
nonnegative-weight spherical flow `x_i'(t) = sphereProj (x t i) (∑ j, a t i j • x t j)` starting
in the open hemisphere `{z | 0 < ⟪z, u⟫}`, the function `t ↦ minCorr u (x t)` is monotone
nondecreasing on `[0, ∞)` (in particular, the open hemisphere is positively invariant). -/
theorem hemisphere_minCorr_monotoneOn [Nonempty ι]
    {u : E} {x : ℝ → ι → E} {a : ℝ → ι → ι → ℝ}
    (hunit : ∀ t i, ‖x t i‖ = 1)
    (ha : ∀ t i j, 0 ≤ a t i j)
    (hx : ∀ t i, HasDerivAt (fun s => x s i)
      (sphereProj (x t i) (∑ j : ι, a t i j • x t j)) t)
    (hpos0 : ∀ i, 0 < ⟪x 0 i, u⟫) :
    MonotoneOn (fun t => minCorr u (x t)) (Ici 0) := by
  have hne : (Finset.univ : Finset ι).Nonempty := Finset.univ_nonempty
  have hcorr_deriv (t : ℝ) (i : ι) : HasDerivAt (fun s => ⟪x s i, u⟫)
      ⟪sphereProj (x t i) (∑ j : ι, a t i j • x t j), u⟫ t := by
    simpa using (hx t i).inner ℝ (hasDerivAt_const t u)
  have hm_cont : Continuous (fun s => minCorr u (x s)) := by
    have hfun : (fun s => minCorr u (x s)) =
        fun s => Finset.univ.inf' hne (fun i => ⟪x s i, u⟫) :=
      funext fun s => minCorr_def u (x s)
    rw [hfun]
    exact cont_finset_inf' hne fun i _ =>
      (show Differentiable ℝ (fun s => ⟪x s i, u⟫) from
        fun s => (hcorr_deriv s i).differentiableAt).continuous
  refine monotoneOn_Ici_of_barrier_deriv_nonneg hm_cont ((lt_minCorr_iff u (x 0) 0).mpr hpos0) ?_
  intro t₀ tstar ε _ _ _ _ _ hm_pos
  obtain ⟨i, _, hi_eq⟩ := Finset.exists_mem_eq_inf' hne (fun j => ⟪x tstar j, u⟫)
  have hi_val : ⟪x tstar i, u⟫ = minCorr u (x tstar) := by
    rw [minCorr_def]
    exact hi_eq.symm
  have hi_min : ∀ j, ⟪x tstar i, u⟫ ≤ ⟪x tstar j, u⟫ := fun j => by
    rw [← hi_eq]
    exact Finset.inf'_le _ (Finset.mem_univ j)
  have hderiv_nn : 0 ≤ ⟪sphereProj (x tstar i) (∑ j : ι, a tstar i j • x tstar j), u⟫ := by
    simpa using hemisphere_minimizer_inner_ge (hunit tstar) (a_min := 0) (c₀ := 0)
      le_rfl (ha tstar i) hi_min le_rfl (by linarith) i
  exact ⟨fun s => ⟪x s i, u⟫, ⟪sphereProj (x tstar i) (∑ j : ι, a tstar i j • x tstar j), u⟫,
    hderiv_nn, hcorr_deriv tstar i, hi_val, fun s _ => minCorr_le u (x s) i⟩

/-- **Unified open-hemisphere consensus theorem:** for any spherical flow
`x_i'(t) = sphereProj (x t i) (∑ j, a t i j • x t j)` with uniformly positive weights
`a t i j ≥ a_min > 0` and vanishing velocities `‖x_i'(t)‖ → 0`, if all initial tokens lie in an
open hemisphere `{z | 0 < ⟪z, u⟫}`, then all pairwise distances satisfy
`‖x t j - x t k‖ → 0` as `t → ∞`. -/
private theorem hemisphere_consensus_of_stationarity
    {u : E}
    {x : ℝ → ι → E} {a : ℝ → ι → ι → ℝ} {a_min : ℝ} (ha_pos : 0 < a_min)
    (hunit : ∀ t i, ‖x t i‖ = 1)
    (ha : ∀ t i j, a_min ≤ a t i j)
    (hx : ∀ t i, HasDerivAt (fun s => x s i)
      (sphereProj (x t i) (∑ j : ι, a t i j • x t j)) t)
    (hpos0 : ∀ i, 0 < ⟪x 0 i, u⟫)
    (hstat : ∀ i, Tendsto
      (fun t => ‖sphereProj (x t i) (∑ j : ι, a t i j • x t j)‖) atTop (𝓝 0))
    (j k : ι) :
    Tendsto (fun t => ‖x t j - x t k‖) atTop (𝓝 0) := by
  have : Nonempty ι := ⟨j⟩
  have hne : (Finset.univ : Finset ι).Nonempty := Finset.univ_nonempty
  let c₀ : ℝ := minCorr u (x 0)
  have hc₀_pos : 0 < c₀ := (lt_minCorr_iff u (x 0) 0).mpr hpos0
  have hmono := hemisphere_minCorr_monotoneOn hunit
    (fun t i r => ha_pos.le.trans (ha t i r)) hx hpos0
  let S : ℝ → ℝ := fun t =>
    ∑ r : ι, ‖sphereProj (x t r) (∑ m : ι, a t r m • x t m)‖
  have hS_lim : Tendsto S atTop (𝓝 0) :=
    tendsto_finset_sum_zero Finset.univ (fun r _ => hstat r)
  let κ : ℝ := a_min * (c₀ / 2)
  have hκ_pos : 0 < κ := by
    dsimp only [κ]
    positivity
  have hbound : ∀ t, 0 ≤ t → ‖x t j - x t k‖ ≤ 2 * Real.sqrt (κ⁻¹ * (S t * ‖u‖)) := by
    intro t ht
    obtain ⟨i, _, hi_eq⟩ := Finset.exists_mem_eq_inf' hne (fun r => ⟪x t r, u⟫)
    have hi_min : ∀ r, ⟪x t i, u⟫ ≤ ⟪x t r, u⟫ := fun r => by
      rw [← hi_eq]
      exact Finset.inf'_le _ (Finset.mem_univ r)
    have hi_ge : c₀ ≤ ⟪x t i, u⟫ := by
      have hle : c₀ ≤ minCorr u (x t) := hmono self_mem_Ici (mem_Ici.mpr ht) ht
      rw [minCorr_def] at hle
      exact hle.trans_eq hi_eq
    have hdist_to_i (m : ι) : ‖x t i - x t m‖ ≤ Real.sqrt (κ⁻¹ * (S t * ‖u‖)) := by
      have h1 : κ * ‖x t i - x t m‖ ^ 2 ≤
          ⟪sphereProj (x t i) (∑ r : ι, a t i r • x t r), u⟫ :=
        hemisphere_minimizer_inner_ge (hunit t) ha_pos.le (ha t i) hi_min hc₀_pos.le hi_ge m
      have h2 : ⟪sphereProj (x t i) (∑ r : ι, a t i r • x t r), u⟫ ≤
          ‖sphereProj (x t i) (∑ r : ι, a t i r • x t r)‖ * ‖u‖ :=
        real_inner_le_norm _ _
      have h3 : ‖sphereProj (x t i) (∑ r : ι, a t i r • x t r)‖ ≤ S t := by
        dsimp only [S]
        exact Finset.single_le_sum
          (f := fun r => ‖sphereProj (x t r) (∑ m : ι, a t r m • x t m)‖)
          (fun r _ => norm_nonneg _) (Finset.mem_univ i)
      have h23 : ⟪sphereProj (x t i) (∑ r : ι, a t i r • x t r), u⟫ ≤ S t * ‖u‖ :=
        h2.trans (mul_le_mul_of_nonneg_right h3 (norm_nonneg u))
      have hsq : ‖x t i - x t m‖ ^ 2 ≤ κ⁻¹ * (S t * ‖u‖) := by
        calc ‖x t i - x t m‖ ^ 2 = κ⁻¹ * (κ * ‖x t i - x t m‖ ^ 2) := by field_simp [hκ_pos.ne']
          _ ≤ κ⁻¹ * (S t * ‖u‖) :=
              mul_le_mul_of_nonneg_left (h1.trans h23) (inv_nonneg.mpr hκ_pos.le)
      calc ‖x t i - x t m‖ = Real.sqrt (‖x t i - x t m‖ ^ 2) :=
            (Real.sqrt_sq (norm_nonneg _)).symm
        _ ≤ Real.sqrt (κ⁻¹ * (S t * ‖u‖)) := Real.sqrt_le_sqrt hsq
    calc ‖x t j - x t k‖
        = ‖(x t i - x t k) - (x t i - x t j)‖ := by
          congr 1
          abel
      _ ≤ ‖x t i - x t k‖ + ‖x t i - x t j‖ := norm_sub_le _ _
      _ ≤ Real.sqrt (κ⁻¹ * (S t * ‖u‖)) + Real.sqrt (κ⁻¹ * (S t * ‖u‖)) := by
          linarith [hdist_to_i j, hdist_to_i k]
      _ = 2 * Real.sqrt (κ⁻¹ * (S t * ‖u‖)) := by ring
  have hrhs_lim : Tendsto (fun t => 2 * Real.sqrt (κ⁻¹ * (S t * ‖u‖))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun t => κ⁻¹ * (S t * ‖u‖)) atTop (𝓝 0) := by
      simpa using (hS_lim.mul_const ‖u‖).const_mul κ⁻¹
    have h2 : Tendsto (fun t => Real.sqrt (κ⁻¹ * (S t * ‖u‖))) atTop (𝓝 0) := by
      have hcomp := (Real.continuous_sqrt.tendsto 0).comp h1
      rw [Real.sqrt_zero] at hcomp
      exact hcomp
    simpa using h2.const_mul (2 : ℝ)
  exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
    ((Filter.eventually_ge_atTop (0 : ℝ)).mono hbound) hrhs_lim

private lemma hemisphere_consensus_of_weights [Nonempty ι]
    {u : E} {x : ℝ → ι → E} {v : ℝ → ι → E}
    {a : ℝ → ι → ι → ℝ} {a_min : ℝ} (ha_pos : 0 < a_min)
    (hunit : ∀ t i, ‖x t i‖ = 1) (ha_ge : ∀ t i j, a_min ≤ a t i j)
    (hrew : ∀ t i, v t i = sphereProj (x t i) (∑ j : ι, a t i j • x t j))
    (hx : ∀ t i, HasDerivAt (fun s => x s i) (v t i) t)
    (hpos0 : ∀ i, 0 < ⟪x 0 i, u⟫)
    (hstat : ∀ i, Tendsto (fun t => ‖v t i‖) atTop (𝓝 0)) :
    MonotoneOn (fun t => minCorr u (x t)) (Ici 0) ∧
      ∀ i j : ι, Tendsto (fun t => ‖x t i - x t j‖) atTop (𝓝 0) := by
  have hx' (t : ℝ) (i : ι) : HasDerivAt (fun s => x s i)
      (sphereProj (x t i) (∑ j : ι, a t i j • x t j)) t := by
    rw [← hrew t i]
    exact hx t i
  have hstat' (i : ι) : Tendsto (fun t =>
      ‖sphereProj (x t i) (∑ j : ι, a t i j • x t j)‖) atTop (𝓝 0) :=
    (hstat i).congr fun t => by rw [hrew t i]
  exact ⟨hemisphere_minCorr_monotoneOn hunit
      (fun t i j => ha_pos.le.trans (ha_ge t i j)) hx' hpos0,
    fun i j => hemisphere_consensus_of_stationarity ha_pos hunit ha_ge hx' hpos0 hstat' i j⟩

/-- Open-hemisphere consensus for exponential USA (following [Geshkovski2025]): for
`usaVel (fun s => Real.exp (β * s))` (any `β : ℝ`), if all initial unit-sphere tokens lie in
an open hemisphere `{z | 0 < ⟪z, u⟫}`, then `minCorr u (x t)` is nondecreasing on
`[0, ∞)` and all pairwise distances satisfy `‖x t i - x t j‖ → 0` as `t → ∞`. -/
theorem usa_hemisphere_consensus [Nonempty ι] (β : ℝ)
    {u : E} {x : ℝ → ι → E}
    (h0 : ∀ i, ‖x 0 i‖ = 1) (hpos0 : ∀ i, 0 < ⟪x 0 i, u⟫)
    (hx : ∀ t i, HasDerivAt (fun s => x s i)
      (usaVel (fun s => Real.exp (β * s)) (x t) i) t) :
    MonotoneOn (fun t => minCorr u (x t)) (Ici 0) ∧
      ∀ i j : ι, Tendsto (fun t => ‖x t i - x t j‖) atTop (𝓝 0) := by
  have hg'_cont : Continuous (fun s : ℝ => Real.exp (β * s)) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_id)
  have hunit : ∀ t i, ‖x t i‖ = 1 := usa_sphere_invariant hg'_cont hx h0
  let a : ℝ → ι → ι → ℝ :=
    fun t i j => (Fintype.card ι : ℝ)⁻¹ * Real.exp (β * ⟪x t i, x t j⟫)
  have hrew (t : ℝ) (i : ι) : usaVel (fun s => Real.exp (β * s)) (x t) i =
      sphereProj (x t i) (∑ j : ι, a t i j • x t j) := by
    rw [usaVel_def]
    simp only [a, Finset.smul_sum, mul_smul]
  have hNpos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  let a_min : ℝ := (Fintype.card ι : ℝ)⁻¹ * Real.exp (-|β|)
  have ha_pos : 0 < a_min := by
    dsimp only [a_min]
    positivity
  have ha_ge (t : ℝ) (i j : ι) : a_min ≤ a t i j := by
    dsimp only [a, a_min]
    gcongr
    have hin : |⟪x t i, x t j⟫| ≤ 1 := by
      calc |⟪x t i, x t j⟫| ≤ ‖x t i‖ * ‖x t j‖ := abs_real_inner_le_norm _ _
        _ = 1 := by rw [hunit t i, hunit t j, mul_one]
    have habs : |β * ⟪x t i, x t j⟫| ≤ |β| := by
      rw [abs_mul]
      nlinarith [abs_nonneg β]
    exact (abs_le.mp habs).left
  exact hemisphere_consensus_of_weights ha_pos hunit ha_ge hrew hx hpos0
    (usa_asymptotic_stationarity hg'_cont h0 hx)

/-- Open-hemisphere consensus for normalized softmax SA (following [Geshkovski2025]): for
`saVel β` (any `β : ℝ`), if all initial unit-sphere tokens lie in an open hemisphere
`{z | 0 < ⟪z, u⟫}`, then `minCorr u (x t)` is nondecreasing on `[0, ∞)` and all
pairwise distances satisfy `‖x t i - x t j‖ → 0` as `t → ∞`. -/
theorem sa_hemisphere_consensus [Nonempty ι] (β : ℝ)
    {u : E} {x : ℝ → ι → E}
    (h0 : ∀ i, ‖x 0 i‖ = 1) (hpos0 : ∀ i, 0 < ⟪x 0 i, u⟫)
    (hx : ∀ t i, HasDerivAt (fun s => x s i) (saVel β (x t) i) t) :
    MonotoneOn (fun t => minCorr u (x t)) (Ici 0) ∧
      ∀ i j : ι, Tendsto (fun t => ‖x t i - x t j‖) atTop (𝓝 0) := by
  have hunit : ∀ t i, ‖x t i‖ = 1 := sa_sphere_invariant β hx h0
  let a : ℝ → ι → ι → ℝ :=
    fun t i j => (saPartition β (x t) i)⁻¹ * Real.exp (β * ⟪x t i, x t j⟫)
  have hrew (t : ℝ) (i : ι) : saVel β (x t) i =
      sphereProj (x t i) (∑ j : ι, a t i j • x t j) := by
    rw [saVel_def]
    simp only [a, ← sphereProj_smul, Finset.smul_sum, mul_smul]
  have hNpos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  let a_min : ℝ := ((Fintype.card ι : ℝ) * Real.exp |β|)⁻¹ * Real.exp (-|β|)
  have ha_pos : 0 < a_min := by
    dsimp only [a_min]
    positivity
  have ha_ge (t : ℝ) (i j : ι) : a_min ≤ a t i j := by
    dsimp only [a, a_min]
    have hZ_le := saPartition_le β (hunit t) i
    have hZ_pos := saPartition_pos β (x t) i
    have hinv : ((Fintype.card ι : ℝ) * Real.exp |β|)⁻¹ ≤ (saPartition β (x t) i)⁻¹ :=
      inv_anti₀ hZ_pos hZ_le
    have hexp : Real.exp (-|β|) ≤ Real.exp (β * ⟪x t i, x t j⟫) := by
      apply Real.exp_le_exp.mpr
      have hin : |⟪x t i, x t j⟫| ≤ 1 := by
        calc |⟪x t i, x t j⟫| ≤ ‖x t i‖ * ‖x t j‖ := abs_real_inner_le_norm _ _
          _ = 1 := by rw [hunit t i, hunit t j, mul_one]
      have habs : |β * ⟪x t i, x t j⟫| ≤ |β| := by
        rw [abs_mul]
        nlinarith [abs_nonneg β]
      exact (abs_le.mp habs).left
    exact mul_le_mul hinv hexp (Real.exp_pos _).le (inv_nonneg.mpr hZ_pos.le)
  exact hemisphere_consensus_of_weights ha_pos hunit ha_ge hrew hx hpos0
    (sa_asymptotic_stationarity β h0 hx)

/-! ### Kuramoto–Lohe (`β = 0`) dynamics, equilibria, and synchronization -/

/-- Empirical centroid (order-parameter vector) `meanToken x = |ι|⁻¹ • ∑ i, x i`. -/
def meanToken (x : ι → E) : E :=
  (Fintype.card ι : ℝ)⁻¹ • ∑ i : ι, x i

/-- Defining formula for `meanToken`. -/
theorem meanToken_def (x : ι → E) :
    meanToken x = (Fintype.card ι : ℝ)⁻¹ • ∑ i : ι, x i := by
  rw [meanToken]

/-- The Kuramoto–Lohe (`β = 0`) velocity field on the unit sphere:
`loheVel x i = sphereProj (x i) (meanToken x)`. -/
def loheVel (x : ι → E) (i : ι) : E :=
  sphereProj (x i) (meanToken x)

/-- Defining formula for `loheVel`. -/
theorem loheVel_def (x : ι → E) (i : ι) :
    loheVel x i = sphereProj (x i) (meanToken x) := by
  rw [loheVel]

/-- `loheVel` coincides with `usaVel (fun _ => 1)`. -/
theorem loheVel_eq_usaVel (x : ι → E) (i : ι) :
    loheVel x i = usaVel (fun _ => 1) x i := by
  rw [loheVel_def, meanToken_def, usaVel_def]
  simp only [one_smul]

/-- `loheVel` coincides with `saVel 0`. -/
theorem loheVel_eq_saVel_zero (x : ι → E) (i : ι) :
    loheVel x i = saVel 0 x i := by
  rw [loheVel_def, meanToken_def, saVel_def, saPartition_def, sphereProj_smul]
  simp only [zero_mul, Real.exp_zero, one_smul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_one]

/-- The `β = 0` interaction energy equals half the squared order parameter:
`interactionEnergy id x = (1 / 2) * ‖meanToken x‖²`. -/
theorem loheEnergy_eq_half_norm_meanToken_sq (x : ι → E) :
    interactionEnergy id x = (1 / 2 : ℝ) * ‖meanToken x‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, meanToken_def, real_inner_smul_left, real_inner_smul_right,
    sum_inner, interactionEnergy_def]
  simp only [id_eq, inner_sum, mul_inv]
  ring

/-- Kuramoto–Lohe energy dissipation identity (following [Geshkovski2025]): along any spherical Lohe
trajectory, `d/dt (½ ‖meanToken (x t)‖²) = |ι|⁻¹ * ∑ i, ‖loheVel (x t) i‖²`. -/
theorem lohe_energy_deriv {x : ℝ → ι → E} {t : ℝ}
    (hunit : ∀ i, ‖x t i‖ = 1)
    (hx : ∀ i, HasDerivAt (fun s => x s i) (loheVel (x t) i) t) :
    HasDerivAt (fun s => (1 / 2 : ℝ) * ‖meanToken (x s)‖ ^ 2)
      ((Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, ‖loheVel (x t) i‖ ^ 2) t := by
  have hx' (i : ι) : HasDerivAt (fun s => x s i) (usaVel (fun _ => 1) (x t) i) t := by
    rw [← loheVel_eq_usaVel]
    exact hx i
  have hd := usa_energy_deriv (g := id) (g' := fun _ => 1) (fun s => hasDerivAt_id s) hunit hx'
  have hfun : (fun s => interactionEnergy id (x s)) =
      fun s => (1 / 2 : ℝ) * ‖meanToken (x s)‖ ^ 2 :=
    funext fun s => loheEnergy_eq_half_norm_meanToken_sq (x s)
  rw [hfun] at hd
  refine hd.congr_deriv ?_
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [loheVel_eq_usaVel]

/-- Classification of open-hemisphere Kuramoto–Lohe equilibria (following [Geshkovski2025]): every
equilibrium of `loheVel` lying in an open hemisphere `{z | 0 < ⟪z, u⟫}` has nonzero centroid,
automatically satisfies `x i = ‖meanToken x‖⁻¹ • meanToken x` for every `i`, and is therefore a
single-cluster consensus configuration `x i = x j`. -/
theorem lohe_equilibrium_hemisphere [Nonempty ι] {u : E} {x : ι → E}
    (hpos : ∀ i, 0 < ⟪x i, u⟫)
    (heq : ∀ i, loheVel x i = 0) :
    meanToken x ≠ 0 ∧
      (∀ i, x i = ‖meanToken x‖⁻¹ • meanToken x) ∧
      (∀ i j, x i = x j) := by
  have hNpos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hmean_pos : 0 < ⟪meanToken x, u⟫ := by
    rw [meanToken_def, real_inner_smul_left, sum_inner]
    exact mul_pos (inv_pos.mpr hNpos)
      (Finset.sum_pos (fun i _ => hpos i) Finset.univ_nonempty)
  have hmean_ne : meanToken x ≠ 0 := by
    intro h0
    rw [h0, inner_zero_left] at hmean_pos
    exact lt_irrefl 0 hmean_pos
  have hnorm_pos : 0 < ‖meanToken x‖ := norm_pos_iff.mpr hmean_ne
  have halign (i : ι) : x i = ‖meanToken x‖⁻¹ • meanToken x := by
    have hzero : sphereProj (x i) (meanToken x) = 0 := by
      rw [← loheVel_def]
      exact heq i
    have hi : meanToken x = ⟪x i, meanToken x⟫ • x i := sub_eq_zero.mp hzero
    have hcoeff_pos : 0 < ⟪x i, meanToken x⟫ := by
      have h := congrArg (fun z => ⟪z, u⟫) hi
      rw [real_inner_smul_left] at h
      have hmul_pos : 0 < ⟪x i, meanToken x⟫ * ⟪x i, u⟫ := h ▸ hmean_pos
      exact pos_of_mul_pos_left hmul_pos (hpos i).le
    have hunit_i : ‖x i‖ = 1 := by
      have h := congrArg (fun z => ⟪x i, z⟫) hi
      rw [real_inner_smul_right, real_inner_self_eq_norm_sq] at h
      have hsq : ‖x i‖ ^ 2 = 1 := by nlinarith [hcoeff_pos]
      nlinarith [norm_nonneg (x i)]
    have hcoeff_eq : ⟪x i, meanToken x⟫ = ‖meanToken x‖ := by
      have hn := congrArg norm hi
      rw [norm_smul, Real.norm_of_nonneg hcoeff_pos.le, hunit_i, mul_one] at hn
      exact hn.symm
    rw [hcoeff_eq] at hi
    calc x i = ‖meanToken x‖⁻¹ • (‖meanToken x‖ • x i) := by
          rw [inv_smul_smul₀ hnorm_pos.ne']
      _ = ‖meanToken x‖⁻¹ • meanToken x := by rw [← hi]
  exact ⟨hmean_ne, halign, fun i j => (halign i).trans (halign j).symm⟩

/-- Kuramoto–Lohe open-hemisphere synchronization (following [Geshkovski2025]): any spherical Lohe
trajectory starting in an open hemisphere `{z | 0 < ⟪z, u⟫}` has nondecreasing minimum
correlation with `u`, pairwise distances `‖x t i - x t j‖ → 0`, and order parameter
`‖meanToken (x t)‖ → 1` as `t → ∞`. -/
theorem lohe_hemisphere_consensus [Nonempty ι] {u : E} {x : ℝ → ι → E}
    (h0 : ∀ i, ‖x 0 i‖ = 1) (hpos0 : ∀ i, 0 < ⟪x 0 i, u⟫)
    (hx : ∀ t i, HasDerivAt (fun s => x s i) (loheVel (x t) i) t) :
    MonotoneOn (fun t => minCorr u (x t)) (Ici 0) ∧
      (∀ i j : ι, Tendsto (fun t => ‖x t i - x t j‖) atTop (𝓝 0)) ∧
      Tendsto (fun t => ‖meanToken (x t)‖) atTop (𝓝 1) := by
  have hx' (t : ℝ) (i : ι) : HasDerivAt (fun s => x s i) (saVel 0 (x t) i) t := by
    rw [← loheVel_eq_saVel_zero]
    exact hx t i
  obtain ⟨hmono, hpair⟩ := sa_hemisphere_consensus 0 h0 hpos0 hx'
  have hunit : ∀ t i, ‖x t i‖ = 1 := sa_sphere_invariant 0 hx' h0
  have hNpos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  let i₀ : ι := Classical.arbitrary ι
  have hdiff_lim : Tendsto (fun t => ‖meanToken (x t) - x t i₀‖) atTop (𝓝 0) := by
    have hle (t : ℝ) : ‖meanToken (x t) - x t i₀‖ ≤
        (Fintype.card ι : ℝ)⁻¹ * ∑ j : ι, ‖x t j - x t i₀‖ := by
      have hrew : meanToken (x t) - x t i₀ =
          (Fintype.card ι : ℝ)⁻¹ • ∑ j : ι, (x t j - x t i₀) := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
          smul_sub, ← Nat.cast_smul_eq_nsmul ℝ, inv_smul_smul₀ hNpos.ne', meanToken_def]
      rw [hrew, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hNpos.le)]
      gcongr
      exact norm_sum_le _ _
    have hsum_lim :
        Tendsto (fun t => (Fintype.card ι : ℝ)⁻¹ * ∑ j : ι, ‖x t j - x t i₀‖) atTop (𝓝 0) := by
      have hsum := tendsto_finset_sum_zero (Finset.univ : Finset ι) (fun j _ => hpair j i₀)
      simpa using hsum.const_mul (Fintype.card ι : ℝ)⁻¹
    exact squeeze_zero (fun _ => norm_nonneg _) hle hsum_lim
  have horder_lim : Tendsto (fun t => ‖meanToken (x t)‖) atTop (𝓝 1) := by
    rw [← tendsto_sub_nhds_zero_iff]
    refine squeeze_zero_norm (fun t => ?_) hdiff_lim
    rw [Real.norm_eq_abs, ← hunit t i₀]
    exact abs_norm_sub_norm_le (meanToken (x t)) (x t i₀)
  exact ⟨hmono, hpair, horder_lim⟩

/-! ### Non-vacuity witnesses -/

/-- Witness: a constant unit-vector configuration on `ℝ` is an SA equilibrium. -/
private example (β : ℝ) (i : Fin 2) :
    HasDerivAt (fun _ : ℝ => (1 : ℝ)) (saVel β (fun _ : Fin 2 => (1 : ℝ)) i) 0 :=
  consensus_is_sa_solution β (by simp) 0 i

/-- Witness: the constant unit-vector configuration on `ℝ` satisfies the open-hemisphere
Kuramoto–Lohe equilibrium classification. -/
private example :
    meanToken (fun _ : Fin 2 => (1 : ℝ)) ≠ 0 ∧
      (∀ _ : Fin 2, (1 : ℝ) =
        ‖meanToken (fun _ : Fin 2 => (1 : ℝ))‖⁻¹ • meanToken (fun _ : Fin 2 => (1 : ℝ))) ∧
      (∀ i j : Fin 2, (fun _ : Fin 2 => (1 : ℝ)) i = (fun _ : Fin 2 => (1 : ℝ)) j) :=
  lohe_equilibrium_hemisphere (u := (1 : ℝ))
    (fun _ => by simp) (fun _ => by
      rw [loheVel_eq_usaVel, usaVel_def]
      simp only [← Finset.sum_smul, ← mul_smul]
      exact sphereProj_self_smul (by simp) _)

end Cslib.MachineLearning.Transformers.GLPR
