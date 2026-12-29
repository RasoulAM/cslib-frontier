/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Will Oursler
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Analysis.SpecialFunctions.LogSumExp
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.InnerProductSpace.Defs
public import Mathlib.Dynamics.FixedPoints.Defs
public import Mathlib.Topology.Connected.Basic
import CslibFrontier.Foundations.Topology.Ostrowski
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Modern continuous Hopfield networks: energy, update, and global convergence

Formalizes the continuous-state modern Hopfield energy, update rule, energy bounds, concave-convex
procedure (CCCP) descent, and global convergence theorems of [Ramsauer2021, Section 2 and
Appendix A.1.2–A.1.4], generalized from `ℝ^d` with `N` stored patterns to any real inner product
space `E` and any finite pattern index type `ι`.

The paper's largest pattern norm `M = max_i ‖x_i‖` is Mathlib's sup norm `‖X‖` on `X : ι → E`
(with `‖X‖ = 0` when `ι` is empty), and the set of stationary points of the update rule is
`Function.fixedPoints (update β X)`. No completeness assumption on `E` is needed for the energy
bounds, CCCP descent, or global convergence: for nonempty `ι`, every iterate after the initial
state lies in the compact set `convexHull ℝ (Set.range X)` (while continuity, Fréchet
differentiability for `β ≠ 0`, and CCCP descent for `0 < β` also hold for empty `ι`, where
`update` is `0`). `[CompleteSpace E]` is required only to identify the Fréchet derivative with
`gradient`.

The main text of [Ramsauer2021, Section 2] states `0 ≤ E ≤ 2 M²` without repeating the domain
hypothesis of Lemma A1; `energy_le_two_mul_sq` holds for all `ξ` with `‖ξ‖ ≤ ‖X‖` (in particular
on `convexHull ℝ (Set.range X)`), and an inline witness at the end of the file shows that
`energy β X ξ > 2 * ‖X‖ ^ 2` can occur outside that ball.

## Main definitions

* `Cslib.MachineLearning.Hopfield.Modern.energy`: the modern continuous Hopfield energy
  `-tempLogSumExp β (fun i => ⟪X i, ξ⟫) + (1 / 2) * ‖ξ‖ ^ 2 + β⁻¹ * log |ι| + (1 / 2) * ‖X‖ ^ 2`.
* `Cslib.MachineLearning.Hopfield.Modern.update`: the update rule
  `f(ξ) = ∑ i, softmax (β • fun j => ⟪X j, ξ⟫) i • X i`.
* `Cslib.MachineLearning.Hopfield.Modern.stationaryLevelSet`: the set `ℒ(a)` of fixed points of
  `update β X` with energy `a`.

## Main results

* `Cslib.MachineLearning.Hopfield.Modern.energy_nonneg`,
  `Cslib.MachineLearning.Hopfield.Modern.energy_le_log_add_half_sq`,
  `Cslib.MachineLearning.Hopfield.Modern.energy_le_two_mul_sq`: energy bounds
  ([Ramsauer2021, Appendix A.1.2, Lemma A1]).
* `Cslib.MachineLearning.Hopfield.Modern.hasFDerivAt_energy`,
  `Cslib.MachineLearning.Hopfield.Modern.hasGradientAt_energy`,
  `Cslib.MachineLearning.Hopfield.Modern.mem_fixedPoints_update_iff_gradient_eq_zero`:
  `∇E(ξ) = ξ - f(ξ)`, identifying fixed points with critical points.
* `Cslib.MachineLearning.Hopfield.Modern.energy_update_le`: quadratic CCCP descent
  `E(f(ξ)) ≤ E(ξ) - (1 / 2) * ‖f(ξ) - ξ‖ ^ 2`.
* `Cslib.MachineLearning.Hopfield.Modern.exists_fixedPoint_tendsto_energy`: global convergence of
  the energy to `E(ξ*)` for a fixed point `ξ*` ([Ramsauer2021, Theorem 1 and Theorem A1]).
* `Cslib.MachineLearning.Hopfield.Modern.antitone_energy_iterate`,
  `Cslib.MachineLearning.Hopfield.Modern.tendsto_norm_iterate_succ_sub`,
  `Cslib.MachineLearning.Hopfield.Modern.global_convergence`: vanishing step sizes, compactness and
  connectedness of the cluster-point set inside `stationaryLevelSet β X E*`, and convergence to a
  single stationary point when that level set is finite ([Ramsauer2021, Theorem 2 and Theorem A2]).

## References

* [H. Ramsauer et al., *Hopfield Networks is All You Need*][Ramsauer2021], Section 2 (Eqs. (1)–(3),
  Theorems 1–2) and Appendix A.1.2–A.1.4 (Lemma A1, Theorems A1–A2).
-/

public noncomputable section

namespace Cslib.MachineLearning.Hopfield.Modern

open Cslib.ForMathlib (isCompact_setOfPred_mapClusterPt
  isConnected_setOfPred_mapClusterPt_of_tendsto_dist)
open Cslib.ForMathlib (tempLogSumExp tempLogSumExp_def softmax softmax_nonneg sum_softmax_eq_one
  sup'_le_tempLogSumExp tempLogSumExp_le_sup'_add
  continuous_tempLogSumExp continuous_softmax hasFDerivAt_tempLogSumExp
  tempLogSumExp_add_sum_softmax_le)
open Filter
open scoped BigOperators RealInnerProductSpace Topology

section EnergyAndUpdate

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Modern continuous Hopfield energy ([Ramsauer2021, Section 2, Eq. (2)]):
`E(ξ) = -tempLogSumExp β (fun i => ⟪X i, ξ⟫) + (1 / 2) * ‖ξ‖ ^ 2 + β⁻¹ * log |ι|`
`+ (1 / 2) * ‖X‖ ^ 2`.
Here `‖X‖` is the sup norm `max_i ‖X i‖`. Intended for `[Nonempty ι]` and `0 < β`; when `β = 0` or
`ι` is empty, the `tempLogSumExp` and `β⁻¹ * log |ι|` terms default to `0`. -/
def energy (β : ℝ) (X : ι → E) (ξ : E) : ℝ :=
  -tempLogSumExp β (fun i => ⟪X i, ξ⟫) + (1 / 2 : ℝ) * ‖ξ‖ ^ 2 +
    β⁻¹ * Real.log (Fintype.card ι : ℝ) + (1 / 2 : ℝ) * ‖X‖ ^ 2

/-- Modern continuous Hopfield update rule ([Ramsauer2021, Section 2, Eq. (3)]):
`f(ξ) = ∑ i, softmax (β • fun j => ⟪X j, ξ⟫) i • X i`. -/
def update (β : ℝ) (X : ι → E) (ξ : E) : E :=
  ∑ i : ι, softmax (β • fun j => ⟪X j, ξ⟫) i • X i

/-- Defining formula for `energy`. -/
theorem energy_def (β : ℝ) (X : ι → E) (ξ : E) :
    energy β X ξ = -tempLogSumExp β (fun i => ⟪X i, ξ⟫) + (1 / 2 : ℝ) * ‖ξ‖ ^ 2 +
      β⁻¹ * Real.log (Fintype.card ι : ℝ) + (1 / 2 : ℝ) * ‖X‖ ^ 2 := by
  rw [energy]

/-- Defining formula for `update`. -/
theorem update_def (β : ℝ) (X : ι → E) (ξ : E) :
    update β X ξ = ∑ i : ι, softmax (β • fun j => ⟪X j, ξ⟫) i • X i := by
  rw [update]

/-- `update β X ξ` lies in the convex hull of the stored patterns for nonempty `ι`. -/
theorem update_mem_convexHull [Nonempty ι] (β : ℝ) (X : ι → E) (ξ : E) :
    update β X ξ ∈ convexHull ℝ (Set.range X) := by
  simpa only [Finset.centerMass, sum_softmax_eq_one, inv_one, one_smul, update_def] using
    Finset.centerMass_mem_convexHull (R := ℝ) Finset.univ
      (fun i _ => softmax_nonneg (β • fun j => ⟪X j, ξ⟫) i)
      (by rw [sum_softmax_eq_one]; exact one_pos)
      (fun i _ => Set.mem_range_self i)

/-- `‖update β X ξ‖ ≤ ‖X‖` for every `ξ`. -/
theorem norm_update_le (β : ℝ) (X : ι → E) (ξ : E) : ‖update β X ξ‖ ≤ ‖X‖ := by
  rcases isEmpty_or_nonempty ι with _ | _
  · simp [update_def]
  · exact mem_closedBall_zero_iff.mp <|
      convexHull_min (by rintro _ ⟨i, rfl⟩; exact mem_closedBall_zero_iff.mpr (norm_le_pi_norm X i))
        (convex_closedBall 0 ‖X‖) (update_mem_convexHull β X ξ)

/-- `update β X` is continuous. -/
@[fun_prop]
theorem continuous_update (β : ℝ) (X : ι → E) : Continuous (update β X) := by
  have hsm : Continuous (fun ξ : E => softmax (β • fun j => ⟪X j, ξ⟫)) :=
    continuous_softmax.comp
      ((continuous_pi fun j => (innerSL ℝ (X j)).continuous).const_smul β)
  exact continuous_finsetSum Finset.univ fun i _ =>
    ((continuous_apply i).comp hsm).smul continuous_const

/-- `energy β X` is continuous. -/
@[fun_prop]
theorem continuous_energy (β : ℝ) (X : ι → E) : Continuous (energy β X) := by
  have hlse : Continuous (fun ξ : E => tempLogSumExp β (fun i => ⟪X i, ξ⟫)) :=
    (continuous_tempLogSumExp β).comp (continuous_pi fun i => (innerSL ℝ (X i)).continuous)
  exact ((hlse.neg.add (continuous_const.mul (continuous_norm.pow 2))).add
    continuous_const).add continuous_const

/-- **Energy lower bound** ([Ramsauer2021, Appendix A.1.2, Lemma A1]):
`0 ≤ energy β X ξ` for all `ξ : E` when `ι` is nonempty and `β ≠ 0`. -/
theorem energy_nonneg [Nonempty ι] {β : ℝ} (hβ : β ≠ 0) (X : ι → E) (ξ : E) :
    0 ≤ energy β X ξ := by
  obtain ⟨k, _, hk⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i => ⟪X i, ξ⟫)
  have hlse := tempLogSumExp_le_sup'_add hβ (fun i => ⟪X i, ξ⟫)
  rw [hk] at hlse
  have hXk : ‖X k‖ ≤ ‖X‖ := norm_le_pi_norm X k
  have hcs : ⟪X k, ξ⟫ ≤ ‖X k‖ * ‖ξ‖ := real_inner_le_norm (X k) ξ
  rw [energy_def]
  nlinarith [sq_nonneg (‖ξ‖ - ‖X k‖), norm_nonneg (X k), norm_nonneg X]

/-- **First energy upper bound** ([Ramsauer2021, Appendix A.1.2, Lemma A1]): for `ξ` in the convex
hull of the stored patterns and `0 < β`,
`energy β X ξ ≤ β⁻¹ * log |ι| + (1 / 2) * ‖X‖ ^ 2`. -/
theorem energy_le_log_add_half_sq {β : ℝ} (hβ : 0 < β) (X : ι → E) {ξ : E}
    (hξ : ξ ∈ convexHull ℝ (Set.range X)) :
    energy β X ξ ≤ β⁻¹ * Real.log (Fintype.card ι : ℝ) + (1 / 2 : ℝ) * ‖X‖ ^ 2 := by
  have : Nonempty ι := Set.range_nonempty_iff_nonempty.mp (convexHull_nonempty_iff.mp ⟨ξ, hξ⟩)
  set s := Finset.univ.sup' Finset.univ_nonempty (fun i => ⟪X i, ξ⟫)
  have hhalf : convexHull ℝ (Set.range X) ⊆ {y : E | ⟪y, ξ⟫ ≤ s} :=
    convexHull_min
      (by rintro _ ⟨i, rfl⟩; exact Finset.le_sup' (fun j => ⟪X j, ξ⟫) (Finset.mem_univ i))
      (by
        simpa only [ContinuousLinearMap.coe_coe, innerSL_apply_apply, real_inner_comm ξ] using
          convex_halfSpace_le (innerSL ℝ ξ).toLinearMap.isLinear s)
  have hξ_sq : ‖ξ‖ ^ 2 ≤ s := real_inner_self_eq_norm_sq ξ ▸ hhalf hξ
  have hlse : s ≤ tempLogSumExp β (fun i => ⟪X i, ξ⟫) := sup'_le_tempLogSumExp hβ _
  rw [energy_def]
  nlinarith [sq_nonneg ‖ξ‖]

/-- **Second energy upper bound** ([Ramsauer2021, Appendix A.1.2, Lemma A1]): for `β ≠ 0` and any
`ξ` with `‖ξ‖ ≤ ‖X‖` (in particular any `ξ ∈ convexHull ℝ (Set.range X)` by `convexHull_min` and
`convex_closedBall`, and any `update β X ξ₀` by `norm_update_le`),
`energy β X ξ ≤ 2 * ‖X‖ ^ 2`. -/
theorem energy_le_two_mul_sq [Nonempty ι] {β : ℝ} (hβ : β ≠ 0) (X : ι → E) {ξ : E}
    (hξ : ‖ξ‖ ≤ ‖X‖) :
    energy β X ξ ≤ 2 * ‖X‖ ^ 2 := by
  obtain ⟨k, _, hk⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i => -⟪X i, ξ⟫)
  have hlse := tempLogSumExp_le_sup'_add (neg_ne_zero.mpr hβ) (fun i => -⟪X i, ξ⟫)
  have hneg : tempLogSumExp (-β) (fun i => -⟪X i, ξ⟫) =
      -tempLogSumExp β (fun i => ⟪X i, ξ⟫) := by
    simp only [tempLogSumExp_def, inv_neg, neg_mul, mul_neg, neg_neg]
  rw [hk, hneg, inv_neg, neg_mul] at hlse
  have hcs : -⟪X k, ξ⟫ ≤ ‖X k‖ * ‖ξ‖ := (neg_le_abs _).trans (abs_real_inner_le_norm (X k) ξ)
  rw [energy_def]
  nlinarith [norm_le_pi_norm X k, norm_nonneg (X k), norm_nonneg ξ]

/-! ### Derivative and CCCP descent -/

/-- Fréchet derivative of `energy β X` at `ξ` is `innerSL ℝ (ξ - update β X ξ)`. -/
theorem hasFDerivAt_energy {β : ℝ} (hβ : β ≠ 0) (X : ι → E) (ξ : E) :
    HasFDerivAt (energy β X) (innerSL ℝ (ξ - update β X ξ)) ξ := by
  have hlin : HasFDerivAt (fun y : E => fun i : ι => ⟪X i, y⟫)
      (ContinuousLinearMap.pi fun i => innerSL ℝ (X i)) ξ :=
    hasFDerivAt_pi.2 fun i => (innerSL ℝ (X i)).hasFDerivAt
  have hlse := (hasFDerivAt_tempLogSumExp hβ (fun i => ⟪X i, ξ⟫)).comp ξ hlin
  have hsq := (hasStrictFDerivAt_norm_sq ξ).hasFDerivAt.const_mul (1 / 2 : ℝ)
  have h := ((hlse.fun_neg.fun_add hsq).add_const
    (β⁻¹ * Real.log (Fintype.card ι : ℝ))).add_const ((1 / 2 : ℝ) * ‖X‖ ^ 2)
  refine h.congr_fderiv ?_
  ext v
  simp only [add_apply, neg_apply,
    ContinuousLinearMap.comp_apply, smul_apply, FunLike.coe_sum,
    Finset.sum_apply, ContinuousLinearMap.proj_apply, ContinuousLinearMap.pi_apply,
    innerSL_apply_apply, nsmul_eq_mul, Nat.cast_ofNat, smul_eq_mul, inner_sub_left, update_def,
    sum_inner, real_inner_smul_left]
  ring

/-- Gradient of `energy β X` at `ξ` is `ξ - update β X ξ`. -/
theorem hasGradientAt_energy [CompleteSpace E] {β : ℝ} (hβ : β ≠ 0)
    (X : ι → E) (ξ : E) :
    HasGradientAt (energy β X) (ξ - update β X ξ) ξ :=
  hasGradientAt_iff_hasFDerivAt.mpr (hasFDerivAt_energy hβ X ξ)

/-- Fixed points of `update β X` are precisely the critical points of `energy β X`. -/
theorem mem_fixedPoints_update_iff_gradient_eq_zero [CompleteSpace E]
    {β : ℝ} (hβ : β ≠ 0) (X : ι → E) (ξ : E) :
    ξ ∈ Function.fixedPoints (update β X) ↔ gradient (energy β X) ξ = 0 := by
  rw [(hasGradientAt_energy hβ X ξ).gradient, sub_eq_zero, eq_comm]
  rfl

/-- Quadratic CCCP descent inequality ([Ramsauer2021, Appendix A.1.4]):
`energy β X (update β X ξ) ≤ energy β X ξ - (1 / 2) * ‖update β X ξ - ξ‖ ^ 2`. -/
theorem energy_update_le {β : ℝ} (hβ : 0 < β) (X : ι → E) (ξ : E) :
    energy β X (update β X ξ) ≤ energy β X ξ - (1 / 2 : ℝ) * ‖update β X ξ - ξ‖ ^ 2 := by
  have hlse := tempLogSumExp_add_sum_softmax_le hβ
    (fun i => ⟪X i, ξ⟫) (fun i => ⟪X i, update β X ξ⟫)
  have hinner : ∑ i : ι, softmax (β • fun j => ⟪X j, ξ⟫) i *
      (⟪X i, update β X ξ⟫ - ⟪X i, ξ⟫) = ⟪update β X ξ, update β X ξ - ξ⟫ := by
    simp only [update_def, sum_inner, real_inner_smul_left, inner_sub_right, mul_sub,
      Finset.sum_sub_distrib]
  rw [hinner, inner_sub_right, real_inner_self_eq_norm_sq] at hlse
  have hsq := norm_sub_sq_real (update β X ξ) ξ
  rw [energy_def, energy_def]
  linarith

/-! ### Global convergence (Theorems 1 and 2) -/

/-- Level set `ℒ(a) = {ξ ∈ fixedPoints (update β X) | energy β X ξ = a}` of stationary points at
energy `a` ([Ramsauer2021, Section 2, Theorem 2]). -/
def stationaryLevelSet (β : ℝ) (X : ι → E) (a : ℝ) : Set E :=
  {ξ ∈ Function.fixedPoints (update β X) | energy β X ξ = a}

/-- Membership characterization for `stationaryLevelSet`. -/
@[simp]
theorem mem_stationaryLevelSet_iff {β : ℝ} {X : ι → E} {a : ℝ} {ξ : E} :
    ξ ∈ stationaryLevelSet β X a ↔ update β X ξ = ξ ∧ energy β X ξ = a := by
  simp only [stationaryLevelSet, Set.mem_ofPred_eq, Function.mem_fixedPoints, Function.IsFixedPt]

/-- Energy is nonincreasing along every orbit of `update β X`. -/
theorem antitone_energy_iterate {β : ℝ} (hβ : 0 < β) (X : ι → E) (ξ₀ : E) :
    Antitone (fun t => energy β X ((update β X)^[t] ξ₀)) :=
  antitone_nat_of_succ_le fun t => by
    rw [Function.iterate_succ_apply']
    linarith [energy_update_le hβ X ((update β X)^[t] ξ₀),
      sq_nonneg ‖update β X ((update β X)^[t] ξ₀) - (update β X)^[t] ξ₀‖]

/-- Successive step sizes `‖ξ^{t+1} - ξ^t‖` converge to `0` along every orbit of `update β X` for
`0 ≤ β`. -/
theorem tendsto_norm_iterate_succ_sub {β : ℝ} (hβ : 0 ≤ β) (X : ι → E) (ξ₀ : E) :
    Tendsto (fun t => ‖(update β X)^[t + 1] ξ₀ - (update β X)^[t] ξ₀‖) atTop (𝓝 0) := by
  have hconst (c : E) (hc : ∀ y, update β X y = c) :
      Tendsto (fun t => ‖(update β X)^[t + 1] ξ₀ - (update β X)^[t] ξ₀‖) atTop (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with t ht
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
    simp only [Function.iterate_succ_apply', hc, sub_self, norm_zero]
  rcases isEmpty_or_nonempty ι with _ | _
  · exact hconst 0 fun y => by simp [update_def]
  rcases hβ.eq_or_lt with rfl | hβ
  · exact hconst (update 0 X 0) fun y => by simp [update_def]
  have hE : Tendsto (fun t => energy β X ((update β X)^[t] ξ₀)) atTop
      (𝓝 (⨅ t, energy β X ((update β X)^[t] ξ₀))) :=
    tendsto_atTop_ciInf (antitone_energy_iterate hβ X ξ₀)
      ⟨0, by rintro _ ⟨t, rfl⟩; exact energy_nonneg hβ.ne' X _⟩
  have hdiff : Tendsto (fun t =>
      2 * (energy β X ((update β X)^[t] ξ₀) - energy β X ((update β X)^[t + 1] ξ₀)))
      atTop (𝓝 0) := by
    simpa only [sub_self, mul_zero, Function.comp_apply] using
      (hE.sub (hE.comp (tendsto_add_atTop_nat 1))).const_mul 2
  have hsq : Tendsto (fun t => ‖(update β X)^[t + 1] ξ₀ - (update β X)^[t] ξ₀‖ ^ 2)
      atTop (𝓝 0) :=
    squeeze_zero (fun _ => sq_nonneg _) (fun t => by
      rw [Function.iterate_succ_apply']
      linarith [energy_update_le hβ X ((update β X)^[t] ξ₀)]) hdiff
  simpa only [Real.sqrt_zero, Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using
    (Real.continuous_sqrt.tendsto 0).comp hsq

/-- **Global convergence to stationary points** ([Ramsauer2021, Section 2, Theorem 2;
Appendix A.1.4, Theorem A2]): for nonempty `ι`, `0 < β`, and any initial state `ξ₀ : E`, setting
`ξ t = (update β X)^[t] ξ₀`, there exists `E_star : ℝ` such that `energy β X (ξ t) → E_star`,
`‖ξ (t + 1) - ξ t‖ → 0`, the cluster-point set `Ω = {y | MapClusterPt y atTop ξ}` is compact and
connected (hence nonempty) and contained in `stationaryLevelSet β X E_star` (so `E_star = E(ξ*)`
for some fixed point `ξ*`), and if `stationaryLevelSet β X E_star` is finite then `ξ` converges
to a point in `stationaryLevelSet β X E_star`. -/
theorem global_convergence [Nonempty ι] {β : ℝ} (hβ : 0 < β) (X : ι → E) (ξ₀ : E) :
    let ξ : ℕ → E := fun t => (update β X)^[t] ξ₀
    let Ω : Set E := {y | MapClusterPt y atTop ξ}
    ∃ E_star : ℝ,
      Tendsto (fun t => energy β X (ξ t)) atTop (𝓝 E_star) ∧
      Tendsto (fun t => ‖ξ (t + 1) - ξ t‖) atTop (𝓝 0) ∧
      IsCompact Ω ∧ IsConnected Ω ∧ Ω ⊆ stationaryLevelSet β X E_star ∧
      ((stationaryLevelSet β X E_star).Finite →
        ∃ ξ_star ∈ stationaryLevelSet β X E_star, Tendsto ξ atTop (𝓝 ξ_star)) := by
  intro ξ Ω
  set E_star : ℝ := ⨅ t, energy β X (ξ t)
  have hE : Tendsto (fun t => energy β X (ξ t)) atTop (𝓝 E_star) :=
    tendsto_atTop_ciInf (antitone_energy_iterate hβ X ξ₀)
      ⟨0, by rintro _ ⟨t, rfl⟩; exact energy_nonneg hβ.ne' X _⟩
  have hstep : Tendsto (fun t => ‖ξ (t + 1) - ξ t‖) atTop (𝓝 0) :=
    tendsto_norm_iterate_succ_sub hβ.le X ξ₀
  have hK : IsCompact (convexHull ℝ (Set.range X)) :=
    (Set.finite_range X).isCompact_convexHull ℝ
  have hmem : ∀ᶠ t : ℕ in atTop, ξ t ∈ convexHull ℝ (Set.range X) := by
    filter_upwards [eventually_ge_atTop 1] with t ht
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
    simpa only [ξ, Function.iterate_succ_apply'] using update_mem_convexHull β X (ξ k)
  have hcomp : IsCompact Ω := isCompact_setOfPred_mapClusterPt hK hmem
  have hconn : IsConnected Ω := isConnected_setOfPred_mapClusterPt_of_tendsto_dist hK hmem
    (by simpa only [dist_eq_norm] using hstep)
  have hsub : Ω ⊆ stationaryLevelSet β X E_star := by
    intro y hy
    obtain ⟨φ, hφ_lim, hφ_top⟩ := hy.exists_seq_tendsto
    refine ⟨?_, tendsto_nhds_unique
      ((continuous_energy β X).continuousAt.tendsto.comp hφ_lim) (hE.comp hφ_top)⟩
    have hf0 : Tendsto (fun k => ‖update β X (ξ (φ k)) - ξ (φ k)‖) atTop (𝓝 0) :=
      (hstep.comp hφ_top).congr fun k => by
        simp only [Function.comp_apply, ξ, Function.iterate_succ_apply']
    have hfy := (((continuous_update β X).sub continuous_id).norm.continuousAt.tendsto).comp hφ_lim
    exact sub_eq_zero.mp (norm_eq_zero.mp (tendsto_nhds_unique hfy hf0))
  refine ⟨E_star, hE, hstep, hcomp, hconn, hsub, fun hfin => ?_⟩
  obtain ⟨y₀, hy₀⟩ := hconn.nonempty
  have hsub_singleton : Ω.Subsingleton :=
    hconn.isPreconnected.isDiscrete_iff_subsingleton.mp (hfin.subset hsub).isDiscrete
  exact ⟨y₀, hsub hy₀, hK.le_nhds_of_unique_clusterPt hmem fun y _ hy => hsub_singleton hy hy₀⟩

/-- **Global convergence of the energy** ([Ramsauer2021, Section 2, Theorem 1; Appendix A.1.4,
Theorem A1]): for nonempty `ι`, `0 < β`, and any `ξ₀ : E`, there exists a fixed point `ξ_star` of
`update β X` such that `energy β X ((update β X)^[t] ξ₀) → energy β X ξ_star`. -/
theorem exists_fixedPoint_tendsto_energy [Nonempty ι] {β : ℝ} (hβ : 0 < β)
    (X : ι → E) (ξ₀ : E) :
    ∃ ξ_star ∈ Function.fixedPoints (update β X),
      Tendsto (fun t => energy β X ((update β X)^[t] ξ₀)) atTop (𝓝 (energy β X ξ_star)) := by
  obtain ⟨_, hE, _, _, hconn, hsub, _⟩ := global_convergence hβ X ξ₀
  obtain ⟨ξ_star, hξ⟩ := hconn.nonempty
  obtain ⟨hfix, hEq⟩ := hsub hξ
  exact ⟨ξ_star, hfix, hEq ▸ hE⟩

end EnergyAndUpdate

/-! ### Energy-bound sharpness witness -/

/-- Boundary witness: `energy β X ξ ≤ 2 * ‖X‖ ^ 2` fails without the norm bound `‖ξ‖ ≤ ‖X‖`. -/
private example :
    let X : Fin 1 → ℝ := fun _ => 1
    2 * ‖X‖ ^ 2 < energy 1 X 4 := by
  intro X
  have hX : ‖X‖ = 1 := by
    refine le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun _ => by simp [X]) ?_
    simp [X]
  rw [energy_def, tempLogSumExp_def, hX]
  simp only [X, Fin.sum_univ_one, Fintype.card_fin, Nat.cast_one, Real.log_one, one_mul, inv_one,
    mul_zero, add_zero, RCLike.inner_apply, conj_trivial, mul_one, Real.log_exp, Real.norm_ofNat]
  norm_num

end Cslib.MachineLearning.Hopfield.Modern
