/-
Copyright (c) 2026 Pierre Tholoniat. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Tholoniat
-/

module
-- upstream: candidate

public import CslibFrontier.Privacy.DifferentialPrivacy.ApproxZeroConcentrated
public import CslibFrontier.Privacy.DifferentialPrivacy.ComputableDiscreteGaussian
public import CslibFrontier.Privacy.DifferentialPrivacy.DiscreteGaussianExactDP

import CslibFrontier.Foundations.Analysis.SpecialFunctions.Hyperbolic
import CslibFrontier.Foundations.Probability.Gaussian.ShiftBounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Midpoint-symmetric Rényi contraction and approximate-zCDP TV-slack bridge for `sampleZ`

This module connects the ideal 1-D discrete Gaussian mechanism `discreteGaussian`
(`CslibFrontier.Privacy.DifferentialPrivacy.DiscreteGaussian`) and its exact `(ε, δ)`-DP
characterization (`CslibFrontier.Privacy.DifferentialPrivacy.DiscreteGaussianExactDP`) to its
strict-PPT computable realization `computableDiscreteGaussian`
(`CslibFrontier.Privacy.DifferentialPrivacy.ComputableDiscreteGaussian`) inside
`ApproxZeroConcentratedDP` (`CslibFrontier.Privacy.DifferentialPrivacy.ApproxZeroConcentrated`):

1. **Midpoint-symmetric truncation Rényi contraction:**
   For any integer centers `μ, ν : ℤ`, scale `σ > 0`, and window
   `I = {z : ℤ | |z - (μ + ν) / 2| ≤ R}` symmetric about the midpoint `(μ + ν) / 2`, conditioning
   `N_ℤ(μ, σ²)` and `N_ℤ(ν, σ²)` on `I` cannot increase any finite-order Rényi moment or Rényi
   divergence `D_α` (`1 < α`, `renyiMoment_filter_discreteGaussian_le`,
   `renyiDiv_filter_discreteGaussian_le`), because the symmetrized power-ratio weight
   `(r ^ α + r ^ (1 - α)) / (r + 1)` is nondecreasing in
   `r = exp (|μ - ν| · |z - (μ + ν) / 2| / σ²)` (`Cslib.ForMathlib.Real.cosh_mul_div_cosh_le` and
   `Cslib.Probability.PMF.renyiMoment_filter_le_of_equiv_threshold`).

2. **Approximate-zCDP TV-slack bridge and adaptive composition for `computableDiscreteGaussian`:**
   Combining midpoint-symmetric Rényi contraction with a sub-Gaussian tail bound outside `I` and a
   pointwise density floor inside `I`
   (`ApproxZeroConcentratedDP.one_sub_add_mul_filter_le_of_closeTo`) transfers any
   statistical-closeness (`CloseTo`) approximation of `discreteGaussian` into
   `ApproxZeroConcentratedDP` with the exact ideal zCDP parameter `ρ = Δ² / (2 σ²)`
   (`approxZeroConcentratedDP_of_closeTo_discreteGaussian`). Specializing to
   `computableDiscreteGaussian` (`1 ≤ sSq`, `8 * (2 * tail + 6) ≤ 2 ^ prec`) yields
   `(π Δ² / sSq, sampleZApproxZCDPDelta sSq Δ R tail prec maxTrials)`-approximate zCDP
   (`approxZeroConcentratedDP_computableDiscreteGaussian`) and multi-round adaptive sequential
   composition via `ApproxZeroConcentratedDP.adaptiveComposition`
   (`approxZeroConcentratedDP_adaptiveComposition_computableDiscreteGaussian`). Transferring
   `differentiallyPrivate_addNoise_discreteGaussian_exact` across
   `closeTo_eval_computableDiscreteGaussian` also sharpens the single-shot `(ε, δ)`-DP guarantee
   of `computableDiscreteGaussian` (`differentiallyPrivate_exact_computableDiscreteGaussian`).

## Main definitions

* `Cslib.Privacy.sampleZApproxZCDPDelta`: explicit approximate-zCDP failure slack for
  `computableDiscreteGaussian` at cutoff radius `R`.

## Main results

* `Cslib.Privacy.renyiMoment_filter_discreteGaussian_le`,
  `Cslib.Privacy.renyiDiv_filter_discreteGaussian_le`: Rényi moment and divergence contraction under
  midpoint-symmetric truncation of 1-D discrete Gaussians.
* `Cslib.Privacy.approxZeroConcentratedDP_of_closeTo_discreteGaussian`: TV-slack transfer from
  ideal `discreteGaussian` into `ApproxZeroConcentratedDP`.
* `Cslib.Privacy.differentiallyPrivate_exact_computableDiscreteGaussian`: sharper single-shot
  exact-DP plus TV-slack guarantee for `computableDiscreteGaussian`.
* `Cslib.Privacy.approxZeroConcentratedDP_computableDiscreteGaussian`,
  `Cslib.Privacy.approxZeroConcentratedDP_adaptiveComposition_computableDiscreteGaussian`:
  approximate-zCDP and multi-round adaptive sequential composition for `computableDiscreteGaussian`.

## References

* [M. Bun and T. Steinke, *Concentrated Differential Privacy: Simplifications, Extensions, and
  Lower Bounds*][BunSteinke2016]
* [C. L. Canonne, G. Kamath, and T. Steinke, *The Discrete Gaussian for Differential
  Privacy*][CanonneKamathSteinke2020]
-/

open scoped ENNReal

public section

namespace Cslib.Privacy

section TruncationRenyi

private theorem discreteGaussian_symm_moment_pointwise {σ α R : ℝ} (hσ : 0 < σ) (hα : 1 < α)
    (μ ν z : ℤ) (hR : 0 ≤ R) :
    let P := discreteGaussian σ hσ μ
    let Q := discreteGaussian σ hσ ν
    let tR := |(μ : ℝ) - ν| * R / σ ^ 2
    let C := ENNReal.ofReal (Real.cosh ((α - 1 / 2) * tR) / Real.cosh ((1 / 2) * tR))
    (|(z : ℝ) - ((μ : ℝ) + ν) / 2| ≤ R →
      P z * (P z / Q z) ^ (α - 1) + Q z * (Q z / P z) ^ (α - 1) ≤ C * (P z + Q z)) ∧
    (R < |(z : ℝ) - ((μ : ℝ) + ν) / 2| →
      C * (P z + Q z) ≤ P z * (P z / Q z) ^ (α - 1) + Q z * (Q z / P z) ^ (α - 1)) := by
  intro P Q tR C
  have hp_top : P z ≠ ⊤ := P.apply_ne_top z
  have hq_top : Q z ≠ ⊤ := Q.apply_ne_top z
  have hpR : 0 < (P z).toReal := ENNReal.toReal_pos (discreteGaussian_apply_pos hσ μ z).ne' hp_top
  have hqR : 0 < (Q z).toReal := ENNReal.toReal_pos (discreteGaussian_apply_pos hσ ν z).ne' hq_top
  set t : ℝ := ((μ : ℝ) - ν) * ((z : ℝ) - ((μ : ℝ) + ν) / 2) / σ ^ 2
  have hratio : (P z).toReal / (Q z).toReal = Real.exp t := by
    have hZ : 0 < ∑' y : ℤ, Real.exp (-(y : ℝ) ^ 2 / (2 * σ ^ 2)) := by
      simpa only [sub_zero] using discreteGaussian_norm_pos hσ 0
    rw [discreteGaussian_apply, discreteGaussian_apply,
      discreteGaussian_norm_eq_zero σ μ, discreteGaussian_norm_eq_zero σ ν,
      ← ENNReal.ofReal_div_of_pos hZ, ← ENNReal.ofReal_div_of_pos hZ,
      ENNReal.toReal_ofReal (div_nonneg (Real.exp_pos _).le hZ.le),
      ENNReal.toReal_ofReal (div_nonneg (Real.exp_pos _).le hZ.le),
      div_div_div_cancel_right₀ hZ.ne', ← Real.exp_sub]
    congr 1
    dsimp only [t]
    field_simp [hσ.ne']
    ring
  set ψt : ℝ := Real.cosh ((α - 1 / 2) * t) / Real.cosh ((1 / 2) * t)
  have hreal : (P z).toReal * ((P z).toReal / (Q z).toReal) ^ (α - 1) +
      (Q z).toReal * ((Q z).toReal / (P z).toReal) ^ (α - 1) =
      ψt * ((P z).toReal + (Q z).toReal) := by
    have hp_eq : (P z).toReal = (Q z).toReal * Real.exp t := by
      rw [mul_comm]
      exact (div_eq_iff hqR.ne').mp hratio
    have hq_div : (Q z).toReal / (P z).toReal = Real.exp (-t) := by
      rw [hp_eq, Real.exp_neg]
      field_simp [hqR.ne', (Real.exp_pos t).ne']
    rw [hratio, hq_div, hp_eq, ← Real.exp_mul, ← Real.exp_mul]
    have hnum : Real.exp t * Real.exp (t * (α - 1)) + Real.exp (-t * (α - 1)) =
        Real.exp (t / 2) * (2 * Real.cosh ((α - 1 / 2) * t)) := by
      rw [Real.cosh_eq, mul_div_cancel₀ _ two_ne_zero, mul_add, ← Real.exp_add, ← Real.exp_add,
        ← Real.exp_add]
      congr 2 <;> ring
    have hden : Real.exp t + 1 = Real.exp (t / 2) * (2 * Real.cosh ((1 / 2) * t)) := by
      rw [Real.cosh_eq, mul_div_cancel₀ _ two_ne_zero, mul_add, ← Real.exp_add, ← Real.exp_add]
      norm_num [show t / 2 + 1 / 2 * t = t by ring, show t / 2 + -(1 / 2 * t) = 0 by ring]
    dsimp only [ψt]
    rw [mul_assoc, ← mul_add, hnum,
      show (Q z).toReal * Real.exp t + (Q z).toReal = (Q z).toReal * (Real.exp t + 1) by ring, hden]
    field_simp [(Real.cosh_pos _).ne']
  have hpt_eq : P z * (P z / Q z) ^ (α - 1) + Q z * (Q z / P z) ^ (α - 1) =
      ENNReal.ofReal ψt * (P z + Q z) := by
    rw [← ENNReal.ofReal_toReal hp_top, ← ENNReal.ofReal_toReal hq_top,
      ← ENNReal.ofReal_div_of_pos hqR, ← ENNReal.ofReal_div_of_pos hpR,
      ENNReal.ofReal_rpow_of_pos (div_pos hpR hqR),
      ENNReal.ofReal_rpow_of_pos (div_pos hqR hpR),
      ← ENNReal.ofReal_mul hpR.le, ← ENNReal.ofReal_mul hqR.le,
      ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add hpR.le hqR.le,
      ← ENNReal.ofReal_mul (div_nonneg (Real.cosh_pos _).le (Real.cosh_pos _).le), hreal]
  rw [hpt_eq]
  have ht_abs : |t| = |(μ : ℝ) - ν| * |(z : ℝ) - ((μ : ℝ) + ν) / 2| / σ ^ 2 := by
    dsimp only [t]
    rw [abs_div, abs_mul, abs_of_pos (sq_pos_of_pos hσ)]
  have hba : |(1 / 2 : ℝ)| ≤ |α - 1 / 2| := by
    rw [abs_of_nonneg (by norm_num), abs_of_nonneg (by linarith)]
    linarith
  refine ⟨fun hz => ?_, fun hz => ?_⟩
  · refine mul_le_mul_left (ENNReal.ofReal_le_ofReal
      (Cslib.ForMathlib.Real.cosh_mul_div_cosh_le hba ?_)) _
    rw [abs_of_nonneg (show 0 ≤ tR by positivity), ht_abs]
    dsimp only [tR]
    gcongr
  · refine mul_le_mul_left (ENNReal.ofReal_le_ofReal
      (Cslib.ForMathlib.Real.cosh_mul_div_cosh_le hba ?_)) _
    rw [abs_of_nonneg (show 0 ≤ tR by positivity), ht_abs]
    dsimp only [tR]
    have hz' : R ≤ |(z : ℝ) - ((μ : ℝ) + ν) / 2| := hz.le
    gcongr

/-- **Rényi moment contraction under midpoint-symmetric truncation:** for any scale `σ > 0`,
finite order `1 < α`, integer centers `μ, ν : ℤ`, and truncation radius `R : ℝ` with nonempty
midpoint-symmetric window `I = {z : ℤ | |z - (μ + ν) / 2| ≤ R}`, conditioning `N_ℤ(μ, σ²)` and
`N_ℤ(ν, σ²)` on `I` cannot increase the order-`α` Rényi moment:
`M_α(N_ℤ(μ, σ²)|_I ‖ N_ℤ(ν, σ²)|_I) ≤ M_α(N_ℤ(μ, σ²) ‖ N_ℤ(ν, σ²))`. -/
theorem renyiMoment_filter_discreteGaussian_le {σ α R : ℝ} (hσ : 0 < σ) (hα : 1 < α) (μ ν : ℤ)
    (hI : ∃ z ∈ {z : ℤ | |(z : ℝ) - ((μ : ℝ) + ν) / 2| ≤ R},
      z ∈ (discreteGaussian σ hσ μ).support)
    (hI' : ∃ z ∈ {z : ℤ | |(z : ℝ) - ((μ : ℝ) + ν) / 2| ≤ R},
      z ∈ (discreteGaussian σ hσ ν).support) :
    Probability.renyiMoment α
        ((discreteGaussian σ hσ μ).filter {z : ℤ | |(z : ℝ) - ((μ : ℝ) + ν) / 2| ≤ R} hI)
        ((discreteGaussian σ hσ ν).filter {z : ℤ | |(z : ℝ) - ((μ : ℝ) + ν) / 2| ≤ R} hI') ≤
      Probability.renyiMoment α (discreteGaussian σ hσ μ) (discreteGaussian σ hσ ν) := by
  have ⟨_, hz₀, _⟩ := hI
  have hR : 0 ≤ R := (abs_nonneg _).trans hz₀
  let τ : ℤ ≃ ℤ := Equiv.subLeft (μ + ν)
  have hPQτ (z : ℤ) : discreteGaussian σ hσ μ (τ z) = discreteGaussian σ hσ ν z := by
    rw [discreteGaussian_apply, discreteGaussian_apply,
      discreteGaussian_norm_eq_zero σ μ, discreteGaussian_norm_eq_zero σ ν]
    congr 3
    rw [show τ z = μ + ν - z from rfl]
    push_cast
    ring
  have hQPτ (z : ℤ) : discreteGaussian σ hσ ν (τ z) = discreteGaussian σ hσ μ z := by
    simpa only [τ, Equiv.subLeft_apply, sub_sub_cancel] using (hPQτ (τ z)).symm
  have hτI (z : ℤ) :
      τ z ∈ {z : ℤ | |(z : ℝ) - ((μ : ℝ) + ν) / 2| ≤ R} ↔
        z ∈ {z : ℤ | |(z : ℝ) - ((μ : ℝ) + ν) / 2| ≤ R} := by
    simp only [τ, Equiv.subLeft_apply, Set.mem_ofPred_eq, Int.cast_sub, Int.cast_add]
    rw [show ((μ : ℝ) + ν - z) - ((μ : ℝ) + ν) / 2 = -((z : ℝ) - ((μ : ℝ) + ν) / 2) by ring,
      abs_neg]
  set tR := |(μ : ℝ) - ν| * R / σ ^ 2
  set C := ENNReal.ofReal (Real.cosh ((α - 1 / 2) * tR) / Real.cosh ((1 / 2) * tR))
  exact Probability.PMF.renyiMoment_filter_le_of_equiv_threshold
    (discreteGaussian σ hσ μ) (discreteGaussian σ hσ ν) τ hPQτ hQPτ hτI hI hI' C
    (fun z hz => (discreteGaussian_symm_moment_pointwise hσ hα μ ν z hR).1 hz)
    (fun z hz => (discreteGaussian_symm_moment_pointwise hσ hα μ ν z hR).2 (not_le.mp hz))

/-- **Rényi divergence contraction under midpoint-symmetric truncation:** for any scale `σ > 0`,
finite order `1 < α`, integer centers `μ, ν : ℤ`, and truncation radius `R : ℝ` with nonempty
midpoint-symmetric window `I = {z : ℤ | |z - (μ + ν) / 2| ≤ R}`, conditioning `N_ℤ(μ, σ²)` and
`N_ℤ(ν, σ²)` on `I` cannot increase the order-`α` Rényi divergence:
`D_α(N_ℤ(μ, σ²)|_I ‖ N_ℤ(ν, σ²)|_I) ≤ D_α(N_ℤ(μ, σ²) ‖ N_ℤ(ν, σ²))`. -/
theorem renyiDiv_filter_discreteGaussian_le {σ α R : ℝ} (hσ : 0 < σ) (hα : 1 < α) (μ ν : ℤ)
    (hI : ∃ z ∈ {z : ℤ | |(z : ℝ) - ((μ : ℝ) + ν) / 2| ≤ R},
      z ∈ (discreteGaussian σ hσ μ).support)
    (hI' : ∃ z ∈ {z : ℤ | |(z : ℝ) - ((μ : ℝ) + ν) / 2| ≤ R},
      z ∈ (discreteGaussian σ hσ ν).support) :
    Probability.PMF.renyiDiv α
        ((discreteGaussian σ hσ μ).filter {z : ℤ | |(z : ℝ) - ((μ : ℝ) + ν) / 2| ≤ R} hI)
        ((discreteGaussian σ hσ ν).filter {z : ℤ | |(z : ℝ) - ((μ : ℝ) + ν) / 2| ≤ R} hI') ≤
      Probability.PMF.renyiDiv α (discreteGaussian σ hσ μ) (discreteGaussian σ hσ ν) := by
  have hmom := renyiMoment_filter_discreteGaussian_le hσ hα μ ν hI hI'
  have hfin : Probability.renyiMoment α (discreteGaussian σ hσ μ) (discreteGaussian σ hσ ν) ≠ ⊤ :=
    fun htop => ENNReal.ofReal_ne_top (top_unique
      ((Probability.PMF.renyiDiv_eq_top_iff α _ _).mpr htop ▸
        renyiDiv_discreteGaussian_int_le hσ hα μ ν))
  have hfin' := ne_top_of_le_ne_top hfin hmom
  rw [Probability.PMF.renyiDiv_of_ne_top hfin', Probability.PMF.renyiDiv_of_ne_top hfin]
  refine ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right ?_ (sub_pos.mpr hα).le)
  have h1R : 1 ≤ (Probability.renyiMoment α
      ((discreteGaussian σ hσ μ).filter _ hI) ((discreteGaussian σ hσ ν).filter _ hI')).toReal := by
    simpa only [ENNReal.toReal_one] using
      (ENNReal.toReal_le_toReal ENNReal.one_ne_top hfin').mpr
        (Probability.PMF.one_le_renyiMoment hα _ _)
  exact Real.log_le_log (lt_of_lt_of_le zero_lt_one h1R)
    ((ENNReal.toReal_le_toReal hfin' hfin).mpr hmom)

end TruncationRenyi

section ApproxZCDPBridge

/-- **TV-slack transfer from ideal discrete Gaussian to `ApproxZeroConcentratedDP`:**
if an arbitrary mechanism `M : D → PMF ℤ` is within statistical distance `η` of
`discreteGaussian σ hσ (q x)` for every `x` (`σ > 0`), where `q : D → ℤ` has sensitivity `Δ`
relative to `Adj`, then for every cutoff radius `R ≥ Δ / 2`, `M` satisfies
`ApproxZeroConcentratedDP` with the exact ideal zCDP budget `Δ² / (2 σ²)` and failure slack
`ofReal (2 exp (-(R - Δ / 2)² / (2 σ²))) + ofReal (Z_σ · exp ((R + Δ / 2)² / (2 σ²))) * η`,
where `Z_σ = ∑' z : ℤ, exp (-z² / (2 σ²))`. -/
theorem approxZeroConcentratedDP_of_closeTo_discreteGaussian {D : Type*} {Adj : D → D → Prop}
    {q : D → ℤ} {M : D → PMF ℤ} {σ Δ R : ℝ} {η : ℝ≥0∞} (hσ : 0 < σ)
    (hq : Sensitivity Adj (fun x => (q x : ℝ)) Δ) (hR : Δ / 2 ≤ R)
    (hclose : ∀ x, Probability.CloseTo (M x) (discreteGaussian σ hσ (q x)) η) :
    ApproxZeroConcentratedDP Adj M (Δ ^ 2 / (2 * σ ^ 2))
      (ENNReal.ofReal (2 * Real.exp (-(R - Δ / 2) ^ 2 / (2 * σ ^ 2))) +
        ENNReal.ofReal
          ((∑' z : ℤ, Real.exp (-(z : ℝ) ^ 2 / (2 * σ ^ 2))) *
            Real.exp ((R + Δ / 2) ^ 2 / (2 * σ ^ 2))) * η) := by
  refine ⟨by positivity, fun x y hxy => ?_⟩
  set I : Set ℤ := {z : ℤ | |(z : ℝ) - ((q x : ℝ) + q y) / 2| ≤ R}
  have hΔxy : |(q x : ℝ) - q y| ≤ Δ := hq hxy
  have hZ : 0 < ∑' z : ℤ, Real.exp (-(z : ℝ) ^ 2 / (2 * σ ^ 2)) := by
    simpa only [sub_zero] using discreteGaussian_norm_pos hσ 0
  set pMin : ℝ≥0∞ := ENNReal.ofReal
    (Real.exp (-(R + Δ / 2) ^ 2 / (2 * σ ^ 2)) / ∑' z : ℤ, Real.exp (-(z : ℝ) ^ 2 / (2 * σ ^ 2)))
  have hpMin_inv : pMin⁻¹ = ENNReal.ofReal ((∑' z : ℤ, Real.exp (-(z : ℝ) ^ 2 / (2 * σ ^ 2))) *
      Real.exp ((R + Δ / 2) ^ 2 / (2 * σ ^ 2))) := by
    rw [← ENNReal.ofReal_inv_of_pos (div_pos (Real.exp_pos _) hZ)]
    congr 1
    rw [inv_div, div_eq_mul_inv, ← Real.exp_neg, neg_div, neg_neg]
  have hside (u v : D) (huv : |(q u : ℝ) - q v| ≤ Δ) :
      let J : Set ℤ := {z : ℤ | |(z : ℝ) - ((q u : ℝ) + q v) / 2| ≤ R}
      ∃ hJ : ∃ z ∈ J, z ∈ (discreteGaussian σ hσ (q u)).support,
        ∀ z, (1 - (ENNReal.ofReal (2 * Real.exp (-(R - Δ / 2) ^ 2 / (2 * σ ^ 2))) +
            pMin⁻¹ * η)) * ((discreteGaussian σ hσ (q u)).filter J hJ) z ≤ M u z := by
    intro J
    have hmid (z : ℤ) : (z : ℝ) - ((q u : ℝ) + q v) / 2 =
        ((z : ℝ) - q u) + ((q u : ℝ) - q v) / 2 := by ring
    have hhalf : |((q u : ℝ) - q v) / 2| ≤ Δ / 2 := by
      rw [abs_div, abs_of_pos (a := (2 : ℝ)) two_pos]
      linarith
    have hJ : ∃ z ∈ J, z ∈ (discreteGaussian σ hσ (q u)).support :=
      ⟨q u, by simpa only [J, Set.mem_ofPred_eq, hmid, sub_self, zero_add] using hhalf.trans hR,
        (PMF.mem_support_iff _ _).mpr (discreteGaussian_apply_pos hσ (q u) (q u)).ne'⟩
    refine ⟨hJ, ApproxZeroConcentratedDP.one_sub_add_mul_filter_le_of_closeTo hJ ?_ ?_ (hclose u)⟩
    · rw [← addNoise_discreteGaussian q hσ u]
      refine (MeasureTheory.measure_mono fun z hz => ?_).trans
        (addNoise_discreteGaussian_toOuterMeasure_abs_sub_le q hσ (sub_nonneg.mpr hR) u)
      simp only [J, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hz
      simp only [Set.mem_ofPred_eq, Int.cast_sub]
      linarith [hmid z ▸ abs_add_le ((z : ℝ) - q u) (((q u : ℝ) - q v) / 2)]
    · intro z hz
      rw [discreteGaussian_apply, discreteGaussian_norm_eq_zero, ← ENNReal.ofReal_div_of_pos hZ]
      refine ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (Real.exp_le_exp.mpr ?_) hZ.le)
      have hdist : |(z : ℝ) - q u| ≤ R + Δ / 2 := by
        have htri := abs_sub ((z : ℝ) - ((q u : ℝ) + q v) / 2) (((q u : ℝ) - q v) / 2)
        rw [show ((z : ℝ) - ((q u : ℝ) + q v) / 2) - ((q u : ℝ) - q v) / 2 = (z : ℝ) - q u by ring]
          at htri
        linarith [show |(z : ℝ) - ((q u : ℝ) + q v) / 2| ≤ R from hz]
      have hsq : ((z : ℝ) - q u) ^ 2 ≤ (R + Δ / 2) ^ 2 :=
        sq_abs ((z : ℝ) - q u) ▸ pow_le_pow_left₀ (abs_nonneg _) hdist 2
      rw [neg_div, neg_div]
      exact neg_le_neg (div_le_div_of_nonneg_right hsq (by positivity))
  obtain ⟨hIx, hdomx⟩ := hside x y hΔxy
  obtain ⟨hIy', hdomy'⟩ := hside y x (abs_sub_comm (q y : ℝ) (q x : ℝ) ▸ hΔxy)
  have hIcomm : {z : ℤ | |(z : ℝ) - ((q y : ℝ) + q x) / 2| ≤ R} = I := by
    ext z
    simp only [I, Set.mem_ofPred_eq, add_comm (q y : ℝ) (q x : ℝ)]
  have hIy : ∃ z ∈ I, z ∈ (discreteGaussian σ hσ (q y)).support := hIcomm ▸ hIy'
  refine ⟨(discreteGaussian σ hσ (q x)).filter I hIx,
    (discreteGaussian σ hσ (q y)).filter I hIy,
    fun z => hpMin_inv ▸ hdomx z,
    fun z => hpMin_inv ▸ (by simpa only [hIcomm] using hdomy' z), fun α hα => ?_⟩
  have hsq : ((q x : ℝ) - q y) ^ 2 ≤ Δ ^ 2 :=
    sq_abs ((q x : ℝ) - q y) ▸ pow_le_pow_left₀ (abs_nonneg _) hΔxy 2
  have hα0 : 0 ≤ α := (zero_lt_one.trans hα).le
  have hbound : ENNReal.ofReal (((q x : ℝ) - q y) ^ 2 / (2 * σ ^ 2) * α) ≤
      ENNReal.ofReal (Δ ^ 2 / (2 * σ ^ 2) * α) := ENNReal.ofReal_le_ofReal (by gcongr)
  refine ⟨(renyiDiv_filter_discreteGaussian_le hσ hα (q x) (q y) hIx hIy).trans
      ((renyiDiv_discreteGaussian_int_le hσ hα (q x) (q y)).trans hbound), ?_⟩
  simpa only [hIcomm] using
    (renyiDiv_filter_discreteGaussian_le hσ hα (q y) (q x) hIy' (hIcomm.symm ▸ hIx)).trans
      ((renyiDiv_discreteGaussian_int_le hσ hα (q y) (q x)).trans
        (by simpa only [show ((q y : ℝ) - q x) ^ 2 = ((q x : ℝ) - q y) ^ 2 by ring] using hbound))

/-- Explicit approximate-zCDP failure slack for `computableDiscreteGaussian` at cutoff radius `R`,
combining the sub-Gaussian tail outside `[-R, R]` with the pointwise TV-slack inflation inside
`[-R, R]` (using the 1-D Gaussian mass bound `Z ≤ (3 / 2) √sSq` for `1 ≤ sSq`). -/
@[expose] noncomputable def sampleZApproxZCDPDelta (sSq : ℚ) (Δ R : ℝ)
    (tail prec maxTrials : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (2 * Real.exp (-Real.pi * (R - Δ / 2) ^ 2 / (sSq : ℝ))) +
    ENNReal.ofReal
      ((3 / 2) * Real.sqrt (sSq : ℝ) *
        Real.exp (Real.pi * (R + Δ / 2) ^ 2 / (sSq : ℝ)) *
        sampleZTVSlack tail prec maxTrials)

private theorem discreteGaussian_norm_le_three_halves_sqrt {sSq : ℚ} (hsSq : (1 : ℚ) ≤ sSq) :
    (∑' z : ℤ,
        Real.exp (-(z : ℝ) ^ 2 /
          (2 * (Real.sqrt (sSq : ℝ) / Real.sqrt (2 * Real.pi)) ^ 2))) ≤
      (3 / 2) * Real.sqrt (sSq : ℝ) := by
  have hs1 : 1 ≤ Real.sqrt (sSq : ℝ) := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt (by exact_mod_cast hsSq : (1 : ℝ) ≤ sSq)
  have hIcc := (ZLattice.gaussianMass_mem_Icc_of_dual_mass_le ZLattice.intLatticeReal
    (Real.sqrt (sSq : ℝ)) (zero_lt_one.trans_le hs1) (1 / 2)
    (Cslib.ForMathlib.ZLattice.gaussianMass_dual_intLatticeReal_sub_one_le_half hs1) 0).2
  rw [Module.finrank_self, pow_one, ZLattice.covolume_intLatticeReal, div_one] at hIcc
  have hZ : (∑' z : ℤ, Real.exp (-(z : ℝ) ^ 2 /
      (2 * (Real.sqrt (sSq : ℝ) / Real.sqrt (2 * Real.pi)) ^ 2))) =
      ZLattice.gaussianMass ZLattice.intLatticeReal (Real.sqrt (sSq : ℝ)) 0 := by
    have h0 := discreteGaussian_norm_eq_gaussianMass
      (Real.sqrt (sSq : ℝ) / Real.sqrt (2 * Real.pi)) 0
    rw [div_mul_cancel₀ _ (Real.sqrt_pos.mpr (by positivity)).ne'] at h0
    simpa only [sub_zero] using h0
  linarith

/-- **Sharper `(ε, δ)`-DP for `computableDiscreteGaussian` via CKS20 Theorem 7:**
for `1 ≤ sSq`, `8 * (2 * tail + 6) ≤ 2 ^ prec`, positive integer sensitivity `Δ : ℕ`, and any
`ε : ℝ`, `computableDiscreteGaussian` satisfies
`(ε, discreteGaussianDelta (√sSq / √(2 π)) _ Δ hΔ ε + (1 + exp ε) · sampleZTVSlack)`-DP,
tightening `differentiallyPrivate_computableDiscreteGaussian`. -/
theorem differentiallyPrivate_exact_computableDiscreteGaussian {D : Type*} {Adj : D → D → Prop}
    {q : D → ℤ} {Δ : ℕ} (hΔ : 0 < Δ) {sSq : ℚ} {tail prec : ℕ} (maxTrials : ℕ)
    (hsSq : (1 : ℚ) ≤ sSq) (hprec : 8 * (2 * tail + 6) ≤ 2 ^ prec)
    (hq : Sensitivity Adj (fun x => (q x : ℝ)) (Δ : ℝ)) (ε : ℝ) :
    DifferentiallyPrivate Adj
      (fun x => ProbComp.eval (computableDiscreteGaussian q sSq tail prec maxTrials x))
      ε
      (discreteGaussianDelta (Real.sqrt (sSq : ℝ) / Real.sqrt (2 * Real.pi))
          (div_pos (Real.sqrt_pos.mpr (by exact_mod_cast zero_lt_one.trans_le hsSq))
            (Real.sqrt_pos.mpr (by positivity)))
          Δ hΔ ε +
        (1 + ENNReal.ofReal (Real.exp ε)) *
          ENNReal.ofReal (sampleZTVSlack tail prec maxTrials)) := by
  have hσ : 0 < Real.sqrt (sSq : ℝ) / Real.sqrt (2 * Real.pi) :=
    div_pos (Real.sqrt_pos.mpr (by exact_mod_cast zero_lt_one.trans_le hsSq))
      (Real.sqrt_pos.mpr (by positivity))
  refine (differentiallyPrivate_addNoise_discreteGaussian_exact hσ hΔ hq ε).of_closeTo fun x => ?_
  rw [addNoise_discreteGaussian q hσ x, show discreteGaussian _ hσ (q x : ℝ) =
      ZLattice.discreteGaussianInt (Real.sqrt (sSq : ℝ))
        (Real.sqrt_pos.mpr (by exact_mod_cast zero_lt_one.trans_le hsSq)) (q x : ℝ) by
    rw [discreteGaussian_eq_discreteGaussianInt]
    congr 1
    exact div_mul_cancel₀ _ (Real.sqrt_pos.mpr (by positivity)).ne']
  exact closeTo_eval_computableDiscreteGaussian q maxTrials hsSq hprec x

/-- **Approximate-zCDP bridge for `computableDiscreteGaussian`:**
for `1 ≤ sSq`, `8 * (2 * tail + 6) ≤ 2 ^ prec`, a query `q : D → ℤ` of sensitivity `Δ` relative
to `Adj`, and any cutoff radius `R ≥ Δ / 2`, `computableDiscreteGaussian` satisfies
`ApproxZeroConcentratedDP` with the exact ideal zCDP parameter `ρ = π Δ² / sSq` and failure slack
`sampleZApproxZCDPDelta sSq Δ R tail prec maxTrials`. -/
theorem approxZeroConcentratedDP_computableDiscreteGaussian {D : Type*} {Adj : D → D → Prop}
    {q : D → ℤ} {Δ R : ℝ} {sSq : ℚ} {tail prec : ℕ} (maxTrials : ℕ)
    (hsSq : (1 : ℚ) ≤ sSq) (hprec : 8 * (2 * tail + 6) ≤ 2 ^ prec)
    (hq : Sensitivity Adj (fun x => (q x : ℝ)) Δ) (hR : Δ / 2 ≤ R) :
    ApproxZeroConcentratedDP Adj
      (fun x => ProbComp.eval (computableDiscreteGaussian q sSq tail prec maxTrials x))
      (Real.pi * Δ ^ 2 / (sSq : ℝ))
      (sampleZApproxZCDPDelta sSq Δ R tail prec maxTrials) := by
  have hsSqR : (0 : ℝ) < (sSq : ℝ) := by exact_mod_cast zero_lt_one.trans_le hsSq
  have hσ : 0 < Real.sqrt (sSq : ℝ) / Real.sqrt (2 * Real.pi) :=
    div_pos (Real.sqrt_pos.mpr hsSqR) (Real.sqrt_pos.mpr (by positivity))
  have h2σ : 2 * (Real.sqrt (sSq : ℝ) / Real.sqrt (2 * Real.pi)) ^ 2 = (sSq : ℝ) / Real.pi := by
    rw [div_pow, Real.sq_sqrt hsSqR.le, Real.sq_sqrt (by positivity)]
    field_simp [Real.pi_pos.ne']
  have hclose (x : D) :
      Probability.CloseTo
        (ProbComp.eval (computableDiscreteGaussian q sSq tail prec maxTrials x))
        (discreteGaussian (Real.sqrt (sSq : ℝ) / Real.sqrt (2 * Real.pi)) hσ (q x))
        (ENNReal.ofReal (sampleZTVSlack tail prec maxTrials)) := by
    rw [show discreteGaussian _ hσ (q x : ℝ) =
        ZLattice.discreteGaussianInt (Real.sqrt (sSq : ℝ))
          (Real.sqrt_pos.mpr hsSqR) (q x : ℝ) by
      rw [discreteGaussian_eq_discreteGaussianInt]
      congr 1
      exact div_mul_cancel₀ _ (Real.sqrt_pos.mpr (by positivity)).ne']
    exact closeTo_eval_computableDiscreteGaussian q maxTrials hsSq hprec x
  have hbase := approxZeroConcentratedDP_of_closeTo_discreteGaussian hσ hq hR hclose
  have hρ : Δ ^ 2 / (2 * (Real.sqrt (sSq : ℝ) / Real.sqrt (2 * Real.pi)) ^ 2) =
      Real.pi * Δ ^ 2 / (sSq : ℝ) := by
    rw [h2σ]
    field_simp [hsSqR.ne', Real.pi_pos.ne']
  have hδ : ENNReal.ofReal (2 * Real.exp (-(R - Δ / 2) ^ 2 /
        (2 * (Real.sqrt (sSq : ℝ) / Real.sqrt (2 * Real.pi)) ^ 2))) +
      ENNReal.ofReal
        ((∑' z : ℤ, Real.exp (-(z : ℝ) ^ 2 /
            (2 * (Real.sqrt (sSq : ℝ) / Real.sqrt (2 * Real.pi)) ^ 2))) *
          Real.exp ((R + Δ / 2) ^ 2 /
            (2 * (Real.sqrt (sSq : ℝ) / Real.sqrt (2 * Real.pi)) ^ 2))) *
        ENNReal.ofReal (sampleZTVSlack tail prec maxTrials) ≤
      sampleZApproxZCDPDelta sSq Δ R tail prec maxTrials := by
    unfold sampleZApproxZCDPDelta
    have hZ_le := discreteGaussian_norm_le_three_halves_sqrt hsSq
    have hexp1 : -(R - Δ / 2) ^ 2 /
        (2 * (Real.sqrt (sSq : ℝ) / Real.sqrt (2 * Real.pi)) ^ 2) =
        -Real.pi * (R - Δ / 2) ^ 2 / (sSq : ℝ) := by
      rw [h2σ]
      field_simp [hsSqR.ne', Real.pi_pos.ne']
    have hexp2 : (R + Δ / 2) ^ 2 /
        (2 * (Real.sqrt (sSq : ℝ) / Real.sqrt (2 * Real.pi)) ^ 2) =
        Real.pi * (R + Δ / 2) ^ 2 / (sSq : ℝ) := by
      rw [h2σ]
      field_simp [hsSqR.ne', Real.pi_pos.ne']
    have hZ_pos : 0 ≤ ∑' z : ℤ, Real.exp (-(z : ℝ) ^ 2 /
        (2 * (Real.sqrt (sSq : ℝ) / Real.sqrt (2 * Real.pi)) ^ 2)) := by
      have := discreteGaussian_norm_pos hσ 0
      simpa only [sub_zero] using this.le
    rw [hexp1, hexp2, ← ENNReal.ofReal_mul (mul_nonneg hZ_pos (Real.exp_pos _).le)]
    gcongr
    have htv0 := sampleZTVSlack_nonneg tail prec maxTrials
    gcongr
  rw [hρ] at hbase
  exact hbase.mono le_rfl hδ

/-- **Multi-round adaptive sequential composition of `computableDiscreteGaussian` in
`ApproxZeroConcentratedDP`:** composing `k` adaptive rounds of `computableDiscreteGaussian` with
history-dependent queries `q history` of sensitivity `Δ i` and parameters
`(sSq i, tail i, prec i, maxTrials i)` satisfying `1 ≤ sSq i`, `8 * (2 * tail i + 6) ≤ 2 ^ prec i`,
and `Δ i / 2 ≤ R i` yields `(∑ i < k, π (Δ i)² / sSq i, 1 - ∏ i < k, (1 - δ i))`-approximate
zCDP, with additive zCDP budgets and multiplicative survival failure. -/
theorem approxZeroConcentratedDP_adaptiveComposition_computableDiscreteGaussian {D : Type*}
    {Adj : D → D → Prop} {q : List ℤ → D → ℤ} {sSq : ℕ → ℚ} {Δ R : ℕ → ℝ}
    {tail prec maxTrials : ℕ → ℕ} (k : ℕ)
    (hsSq : ∀ i < k, (1 : ℚ) ≤ sSq i)
    (hprec : ∀ i < k, 8 * (2 * tail i + 6) ≤ 2 ^ prec i)
    (hq : ∀ history : List ℤ, history.length < k →
      Sensitivity Adj (fun x => (q history x : ℝ)) (Δ history.length))
    (hR : ∀ i < k, Δ i / 2 ≤ R i) :
    ApproxZeroConcentratedDP Adj
      (adaptiveComposition
        (fun history x =>
          ProbComp.eval
            (computableDiscreteGaussian (q history) (sSq history.length) (tail history.length)
              (prec history.length) (maxTrials history.length) x)) k)
      (∑ i ∈ Finset.range k, Real.pi * (Δ i) ^ 2 / (sSq i : ℝ))
      (1 - ∏ i ∈ Finset.range k,
        (1 - sampleZApproxZCDPDelta (sSq i) (Δ i) (R i) (tail i) (prec i) (maxTrials i))) :=
  ApproxZeroConcentratedDP.adaptiveComposition k
    (fun i hi => by
      have hs : (0 : ℝ) < (sSq i : ℝ) := by exact_mod_cast zero_lt_one.trans_le (hsSq i hi)
      positivity)
    fun history hlen =>
      approxZeroConcentratedDP_computableDiscreteGaussian (maxTrials history.length)
        (hsSq history.length hlen) (hprec history.length hlen) (hq history hlen)
        (hR history.length hlen)

end ApproxZCDPBridge

/-! ### Non-vacuous adaptive composition witness -/

section Witnesses

-- Non-vacuous `computableDiscreteGaussian` `ApproxZeroConcentratedDP` + genuinely adaptive
-- 2-round composition witness (`q` flips sign based on round-1 output parity; `δ < 1 / 2 < 1`).
private example :
    let q : List ℤ → Bool → ℤ := fun history b =>
      if history.headD 0 % 2 = 0 then (if b then 1 else 0) else (if b then -1 else 0)
    ∃ δ : ℝ≥0∞, δ < 1 / 2 ∧
      ApproxZeroConcentratedDP (fun a b : Bool => a ≠ b)
        (adaptiveComposition
          (fun history x =>
            ProbComp.eval (computableDiscreteGaussian (q history) 4 3 30 3840 x)) 2)
        (Real.pi / 2) δ := by
  intro q
  generalize hm : (3840 : ℕ) = m
  have hcomp := approxZeroConcentratedDP_adaptiveComposition_computableDiscreteGaussian
    (Adj := fun a b : Bool => a ≠ b) (q := q) (sSq := fun _ => 4) (Δ := fun _ => 1)
    (R := fun _ => 5 / 2) (tail := fun _ => 3) (prec := fun _ => 30) (maxTrials := fun _ => m) 2
    (fun _ _ => by norm_num) (fun _ _ => by norm_num)
    (fun _ history a b hab => by
      dsimp only [q]
      split_ifs <;> cases a <;> cases b <;> simp at hab ⊢)
    (fun _ _ => by norm_num)
  rw [show (∑ _i ∈ Finset.range 2, Real.pi * (1 : ℝ) ^ 2 / ((4 : ℚ) : ℝ)) = Real.pi / 2 by
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Rat.cast_ofNat]
    ring] at hcomp
  refine ⟨_, ?_, hcomp⟩
  have hexp_pow (x c b : ℝ) (n : ℕ) (hb : Real.exp c ≤ b) (hx : x ≤ (n : ℝ) * c) :
      Real.exp x ≤ b ^ n :=
    ((Real.exp_le_exp.mpr hx).trans_eq (Real.exp_natCast_mul n c)).trans
      (pow_le_pow_left₀ (Real.exp_pos _).le hb n)
  have hδ1_lt : sampleZApproxZCDPDelta 4 1 (5 / 2) 3 30 m < ENNReal.ofReal (1 / 4) := by
    unfold sampleZApproxZCDPDelta
    rw [show ((4 : ℚ) : ℝ) = 4 by norm_num]
    have ht1 : Real.exp (-Real.pi * (5 / 2 - 1 / 2) ^ 2 / 4) ≤ (2 / 5 : ℝ) ^ 3 :=
      hexp_pow _ (-1) (2 / 5) 3 (by linarith [Real.exp_neg_one_lt_d9])
        (by linarith [Real.pi_gt_three, (Nat.cast_ofNat : ((3 : ℕ) : ℝ) = 3)])
    have htv_le : sampleZTVSlack 3 30 m ≤ 2 / (2 : ℝ) ^ 20 := by
      unfold sampleZTVSlack
      rw [show ((3 : ℕ) : ℝ) = 3 by norm_num]
      have hrej : (1 - 1 / (16 * (2 * (3 : ℝ) + 6))) ^ m ≤ (1 / 2 : ℝ) ^ 20 := by
        refine (pow_le_pow_left₀ (b := Real.exp (-(1 / 192))) (by norm_num)
          (by linarith [Real.add_one_le_exp (-(1 / 192 : ℝ))]) m).trans ?_
        rw [← Real.exp_natCast_mul]
        exact hexp_pow _ (-1) (1 / 2) 20 (by linarith [Real.exp_neg_one_lt_d9]) (hm ▸ by norm_num)
      have htail3 : Real.exp (-Real.pi * (3 : ℝ) ^ 2) ≤ (1 / 2 : ℝ) ^ 27 :=
        hexp_pow _ (-1) (1 / 2) 27 (by linarith [Real.exp_neg_one_lt_d9])
          (by linarith [Real.pi_gt_three, (Nat.cast_ofNat : ((27 : ℕ) : ℝ) = 27)])
      linarith
    have hcoeff : Real.exp (Real.pi * (5 / 2 + 1 / 2) ^ 2 / 4) ≤ (3 : ℝ) ^ 9 :=
      hexp_pow _ 1 3 9 (by linarith [Real.exp_one_lt_d9])
        (by linarith [Real.pi_lt_four, (Nat.cast_ofNat : ((9 : ℕ) : ℝ) = 9)])
    have htv0 := sampleZTVSlack_nonneg 3 30 m
    have ht2 : (3 / 2) * Real.sqrt 4 * Real.exp (Real.pi * (5 / 2 + 1 / 2) ^ 2 / 4) *
        sampleZTVSlack 3 30 m ≤ 3 * (3 : ℝ) ^ 9 * (2 / (2 : ℝ) ^ 20) := by
      rw [show Real.sqrt 4 = 2 by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)],
        show (3 / 2 : ℝ) * 2 = 3 by norm_num]
      gcongr
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by linarith)
  set d := sampleZApproxZCDPDelta 4 1 (5 / 2) 3 30 m
  have h2le : 1 - ∏ _i ∈ Finset.range 2, (1 - d) ≤ d + d := by
    simp only [Finset.prod_const, Finset.card_range, sq]
    refine tsub_le_iff_left.mpr ((le_tsub_add (a := d) (b := 1)).trans ?_)
    simpa only [add_assoc] using add_le_add
      (((le_mul_of_one_le_left' (a := 1 - d) (le_tsub_add (a := d) (b := 1))).trans_eq
        (add_mul ..)).trans (add_le_add le_rfl (mul_le_of_le_one_right' tsub_le_self))) (le_refl d)
  refine h2le.trans_lt ((ENNReal.add_lt_add hδ1_lt hδ1_lt).trans_eq ?_)
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num),
    show (1 / 4 : ℝ) + 1 / 4 = 1 / 2 by norm_num,
    ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2), ENNReal.ofReal_one, ENNReal.ofReal_ofNat]

end Witnesses

end Cslib.Privacy
