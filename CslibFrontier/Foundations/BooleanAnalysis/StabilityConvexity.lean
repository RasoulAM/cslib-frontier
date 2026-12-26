/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.BooleanAnalysis.CoordinateOperators
public import CslibFrontier.Foundations.BooleanAnalysis.Noise
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Exp
import CslibFrontier.Foundations.BooleanAnalysis.StableInfluence
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith

/-!
# Derivatives, convexity, and Lipschitz bounds for noise operators and spectral functionals

This file collects four analytic regularity properties of the noise operator `T_ρ`, the noise
stability `Stab_ρ[f]`, and nonnegative quadratic spectral functionals
[O'Donnell, Exercises 2.18, 2.41, 2.46, and 2.48][ODonnell2014]:

* **Laplacian as generator of `T_ρ`** (Exercise 2.18): at `ρ = 1`, the derivative of `ρ ↦ T_ρ f x`
  is `L f x` (`BitString.hasDerivAt_noiseOp_one`), and at `t = 0`, the derivative of
  `t ↦ T_{e^{-t}} f x` is `-L f x` (`BitString.hasDerivAt_noiseOp_exp_neg_zero`).
* **Convexity of `Stab_ρ[f]`** (Exercise 2.41): `ρ ↦ Stab_ρ[f]` is convex on `[0, ∞)` — and hence
  on `[0, 1]` — as a nonnegative linear combination of the convex monomials `ρ ↦ ρ ^ |S|`
  (`BitString.convexOn_noiseStability`).
* **Lipschitz bound for `Stab_ρ[f]`** (Exercise 2.46): for `0 ≤ ρ - ε ≤ ρ < 1`,
  `|Stab_ρ[f] - Stab_{ρ - ε}[f]| ≤ ε / (1 - ρ) * Var[f]` (`BitString.abs_noiseStability_sub_le`),
  proved via the Mean Value Theorem, `BitString.hasDerivAt_noiseStability`, and
  `BitString.mul_totalStableInfluence_le`.
* **Convexity of nonnegative quadratic spectral functionals** (Exercise 2.48): for any weights
  `c : Finset ι → ℝ` with `c S ≥ 0`, the functional `f ↦ ∑ S, c S * f̂(S) ^ 2` is convex on
  `(ι → Bool) → ℝ` (`BitString.convexOn_sum_mul_fourierCoeff_sq`), covering `Var`, `W^k`, `Infᵢ`,
  `I`, `Infᵢ^{(1 - δ)}`, and `Stab_ρ` (`ρ ≥ 0`) via their Fourier sum formulas.

## Main results

* `Cslib.BitString.hasDerivAt_noiseOp_one`, `Cslib.BitString.hasDerivAt_noiseOp_exp_neg_zero`:
  `d/dρ T_ρ f x |_{ρ=1} = L f x` and `d/dt T_{e^{-t}} f x |_{t=0} = -L f x` (Exercise 2.18).
* `Cslib.BitString.convexOn_noiseStability`: convexity of `ρ ↦ Stab_ρ[f]` on `[0, ∞)`
  (Exercise 2.41).
* `Cslib.BitString.abs_noiseStability_sub_le`: Lipschitz bound for `Stab_ρ[f]` on `[0, 1)`
  (Exercise 2.46).
* `Cslib.BitString.convexOn_sum_mul_fourierCoeff_sq`: convexity of `f ↦ ∑ S, c S * f̂(S) ^ 2` for
  nonnegative weights `c` (Exercise 2.48).

## References

* [R. O'Donnell, *Analysis of Boolean Functions*][ODonnell2014]
-/

public section

namespace Cslib.BitString

open Finset
open scoped BigOperators

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Exercise 2.18 (first identity)**: the derivative of `ρ ↦ T_ρ f x` at `ρ = 1` is `L f x`
[O'Donnell, Exercise 2.18][ODonnell2014]. -/
theorem hasDerivAt_noiseOp_one (f : (ι → Bool) → ℝ) (x : ι → Bool) :
    HasDerivAt (fun ρ => noiseOp ρ f x) (laplacian f x) 1 := by
  have hfn : (fun ρ => noiseOp ρ f x) =
      fun ρ => ∑ S, ρ ^ #S * (fourierCoeff f S * chi ℝ S x) :=
    funext fun ρ => by rw [noiseOp_eq_sum]; exact sum_congr rfl fun S _ => by ring
  have hval : ∑ S : Finset ι, (#S : ℝ) * (1 : ℝ) ^ (#S - 1) * (fourierCoeff f S * chi ℝ S x) =
      laplacian f x := by
    rw [← sum_fourierCoeff_mul_chi (laplacian f) x]
    refine sum_congr rfl fun S _ => ?_
    rw [fourierCoeff_laplacian, one_pow, mul_one, mul_assoc]
  rw [hfn, ← hval]
  exact HasDerivAt.fun_sum fun S _ => (hasDerivAt_pow #S 1).mul_const _

/-- **Exercise 2.18 (second identity)**: the derivative of `t ↦ T_{e^{-t}} f x` at `t = 0` is
`-L f x` [O'Donnell, Exercise 2.18][ODonnell2014]. -/
theorem hasDerivAt_noiseOp_exp_neg_zero (f : (ι → Bool) → ℝ) (x : ι → Bool) :
    HasDerivAt (fun t => noiseOp (Real.exp (-t)) f x) (-laplacian f x) 0 := by
  have hexp : HasDerivAt (fun t : ℝ => Real.exp (-t)) (-1) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).neg.exp)
  have h1 : HasDerivAt (fun ρ => noiseOp ρ f x) (laplacian f x) (Real.exp (-0)) := by
    simpa using hasDerivAt_noiseOp_one f x
  simpa [Function.comp_def] using h1.comp (0 : ℝ) hexp

/-- **Exercise 2.41**: `ρ ↦ Stab_ρ[f]` is convex on `[0, ∞)` (and hence on `[0, 1]`), as a
nonnegative combination of the convex monomials `ρ ↦ ρ ^ |S|`
[O'Donnell, Exercise 2.41][ODonnell2014]. -/
theorem convexOn_noiseStability (f : (ι → Bool) → ℝ) :
    ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun ρ => noiseStability ρ f) := by
  refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab => ?_⟩
  simp only [noiseStability_eq_sum, smul_eq_mul, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun S _ => ?_
  have hpow := (convexOn_pow #S).2 hx hy ha hb hab
  simp only [smul_eq_mul] at hpow
  nlinarith [mul_le_mul_of_nonneg_right hpow (sq_nonneg (fourierCoeff f S))]

/-- **Exercise 2.46**: Lipschitz bound for `Stab_ρ[f]` on `[0, 1)`: when `0 ≤ ρ - ε ≤ ρ < 1`,
`|Stab_ρ[f] - Stab_{ρ - ε}[f]| ≤ (ε / (1 - ρ)) · Var[f]`
[O'Donnell, Exercise 2.46][ODonnell2014]. -/
theorem abs_noiseStability_sub_le {ρ ε : ℝ} (h0 : 0 ≤ ρ - ε) (hε : 0 ≤ ε) (h1 : ρ < 1)
    (f : (ι → Bool) → ℝ) :
    |noiseStability ρ f - noiseStability (ρ - ε) f| ≤
      ε / (1 - ρ) * 𝔼 x, (f x - 𝔼 y, f y) ^ 2 := by
  have h1ρ : 0 < 1 - ρ := sub_pos.2 h1
  rcases hε.eq_or_lt with rfl | hεpos
  · simp
  have hlt : ρ - ε < ρ := by linarith
  have hcont : ContinuousOn (fun r => noiseStability r f) (Set.Icc (ρ - ε) ρ) :=
    (fun r _ => (hasDerivAt_noiseStability f r).continuousAt.continuousWithinAt)
  have hderiv : ∀ r ∈ Set.Ioo (ρ - ε) ρ,
      HasDerivAt (fun r => noiseStability r f) (totalStableInfluence r f) r :=
    fun r _ => hasDerivAt_noiseStability f r
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun r => noiseStability r f)
    (fun r => totalStableInfluence r f) hlt hcont hderiv
  have hc0 : 0 ≤ c := by linarith [hc.1]
  have hmono : totalStableInfluence c f ≤ totalStableInfluence ρ f := by
    rw [totalStableInfluence_eq_sum, totalStableInfluence_eq_sum]
    exact sum_le_sum fun S _ =>
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hc0 hc.2.le _) (Nat.cast_nonneg _))
        (sq_nonneg _)
  have hnonneg : 0 ≤ totalStableInfluence c f := totalStableInfluence_nonneg hc0 f
  have hcap : (1 - ρ) * totalStableInfluence ρ f ≤ 𝔼 x, (f x - 𝔼 y, f y) ^ 2 := by
    have h := mul_totalStableInfluence_le (δ := 1 - ρ) h1ρ.le (by linarith) f
    simpa [sub_sub_cancel] using h
  have hdiff : noiseStability ρ f - noiseStability (ρ - ε) f =
      ε * totalStableInfluence c f := by
    have hsub : ρ - (ρ - ε) = ε := by ring
    rw [hsub] at hslope
    linarith [(eq_div_iff hεpos.ne').1 hslope]
  rw [hdiff, abs_of_nonneg (mul_nonneg hε hnonneg), div_mul_eq_mul_div, le_div_iff₀ h1ρ]
  nlinarith [mul_le_mul_of_nonneg_left hmono hε]

/-- **Exercise 2.48**: every nonnegative quadratic spectral functional
`F[f] = ∑_S c_S f̂(S) ^ 2` (`c_S ≥ 0`) is convex on `(ι → Bool) → ℝ`
[O'Donnell, Exercise 2.48][ODonnell2014]. -/
theorem convexOn_sum_mul_fourierCoeff_sq {c : Finset ι → ℝ} (hc : ∀ S, 0 ≤ c S) :
    ConvexOn ℝ Set.univ (fun f : (ι → Bool) → ℝ => ∑ S, c S * fourierCoeff f S ^ 2) := by
  refine ⟨convex_univ, fun f _ g _ a b ha hb hab => ?_⟩
  simp only [smul_eq_mul, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun S _ => ?_
  have hfc : fourierCoeff (a • f + b • g) S = a * fourierCoeff f S + b * fourierCoeff g S := by
    have hfn : (a • f + b • g : (ι → Bool) → ℝ) = fun x => a * f x + b * g x := rfl
    rw [hfn, fourierCoeff_add, fourierCoeff_const_mul, fourierCoeff_const_mul]
  rw [hfc]
  have hsq : (a * fourierCoeff f S + b * fourierCoeff g S) ^ 2 ≤
      a * fourierCoeff f S ^ 2 + b * fourierCoeff g S ^ 2 := by
    simpa [smul_eq_mul] using
      (even_two.convexOn_pow (𝕜 := ℝ)).2 (Set.mem_univ (fourierCoeff f S))
        (Set.mem_univ (fourierCoeff g S)) ha hb hab
  nlinarith [mul_le_mul_of_nonneg_left hsq (hc S)]

end Cslib.BitString
