/-
Copyright (c) 2026 Pierre Tholoniat. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Tholoniat
-/

module
-- upstream: candidate

public import CslibFrontier.Privacy.DifferentialPrivacy.DiscreteGaussian

import CslibFrontier.Foundations.Probability.Gaussian.MassBounds
import CslibFrontier.Probability.PMF.Union
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact `(ε, δ)`-DP for the 1-D discrete Gaussian mechanism

This module formalizes the exact `(ε, δ)`-differential privacy characterization of the 1-D
discrete Gaussian mechanism `discreteGaussian`
(`CslibFrontier.Privacy.DifferentialPrivacy.DiscreteGaussian`, [CanonneKamathSteinke2020,
Theorem 7, eq. (4)]): for scale `σ > 0`, positive integer sensitivity `Δ : ℕ` (`0 < Δ`), and any
`ε : ℝ`, define
```
discreteGaussianDelta σ hσ Δ hΔ ε =
  Pr_{Y ~ N_ℤ(0, σ²)}[Y > ε σ² / Δ - Δ / 2] -
    exp ε · Pr_{Y ~ N_ℤ(0, σ²)}[Y > ε σ² / Δ + Δ / 2].
```
We prove that `discreteGaussianDelta σ hσ Δ hΔ ε` equals the exact hockey-stick divergence
`hockeyStick (ofReal (exp ε)) (discreteGaussian σ hσ 0) (discreteGaussian σ hσ Δ)`
(`discreteGaussianDelta_eq_hockeyStick`, `hockeyStick_discreteGaussian_eq`), is monotone in the
integer sensitivity `Δ` (`discreteGaussianDelta_mono_sensitivity`), lies strictly in `(0, 1)`
(`discreteGaussianDelta_pos`, `discreteGaussianDelta_lt_one`), and is always at most the generic
zCDP-to-approx-DP conversion `zcdpDelta (Δ² / (2 σ²)) ε` (`discreteGaussianDelta_le_zcdpDelta`).
Consequently, adding `N_ℤ(0, σ²)` noise to any integer-valued query `q : D → ℤ` of integer
sensitivity `Δ` over arbitrary `(D, Adj)` satisfies `(ε, discreteGaussianDelta σ hσ Δ hΔ ε)`-DP
(`differentiallyPrivate_addNoise_discreteGaussian_exact`), with valid-budget parameters whenever
`0 ≤ ε` (`differentiallyPrivateWithValidBudget_addNoise_discreteGaussian_exact`), and this `δ` is
the exact smallest achievable value whenever `q` attains sensitivity `Δ` on an adjacent pair
(`differentiallyPrivate_addNoise_discreteGaussian_exact_iff`).

**Integrality note on [CanonneKamathSteinke2020, Theorem 7]:** the paper states `Δ > 0` as a real
number for an integer-valued query `q : X^n → ℤ`, omitting integrality of `Δ`. For non-integer `Δ`
(for instance `σ = 1`, `ε = 8 / 5`, `Δ = 6 / 5`), eq. (4) can drop strictly below its value at
`⌊Δ⌋ = 1` and fail `(ε, δ)`-DP for a sensitivity-`1` query (witnessed in the boundary example at
the end of this module). Restricting to positive integer `Δ : ℕ` (equivalently `⌊Δ⌋` for real
`Δ ≥ 1`) makes Theorem 7 both sound and tight, and removes the paper's `0 < ε` restriction.
Analytic upper bounds ([CanonneKamathSteinke2020, Lemmas 10–11]) are not formalized here.

## Main definitions

* `Cslib.Privacy.discreteGaussianDelta`: exact hockey-stick / `(ε, δ)`-DP parameter of the 1-D
  discrete Gaussian mechanism [CanonneKamathSteinke2020, Theorem 7, eq. (4)].

## Main results

* `Cslib.Privacy.discreteGaussianDelta_eq_hockeyStick`,
  `Cslib.Privacy.hockeyStick_discreteGaussian_eq`: exact hockey-stick divergence of shifted 1-D
  discrete Gaussians.
* `Cslib.Privacy.discreteGaussianDelta_mono_sensitivity`,
  `Cslib.Privacy.discreteGaussianDelta_anti_right`,
  `Cslib.Privacy.discreteGaussianDelta_pos`,
  `Cslib.Privacy.discreteGaussianDelta_lt_one`,
  `Cslib.Privacy.discreteGaussianDelta_le_zcdpDelta`: monotonicity, non-degeneracy, and comparison
  with `zcdpDelta`.
* `Cslib.Privacy.differentiallyPrivate_addNoise_discreteGaussian_exact`,
  `Cslib.Privacy.differentiallyPrivateWithValidBudget_addNoise_discreteGaussian_exact`,
  `Cslib.Privacy.differentiallyPrivate_addNoise_discreteGaussian_exact_iff`:
  [CanonneKamathSteinke2020, Theorem 7] sufficiency, valid-budget specialization, and exact
  tightness.

## References

* [C. L. Canonne, G. Kamath, and T. Steinke, *The Discrete Gaussian for Differential
  Privacy*][CanonneKamathSteinke2020]
-/

open scoped ENNReal

public section

namespace Cslib.Privacy

section ExactDP

/-- Exact `(ε, δ)`-differential privacy slack of the 1-D discrete Gaussian mechanism `N_ℤ(0, σ²)`
for positive integer sensitivity `Δ : ℕ` (`0 < Δ`) and target `ε : ℝ`
[CanonneKamathSteinke2020, Theorem 7, eq. (4)]:
`Pr_{Y ~ N_ℤ(0, σ²)}[Y > ε σ² / Δ - Δ / 2] - exp ε · Pr_{Y ~ N_ℤ(0, σ²)}[Y > ε σ² / Δ + Δ / 2]`.

The integer sensitivity `Δ : ℕ` (`0 < Δ`) avoids both division by zero and the non-integer
monotonicity erratum of eq. (4) for integer-valued queries (see the boundary witness below). -/
@[expose] noncomputable def discreteGaussianDelta (σ : ℝ) (hσ : 0 < σ) (Δ : ℕ) (_hΔ : 0 < Δ)
    (ε : ℝ) : ℝ≥0∞ :=
  (discreteGaussian σ hσ 0).toOuterMeasure
      {y : ℤ | ε * σ ^ 2 / (Δ : ℝ) - (Δ : ℝ) / 2 < (y : ℝ)} -
    ENNReal.ofReal (Real.exp ε) *
      (discreteGaussian σ hσ 0).toOuterMeasure
        {y : ℤ | ε * σ ^ 2 / (Δ : ℝ) + (Δ : ℝ) / 2 < (y : ℝ)}

private theorem discreteGaussian_norm_eq_zero (σ : ℝ) (μ : ℤ) :
    (∑' y : ℤ, Real.exp (-((y : ℝ) - (μ : ℝ)) ^ 2 / (2 * σ ^ 2))) =
      ∑' y : ℤ, Real.exp (-(y : ℝ) ^ 2 / (2 * σ ^ 2)) := by
  rw [← (Equiv.addRight μ).tsum_eq]
  refine tsum_congr fun y => ?_
  change Real.exp (-(((y + μ : ℤ) : ℝ) - (μ : ℝ)) ^ 2 / (2 * σ ^ 2)) = _
  rw [Int.cast_add, add_sub_cancel_right]

private theorem discreteGaussian_norm_eq_gaussianMass {σ : ℝ} (hσ : 0 < σ) :
    (∑' y : ℤ, Real.exp (-(y : ℝ) ^ 2 / (2 * σ ^ 2))) =
      ZLattice.gaussianMass ZLattice.intLatticeReal (σ * Real.sqrt (2 * Real.pi)) 0 := by
  unfold ZLattice.gaussianMass
  rw [← ZLattice.intLatticeRealEquiv.toEquiv.tsum_eq]
  refine tsum_congr fun y => ?_
  have he : (ZLattice.intLatticeRealEquiv.toEquiv y : ℝ) = (y : ℝ) :=
    ZLattice.coe_intLatticeRealEquiv y
  unfold ProbabilityTheory.gaussianWeight
  rw [he, sub_zero, mul_pow, Real.sq_sqrt (by positivity), Real.norm_eq_abs, sq_abs]
  congr 1
  field_simp [Real.pi_pos.ne', hσ.ne']

private theorem discreteGaussian_norm_pos {σ : ℝ} (hσ : 0 < σ) :
    0 < ∑' y : ℤ, Real.exp (-(y : ℝ) ^ 2 / (2 * σ ^ 2)) := by
  rw [discreteGaussian_norm_eq_gaussianMass hσ]
  exact ZLattice.gaussianMass_pos ZLattice.intLatticeReal _ (by positivity) 0

private theorem discreteGaussian_apply_pos {σ : ℝ} (hσ : 0 < σ) (μ : ℤ) (y : ℤ) :
    0 < discreteGaussian σ hσ μ y := by
  rw [discreteGaussian_apply, discreteGaussian_norm_eq_zero]
  have hZ : 0 < ∑' z : ℤ, Real.exp (-(z : ℝ) ^ 2 / (2 * σ ^ 2)) := discreteGaussian_norm_pos hσ
  rw [← ENNReal.ofReal_div_of_pos hZ]
  exact ENNReal.ofReal_pos.mpr (div_pos (Real.exp_pos _) hZ)

private theorem discreteGaussian_apply_lt_iff {σ : ℝ} (hσ : 0 < σ) {d : ℕ} (hd : 0 < d)
    (ε : ℝ) (y : ℤ) :
    ENNReal.ofReal (Real.exp ε) * discreteGaussian σ hσ (d : ℝ) y < discreteGaussian σ hσ 0 y ↔
      ε * σ ^ 2 / (d : ℝ) - (d : ℝ) / 2 < -(y : ℝ) := by
  have hZ : 0 < ∑' z : ℤ, Real.exp (-(z : ℝ) ^ 2 / (2 * σ ^ 2)) := discreteGaussian_norm_pos hσ
  have hdR : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hZd : (∑' w : ℤ, Real.exp (-((w : ℝ) - (d : ℝ)) ^ 2 / (2 * σ ^ 2))) =
      ∑' w : ℤ, Real.exp (-(w : ℝ) ^ 2 / (2 * σ ^ 2)) := by
    simpa only [Int.cast_natCast] using discreteGaussian_norm_eq_zero σ (d : ℤ)
  have hZ0 : (∑' w : ℤ, Real.exp (-((w : ℝ) - 0) ^ 2 / (2 * σ ^ 2))) =
      ∑' w : ℤ, Real.exp (-(w : ℝ) ^ 2 / (2 * σ ^ 2)) := by
    simp only [sub_zero]
  rw [discreteGaussian_apply, discreteGaussian_apply, sub_zero, hZd, hZ0,
    ← ENNReal.ofReal_div_of_pos hZ, ← ENNReal.ofReal_div_of_pos hZ,
    ← ENNReal.ofReal_mul (Real.exp_pos _).le,
    ENNReal.ofReal_lt_ofReal_iff (div_pos (Real.exp_pos _) hZ),
    mul_div_assoc', div_lt_div_iff_of_pos_right hZ, ← Real.exp_add, Real.exp_lt_exp]
  have h2σ : 0 < 2 * σ ^ 2 := by positivity
  rw [← lt_sub_iff_add_lt]
  have hdiff : -(y : ℝ) ^ 2 / (2 * σ ^ 2) - -((y : ℝ) - (d : ℝ)) ^ 2 / (2 * σ ^ 2) =
      (d : ℝ) * ((d : ℝ) - 2 * (y : ℝ)) / (2 * σ ^ 2) := by
    field_simp [hσ.ne']
    ring
  rw [hdiff, lt_div_iff₀ h2σ]
  constructor <;> intro h
  · rw [sub_lt_iff_lt_add, div_lt_iff₀ hdR]
    nlinarith
  · rw [sub_lt_iff_lt_add, div_lt_iff₀ hdR] at h
    nlinarith

private theorem discreteGaussian_toOuterMeasure_neg_set {σ : ℝ} (hσ : 0 < σ) (S : Set ℤ) :
    (discreteGaussian σ hσ 0).toOuterMeasure (Neg.neg ⁻¹' S) =
      (discreteGaussian σ hσ 0).toOuterMeasure S := by
  rw [← PMF.toOuterMeasure_map_apply, discreteGaussian_map_neg]

private theorem discreteGaussian_toOuterMeasure_shift_set {σ : ℝ} (hσ : 0 < σ) (k : ℤ) (S : Set ℤ) :
    (discreteGaussian σ hσ (k : ℝ)).toOuterMeasure S =
      (discreteGaussian σ hσ 0).toOuterMeasure ((k + ·) ⁻¹' S) := by
  rw [← PMF.toOuterMeasure_map_apply, discreteGaussian_map_add, zero_add]

/-- **Exact hockey-stick divergence of `N_ℤ(0, σ²)` from `N_ℤ(Δ, σ²)`**
[CanonneKamathSteinke2020, Theorem 7, eq. (4)]: for `σ > 0`, positive integer `Δ : ℕ`, and any
`ε : ℝ`, `discreteGaussianDelta σ hσ Δ hΔ ε` equals
`hockeyStick (ofReal (exp ε)) (discreteGaussian σ hσ 0) (discreteGaussian σ hσ Δ)`. -/
theorem discreteGaussianDelta_eq_hockeyStick {σ : ℝ} (hσ : 0 < σ) {Δ : ℕ} (hΔ : 0 < Δ) (ε : ℝ) :
    discreteGaussianDelta σ hσ Δ hΔ ε =
      Probability.PMF.hockeyStick (ENNReal.ofReal (Real.exp ε))
        (discreteGaussian σ hσ 0) (discreteGaussian σ hσ (Δ : ℝ)) := by
  rw [Probability.PMF.hockeyStick_eq_toOuterMeasure_sub]
  have hT : {y : ℤ | ENNReal.ofReal (Real.exp ε) * discreteGaussian σ hσ (Δ : ℝ) y <
        discreteGaussian σ hσ 0 y} =
      {y : ℤ | ε * σ ^ 2 / (Δ : ℝ) - (Δ : ℝ) / 2 < -(y : ℝ)} := by
    ext y
    exact discreteGaussian_apply_lt_iff hσ hΔ ε y
  rw [hT]
  have h1 : (discreteGaussian σ hσ 0).toOuterMeasure
      {y : ℤ | ε * σ ^ 2 / (Δ : ℝ) - (Δ : ℝ) / 2 < -(y : ℝ)} =
      (discreteGaussian σ hσ 0).toOuterMeasure
        {y : ℤ | ε * σ ^ 2 / (Δ : ℝ) - (Δ : ℝ) / 2 < (y : ℝ)} := by
    have hset : {y : ℤ | ε * σ ^ 2 / (Δ : ℝ) - (Δ : ℝ) / 2 < -(y : ℝ)} =
        Neg.neg ⁻¹' {y : ℤ | ε * σ ^ 2 / (Δ : ℝ) - (Δ : ℝ) / 2 < (y : ℝ)} := by
      ext y
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, Int.cast_neg]
    rw [hset, discreteGaussian_toOuterMeasure_neg_set]
  have h2 : (discreteGaussian σ hσ (Δ : ℝ)).toOuterMeasure
      {y : ℤ | ε * σ ^ 2 / (Δ : ℝ) - (Δ : ℝ) / 2 < -(y : ℝ)} =
      (discreteGaussian σ hσ 0).toOuterMeasure
        {y : ℤ | ε * σ ^ 2 / (Δ : ℝ) + (Δ : ℝ) / 2 < (y : ℝ)} := by
    have hshift := discreteGaussian_toOuterMeasure_shift_set hσ (Δ : ℤ)
      {y : ℤ | ε * σ ^ 2 / (Δ : ℝ) - (Δ : ℝ) / 2 < -(y : ℝ)}
    rw [Int.cast_natCast] at hshift
    rw [hshift]
    have hset : ((Δ : ℤ) + ·) ⁻¹' {y : ℤ | ε * σ ^ 2 / (Δ : ℝ) - (Δ : ℝ) / 2 < -(y : ℝ)} =
        Neg.neg ⁻¹' {y : ℤ | ε * σ ^ 2 / (Δ : ℝ) + (Δ : ℝ) / 2 < (y : ℝ)} := by
      ext y
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, Int.cast_add, Int.cast_natCast, Int.cast_neg]
      constructor <;> intro h <;> linarith
    rw [hset, discreteGaussian_toOuterMeasure_neg_set]
  rw [h1, h2]
  rfl

/-- **Exact hockey-stick divergence of arbitrary distinct integer-centered discrete Gaussians:**
for `σ > 0`, `μ ≠ ν : ℤ`, and any `ε : ℝ`,
`hockeyStick (ofReal (exp ε)) (discreteGaussian σ hσ μ) (discreteGaussian σ hσ ν)` equals
`discreteGaussianDelta σ hσ (μ - ν).natAbs _ ε`. -/
theorem hockeyStick_discreteGaussian_eq {σ : ℝ} (hσ : 0 < σ) {μ ν : ℤ} (hne : μ ≠ ν) (ε : ℝ) :
    Probability.PMF.hockeyStick (ENNReal.ofReal (Real.exp ε))
        (discreteGaussian σ hσ μ) (discreteGaussian σ hσ ν) =
      discreteGaussianDelta σ hσ (μ - ν).natAbs (Int.natAbs_pos.mpr (sub_ne_zero.mpr hne)) ε := by
  have hshift : Probability.PMF.hockeyStick (ENNReal.ofReal (Real.exp ε))
      (discreteGaussian σ hσ μ) (discreteGaussian σ hσ ν) =
      Probability.PMF.hockeyStick (ENNReal.ofReal (Real.exp ε))
        (discreteGaussian σ hσ 0) (discreteGaussian σ hσ ((ν - μ : ℤ) : ℝ)) := by
    have hm : (discreteGaussian σ hσ 0).map (μ + ·) = discreteGaussian σ hσ μ := by
      simpa only [zero_add] using discreteGaussian_map_add σ hσ 0 μ
    have hn : (discreteGaussian σ hσ ((ν - μ : ℤ) : ℝ)).map (μ + ·) = discreteGaussian σ hσ ν := by
      rw [discreteGaussian_map_add]
      congr 1
      push_cast
      ring
    rw [← hm, ← hn]
    exact Probability.PMF.hockeyStick_map_equiv _ _ _ (Equiv.addLeft μ)
  rw [hshift, discreteGaussianDelta_eq_hockeyStick]
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have habs : ((μ - ν).natAbs : ℤ) = ν - μ := by omega
    have hd : (((μ - ν).natAbs : ℕ) : ℝ) = ((ν - μ : ℤ) : ℝ) := by
      rw [← Int.cast_natCast, habs]
    rw [hd]
  · have habs : ((μ - ν).natAbs : ℤ) = μ - ν := by omega
    have hd : (((μ - ν).natAbs : ℕ) : ℝ) = ((μ - ν : ℤ) : ℝ) := by
      rw [← Int.cast_natCast, habs]
    have hnegd : (discreteGaussian σ hσ ((ν - μ : ℤ) : ℝ)).map (Equiv.neg ℤ) =
        discreteGaussian σ hσ (((μ - ν).natAbs : ℕ) : ℝ) := by
      rw [hd]
      have h1 : discreteGaussian σ hσ ((ν - μ : ℤ) : ℝ) =
          (discreteGaussian σ hσ 0).map ((ν - μ) + ·) := by
        simpa only [zero_add] using (discreteGaussian_map_add σ hσ 0 (ν - μ)).symm
      rw [h1, PMF.map_comp]
      have hcomp : (Equiv.neg ℤ : ℤ → ℤ) ∘ ((ν - μ) + ·) = ((μ - ν) + ·) ∘ Neg.neg := by
        funext z
        change -(ν - μ + z) = μ - ν + -z
        omega
      rw [hcomp, ← PMF.map_comp, discreteGaussian_map_neg, discreteGaussian_map_add, zero_add]
    have hneg0 : (discreteGaussian σ hσ 0).map (Equiv.neg ℤ) = discreteGaussian σ hσ 0 :=
      discreteGaussian_map_neg σ hσ
    calc Probability.PMF.hockeyStick (ENNReal.ofReal (Real.exp ε))
            (discreteGaussian σ hσ 0) (discreteGaussian σ hσ ((ν - μ : ℤ) : ℝ))
        = Probability.PMF.hockeyStick (ENNReal.ofReal (Real.exp ε))
            ((discreteGaussian σ hσ 0).map (Equiv.neg ℤ))
            ((discreteGaussian σ hσ ((ν - μ : ℤ) : ℝ)).map (Equiv.neg ℤ)) :=
          (Probability.PMF.hockeyStick_map_equiv _ _ _ (Equiv.neg ℤ)).symm
      _ = Probability.PMF.hockeyStick (ENNReal.ofReal (Real.exp ε))
            (discreteGaussian σ hσ 0) (discreteGaussian σ hσ (((μ - ν).natAbs : ℕ) : ℝ)) := by
          rw [hneg0, hnegd]

/-- `discreteGaussianDelta` is strictly positive for all `σ > 0`, `0 < Δ`, and `ε : ℝ`
(in particular, the discrete Gaussian mechanism never achieves pure `(ε, 0)`-DP for `Δ ≥ 1`). -/
theorem discreteGaussianDelta_pos {σ : ℝ} (hσ : 0 < σ) {Δ : ℕ} (hΔ : 0 < Δ) (ε : ℝ) :
    0 < discreteGaussianDelta σ hσ Δ hΔ ε := by
  rw [discreteGaussianDelta_eq_hockeyStick, Probability.PMF.hockeyStick]
  set t : ℝ := ε * σ ^ 2 / (Δ : ℝ) - (Δ : ℝ) / 2
  set y : ℤ := -(Int.floor t + 1)
  have hy_lt : t < -(y : ℝ) := by
    have hfl : t < (Int.floor t : ℝ) + 1 := Int.lt_floor_add_one t
    have hyR : -(y : ℝ) = (Int.floor t : ℝ) + 1 := by
      dsimp only [y]
      push_cast
      ring
    linarith
  have hterm : ENNReal.ofReal (Real.exp ε) * discreteGaussian σ hσ (Δ : ℝ) y <
      discreteGaussian σ hσ 0 y :=
    (discreteGaussian_apply_lt_iff hσ hΔ ε y).mpr hy_lt
  exact lt_of_lt_of_le (tsub_pos_of_lt hterm)
    (le_tsum (f := fun z : ℤ =>
      discreteGaussian σ hσ 0 z - ENNReal.ofReal (Real.exp ε) * discreteGaussian σ hσ (Δ : ℝ) z) y)

/-- `discreteGaussianDelta` is strictly less than `1` for all `σ > 0`, `0 < Δ`, and `ε : ℝ`. -/
theorem discreteGaussianDelta_lt_one {σ : ℝ} (hσ : 0 < σ) {Δ : ℕ} (hΔ : 0 < Δ) (ε : ℝ) :
    discreteGaussianDelta σ hσ Δ hΔ ε < 1 := by
  set S : Set ℤ := {y : ℤ | ε * σ ^ 2 / (Δ : ℝ) - (Δ : ℝ) / 2 < (y : ℝ)}
  have hle : discreteGaussianDelta σ hσ Δ hΔ ε ≤ (discreteGaussian σ hσ 0).toOuterMeasure S :=
    tsub_le_self
  refine lt_of_le_of_lt hle ?_
  set y₀ : ℤ := Int.floor (ε * σ ^ 2 / (Δ : ℝ) - (Δ : ℝ) / 2)
  have hy₀_not : y₀ ∉ S := by
    simp only [S, Set.mem_ofPred_eq, not_lt]
    exact Int.floor_le _
  have hcompl_pos : 0 < (discreteGaussian σ hσ 0).toOuterMeasure Sᶜ := by
    have hmem : {y₀} ⊆ Sᶜ := Set.singleton_subset_iff.mpr hy₀_not
    refine lt_of_lt_of_le ?_ (MeasureTheory.measure_mono hmem)
    rw [PMF.toOuterMeasure_apply_singleton]
    simpa only [Int.cast_zero] using discreteGaussian_apply_pos hσ 0 y₀
  have hadd := Probability.PMF.toOuterMeasure_add_compl_ennreal (discreteGaussian σ hσ 0) S
  by_contra hnot
  push Not at hnot
  have heq1 : (discreteGaussian σ hσ 0).toOuterMeasure S = 1 :=
    le_antisymm (Probability.PMF.toOuterMeasure_le_one _ _) hnot
  rw [heq1] at hadd
  exact hcompl_pos.ne'
    ((ENNReal.add_right_inj ENNReal.one_ne_top).mp (hadd.trans (add_zero 1).symm))

/-- `discreteGaussianDelta` is antitone in the target privacy parameter `ε`. -/
theorem discreteGaussianDelta_anti_right {σ : ℝ} (hσ : 0 < σ) {Δ : ℕ} (hΔ : 0 < Δ)
    {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂) :
    discreteGaussianDelta σ hσ Δ hΔ ε₂ ≤ discreteGaussianDelta σ hσ Δ hΔ ε₁ := by
  rw [discreteGaussianDelta_eq_hockeyStick, discreteGaussianDelta_eq_hockeyStick]
  exact Probability.PMF.hockeyStick_anti (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr hε)) _ _

private theorem discreteGaussianDelta_step_le {σ : ℝ} (hσ : 0 < σ) {d : ℕ} (hd : 0 < d) (ε : ℝ) :
    discreteGaussianDelta σ hσ d hd ε ≤
      discreteGaussianDelta σ hσ (d + 1) (Nat.succ_pos d) ε := by
  rw [discreteGaussianDelta_eq_hockeyStick, discreteGaussianDelta_eq_hockeyStick]
  set c := ENNReal.ofReal (Real.exp ε)
  set P := discreteGaussian σ hσ 0
  set Qd := discreteGaussian σ hσ (d : ℝ)
  set Qd1 := discreteGaussian σ hσ ((d + 1 : ℕ) : ℝ)
  set T : Set ℤ := {y : ℤ | c * Qd y < P y}
  have hT_eq : T = {y : ℤ | ε * σ ^ 2 / (d : ℝ) - (d : ℝ) / 2 < -(y : ℝ)} := by
    ext y
    exact discreteGaussian_apply_lt_iff hσ hd ε y
  have hQ_le : Qd1.toOuterMeasure T ≤ Qd.toOuterMeasure T := by
    have h1 : Qd1.toOuterMeasure T = P.toOuterMeasure (((d + 1 : ℤ) + ·) ⁻¹' T) := by
      dsimp only [Qd1, P]
      rw [Nat.cast_add, Nat.cast_one]
      have hs := discreteGaussian_toOuterMeasure_shift_set hσ (d + 1 : ℤ) T
      simpa only [Int.cast_add, Int.cast_natCast, Int.cast_one] using hs
    have h0 : Qd.toOuterMeasure T = P.toOuterMeasure (((d : ℤ) + ·) ⁻¹' T) := by
      dsimp only [Qd, P]
      have hs := discreteGaussian_toOuterMeasure_shift_set hσ (d : ℤ) T
      simpa only [Int.cast_natCast] using hs
    rw [h1, h0]
    refine MeasureTheory.measure_mono fun z hz => ?_
    rw [Set.mem_preimage, hT_eq, Set.mem_ofPred_eq] at hz ⊢
    rw [Int.cast_add, Int.cast_add, Int.cast_natCast, Int.cast_one] at hz
    rw [Int.cast_add, Int.cast_natCast]
    linarith
  have hvar := Probability.PMF.toOuterMeasure_le_mul_add_hockeyStick c P Qd1 T
  have hsplit :
      P.toOuterMeasure T = c * Qd.toOuterMeasure T + Probability.PMF.hockeyStick c P Qd := by
    have hsub := Probability.PMF.hockeyStick_eq_toOuterMeasure_sub c P Qd
    have hle : c * Qd.toOuterMeasure T ≤ P.toOuterMeasure T := by
      rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply, ← ENNReal.tsum_mul_left]
      refine tsum_le_tsum fun y => ?_
      by_cases hy : y ∈ T
      · simpa only [Set.indicator_of_mem hy] using hy.le
      · simp only [Set.indicator_of_notMem hy, mul_zero, le_refl]
    rw [hsub, add_tsub_cancel_of_le hle]
  have hcomb : c * Qd.toOuterMeasure T + Probability.PMF.hockeyStick c P Qd ≤
      c * Qd.toOuterMeasure T + Probability.PMF.hockeyStick c P Qd1 := calc
    c * Qd.toOuterMeasure T + Probability.PMF.hockeyStick c P Qd
        = P.toOuterMeasure T := hsplit.symm
    _ ≤ c * Qd1.toOuterMeasure T + Probability.PMF.hockeyStick c P Qd1 := hvar
    _ ≤ c * Qd.toOuterMeasure T + Probability.PMF.hockeyStick c P Qd1 := by gcongr
  exact (ENNReal.add_le_add_iff_left
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Probability.PMF.toOuterMeasure_ne_top Qd T))).mp
    hcomb

/-- `discreteGaussianDelta` is monotone in the positive integer sensitivity `Δ : ℕ`. -/
theorem discreteGaussianDelta_mono_sensitivity {σ : ℝ} (hσ : 0 < σ) {Δ₁ Δ₂ : ℕ}
    (hΔ₁ : 0 < Δ₁) (hle : Δ₁ ≤ Δ₂) (ε : ℝ) :
    discreteGaussianDelta σ hσ Δ₁ hΔ₁ ε ≤
      discreteGaussianDelta σ hσ Δ₂ (lt_of_lt_of_le hΔ₁ hle) ε := by
  induction hle with
  | refl => exact le_rfl
  | @step m hm ih =>
    exact ih.trans (discreteGaussianDelta_step_le hσ (lt_of_lt_of_le hΔ₁ hm) ε)

/-- **Comparison with zCDP conversion:** the exact discrete Gaussian `(ε, δ)`-DP parameter
`discreteGaussianDelta σ hσ Δ hΔ ε` is always at most the generic zCDP-to-approx-DP bound
`zcdpDelta (Δ² / (2 σ²)) ε` of [CanonneKamathSteinke2020, Corollary 13]. -/
theorem discreteGaussianDelta_le_zcdpDelta {σ : ℝ} (hσ : 0 < σ) {Δ : ℕ} (hΔ : 0 < Δ) (ε : ℝ) :
    discreteGaussianDelta σ hσ Δ hΔ ε ≤ zcdpDelta ((Δ : ℝ) ^ 2 / (2 * σ ^ 2)) ε := by
  rw [discreteGaussianDelta_eq_hockeyStick]
  have hq : Sensitivity (fun a b : Bool => a ≠ b)
      (fun b : Bool => ((if b then (Δ : ℤ) else 0 : ℤ) : ℝ)) (Δ : ℝ) := by
    intro a b hab
    cases a <;> cases b
    · exact (hab rfl).elim
    · simp only [Bool.false_eq_true, ↓reduceIte, Int.cast_zero, Int.cast_natCast, zero_sub, abs_neg,
        Nat.abs_cast, le_refl]
    · simp only [↓reduceIte, Bool.false_eq_true, Int.cast_natCast, Int.cast_zero, sub_zero,
        Nat.abs_cast, le_refl]
    · exact (hab rfl).elim
  have hdp := (zeroConcentratedDP_addNoise_discreteGaussian hσ hq).differentiallyPrivate_sharp ε
  have hhs := DifferentiallyPrivate.iff_hockeyStick_le.mp hdp
    (show (false : Bool) ≠ true from Bool.false_ne_true)
  simpa only [addNoise_discreteGaussian, Bool.false_eq_true, ↓reduceIte, Int.cast_zero,
    Int.cast_natCast] using hhs

/-- **Exact `(ε, δ)`-DP of the 1-D discrete Gaussian mechanism**
[CanonneKamathSteinke2020, Theorem 7, eq. (4)]: adding centered `N_ℤ(0, σ²)` noise (`σ > 0`) to
an integer-valued query `q : D → ℤ` of positive integer sensitivity `Δ : ℕ` over arbitrary
`(D, Adj)` satisfies `(ε, discreteGaussianDelta σ hσ Δ hΔ ε)`-DP for every `ε : ℝ`. -/
theorem differentiallyPrivate_addNoise_discreteGaussian_exact {D : Type*} {Adj : D → D → Prop}
    {q : D → ℤ} {σ : ℝ} (hσ : 0 < σ) {Δ : ℕ} (hΔ : 0 < Δ)
    (hq : Sensitivity Adj (fun x => (q x : ℝ)) (Δ : ℝ)) (ε : ℝ) :
    DifferentiallyPrivate Adj (addNoise q (discreteGaussian σ hσ 0)) ε
      (discreteGaussianDelta σ hσ Δ hΔ ε) := by
  rw [DifferentiallyPrivate.iff_hockeyStick_le]
  intro x y hxy
  rw [addNoise_discreteGaussian q hσ x, addNoise_discreteGaussian q hσ y]
  rcases eq_or_ne (q x) (q y) with heq | hne
  · rw [heq]
    rcases le_or_gt 0 ε with hε | hε
    · rw [Probability.PMF.hockeyStick_self (ENNReal.one_le_ofReal.mpr (Real.one_le_exp hε))]
      exact zero_le
    · have hself : Probability.PMF.hockeyStick (ENNReal.ofReal (Real.exp ε))
          (discreteGaussian σ hσ (q y)) (discreteGaussian σ hσ (q y)) =
          1 - ENNReal.ofReal (Real.exp ε) := by
        rw [Probability.PMF.hockeyStick]
        have hterm (z : ℤ) :
            discreteGaussian σ hσ (q y) z -
              ENNReal.ofReal (Real.exp ε) * discreteGaussian σ hσ (q y) z =
            (1 - ENNReal.ofReal (Real.exp ε)) * discreteGaussian σ hσ (q y) z := by
          rw [ENNReal.sub_mul fun _ _ => (discreteGaussian σ hσ (q y)).apply_ne_top z, one_mul]
        rw [tsum_congr hterm, ENNReal.tsum_mul_left, (discreteGaussian σ hσ (q y)).tsum_coe,
          mul_one]
      rw [hself, discreteGaussianDelta_eq_hockeyStick]
      have huniv := Probability.PMF.toOuterMeasure_le_mul_add_hockeyStick
        (ENNReal.ofReal (Real.exp ε)) (discreteGaussian σ hσ 0) (discreteGaussian σ hσ (Δ : ℝ))
        Set.univ
      have hu1 : (discreteGaussian σ hσ 0).toOuterMeasure Set.univ = 1 := by
        rw [PMF.toOuterMeasure_apply]
        simpa only [Set.indicator_univ] using (discreteGaussian σ hσ 0).tsum_coe
      have hu2 : (discreteGaussian σ hσ (Δ : ℝ)).toOuterMeasure Set.univ = 1 := by
        rw [PMF.toOuterMeasure_apply]
        simpa only [Set.indicator_univ] using (discreteGaussian σ hσ (Δ : ℝ)).tsum_coe
      rw [hu1, hu2, mul_one] at huniv
      exact tsub_le_iff_left.mpr huniv
  · rw [hockeyStick_discreteGaussian_eq hσ hne ε]
    have hle_nat : (q x - q y).natAbs ≤ Δ := by
      have habs : |((q x - q y : ℤ) : ℝ)| ≤ (Δ : ℝ) := by
        simpa only [Int.cast_sub] using hq hxy
      have hcast : ((q x - q y).natAbs : ℝ) ≤ (Δ : ℝ) := by
        rwa [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast] at habs
      exact_mod_cast hcast
    exact discreteGaussianDelta_mono_sensitivity hσ (Int.natAbs_pos.mpr (sub_ne_zero.mpr hne))
      hle_nat ε

/-- **Valid-budget specialization of [CanonneKamathSteinke2020, Theorem 7]:** for `0 ≤ ε`,
`σ > 0`, and positive integer sensitivity `Δ : ℕ`, the 1-D discrete Gaussian mechanism satisfies
`DifferentiallyPrivateWithValidBudget` at `(ε, discreteGaussianDelta σ hσ Δ hΔ ε)`. -/
theorem differentiallyPrivateWithValidBudget_addNoise_discreteGaussian_exact {D : Type*}
    {Adj : D → D → Prop} {q : D → ℤ} {σ : ℝ} (hσ : 0 < σ) {Δ : ℕ} (hΔ : 0 < Δ)
    (hq : Sensitivity Adj (fun x => (q x : ℝ)) (Δ : ℝ)) {ε : ℝ} (hε : 0 ≤ ε) :
    DifferentiallyPrivateWithValidBudget Adj (addNoise q (discreteGaussian σ hσ 0)) ε
      (discreteGaussianDelta σ hσ Δ hΔ ε) :=
  ⟨hε, discreteGaussianDelta_lt_one hσ hΔ ε,
    differentiallyPrivate_addNoise_discreteGaussian_exact hσ hΔ hq ε⟩

/-- **Exact tightness characterization of [CanonneKamathSteinke2020, Theorem 7]:** when an
integer-valued query `q : D → ℤ` of positive integer sensitivity `Δ : ℕ` attains `|q x - q y| = Δ`
on at least one adjacent pair, `addNoise q (discreteGaussian σ hσ 0)` is `(ε, δ)`-DP if and only
if `discreteGaussianDelta σ hσ Δ hΔ ε ≤ δ`. -/
theorem differentiallyPrivate_addNoise_discreteGaussian_exact_iff {D : Type*} {Adj : D → D → Prop}
    {q : D → ℤ} {σ : ℝ} (hσ : 0 < σ) {Δ : ℕ} (hΔ : 0 < Δ)
    (hq : Sensitivity Adj (fun x => (q x : ℝ)) (Δ : ℝ))
    (hattain : ∃ x y, Adj x y ∧ |(q x : ℝ) - (q y : ℝ)| = (Δ : ℝ))
    (ε : ℝ) (δ : ℝ≥0∞) :
    DifferentiallyPrivate Adj (addNoise q (discreteGaussian σ hσ 0)) ε δ ↔
      discreteGaussianDelta σ hσ Δ hΔ ε ≤ δ := by
  constructor
  · intro hdp
    obtain ⟨x, y, hxy, heq⟩ := hattain
    have hhs := DifferentiallyPrivate.iff_hockeyStick_le.mp hdp hxy
    rw [addNoise_discreteGaussian q hσ x, addNoise_discreteGaussian q hσ y] at hhs
    have habs_eq : (q x - q y).natAbs = Δ := by
      have habs : |((q x - q y : ℤ) : ℝ)| = (Δ : ℝ) := by
        simpa only [Int.cast_sub] using heq
      have hcast : ((q x - q y).natAbs : ℝ) = (Δ : ℝ) := by
        rwa [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast] at habs
      exact_mod_cast hcast
    have hne : q x ≠ q y := fun h => by
      rw [h, sub_self, Int.natAbs_zero] at habs_eq
      exact hΔ.ne habs_eq
    rw [hockeyStick_discreteGaussian_eq hσ hne ε] at hhs
    simpa only [habs_eq] using hhs
  · intro hle
    exact (differentiallyPrivate_addNoise_discreteGaussian_exact hσ hΔ hq ε).mono le_rfl hle

end ExactDP

/-! ### Non-vacuous positive and boundary witnesses -/

section Witnesses

-- 1. Non-degenerate `n = 2` positive & exact-tightness witness for CKS20 Theorem 7.
private example :
    let q : (Fin 2 → Bool) → ℤ := fun x => (if x 0 then 1 else 0) + (if x 1 then 1 else 0)
    let M := addNoise q (discreteGaussian 1 one_pos 0)
    DifferentiallyPrivateWithValidBudget (HammingAdjacent (ι := Fin 2) (X := Bool)) M 1
      (discreteGaussianDelta 1 one_pos 1 one_pos 1) ∧
    0 < discreteGaussianDelta 1 one_pos 1 one_pos 1 ∧
    ¬ DifferentiallyPrivate (HammingAdjacent (ι := Fin 2) (X := Bool)) M 1 0 := by
  intro q M
  have hq : Sensitivity (HammingAdjacent (ι := Fin 2) (X := Bool)) (fun x => (q x : ℝ)) 1 := by
    intro x y hsub
    by_cases h0 : x 0 = y 0
    · cases hx1 : x 1 <;> cases hy1 : y 1 <;> simp [q, h0, hx1, hy1]
    · have h1 : x 1 = y 1 := by
        by_contra h1ne
        exact (by decide : (0 : Fin 2) ≠ 1) (hsub h0 h1ne)
      cases hx0 : x 0 <;> cases hy0 : y 0 <;> simp [q, h1, hx0, hy0]
  have hattain : ∃ x y, HammingAdjacent (ι := Fin 2) (X := Bool) x y ∧
      |(q x : ℝ) - (q y : ℝ)| = 1 :=
    ⟨fun _ => false, Function.update (fun _ => false) 0 true,
      hammingAdjacent_update _ 0 true, by norm_num [q]⟩
  refine ⟨differentiallyPrivateWithValidBudget_addNoise_discreteGaussian_exact one_pos one_pos
      (by simpa only [Nat.cast_one] using hq) zero_le_one,
    discreteGaussianDelta_pos one_pos one_pos 1, ?_⟩
  rw [differentiallyPrivate_addNoise_discreteGaussian_exact_iff one_pos one_pos
    (by simpa only [Nat.cast_one] using hq) (by simpa only [Nat.cast_one] using hattain)]
  exact not_le.mpr (discreteGaussianDelta_pos one_pos one_pos 1)

private theorem set_gt_eq_ge_int {c : ℝ} {k : ℤ} (h1 : (k : ℝ) - 1 ≤ c) (h2 : c < k) :
    {y : ℤ | c < (y : ℝ)} = {y : ℤ | k ≤ y} := by
  ext y
  simp only [Set.mem_ofPred_eq]
  constructor <;> intro h
  · have hlt : (k - 1 : ℤ) < y := (Int.cast_lt (R := ℝ)).mp (by
      rw [Int.cast_sub, Int.cast_one]
      linarith)
    omega
  · have hle : (k : ℝ) ≤ (y : ℝ) := Int.cast_le.mpr h
    linarith

private theorem toOuterMeasure_ge_split (P : PMF ℤ) (k : ℤ) :
    P.toOuterMeasure {y : ℤ | k ≤ y} = P k + P.toOuterMeasure {y : ℤ | k + 1 ≤ y} := by
  have hunion : {y : ℤ | k ≤ y} = {k} ∪ {y : ℤ | k + 1 ≤ y} := by
    ext y
    simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_singleton_iff]
    omega
  have hdisj : Disjoint ({k} : Set ℤ) {y : ℤ | k + 1 ≤ y} :=
    Set.disjoint_singleton_left.mpr (by
      simp only [Set.mem_ofPred_eq]
      omega)
  rw [hunion, Probability.PMF.toOuterMeasure_union_of_disjoint P hdisj,
    PMF.toOuterMeasure_apply_singleton]

-- 2. Strict separation: CKS20 Theorem 7 strictly dominates `zcdpDelta` at `σ = 1, Δ = 1, ε = 0`.
private example :
    discreteGaussianDelta 1 one_pos 1 one_pos 0 < zcdpDelta (1 ^ 2 / (2 * 1 ^ 2)) 0 := by
  have hlt_exact : discreteGaussianDelta 1 one_pos 1 one_pos 0 < ENNReal.ofReal (2 / 5) := by
    have hdiff : discreteGaussianDelta 1 one_pos 1 one_pos 0 = discreteGaussian 1 one_pos 0 0 := by
      unfold discreteGaussianDelta
      rw [set_gt_eq_ge_int (k := 0) (by norm_num) (by norm_num),
        set_gt_eq_ge_int (k := 1) (by norm_num) (by norm_num),
        Real.exp_zero, ENNReal.ofReal_one, one_mul, toOuterMeasure_ge_split _ 0, zero_add,
        ENNReal.add_sub_cancel_right (Probability.PMF.toOuterMeasure_ne_top _ _)]
    rw [hdiff, discreteGaussian_apply]
    simp only [Int.cast_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      neg_zero, zero_div, Real.exp_zero]
    have hZ_ge : Real.sqrt (2 * Real.pi) ≤ ∑' y : ℤ, Real.exp (-(y : ℝ) ^ 2 / (2 * 1 ^ 2)) := by
      rw [discreteGaussian_norm_eq_gaussianMass one_pos, one_mul]
      have hlb := Cslib.ForMathlib.ZLattice.div_covolume_le_gaussianMass_zero
        ZLattice.intLatticeReal (Real.sqrt (2 * Real.pi)) (by positivity)
      rwa [Module.finrank_self, pow_one, ZLattice.covolume_intLatticeReal, div_one] at hlb
    have hZ_gt : (5 / 2 : ℝ) < ∑' y : ℤ, Real.exp (-(y : ℝ) ^ 2 / (2 * 1 ^ 2)) :=
      lt_of_lt_of_le ((Real.lt_sqrt (by norm_num)).mpr (by linarith [Real.pi_gt_d2])) hZ_ge
    have hZ_pos : 0 < ∑' y : ℤ, Real.exp (-(y : ℝ) ^ 2 / (2 * 1 ^ 2)) :=
      lt_trans (by norm_num) hZ_gt
    rw [← ENNReal.ofReal_div_of_pos hZ_pos, ENNReal.ofReal_lt_ofReal_iff (by norm_num),
      div_lt_div_iff₀ hZ_pos (by norm_num)]
    linarith
  have hge_zcdp : ENNReal.ofReal (2 / 5) ≤ zcdpDelta (1 ^ 2 / (2 * 1 ^ 2)) 0 := by
    rw [le_zcdpDelta_iff]
    intro α hα
    refine ENNReal.ofReal_le_ofReal ?_
    set t : ℝ := α - 1
    have ht : 0 < t := sub_pos.mpr hα
    have hα_eq : α = t + 1 := by ring
    have hrew : Real.exp ((α - 1) * (α * (1 ^ 2 / (2 * 1 ^ 2)) - 0)) / (α - 1) *
        (1 - 1 / α) ^ α = Real.exp (t * (t + 1) / 2) / (t + 1) * (t / (t + 1)) ^ t := by
      have hbase : 1 - 1 / α = t / (t + 1) := by
        rw [hα_eq]
        field_simp [show t + 1 ≠ 0 by linarith]
        ring
      have harg : (α - 1) * (α * (1 ^ 2 / (2 * 1 ^ 2)) - 0) = t * (t + 1) / 2 := by
        rw [hα_eq]
        ring
      rw [harg, hbase, hα_eq, Real.rpow_add_one (div_pos ht (by linarith)).ne' t]
      field_simp [ht.ne', show t + 1 ≠ 0 by linarith]
      ring
    rw [hrew]
    rcases le_or_gt 1 t with ht1 | ht1
    · have hpow_le : (1 + 1 / t) ^ t ≤ Real.exp 1 := calc
        (1 + 1 / t) ^ t ≤ (Real.exp (1 / t)) ^ t := Real.rpow_le_rpow (by positivity)
            (by simpa only [add_comm] using Real.add_one_le_exp (1 / t)) ht.le
        _ = Real.exp 1 := by rw [← Real.exp_mul, one_div_mul_cancel ht.ne']
      have hpow_ge : Real.exp (-1) ≤ (t / (t + 1)) ^ t := by
        rw [Real.exp_neg, show t / (t + 1) = (1 + 1 / t)⁻¹ by field_simp [ht.ne'],
          Real.inv_rpow (by positivity)]
        exact inv_anti₀ (Real.rpow_pos_of_pos (by positivity) _) hpow_le
      calc (2 / 5 : ℝ) ≤ t / 2 := by linarith
        _ = (t * (t + 1) / 2) / (t + 1) := by field_simp [show t + 1 ≠ 0 by linarith]
        _ ≤ Real.exp (t * (t + 1) / 2 - 1) / (t + 1) := by
            gcongr
            linarith [Real.add_one_le_exp (t * (t + 1) / 2 - 1)]
        _ = Real.exp (t * (t + 1) / 2) / (t + 1) * Real.exp (-1) := by
            rw [Real.exp_sub, Real.exp_neg, div_eq_mul_inv]
            ring
        _ ≤ Real.exp (t * (t + 1) / 2) / (t + 1) * (t / (t + 1)) ^ t := by gcongr
    · have ham := Real.geom_mean_le_arith_mean2_weighted (show 0 ≤ 1 - t by linarith) ht.le
        zero_le_one (by positivity : (0 : ℝ) ≤ 1 + 1 / t) (by ring)
      rw [Real.one_rpow, one_mul, mul_one, mul_add, mul_one, mul_one_div_cancel ht.ne'] at ham
      have hpow_ge : 1 / 2 ≤ (t / (t + 1)) ^ t := by
        rw [show t / (t + 1) = (1 + 1 / t)⁻¹ by field_simp [ht.ne'],
          Real.inv_rpow (by positivity), one_div]
        exact inv_anti₀ (Real.rpow_pos_of_pos (by positivity) _) (by linarith)
      calc (2 / 5 : ℝ) ≤ (1 + t * (t + 1) / 2) / (t + 1) * (1 / 2) := by
            rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
            nlinarith [sq_nonneg (t - 3 / 10)]
        _ ≤ Real.exp (t * (t + 1) / 2) / (t + 1) * (t / (t + 1)) ^ t := by
            gcongr
            linarith [Real.add_one_le_exp (t * (t + 1) / 2)]
  exact lt_of_lt_of_le hlt_exact hge_zcdp

-- 3. Boundary / falsification witness for the non-integer `Δ` erratum in CKS20 Theorem 7:
--    at `σ = 1`, `ε = 8 / 5`, `Δ_real = 6 / 5`, eq. (4) evaluated at `Δ_real` falls strictly below
--    `discreteGaussianDelta 1 _ 1 _ (8 / 5)` and fails `(ε, δ)`-DP for a sensitivity-`1` query.
private example :
    let q : Bool → ℤ := fun b => if b then 1 else 0
    let δBad : ℝ≥0∞ :=
      (discreteGaussian 1 one_pos 0).toOuterMeasure
          {y : ℤ | (8 / 5 : ℝ) * 1 ^ 2 / (6 / 5) - (6 / 5) / 2 < (y : ℝ)} -
        ENNReal.ofReal (Real.exp (8 / 5)) *
          (discreteGaussian 1 one_pos 0).toOuterMeasure
            {y : ℤ | (8 / 5 : ℝ) * 1 ^ 2 / (6 / 5) + (6 / 5) / 2 < (y : ℝ)}
    Sensitivity (fun a b : Bool => a ≠ b) (fun b => (q b : ℝ)) (6 / 5) ∧
    δBad < discreteGaussianDelta 1 one_pos 1 one_pos (8 / 5) ∧
    ¬ DifferentiallyPrivate (fun a b : Bool => a ≠ b)
        (addNoise q (discreteGaussian 1 one_pos 0)) (8 / 5) δBad := by
  intro q δBad
  have hq1 : Sensitivity (fun a b : Bool => a ≠ b) (fun b => (q b : ℝ)) 1 := by
    intro a b hab
    cases a <;> cases b <;> simp [q] at hab ⊢
  have hgap : discreteGaussian 1 one_pos 0 1 <
      ENNReal.ofReal (Real.exp (8 / 5)) * discreteGaussian 1 one_pos 0 2 := by
    have hZ := discreteGaussian_norm_pos one_pos
    rw [discreteGaussian_apply, discreteGaussian_apply]
    simp only [sub_zero]
    rw [← ENNReal.ofReal_div_of_pos hZ, ← ENNReal.ofReal_div_of_pos hZ,
      ← ENNReal.ofReal_mul (Real.exp_pos _).le,
      ENNReal.ofReal_lt_ofReal_iff (mul_pos (Real.exp_pos _) (div_pos (Real.exp_pos _) hZ)),
      mul_div_assoc', div_lt_div_iff_of_pos_right hZ, ← Real.exp_add, Real.exp_lt_exp]
    norm_num
  have hlt : δBad < discreteGaussianDelta 1 one_pos 1 one_pos (8 / 5) := by
    set E := ENNReal.ofReal (Real.exp (8 / 5))
    set A := (discreteGaussian 1 one_pos 0).toOuterMeasure {y : ℤ | (2 : ℤ) ≤ y}
    set B := (discreteGaussian 1 one_pos 0).toOuterMeasure {y : ℤ | (3 : ℤ) ≤ y}
    set p1 := discreteGaussian 1 one_pos 0 1
    set p2 := discreteGaussian 1 one_pos 0 2
    have hsplit1 : (discreteGaussian 1 one_pos 0).toOuterMeasure {y : ℤ | (1 : ℤ) ≤ y} = p1 + A :=
      toOuterMeasure_ge_split _ 1
    have hsplit2 : A = p2 + B := toOuterMeasure_ge_split _ 2
    have hbad_eq : δBad = (p1 + A) - (E * p2 + E * B) := by
      dsimp only [δBad]
      rw [set_gt_eq_ge_int (k := 1) (by norm_num) (by norm_num),
        set_gt_eq_ge_int (k := 2) (by norm_num) (by norm_num), hsplit1]
      change (p1 + A) - E * A = (p1 + A) - (E * p2 + E * B)
      conv_lhs =>
        arg 2
        rw [hsplit2, mul_add]
    have hgood_eq : discreteGaussianDelta 1 one_pos 1 one_pos (8 / 5) = A - E * B := by
      unfold discreteGaussianDelta
      rw [set_gt_eq_ge_int (k := 2) (by norm_num) (by norm_num),
        set_gt_eq_ge_int (k := 3) (by norm_num) (by norm_num)]
    rw [hbad_eq, hgood_eq]
    have hA_top : A ≠ ⊤ := Probability.PMF.toOuterMeasure_ne_top _ _
    have hEB_top : E * B ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Probability.PMF.toOuterMeasure_ne_top _ _)
    have hp1_top : p1 ≠ ⊤ := (discreteGaussian 1 one_pos 0).apply_ne_top 1
    have hEp2_top : E * p2 ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top ((discreteGaussian 1 one_pos 0).apply_ne_top 2)
    have hEB_lt_A : E * B < A :=
      tsub_pos_iff_lt.mp (hgood_eq ▸ discreteGaussianDelta_pos one_pos one_pos (8 / 5))
    have hgapR : p1.toReal < (E * p2).toReal := (ENNReal.toReal_lt_toReal hp1_top hEp2_top).mpr hgap
    have hEBR : (E * B).toReal < A.toReal := (ENNReal.toReal_lt_toReal hEB_top hA_top).mpr hEB_lt_A
    rw [← ENNReal.toReal_lt_toReal (ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hp1_top, hA_top⟩)
        tsub_le_self) (ne_top_of_le_ne_top hA_top tsub_le_self)]
    rcases le_or_gt (p1 + A) (E * p2 + E * B) with hle | hgt
    · rw [tsub_eq_zero_of_le hle, ENNReal.toReal_zero,
        ENNReal.toReal_sub_of_le hEB_lt_A.le hA_top]
      linarith
    · rw [ENNReal.toReal_sub_of_le hgt.le (ENNReal.add_ne_top.mpr ⟨hp1_top, hA_top⟩),
        ENNReal.toReal_add hp1_top hA_top, ENNReal.toReal_add hEp2_top hEB_top,
        ENNReal.toReal_sub_of_le hEB_lt_A.le hA_top]
      linarith
  refine ⟨hq1.mono (by norm_num), hlt, ?_⟩
  rw [differentiallyPrivate_addNoise_discreteGaussian_exact_iff one_pos one_pos
    (by simpa only [Nat.cast_one] using hq1) ⟨false, true, Bool.false_ne_true, by norm_num [q]⟩]
  exact not_le.mpr hlt

end Witnesses

end Cslib.Privacy
