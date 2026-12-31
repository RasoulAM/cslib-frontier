/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Will Oursler
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Analysis.SpecialFunctions.LambertW
public import CslibFrontier.Foundations.Probability.SphericalMarginal
public import CslibFrontier.MachineLearning.Hopfield.Modern.Retrieval
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.MeasureTheory.Constructions.Pi
import CslibFrontier.Foundations.Data.Fin.CardFilter
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Modern continuous Hopfield networks: exponential storage capacity on the sphere

Formalizes the spherical random-pattern exponential storage capacity theorem and its supporting
spherical-cap and minimum-angle tail bounds from [Ramsauer2021, Section 2, Theorem 3; Appendix
A.1.5–A.1.6, Theorem A5 and Lemmas A13–A15], building on the exact spherical coordinate marginal
`sphericalMarginal` (`SphericalMarginal.lean`), the principal Lambert `W` branch `lambertW0`
(`LambertW.lean`), and the deterministic local storage criterion `isPatternStored_of_master`
(`Retrieval.lean`).

Two source-statement notes:

* **Cosine upper bound (Lemma A15):** `cos_le_one_sub_sq_div_five` proves
  `cos x ≤ 1 - x ^ 2 / 5` on `[0, π]` via `1 - cos x = 2 * sin (x / 2) ^ 2` and Jordan's
  inequality `Real.mul_le_sin`, avoiding the source's invalid infinite-product truncation on
  `(π / 2, π]`.
* **Standing assumption `1 < 2 N² β M²` (Theorem 3 / A5):** The printed statement of Theorem 3 / A5
  in [Ramsauer2021] omits the standing assumption `1 < 2 (N - 1) N β M²` from Appendix A.1.6.
  `storage_capacity` restores `1 < 2 * N ^ 2 * β * M ^ 2` (with corollaries
  `storage_capacity_of_assumeA` and `storage_capacity_floor`), and `storage_capacity_needs_assumeA`
  exhibits an explicit counterexample (`d = 10`, `β = 10⁻⁶`, `K = 1`, `p = 1 / 2`) where the
  printed hypotheses hold yet `β * M ^ 2 < 1` forces storage probability `0` for every `N ≥ 2`.

## Main definitions

* `Cslib.MachineLearning.Hopfield.Modern.sphereCapKappa`: spherical-cap constant
  `κ_m = (1 / (m * √π)) * Γ((m + 1) / 2) / Γ(m / 2)`.
* `Cslib.MachineLearning.Hopfield.Modern.minSphereAngle`: minimum pairwise geodesic angle
  `α_min = min_{i < j} arccos ⟪u i, u j⟫` among `N` vectors in `ℝ^d`.
* `Cslib.MachineLearning.Hopfield.Modern.scaledSpherePatterns`: law of `N` i.i.d. uniform patterns
  on the sphere of radius `M` in `EuclideanSpace ℝ (Fin d)`.
* `Cslib.MachineLearning.Hopfield.Modern.storageA`,
  `Cslib.MachineLearning.Hopfield.Modern.storageB`,
  `Cslib.MachineLearning.Hopfield.Modern.storageC`: parameters `a`, `b`, and exponential capacity
  base `c = b / W₀(exp (a + log b))` of Theorem 3 / A5.

## Main results

* `Cslib.MachineLearning.Hopfield.Modern.sphereCapKappa_le_inv_sqrt`,
  `Cslib.MachineLearning.Hopfield.Modern.sphereCapKappa_bounds`: upper and two-sided bounds on
  `κ_m` ([Ramsauer2021, Lemma A14]).
* `Cslib.MachineLearning.Hopfield.Modern.cos_le_one_sub_sq_div_five`: `cos x ≤ 1 - x ^ 2 / 5` on
  `[0, π]` ([Ramsauer2021, Lemma A15]).
* `Cslib.MachineLearning.Hopfield.Modern.sphericalMarginal_Ioi_cos_le`,
  `Cslib.MachineLearning.Hopfield.Modern.sphereMeasure_cap_le`,
  `Cslib.MachineLearning.Hopfield.Modern.brauchart_min_angle_lt_le`,
  `Cslib.MachineLearning.Hopfield.Modern.brauchart_min_angle_tail`: non-asymptotic spherical-cap
  and minimum-angle tail bounds (Brauchart et al. 2018; [Ramsauer2021, Lemma A13]).
* `Cslib.MachineLearning.Hopfield.Modern.storage_capacity`,
  `Cslib.MachineLearning.Hopfield.Modern.storage_capacity_of_assumeA`,
  `Cslib.MachineLearning.Hopfield.Modern.storage_capacity_floor`: exponential storage capacity on
  the sphere ([Ramsauer2021, Theorem 3 and Theorem A5]).
* `Cslib.MachineLearning.Hopfield.Modern.not_all_patterns_stored_of_mul_sq_lt_one`,
  `Cslib.MachineLearning.Hopfield.Modern.storage_capacity_needs_assumeA`: impossibility when
  `β * ‖X‖ ^ 2 < 1` and explicit counterexample showing the standing assumption cannot be omitted.

## References

* [H. Ramsauer et al., *Hopfield Networks is All You Need*][Ramsauer2021], Section 2 (Theorem 3)
  and Appendix A.1.5–A.1.6 (Theorem A5, Lemmas A13–A15).
-/

public noncomputable section

namespace Cslib.MachineLearning.Hopfield.Modern

open Cslib.ForMathlib (lambertW0 lambertW0_mul_exp lambertW0_pos lambertW0_le_iff)
open Cslib.ForMathlib.ProbabilityTheory (sphereMeasure ae_norm_eq_one_sphereMeasure
  sphericalMarginal sphericalMarginal_def sphericalMarginalNorm sphericalMarginalNorm_def
  sphericalMarginalNorm_pos sphericalMarginalDensity sphericalMarginalDensity_def
  sphericalMarginal_isProbabilityMeasure sphereMeasure_map_inner)
open Filter MeasureTheory Set
open scoped BigOperators ENNReal NNReal RealInnerProductSpace Topology

/-! ### Spherical-cap constant, cosine bound, and minimum-angle tail -/

section SphericalCapAndMinAngle

/-- Spherical-cap constant `κ_m = (1 / (m * √π)) * Γ((m + 1) / 2) / Γ(m / 2)`
([Ramsauer2021, Appendix A.1.5, Lemma A13]). Intended for `m ≥ 1`; for `m = 0`, returns `0`. -/
def sphereCapKappa (m : ℕ) : ℝ :=
  (1 / ((m : ℝ) * Real.sqrt Real.pi)) *
    (Real.Gamma (((m : ℝ) + 1) / 2) / Real.Gamma ((m : ℝ) / 2))

/-- Defining formula for `sphereCapKappa`. -/
theorem sphereCapKappa_def (m : ℕ) :
    sphereCapKappa m =
      (1 / ((m : ℝ) * Real.sqrt Real.pi)) *
        (Real.Gamma (((m : ℝ) + 1) / 2) / Real.Gamma ((m : ℝ) / 2)) := by
  rw [sphereCapKappa]

/-- `sphereCapKappa m > 0` for all `m ≥ 1`. -/
theorem sphereCapKappa_pos {m : ℕ} (hm : 1 ≤ m) : 0 < sphereCapKappa m := by
  have hmr : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  rw [sphereCapKappa_def]
  exact mul_pos (div_pos one_pos (mul_pos hmr (Real.sqrt_pos.mpr Real.pi_pos)))
    (div_pos (Real.Gamma_pos_of_pos (by linarith)) (Real.Gamma_pos_of_pos (by linarith)))

/-- Relation between `sphereCapKappa (d - 1)` and `sphericalMarginalNorm d` for `d ≥ 2`. -/
theorem sphereCapKappa_eq_inv_sphericalMarginalNorm {d : ℕ} (hd : 2 ≤ d) :
    sphereCapKappa (d - 1) = (sphericalMarginalNorm d)⁻¹ / ((d : ℝ) - 1) := by
  have hcast : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
  have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hG1 : Real.Gamma (((d : ℝ) - 1) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hG2 : Real.Gamma ((d : ℝ) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  rw [sphereCapKappa_def, sphericalMarginalNorm_def, hcast,
    show (d : ℝ) - 1 + 1 = (d : ℝ) by ring]
  field_simp [hd1.ne', hpi, hG1, hG2]

/-- Log-convexity (Gautschi) bound `Γ(x + 1 / 2) ≤ √x * Γ(x)` for `x > 0`. -/
private theorem gamma_add_half_le {x : ℝ} (hx : 0 < x) :
    Real.Gamma (x + 1 / 2) ≤ Real.sqrt x * Real.Gamma x := by
  have h := Real.Gamma_mul_add_mul_le_rpow_Gamma_mul_rpow_Gamma hx (by linarith : 0 < x + 1)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  rw [show (1 / 2 : ℝ) * x + 1 / 2 * (x + 1) = x + 1 / 2 by ring,
    Real.Gamma_add_one hx.ne', ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow] at h
  have hG : 0 < Real.Gamma x := Real.Gamma_pos_of_pos hx
  refine h.trans_eq ?_
  rw [Real.sqrt_mul hx.le, mul_left_comm, Real.mul_self_sqrt hG.le]

/-- Upper bound `sphereCapKappa m ≤ 1 / √(2 * π * m)` for every `m ≥ 1` (tightening the
`exp (1 / 12)` factor in [Ramsauer2021, Lemma A14]). -/
theorem sphereCapKappa_le_inv_sqrt {m : ℕ} (hm : 1 ≤ m) :
    sphereCapKappa m ≤ 1 / Real.sqrt (2 * Real.pi * (m : ℝ)) := by
  have hmr : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hx : (0 : ℝ) < (m : ℝ) / 2 := half_pos hmr
  have hG : 0 < Real.Gamma ((m : ℝ) / 2) := Real.Gamma_pos_of_pos hx
  have hrat : Real.Gamma (((m : ℝ) + 1) / 2) / Real.Gamma ((m : ℝ) / 2) ≤
      Real.sqrt ((m : ℝ) / 2) := by
    rw [div_le_iff₀ hG, show ((m : ℝ) + 1) / 2 = (m : ℝ) / 2 + 1 / 2 by ring]
    exact gamma_add_half_le hx
  rw [sphereCapKappa_def]
  have hpi : 0 < Real.pi := Real.pi_pos
  have hpref : 0 ≤ 1 / ((m : ℝ) * Real.sqrt Real.pi) := by positivity
  refine (mul_le_mul_of_nonneg_left hrat hpref).trans_eq ?_
  have hsq : Real.sqrt (2 * Real.pi * (m : ℝ)) * Real.sqrt ((m : ℝ) / 2) =
      (m : ℝ) * Real.sqrt Real.pi := by
    rw [← Real.sqrt_mul (by positivity),
      show 2 * Real.pi * (m : ℝ) * ((m : ℝ) / 2) = (m : ℝ) ^ 2 * Real.pi by ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hmr.le]
  have hs1 : Real.sqrt (2 * Real.pi * (m : ℝ)) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hs2 : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr hpi).ne'
  rw [one_div_mul_eq_div, div_eq_div_iff (mul_ne_zero hmr.ne' hs2) hs1, one_mul, mul_comm]
  exact hsq

private theorem exp_four_thirds_gt : (3.15 : ℝ) < Real.exp (4 / 3) := by
  have he4 : (53 : ℝ) < Real.exp 4 := by
    have h1 : (2.71 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    have h2 : (2.71 : ℝ) ^ 4 < (Real.exp 1) ^ 4 :=
      pow_lt_pow_left₀ h1 (by norm_num) (by norm_num)
    rw [← Real.exp_natCast_mul, Nat.cast_ofNat, mul_one] at h2
    linarith [show (53 : ℝ) < (2.71 : ℝ) ^ 4 by norm_num]
  by_contra hle
  push Not at hle
  have h3 : (Real.exp (4 / 3)) ^ 3 ≤ (3.15 : ℝ) ^ 3 :=
    pow_le_pow_left₀ (Real.exp_pos _).le hle 3
  rw [← Real.exp_natCast_mul] at h3
  have hmul : ((3 : ℕ) : ℝ) * (4 / 3 : ℝ) = 4 := by norm_num
  rw [hmul] at h3
  linarith [show (3.15 : ℝ) ^ 3 < 53 by norm_num]

private theorem inv_sqrt_two_pi_succ_le_sphereCapKappa {m : ℕ} (hm : 1 ≤ m) :
    1 / Real.sqrt (2 * Real.pi * ((m : ℝ) + 1)) ≤ sphereCapKappa m := by
  have hmr : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hpi : 0 < Real.pi := Real.pi_pos
  have hx : (0 : ℝ) < (m : ℝ) / 2 := half_pos hmr
  have hG := gamma_add_half_le (by linarith : 0 < (m : ℝ) / 2 + 1 / 2)
  rw [show (m : ℝ) / 2 + 1 / 2 + 1 / 2 = (m : ℝ) / 2 + 1 by ring,
    Real.Gamma_add_one hx.ne',
    show (m : ℝ) / 2 + 1 / 2 = ((m : ℝ) + 1) / 2 by ring] at hG
  have hG0 : 0 < Real.Gamma ((m : ℝ) / 2) := Real.Gamma_pos_of_pos hx
  have hs : 0 < Real.sqrt (((m : ℝ) + 1) / 2) := Real.sqrt_pos.mpr (by linarith)
  have hrat : ((m : ℝ) / 2) / Real.sqrt (((m : ℝ) + 1) / 2) ≤
      Real.Gamma (((m : ℝ) + 1) / 2) / Real.Gamma ((m : ℝ) / 2) := by
    rw [div_le_div_iff₀ hs hG0]
    linarith [show Real.Gamma (((m : ℝ) + 1) / 2) * Real.sqrt (((m : ℝ) + 1) / 2) =
      Real.sqrt (((m : ℝ) + 1) / 2) * Real.Gamma (((m : ℝ) + 1) / 2) by ring]
  rw [sphereCapKappa_def]
  have h1 := mul_le_mul_of_nonneg_left hrat
    (by positivity : 0 ≤ 1 / ((m : ℝ) * Real.sqrt Real.pi))
  refine le_trans (le_of_eq ?_) h1
  have hsq : Real.sqrt (2 * Real.pi * ((m : ℝ) + 1)) =
      2 * Real.sqrt Real.pi * Real.sqrt (((m : ℝ) + 1) / 2) := by
    have h2s : (2 : ℝ) = Real.sqrt 4 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    calc Real.sqrt (2 * Real.pi * ((m : ℝ) + 1))
        = Real.sqrt (4 * (Real.pi * (((m : ℝ) + 1) / 2))) := by congr 1; ring
      _ = Real.sqrt 4 * (Real.sqrt Real.pi * Real.sqrt (((m : ℝ) + 1) / 2)) := by
          rw [Real.sqrt_mul (by norm_num), Real.sqrt_mul hpi.le]
      _ = 2 * Real.sqrt Real.pi * Real.sqrt (((m : ℝ) + 1) / 2) := by
          rw [← h2s, mul_assoc]
  have hspi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr hpi).ne'
  rw [hsq]
  field_simp [hmr.ne', hspi, hs.ne']

private theorem sphereCapKappa_ge_lower {m : ℕ} (hm : 1 ≤ m) :
    1 / (Real.exp (1 / 6) * Real.sqrt (Real.exp 1 * Real.pi * (m : ℝ))) ≤ sphereCapKappa m := by
  have hmr : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hpi : 0 < Real.pi := Real.pi_pos
  have hden_pos : 0 < Real.exp (1 / 6) * Real.sqrt (Real.exp 1 * Real.pi * (m : ℝ)) := by
    positivity
  have hden_sq : (Real.exp (1 / 6) * Real.sqrt (Real.exp 1 * Real.pi * (m : ℝ))) ^ 2 =
      Real.exp (4 / 3) * Real.pi * (m : ℝ) := by
    rw [mul_pow, Real.sq_sqrt (by positivity), ← Real.exp_natCast_mul]
    have he : Real.exp (((2 : ℕ) : ℝ) * (1 / 6 : ℝ)) * Real.exp 1 = Real.exp (4 / 3) := by
      rw [← Real.exp_add]
      norm_num
    rw [← mul_assoc, ← mul_assoc, he]
  rcases eq_or_lt_of_le hm with rfl | hm2
  · have hk1 : sphereCapKappa 1 = 1 / Real.pi := by
      rw [sphereCapKappa_def]
      simp only [Nat.cast_one, one_mul, show ((1 : ℝ) + 1) / 2 = 1 by norm_num,
        Real.Gamma_one, Real.Gamma_one_half_eq]
      rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt hpi.le]
    rw [hk1]
    refine one_div_le_one_div_of_le hpi ?_
    have hsq : Real.pi ^ 2 ≤
        (Real.exp (1 / 6) * Real.sqrt (Real.exp 1 * Real.pi * (1 : ℝ))) ^ 2 := by
      simp only [Nat.cast_one, mul_one] at hden_sq
      rw [mul_one, hden_sq]
      have hpi_le : Real.pi ≤ Real.exp (4 / 3) := (Real.pi_lt_d2.trans exp_four_thirds_gt).le
      nlinarith only [hpi_le, hpi]
    simp only [Nat.cast_one] at hden_pos ⊢
    nlinarith only [hsq, hpi, hden_pos]
  · have hmr2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
    refine le_trans ?_ (inv_sqrt_two_pi_succ_le_sphereCapKappa hm)
    refine one_div_le_one_div_of_le (Real.sqrt_pos.mpr (by positivity)) ?_
    have hsq : (Real.sqrt (2 * Real.pi * ((m : ℝ) + 1))) ^ 2 ≤
        (Real.exp (1 / 6) * Real.sqrt (Real.exp 1 * Real.pi * (m : ℝ))) ^ 2 := by
      rw [Real.sq_sqrt (by positivity), hden_sq]
      have h1 : 2 * ((m : ℝ) + 1) ≤ 3 * (m : ℝ) := by linarith
      have h2 : 3 * (m : ℝ) ≤ Real.exp (4 / 3) * (m : ℝ) :=
        mul_le_mul_of_nonneg_right (by linarith [exp_four_thirds_gt]) hmr.le
      have h3 := mul_le_mul_of_nonneg_left (h1.trans h2) hpi.le
      linarith
    nlinarith only [hsq, hden_pos, Real.sqrt_nonneg (2 * Real.pi * ((m : ℝ) + 1))]

/-- **Two-sided bounds on `κ_m`** ([Ramsauer2021, Appendix A.1.5, Lemma A14]): for all `m ≥ 1`,
`1 / (exp (1 / 6) * √(e * π * m)) ≤ κ_m ≤ exp (1 / 12) / √(2 * π * m) < 1`. -/
theorem sphereCapKappa_bounds {m : ℕ} (hm : 1 ≤ m) :
    1 / (Real.exp (1 / 6) * Real.sqrt (Real.exp 1 * Real.pi * (m : ℝ))) ≤ sphereCapKappa m ∧
      sphereCapKappa m ≤ Real.exp (1 / 12) / Real.sqrt (2 * Real.pi * (m : ℝ)) ∧
      Real.exp (1 / 12) / Real.sqrt (2 * Real.pi * (m : ℝ)) < 1 := by
  have hmr1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hpi : 0 < Real.pi := Real.pi_pos
  refine ⟨sphereCapKappa_ge_lower hm, ?_, ?_⟩
  · exact (sphereCapKappa_le_inv_sqrt hm).trans
      (div_le_div_of_nonneg_right (Real.one_le_exp (by norm_num)) (Real.sqrt_nonneg _))
  · rw [div_lt_one (Real.sqrt_pos.mpr (by positivity))]
    have h1 : Real.exp (1 / 12) < 2 := by
      rw [← Real.exp_log (by norm_num : (0 : ℝ) < 2)]
      exact Real.exp_lt_exp.mpr (by linarith [Real.log_two_gt_d9])
    have h2 : (2 : ℝ) < Real.sqrt (2 * Real.pi * (m : ℝ)) := by
      have h6 : (4 : ℝ) < 2 * Real.pi * (m : ℝ) := by nlinarith only [Real.pi_gt_three, hmr1]
      have hlt := Real.sqrt_lt_sqrt (by norm_num) h6
      rwa [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at hlt
    exact h1.trans h2

/-- **Cosine upper bound** ([Ramsauer2021, Appendix A.1.5, Lemma A15]): for `0 ≤ x ≤ π`,
`cos x ≤ 1 - x ^ 2 / 5`. -/
theorem cos_le_one_sub_sq_div_five {x : ℝ} (hx0 : 0 ≤ x) (hxpi : x ≤ Real.pi) :
    Real.cos x ≤ 1 - x ^ 2 / 5 := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hsin : 2 / Real.pi * (x / 2) ≤ Real.sin (x / 2) :=
    Real.mul_le_sin (by linarith) (by linarith)
  have hsin' : x / Real.pi ≤ Real.sin (x / 2) := by
    linarith [show 2 / Real.pi * (x / 2) = x / Real.pi by ring]
  have hsq : (x / Real.pi) ^ 2 ≤ Real.sin (x / 2) ^ 2 :=
    pow_le_pow_left₀ (div_nonneg hx0 hpi.le) hsin' 2
  have hhalf : Real.cos x = 1 - 2 * Real.sin (x / 2) ^ 2 := by
    have h := Real.cos_two_mul (x / 2)
    have hs := Real.sin_sq_add_cos_sq (x / 2)
    rw [show 2 * (x / 2) = x by ring] at h
    linarith
  have hpi2 : Real.pi ^ 2 ≤ 10 := by
    nlinarith only [Real.pi_lt_d2, hpi]
  have h5 : x ^ 2 / 5 ≤ 2 * (x / Real.pi) ^ 2 := by
    rw [div_pow, show 2 * (x ^ 2 / Real.pi ^ 2) = x ^ 2 * (2 / Real.pi ^ 2) by ring,
      div_eq_mul_one_div]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg x)
    rw [div_le_div_iff₀ (by norm_num) (sq_pos_of_pos hpi)]
    linarith
  linarith

private theorem sphericalMarginal_compl_Ioo (d : ℕ) :
    sphericalMarginal d (Ioo (-1 : ℝ) 1)ᶜ = 0 := by
  rw [sphericalMarginal_def, withDensity_apply _ measurableSet_Ioo.compl]
  rw [setLIntegral_congr_fun (g := fun _ => 0) measurableSet_Ioo.compl]
  · exact lintegral_zero
  · intro t ht
    simp only [sphericalMarginalDensity_def, indicator_of_notMem ht, ENNReal.ofReal_zero]

private theorem cos_image_Ioo {θ : ℝ} (hθ0 : 0 ≤ θ) (hθpi : θ ≤ Real.pi) :
    Real.cos '' Ioo 0 θ = Ioo (Real.cos θ) 1 := by
  have hcos_ge : -1 ≤ Real.cos θ := Real.neg_one_le_cos θ
  ext t
  simp only [mem_image, mem_Ioo]
  constructor
  · rintro ⟨φ, ⟨hφ0, hφθ⟩, rfl⟩
    refine ⟨Real.strictAntiOn_cos ⟨hφ0.le, hφθ.le.trans hθpi⟩ ⟨hθ0, hθpi⟩ hφθ, ?_⟩
    rw [← Real.cos_zero]
    exact Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨hφ0.le, hφθ.le.trans hθpi⟩ hφ0
  · rintro ⟨ht1, ht2⟩
    have ht_lo : -1 ≤ t := hcos_ge.trans ht1.le
    refine ⟨Real.arccos t, ⟨?_, ?_⟩, Real.cos_arccos ht_lo ht2.le⟩
    · rw [← Real.arccos_one]
      exact Real.strictAntiOn_arccos ⟨ht_lo, ht2.le⟩ ⟨by norm_num, le_rfl⟩ ht2
    · rw [← Real.arccos_cos hθ0 hθpi]
      exact Real.strictAntiOn_arccos ⟨hcos_ge, Real.cos_le_one θ⟩ ⟨ht_lo, ht2.le⟩ ht1

private theorem sphericalMarginal_Ioi_cos_eq (d : ℕ) (θ : ℝ) :
    sphericalMarginal d (Ioi (Real.cos θ)) =
      ∫⁻ t in Ioo (Real.cos θ) 1,
        ENNReal.ofReal ((sphericalMarginalNorm d)⁻¹ * (1 - t ^ 2) ^ (((d : ℝ) - 3) / 2)) := by
  have hcos_ge : -1 ≤ Real.cos θ := Real.neg_one_le_cos θ
  rw [sphericalMarginal_def, withDensity_apply _ measurableSet_Ioi]
  have hcongr : ∀ t, ENNReal.ofReal (sphericalMarginalDensity d t) =
      (Ioo (-1 : ℝ) 1).indicator
        (fun s => ENNReal.ofReal ((sphericalMarginalNorm d)⁻¹ *
          (1 - s ^ 2) ^ (((d : ℝ) - 3) / 2))) t := by
    intro t
    by_cases ht : t ∈ Ioo (-1 : ℝ) 1
    · simp only [sphericalMarginalDensity_def, indicator_of_mem ht]
    · simp only [sphericalMarginalDensity_def, indicator_of_notMem ht, ENNReal.ofReal_zero]
  simp_rw [hcongr]
  rw [setLIntegral_indicator measurableSet_Ioo]
  have hinter : Ioi (Real.cos θ) ∩ Ioo (-1 : ℝ) 1 = Ioo (Real.cos θ) 1 := by
    ext t
    simp only [mem_inter_iff, mem_Ioi, mem_Ioo]
    exact ⟨fun ⟨h1, _, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨h1, lt_of_le_of_lt hcos_ge h1, h2⟩⟩
  rw [inter_comm, hinter]

private theorem sphericalMarginal_Ioi_cos_pi_eq_one {d : ℕ} (hd : 2 ≤ d) :
    sphericalMarginal d (Ioi (Real.cos Real.pi)) = 1 := by
  have : IsProbabilityMeasure (sphericalMarginal d) := sphericalMarginal_isProbabilityMeasure hd
  rw [Real.cos_pi]
  have hcompl : sphericalMarginal d (Ioi (-1 : ℝ))ᶜ = 0 :=
    measure_mono_null (compl_subset_compl.mpr Ioo_subset_Ioi_self)
      (sphericalMarginal_compl_Ioo d)
  rw [← measure_univ (μ := sphericalMarginal d),
    ← measure_add_measure_compl (μ := sphericalMarginal d) (s := Ioi (-1 : ℝ))
      measurableSet_Ioi, hcompl, add_zero]

private theorem sphericalMarginal_Ioi_cos_le_of_le_pi {d : ℕ} (hd : 2 ≤ d)
    {φ : ℝ} (hφ0 : 0 ≤ φ) (hφpi : φ ≤ Real.pi) :
    sphericalMarginal d (Ioi (Real.cos φ)) ≤
      ENNReal.ofReal (sphereCapKappa (d - 1) * φ ^ (d - 1)) := by
  have hZ : 0 < sphericalMarginalNorm d := sphericalMarginalNorm_pos hd
  have hinj : InjOn Real.cos (Ioo 0 φ) :=
    Real.strictAntiOn_cos.injOn.mono
      (show Ioo 0 φ ⊆ Icc 0 Real.pi from fun _ ht => ⟨ht.1.le, ht.2.le.trans hφpi⟩)
  have hderiv : ∀ t ∈ Ioo 0 φ, HasDerivWithinAt Real.cos (-Real.sin t) (Ioo 0 φ) t :=
    fun t _ => (Real.hasDerivAt_cos t).hasDerivWithinAt
  rw [sphericalMarginal_Ioi_cos_eq, ← cos_image_Ioo hφ0 hφpi,
    lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo hderiv hinj]
  have hpt : ∀ t ∈ Ioo 0 φ,
      ENNReal.ofReal |-Real.sin t| *
          ENNReal.ofReal ((sphericalMarginalNorm d)⁻¹ *
            (1 - Real.cos t ^ 2) ^ (((d : ℝ) - 3) / 2)) ≤
        ENNReal.ofReal ((sphericalMarginalNorm d)⁻¹ * t ^ (d - 2)) := fun t ht => by
    have hsin_pos : 0 < Real.sin t := Real.sin_pos_of_pos_of_lt_pi ht.1 (ht.2.trans_le hφpi)
    rw [abs_neg, abs_of_pos hsin_pos, ← ENNReal.ofReal_mul hsin_pos.le]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1cos : 1 - Real.cos t ^ 2 = Real.sin t ^ 2 := by linarith [Real.sin_sq_add_cos_sq t]
    have hd2r : ((2 : ℕ) : ℝ) * (((d : ℝ) - 3) / 2) + 1 = ((d - 2 : ℕ) : ℝ) := by
      rw [Nat.cast_sub hd]
      push_cast
      ring
    have hpow : Real.sin t * (Real.sin t ^ 2) ^ (((d : ℝ) - 3) / 2) = Real.sin t ^ (d - 2) := by
      rw [← Real.rpow_natCast (Real.sin t) 2, ← Real.rpow_mul hsin_pos.le, mul_comm,
        ← Real.rpow_add_one hsin_pos.ne', hd2r, Real.rpow_natCast]
    rw [h1cos, mul_left_comm, hpow]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hsin_pos.le (Real.sin_le ht.1.le) (d - 2)) (inv_nonneg.mpr hZ.le)
  refine (setLIntegral_mono_ae' measurableSet_Ioo (Eventually.of_forall hpt)).trans_eq ?_
  have hint : IntegrableOn (fun t : ℝ => (sphericalMarginalNorm d)⁻¹ * t ^ (d - 2)) (Ioo 0 φ) :=
    ((continuous_const.mul (continuous_pow (d - 2))).continuousOn.integrableOn_Icc).mono_set
      Ioo_subset_Icc_self
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (ae_restrict_of_forall_mem measurableSet_Ioo fun t ht =>
      mul_nonneg (inv_nonneg.mpr hZ.le) (pow_nonneg ht.1.le _))]
  congr 1
  have hd2r' : ((d - 2 : ℕ) : ℝ) + 1 = (d : ℝ) - 1 := by
    rw [Nat.cast_sub hd]
    push_cast
    ring
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hφ0,
    intervalIntegral.integral_const_mul, integral_pow, show d - 2 + 1 = d - 1 by omega,
    zero_pow (by omega : d - 1 ≠ 0), sub_zero, hd2r',
    sphereCapKappa_eq_inv_sphericalMarginalNorm hd]
  ring

private theorem one_le_ofReal_sphereCapKappa_mul_pow {d : ℕ} (hd : 2 ≤ d)
    {θ : ℝ} (hθpi : Real.pi ≤ θ) :
    (1 : ℝ≥0∞) ≤ ENNReal.ofReal (sphereCapKappa (d - 1) * θ ^ (d - 1)) := by
  calc (1 : ℝ≥0∞) = sphericalMarginal d (Ioi (Real.cos Real.pi)) :=
        (sphericalMarginal_Ioi_cos_pi_eq_one hd).symm
    _ ≤ ENNReal.ofReal (sphereCapKappa (d - 1) * Real.pi ^ (d - 1)) :=
        sphericalMarginal_Ioi_cos_le_of_le_pi hd Real.pi_pos.le le_rfl
    _ ≤ ENNReal.ofReal (sphereCapKappa (d - 1) * θ ^ (d - 1)) :=
        ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ Real.pi_pos.le hθpi (d - 1)) (sphereCapKappa_pos (by omega)).le)

/-- Non-asymptotic spherical-cap upper bound on the 1D marginal `sphericalMarginal d` for `d ≥ 2`
and all `0 ≤ θ`:
`sphericalMarginal d (Ioi (cos θ)) ≤ ENNReal.ofReal (sphereCapKappa (d - 1) * θ ^ (d - 1))`. -/
theorem sphericalMarginal_Ioi_cos_le {d : ℕ} (hd : 2 ≤ d) {θ : ℝ} (hθ0 : 0 ≤ θ) :
    sphericalMarginal d (Ioi (Real.cos θ)) ≤
      ENNReal.ofReal (sphereCapKappa (d - 1) * θ ^ (d - 1)) := by
  have : IsProbabilityMeasure (sphericalMarginal d) := sphericalMarginal_isProbabilityMeasure hd
  by_cases hθpi : θ ≤ Real.pi
  · exact sphericalMarginal_Ioi_cos_le_of_le_pi hd hθ0 hθpi
  · exact ((measure_mono (subset_univ _)).trans_eq measure_univ).trans
      (one_le_ofReal_sphereCapKappa_mul_pow hd (not_le.mp hθpi).le)

/-- Spherical-cap bound for `sphereMeasure d` (`d ≥ 2`, `‖e‖ = 1`, all `θ ≥ 0`):
`sphereMeasure d {x | arccos ⟪x, e⟫ < θ} ≤ ENNReal.ofReal (sphereCapKappa (d - 1) * θ ^ (d - 1))`.
-/
theorem sphereMeasure_cap_le {d : ℕ} (hd : 2 ≤ d)
    {e : EuclideanSpace ℝ (Fin d)} (he : ‖e‖ = 1) {θ : ℝ} (hθ : 0 ≤ θ) :
    sphereMeasure d {x | Real.arccos ⟪x, e⟫ < θ} ≤
      ENNReal.ofReal (sphereCapKappa (d - 1) * θ ^ (d - 1)) := by
  have : IsProbabilityMeasure (sphericalMarginal d) := sphericalMarginal_isProbabilityMeasure hd
  by_cases hθpi : θ ≤ Real.pi
  · have hmeas : Measurable (fun x : EuclideanSpace ℝ (Fin d) => ⟪x, e⟫) :=
      (continuous_id.inner continuous_const).measurable
    have hset : MeasurableSet {t : ℝ | Real.arccos t < θ} :=
      (isOpen_lt Real.continuous_arccos continuous_const).measurableSet
    have hmap : sphereMeasure d {x | Real.arccos ⟪x, e⟫ < θ} =
        sphericalMarginal d {t : ℝ | Real.arccos t < θ} := by
      rw [← sphereMeasure_map_inner hd he, Measure.map_apply hmeas hset]
      rfl
    rw [hmap]
    have hsub : {t : ℝ | Real.arccos t < θ} ⊆ Ioi (Real.cos θ) ∪ (Ioo (-1 : ℝ) 1)ᶜ := by
      intro t ht
      by_cases hmem : t ∈ Ioo (-1 : ℝ) 1
      · left
        rw [mem_Ioi]
        by_contra hle
        push Not at hle
        have h1 : θ ≤ Real.arccos t := by
          rw [← Real.arccos_cos hθ hθpi]
          exact Real.strictAntiOn_arccos.antitoneOn ⟨hmem.1.le, hmem.2.le⟩
            ⟨Real.neg_one_le_cos θ, Real.cos_le_one θ⟩ hle
        exact not_lt_of_ge h1 ht
      · exact Or.inr hmem
    calc sphericalMarginal d {t : ℝ | Real.arccos t < θ}
        ≤ sphericalMarginal d (Ioi (Real.cos θ) ∪ (Ioo (-1 : ℝ) 1)ᶜ) := measure_mono hsub
      _ ≤ sphericalMarginal d (Ioi (Real.cos θ)) + sphericalMarginal d (Ioo (-1 : ℝ) 1)ᶜ :=
          measure_union_le _ _
      _ = sphericalMarginal d (Ioi (Real.cos θ)) := by
          rw [sphericalMarginal_compl_Ioo d, add_zero]
      _ ≤ ENNReal.ofReal (sphereCapKappa (d - 1) * θ ^ (d - 1)) :=
          sphericalMarginal_Ioi_cos_le hd hθ
  · exact ((measure_mono (subset_univ _)).trans_eq measure_univ).trans
      (one_le_ofReal_sphereCapKappa_mul_pow hd (not_le.mp hθpi).le)

private theorem measurePreserving_pi_pair {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {N : ℕ} {i j : Fin N} (hij : i ≠ j) :
    MeasurePreserving (fun u : Fin N → α => (u i, u j))
      (Measure.pi fun _ : Fin N => μ) (μ.prod μ) := by
  cases N with
  | zero => exact i.elim0
  | succ n =>
    obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq hij.symm
    have h1 := measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => μ) i
    have h2 : MeasurePreserving (Prod.map id (Function.eval k))
        (μ.prod (Measure.pi fun _ : Fin n => μ)) (μ.prod μ) :=
      (MeasurePreserving.id μ).prod (measurePreserving_eval (fun _ : Fin n => μ) k)
    have hcomp := h2.comp h1
    have heq : (Prod.map id (Function.eval k) ∘
        MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => α) i) =
        fun u : Fin (n + 1) → α => (u i, u j) := by
      funext u
      exact Prod.ext rfl (congrArg u hk)
    rwa [heq] at hcomp

/-- Minimum pairwise geodesic angle `α_min = min_{i < j} arccos ⟪u i, u j⟫` among `N` vectors in
`EuclideanSpace ℝ (Fin d)` ([Ramsauer2021, Appendix A.1.5, Lemma A13]). Intended for `N ≥ 2` and
unit vectors `‖u i‖ = 1`; for `N ≤ 1`, returns `Real.pi`. -/
def minSphereAngle {d N : ℕ} (u : Fin N → EuclideanSpace ℝ (Fin d)) : ℝ :=
  if h : (Finset.univ.filter fun p : Fin N × Fin N => p.1 < p.2).Nonempty then
    (Finset.univ.filter fun p : Fin N × Fin N => p.1 < p.2).inf' h
      (fun p => Real.arccos ⟪u p.1, u p.2⟫)
  else Real.pi

/-- Defining formula for `minSphereAngle`. -/
theorem minSphereAngle_def {d N : ℕ} (u : Fin N → EuclideanSpace ℝ (Fin d)) :
    minSphereAngle u =
      if h : (Finset.univ.filter fun p : Fin N × Fin N => p.1 < p.2).Nonempty then
        (Finset.univ.filter fun p : Fin N × Fin N => p.1 < p.2).inf' h
          (fun p => Real.arccos ⟪u p.1, u p.2⟫)
      else Real.pi := by
  rw [minSphereAngle]

/-- For `N ≥ 2`, `θ ≤ minSphereAngle u` iff `θ ≤ arccos ⟪u i, u j⟫` for all `i < j`. -/
theorem le_minSphereAngle_iff {d N : ℕ} (hN : 2 ≤ N)
    (u : Fin N → EuclideanSpace ℝ (Fin d)) (θ : ℝ) :
    θ ≤ minSphereAngle u ↔ ∀ i j : Fin N, i < j → θ ≤ Real.arccos ⟪u i, u j⟫ := by
  have hne : (Finset.univ.filter fun p : Fin N × Fin N => p.1 < p.2).Nonempty := by
    refine ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), ?_⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, show (0 : ℕ) < 1 by norm_num⟩
  rw [minSphereAngle_def, dite_eq_left hne]
  simp only [Finset.le_inf'_iff, Finset.mem_filter, Finset.mem_univ, true_and, Prod.forall]

private theorem pi_sphereMeasure_pair_lt_le {d N : ℕ} (hd : 2 ≤ d) {θ : ℝ} (hθ : 0 ≤ θ)
    {i j : Fin N} (hij : i ≠ j) :
    Measure.pi (fun _ : Fin N => sphereMeasure d) {u | Real.arccos ⟪u i, u j⟫ < θ} ≤
      ENNReal.ofReal (sphereCapKappa (d - 1) * θ ^ (d - 1)) := by
  let μ : Measure (EuclideanSpace ℝ (Fin d)) := sphereMeasure d
  have hmp := measurePreserving_pi_pair (μ := μ) hij
  let A : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :=
    {q | Real.arccos ⟪q.1, q.2⟫ < θ}
  have hA : MeasurableSet A :=
    (isOpen_lt (Real.continuous_arccos.comp (continuous_fst.inner continuous_snd))
      continuous_const).measurableSet
  have heq : Measure.pi (fun _ : Fin N => μ) {u | Real.arccos ⟪u i, u j⟫ < θ} =
      (μ.prod μ) A := by
    rw [← hmp.measure_preimage hA.nullMeasurableSet]
    rfl
  rw [heq, Measure.prod_apply hA]
  have hae : ∀ᵐ x ∂μ, μ (Prod.mk x ⁻¹' A) ≤
      ENNReal.ofReal (sphereCapKappa (d - 1) * θ ^ (d - 1)) := by
    filter_upwards [ae_norm_eq_one_sphereMeasure (d := d) (by omega)] with x hx
    have hsec : Prod.mk x ⁻¹' A = {y | Real.arccos ⟪y, x⟫ < θ} := by
      ext y
      simp only [A, mem_preimage, mem_ofPred_eq, real_inner_comm x y]
    rw [hsec]
    exact sphereMeasure_cap_le hd hx hθ
  calc ∫⁻ x, μ (Prod.mk x ⁻¹' A) ∂μ
      ≤ ∫⁻ _x, ENNReal.ofReal (sphereCapKappa (d - 1) * θ ^ (d - 1)) ∂μ :=
        lintegral_mono_ae hae
    _ = ENNReal.ofReal (sphereCapKappa (d - 1) * θ ^ (d - 1)) := by
        rw [lintegral_const, measure_univ, mul_one]

/-- Union-bound upper estimate on the lower tail of the minimum pairwise angle of `N` i.i.d. uniform
points on `S^{d - 1}` (`d ≥ 2`, `θ ≥ 0`):
`ℙ(∃ i < j, arccos ⟪u i, u j⟫ < θ) ≤ (κ_{d - 1} / 2) * N ^ 2 * θ ^ (d - 1)`. -/
theorem brauchart_min_angle_lt_le {d N : ℕ} (hd : 2 ≤ d) {θ : ℝ} (hθ : 0 ≤ θ) :
    Measure.pi (fun _ : Fin N => sphereMeasure d)
        {u | ∃ i j : Fin N, i < j ∧ Real.arccos ⟪u i, u j⟫ < θ} ≤
      ENNReal.ofReal (sphereCapKappa (d - 1) / 2 * (N : ℝ) ^ 2 * θ ^ (d - 1)) := by
  let μ : Measure (EuclideanSpace ℝ (Fin d)) := sphereMeasure d
  let P : Finset (Fin N × Fin N) := Finset.univ.filter fun p => p.1 < p.2
  have hsub : {u : Fin N → EuclideanSpace ℝ (Fin d) |
        ∃ i j : Fin N, i < j ∧ Real.arccos ⟪u i, u j⟫ < θ} ⊆
      ⋃ p ∈ P, {u | Real.arccos ⟪u p.1, u p.2⟫ < θ} := by
    rintro u ⟨i, j, hij, hlt⟩
    exact mem_biUnion
      (show (i, j) ∈ P from Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩) hlt
  have hcard_le : (P.card : ℝ) ≤ (N : ℝ) ^ 2 / 2 := by
    have h2 : 2 * P.card ≤ N * N := by
      have hch : P.card = Nat.choose N 2 := Fin.card_lt_pairs_eq_choose_two N
      rw [hch, Nat.choose_two_right]
      exact (Nat.mul_div_le (N * (N - 1)) 2).trans (Nat.mul_le_mul_left N (Nat.sub_le N 1))
    have h2r : (2 : ℝ) * (P.card : ℝ) ≤ (N : ℝ) * (N : ℝ) := by exact_mod_cast h2
    linarith [sq (N : ℝ)]
  have hκ_nn : 0 ≤ sphereCapKappa (d - 1) * θ ^ (d - 1) :=
    mul_nonneg (sphereCapKappa_pos (by omega)).le (pow_nonneg hθ _)
  calc Measure.pi (fun _ : Fin N => μ)
          {u | ∃ i j : Fin N, i < j ∧ Real.arccos ⟪u i, u j⟫ < θ}
      ≤ ∑ p ∈ P,
          Measure.pi (fun _ : Fin N => μ) {u | Real.arccos ⟪u p.1, u p.2⟫ < θ} :=
        (measure_mono hsub).trans (measure_biUnion_finset_le _ _)
    _ ≤ ∑ _p ∈ P,
          ENNReal.ofReal (sphereCapKappa (d - 1) * θ ^ (d - 1)) :=
        Finset.sum_le_sum fun p hp =>
          pi_sphereMeasure_pair_lt_le hd hθ (Finset.mem_filter.mp hp).2.ne
    _ = ENNReal.ofReal ((P.card : ℝ) *
          (sphereCapKappa (d - 1) * θ ^ (d - 1))) := by
        rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
          ENNReal.ofReal_natCast]
    _ ≤ ENNReal.ofReal (sphereCapKappa (d - 1) / 2 * (N : ℝ) ^ 2 * θ ^ (d - 1)) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have := mul_le_mul_of_nonneg_right hcard_le hκ_nn
        linarith [show (N : ℝ) ^ 2 / 2 * (sphereCapKappa (d - 1) * θ ^ (d - 1)) =
          sphereCapKappa (d - 1) / 2 * (N : ℝ) ^ 2 * θ ^ (d - 1) by ring]

/-- **Minimum-angle tail bound** (Brauchart et al. 2018; [Ramsauer2021, Appendix A.1.5,
Lemma A13]): for `d ≥ 2`, `N ≥ 2`, and `δ ≥ 0`,
`ℙ(N ^ (2 / (d - 1)) * α_min ≥ δ) ≥ 1 - (κ_{d - 1} / 2) * δ ^ (d - 1)`. -/
theorem brauchart_min_angle_tail {d N : ℕ} (hd : 2 ≤ d) (hN : 2 ≤ N) {δ : ℝ} (hδ : 0 ≤ δ) :
    ENNReal.ofReal (1 - sphereCapKappa (d - 1) / 2 * δ ^ (d - 1)) ≤
      Measure.pi (fun _ : Fin N => sphereMeasure d)
        {u | δ ≤ (N : ℝ) ^ (2 / ((d : ℝ) - 1)) * minSphereAngle u} := by
  have hNr : (0 : ℝ) < (N : ℝ) := by
    have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  set s : ℝ := (N : ℝ) ^ (2 / ((d : ℝ) - 1))
  have hs_pos : 0 < s := Real.rpow_pos_of_pos hNr _
  set θ : ℝ := δ / s
  have hθ : 0 ≤ θ := div_nonneg hδ hs_pos.le
  let B : Set (Fin N → EuclideanSpace ℝ (Fin d)) :=
    {u | ∃ i j : Fin N, i < j ∧ Real.arccos ⟪u i, u j⟫ < θ}
  have hB_meas : MeasurableSet B := by
    have : B = ⋃ i : Fin N, ⋃ j : Fin N, ⋃ _ : i < j, {u | Real.arccos ⟪u i, u j⟫ < θ} := by
      ext u
      simp [B]
    rw [this]
    refine MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun j =>
      MeasurableSet.iUnion fun _ => ?_
    exact (isOpen_lt (Real.continuous_arccos.comp
      ((continuous_apply i).inner (continuous_apply j))) continuous_const).measurableSet
  have hcompl_eq : Bᶜ = {u | δ ≤ s * minSphereAngle u} := by
    ext u
    simp only [B, mem_compl_iff, mem_ofPred_eq, not_exists, not_and, not_lt]
    rw [← div_le_iff₀' hs_pos, le_minSphereAngle_iff hN]
  have hspow : s ^ (d - 1) = (N : ℝ) ^ 2 := by
    dsimp only [s]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hNr.le, Nat.cast_sub (by omega : 1 ≤ d),
      Nat.cast_one, div_mul_cancel₀ 2 hd1.ne', Real.rpow_two]
  have hB_le : Measure.pi (fun _ : Fin N => sphereMeasure d) B ≤
      ENNReal.ofReal (sphereCapKappa (d - 1) / 2 * δ ^ (d - 1)) := by
    refine (brauchart_min_angle_lt_le hd hθ).trans_eq ?_
    congr 1
    dsimp only [θ]
    rw [div_pow, hspow]
    field_simp [hNr.ne']
  rw [← hcompl_eq, prob_compl_eq_one_sub hB_meas]
  have hκδ_nn : 0 ≤ sphereCapKappa (d - 1) / 2 * δ ^ (d - 1) :=
    mul_nonneg (div_nonneg (sphereCapKappa_pos (by omega)).le (by norm_num)) (pow_nonneg hδ _)
  rw [ENNReal.ofReal_sub 1 hκδ_nn, ENNReal.ofReal_one]
  exact tsub_le_tsub_left hB_le 1

end SphericalCapAndMinAngle

/-! ### Exponential storage capacity (Theorem 3 / A5) and omitted-hypothesis witness -/

section StorageCapacity

/-- Law of `N` i.i.d. patterns drawn uniformly from the Euclidean sphere of radius `M` in
`EuclideanSpace ℝ (Fin d)`, defined as the `N`-fold product of
`(sphereMeasure d).map (fun u => M • u)`. Intended for `d ≥ 1` and `M > 0`. -/
def scaledSpherePatterns (d N : ℕ) (M : ℝ) :
    Measure (Fin N → EuclideanSpace ℝ (Fin d)) :=
  Measure.pi fun _ : Fin N => (sphereMeasure d).map (fun u => M • u)

/-- Defining formula for `scaledSpherePatterns`. -/
theorem scaledSpherePatterns_def (d N : ℕ) (M : ℝ) :
    scaledSpherePatterns d N M =
      Measure.pi fun _ : Fin N => (sphereMeasure d).map (fun u => M • u) := by
  rw [scaledSpherePatterns]

/-- `scaledSpherePatterns d N M` is a probability measure. -/
instance isProbabilityMeasure_scaledSpherePatterns (d N : ℕ) (M : ℝ) :
    IsProbabilityMeasure (scaledSpherePatterns d N M) := by
  have hsm : Measurable (fun u : EuclideanSpace ℝ (Fin d) => M • u) :=
    (continuous_id.const_smul M).measurable
  have hfac : ∀ _ : Fin N, IsProbabilityMeasure ((sphereMeasure d).map (fun u => M • u)) :=
    fun _ => ⟨by rw [Measure.map_apply hsm MeasurableSet.univ, preimage_univ, measure_univ]⟩
  rw [scaledSpherePatterns_def]
  infer_instance

/-- `scaledSpherePatterns d N M` equals the pushforward of `N` i.i.d. unit-sphere vectors under
coordinatewise scaling `u ↦ (i ↦ M • u i)`. -/
theorem scaledSpherePatterns_eq_map (d N : ℕ) (M : ℝ) :
    scaledSpherePatterns d N M =
      (Measure.pi fun _ : Fin N => sphereMeasure d).map (fun u i => M • u i) := by
  have hsm : Measurable (fun u : EuclideanSpace ℝ (Fin d) => M • u) :=
    (continuous_id.const_smul M).measurable
  rw [scaledSpherePatterns_def]
  exact (Measure.pi_map_pi (μ := fun _ : Fin N => sphereMeasure d)
    (f := fun _ u => M • u) (fun _ => hsm.aemeasurable)).symm

/-- Parameter `a = (2 / (d - 1)) * (1 + log (2 * β * K ^ 2 * p * (d - 1)))` of Theorem 3 / A5
([Ramsauer2021, Section 2, Theorem 3; Appendix A.1.6, Theorem A5]).
Intended for `d ≥ 2`, `β > 0`, `K > 0`, and `0 < p ≤ 1`. -/
def storageA (d : ℕ) (β K p : ℝ) : ℝ :=
  2 / ((d : ℝ) - 1) * (1 + Real.log (2 * β * K ^ 2 * p * ((d : ℝ) - 1)))

/-- Defining formula for `storageA`. -/
theorem storageA_def (d : ℕ) (β K p : ℝ) :
    storageA d β K p =
      2 / ((d : ℝ) - 1) * (1 + Real.log (2 * β * K ^ 2 * p * ((d : ℝ) - 1))) := by
  rw [storageA]

/-- Parameter `b = 2 * K ^ 2 * β / 5` of Theorem 3 / A5 ([Ramsauer2021, Section 2, Theorem 3;
Appendix A.1.6, Theorem A5]). -/
def storageB (β K : ℝ) : ℝ :=
  2 * K ^ 2 * β / 5

/-- Defining formula for `storageB`. -/
theorem storageB_def (β K : ℝ) : storageB β K = 2 * K ^ 2 * β / 5 := by
  rw [storageB]

/-- Exponential capacity base `c = b / W₀(exp (a + log b))` of Theorem 3 / A5
([Ramsauer2021, Section 2, Theorem 3; Appendix A.1.6, Theorem A5]).
Intended for `d ≥ 2`, `β > 0`, `K > 0`, and `0 < p ≤ 1`. -/
def storageC (d : ℕ) (β K p : ℝ) : ℝ :=
  storageB β K / lambertW0 (Real.exp (storageA d β K p + Real.log (storageB β K)))

/-- Defining formula for `storageC`. -/
theorem storageC_def (d : ℕ) (β K p : ℝ) :
    storageC d β K p =
      storageB β K / lambertW0 (Real.exp (storageA d β K p + Real.log (storageB β K))) := by
  rw [storageC]

/-- `storageB β K > 0` for `β > 0` and `K > 0`. -/
theorem storageB_pos {β K : ℝ} (hβ : 0 < β) (hK : 0 < K) : 0 < storageB β K := by
  rw [storageB_def]
  positivity

/-- `storageC d β K p > 0` for `β > 0` and `K > 0`. -/
theorem storageC_pos (d : ℕ) {β K : ℝ} (hβ : 0 < β) (hK : 0 < K) (p : ℝ) :
    0 < storageC d β K p := by
  rw [storageC_def]
  exact div_pos (storageB_pos hβ hK) (lambertW0_pos (Real.exp_pos _))

/-- Defining equation `a * c + c * log c = b` satisfied by `c = storageC d β K p`
([Ramsauer2021, Appendix A.1.6, proof of Theorem A5]). -/
theorem storageC_eq (d : ℕ) {β K : ℝ} (hβ : 0 < β) (hK : 0 < K) (p : ℝ) :
    storageA d β K p * storageC d β K p +
      storageC d β K p * Real.log (storageC d β K p) = storageB β K := by
  set a := storageA d β K p
  set b := storageB β K
  have hb : 0 < b := storageB_pos hβ hK
  set w := lambertW0 (Real.exp (a + Real.log b))
  have hw : 0 < w := lambertW0_pos (Real.exp_pos _)
  have hweq : w * Real.exp w = Real.exp (a + Real.log b) :=
    lambertW0_mul_exp (le_trans (neg_nonpos.mpr (Real.exp_pos _).le) (Real.exp_pos _).le)
  have hlog : Real.log w + w = a + Real.log b := by
    have h := congrArg Real.log hweq
    rwa [Real.log_mul hw.ne' (Real.exp_pos w).ne', Real.log_exp, Real.log_exp] at h
  rw [storageC_def, Real.log_div hb.ne' hw.ne']
  have h1 : a + (Real.log b - Real.log w) = w := by linarith
  calc a * (b / w) + b / w * (Real.log b - Real.log w)
      = (b / w) * (a + (Real.log b - Real.log w)) := by ring
    _ = (b / w) * w := by rw [h1]
    _ = b := div_mul_cancel₀ b hw.ne'

/-- Lower-bound equivalence for `storageC`: for `β > 0`, `K > 0`, and `c₀ > 0`,
`c₀ ≤ storageC d β K p ↔ storageA d β K p + log c₀ ≤ storageB β K / c₀`. -/
theorem le_storageC_iff (d : ℕ) {β K c₀ : ℝ} (hβ : 0 < β) (hK : 0 < K) (p : ℝ) (hc₀ : 0 < c₀) :
    c₀ ≤ storageC d β K p ↔
      storageA d β K p + Real.log c₀ ≤ storageB β K / c₀ := by
  set a := storageA d β K p
  set b := storageB β K
  have hb : 0 < b := storageB_pos hβ hK
  set x := Real.exp (a + Real.log b)
  have hx_pos : 0 < x := Real.exp_pos _
  have hx_dom : -Real.exp (-1) ≤ x :=
    le_trans (neg_nonpos.mpr (Real.exp_pos _).le) hx_pos.le
  have hw_pos : 0 < lambertW0 x := lambertW0_pos hx_pos
  have hbc_dom : (-1 : ℝ) ≤ b / c₀ := le_trans (by norm_num) (div_nonneg hb.le hc₀.le)
  rw [storageC_def, le_div_iff₀ hw_pos, mul_comm, ← le_div_iff₀ hc₀,
    lambertW0_le_iff hx_dom hbc_dom]
  have hx_eq : x = Real.exp a * b := by
    dsimp only [x]
    rw [Real.exp_add, Real.exp_log hb]
  rw [hx_eq, ← Real.exp_le_exp (x := a + Real.log c₀), Real.exp_add, Real.exp_log hc₀]
  constructor
  · intro h
    have h1 := mul_le_mul_of_nonneg_right h hc₀.le
    have h2 : b / c₀ * Real.exp (b / c₀) * c₀ = b * Real.exp (b / c₀) := by
      field_simp [hc₀.ne']
    rw [h2] at h1
    exact le_of_mul_le_mul_left (by linarith) hb
  · intro h
    have h1 := mul_le_mul_of_nonneg_left h hb.le
    have h2 : b * (Real.exp a * c₀) = (Real.exp a * b) * c₀ := by ring
    rw [h2] at h1
    have h3 := (le_div_iff₀ hc₀).mpr h1
    linarith [show b * Real.exp (b / c₀) / c₀ = b / c₀ * Real.exp (b / c₀) by ring]

/-- If `0 ≤ β`, `β * ‖X‖ ^ 2 < 1`, and `|ι| ≥ 2`, `update β X` is a global contraction on `E`, so
no family of sets `S` can simultaneously store all patterns. -/
theorem not_all_patterns_stored_of_mul_sq_lt_one {ι E : Type*} [Fintype ι] [Nontrivial ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {β : ℝ} (hβ : 0 ≤ β) (X : ι → E) (hlt : β * ‖X‖ ^ 2 < 1) (S : ι → Set E) :
    ¬ ∀ i : ι, IsPatternStored β X S i := by
  intro hS
  obtain ⟨i, j, hij⟩ := exists_pair_ne ι
  obtain ⟨_, xᵢ, hxᵢ, hfᵢ, _, _, hdisj⟩ := isPatternStored_iff.mp (hS i)
  obtain ⟨_, xⱼ, hxⱼ, hfⱼ, _, _, _⟩ := isPatternStored_iff.mp (hS j)
  have hcon := contractingWith_update_of_center hβ hlt X 0
    fun k => by simpa only [sub_zero] using norm_le_pi_norm X k
  exact Set.disjoint_left.mp (hdisj j hij.symm) hxᵢ (hcon.fixedPoint_unique' hfᵢ hfⱼ ▸ hxⱼ)

private theorem pi_norm_eq_of_forall_norm_eq {ι E : Type*} [Fintype ι] [Nonempty ι]
    [NormedAddCommGroup E] {X : ι → E} {M : ℝ} (hM : 0 ≤ M) (hX : ∀ i, ‖X i‖ = M) :
    ‖X‖ = M :=
  le_antisymm ((pi_norm_le_iff_of_nonneg hM).mpr fun i => (hX i).le) <|
    let ⟨i₀⟩ := ‹Nonempty ι›
    (hX i₀).symm.le.trans (norm_le_pi_norm X i₀)

private theorem sphereMeasure_compl_sphere {d : ℕ} (hd : 1 ≤ d) :
    sphereMeasure d (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)ᶜ = 0 := by
  have hae : ∀ᵐ x ∂sphereMeasure d, x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 := by
    filter_upwards [ae_norm_eq_one_sphereMeasure hd] with x hx
    simpa only [Metric.mem_sphere, dist_zero_right] using hx
  exact ae_iff.mp hae

private theorem pi_sphereMeasure_exists_norm_ne_one {d N : ℕ} (hd : 1 ≤ d) :
    Measure.pi (fun _ : Fin N => sphereMeasure d) (⋃ i : Fin N, {u | ‖u i‖ ≠ 1}) = 0 := by
  refine measure_iUnion_null fun i => ?_
  have hmp := measurePreserving_eval (fun _ : Fin N => sphereMeasure d) i
  have hset : {u : Fin N → EuclideanSpace ℝ (Fin d) | ‖u i‖ ≠ 1} =
      Function.eval i ⁻¹' (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)ᶜ := by
    ext u
    simp
  rw [hset, hmp.measure_preimage Metric.isClosed_sphere.measurableSet.compl.nullMeasurableSet]
  exact sphereMeasure_compl_sphere hd

private theorem storage_capacity_tail_le_p {d N : ℕ} (hd : 2 ≤ d) (hN : 2 ≤ N)
    {β K p : ℝ} (hβ : 0 < β) (hK : 0 < K) (hp0 : 0 < p)
    (hN_le : (N : ℝ) ≤ Real.sqrt p * (storageC d β K p) ^ (((d : ℝ) - 1) / 4))
    (hassume : 1 < 2 * (N : ℝ) ^ 2 * β * (K * Real.sqrt ((d : ℝ) - 1)) ^ 2) :
    let M : ℝ := K * Real.sqrt ((d : ℝ) - 1)
    let T : ℝ := 2 / (β * (N : ℝ)) + β⁻¹ * Real.log (2 * (N : ℝ) ^ 2 * β * M ^ 2)
    let θ : ℝ := Real.sqrt (5 * T) / M
    sphereCapKappa (d - 1) / 2 * (N : ℝ) ^ 2 * θ ^ (d - 1) ≤ p := by
  intro M T θ
  set m : ℝ := (d : ℝ) - 1
  have hm1 : (1 : ℝ) ≤ m := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    dsimp only [m]
    linarith
  have hm_cast : ((d - 1 : ℕ) : ℝ) = m := by
    dsimp only [m]
    rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
  have hM_sq : M ^ 2 = K ^ 2 * m := by
    dsimp only [M]
    rw [mul_pow, Real.sq_sqrt (by linarith)]
  have hNr2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  set c := storageC d β K p
  have hc_pos : 0 < c := storageC_pos d hβ hK p
  have hT_pos : 0 < T :=
    add_pos (by positivity) (mul_pos (inv_pos.mpr hβ) (Real.log_pos hassume))
  have hθ_sq : θ ^ 2 = 5 * T / M ^ 2 := by
    dsimp only [θ]
    rw [div_pow, Real.sq_sqrt (by positivity)]
  have hκ_le : sphereCapKappa (d - 1) / 2 ≤ 1 := by
    have h1 := (sphereCapKappa_bounds (by omega : 1 ≤ d - 1)).2
    have h2 : (1 : ℝ) ≤ Real.sqrt (2 * Real.pi * ((d - 1 : ℕ) : ℝ)) := by
      rw [← Real.sqrt_one]
      refine Real.sqrt_le_sqrt ?_
      rw [hm_cast]
      nlinarith [Real.pi_gt_three]
    linarith [div_le_one_of_le₀ h2 (by positivity)]
  have hN_sq : (N : ℝ) ^ 2 ≤ p * c ^ (m / 2) := by
    have h1 := pow_le_pow_left₀ (by linarith) hN_le 2
    rwa [mul_pow, Real.sq_sqrt hp0.le, ← Real.rpow_natCast (c ^ (m / 4)) 2,
      ← Real.rpow_mul hc_pos.le, show m / 4 * ((2 : ℕ) : ℝ) = m / 2 by ring] at h1
  have hT_le : T ≤ m / (2 * β) * (storageA d β K p + Real.log c) := by
    have h2N : 2 / (β * (N : ℝ)) ≤ β⁻¹ := by
      rw [div_le_iff₀ (by positivity),
        show β⁻¹ * (β * (N : ℝ)) = (N : ℝ) by field_simp [hβ.ne']]
      exact hNr2
    have harg : 2 * (N : ℝ) ^ 2 * β * M ^ 2 ≤ (2 * β * K ^ 2 * p * m) * c ^ (m / 2) := by
      rw [hM_sq]
      nlinarith [mul_le_mul_of_nonneg_right hN_sq (by positivity : 0 ≤ 2 * β * (K ^ 2 * m))]
    have hlog : Real.log (2 * (N : ℝ) ^ 2 * β * M ^ 2) ≤
        Real.log (2 * β * K ^ 2 * p * m) + m / 2 * Real.log c :=
      (Real.log_le_log (by positivity) harg).trans_eq (by
        rw [Real.log_mul (by positivity) (Real.rpow_pos_of_pos hc_pos _).ne', Real.log_rpow hc_pos])
    refine (add_le_add h2N (mul_le_mul_of_nonneg_left hlog (inv_nonneg.mpr hβ.le))).trans_eq ?_
    rw [storageA_def]
    change _ = m / (2 * β) * (2 / m * (1 + Real.log (2 * β * K ^ 2 * p * m)) + Real.log c)
    field_simp [hβ.ne', (by linarith : m ≠ 0)]
    ring
  have hcθ : c * θ ^ 2 ≤ 1 := by
    have hceq : c * (storageA d β K p + Real.log c) = storageB β K := by
      linarith [storageC_eq d hβ hK p]
    rw [hθ_sq, hM_sq]
    calc c * (5 * T / (K ^ 2 * m))
        ≤ c * (5 * (m / (2 * β) * (storageA d β K p + Real.log c)) / (K ^ 2 * m)) := by gcongr
      _ = 5 * (c * (storageA d β K p + Real.log c)) / (2 * K ^ 2 * β) := by
          field_simp [hK.ne', (by linarith : m ≠ 0), hβ.ne']
      _ = 1 := by
          rw [hceq, storageB_def]
          field_simp [hK.ne', hβ.ne']
  have hpow_le : c ^ (m / 2) * θ ^ (d - 1) ≤ 1 := by
    have hθ_rpow : θ ^ (d - 1) = (θ ^ 2) ^ (m / 2) := by
      rw [← Real.rpow_natCast θ (d - 1), ← Real.rpow_natCast θ 2,
        ← Real.rpow_mul (div_nonneg (Real.sqrt_nonneg _) (by positivity)), hm_cast,
        show ((2 : ℕ) : ℝ) * (m / 2) = m by ring]
    rw [hθ_rpow, ← Real.mul_rpow hc_pos.le (sq_nonneg θ)]
    exact (Real.rpow_le_rpow (by positivity) hcθ (by positivity)).trans_eq (Real.one_rpow _)
  calc sphereCapKappa (d - 1) / 2 * (N : ℝ) ^ 2 * θ ^ (d - 1)
      ≤ 1 * (p * c ^ (m / 2)) * θ ^ (d - 1) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul hκ_le hN_sq (by positivity) zero_le_one) (by positivity)
    _ = p * (c ^ (m / 2) * θ ^ (d - 1)) := by ring
    _ ≤ p * 1 := mul_le_mul_of_nonneg_left hpow_le hp0.le
    _ = p := mul_one p

private theorem measurableSet_storageEvent (d N : ℕ) (M T : ℝ) :
    MeasurableSet {X : Fin N → EuclideanSpace ℝ (Fin d) |
      (∀ i, ‖X i‖ = M) ∧ ∀ i j : Fin N, j ≠ i → T ≤ ⟪X i, X i⟫ - ⟪X i, X j⟫} := by
  rw [show {X : Fin N → EuclideanSpace ℝ (Fin d) |
        (∀ i, ‖X i‖ = M) ∧ ∀ i j : Fin N, j ≠ i → T ≤ ⟪X i, X i⟫ - ⟪X i, X j⟫} =
      (⋂ i : Fin N, {X | ‖X i‖ = M}) ∩
        ⋂ i : Fin N, ⋂ j : Fin N, ⋂ _ : j ≠ i, {X | T ≤ ⟪X i, X i⟫ - ⟪X i, X j⟫} by
    ext X
    simp]
  exact (MeasurableSet.iInter fun i =>
      (isClosed_eq (continuous_apply i).norm continuous_const).measurableSet).inter
    (MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
      (isClosed_le continuous_const (((continuous_apply i).inner (continuous_apply i)).sub
        ((continuous_apply i).inner (continuous_apply j)))).measurableSet)

private theorem storage_capacity_preimage_sub {d N : ℕ} {M T : ℝ}
    (hM_pos : 0 < M) (hT_pos : 0 < T) :
    let θ : ℝ := Real.sqrt (5 * T) / M
    let E : Set (Fin N → EuclideanSpace ℝ (Fin d)) :=
      {X | (∀ i, ‖X i‖ = M) ∧ ∀ i j : Fin N, j ≠ i → T ≤ ⟪X i, X i⟫ - ⟪X i, X j⟫}
    (fun (u : Fin N → EuclideanSpace ℝ (Fin d)) i => M • u i) ⁻¹' Eᶜ ⊆
      (⋃ i : Fin N, {u | ‖u i‖ ≠ 1}) ∪
        {u | ∃ i j : Fin N, i < j ∧ Real.arccos ⟪u i, u j⟫ < θ} := by
  intro θ E u hu
  by_contra hnot
  simp only [mem_union, mem_iUnion, mem_ofPred_eq, not_or, not_exists, not_not, not_and,
    not_lt] at hnot
  rcases hnot with ⟨hunit, hang⟩
  refine hu ⟨fun i => by rw [norm_smul, Real.norm_of_nonneg hM_pos.le, hunit i, mul_one],
    fun i j hji => ?_⟩
  have hθ_le : θ ≤ Real.arccos ⟪u i, u j⟫ := by
    rcases lt_or_gt_of_ne hji.symm with hij | hji'
    · exact hang i j hij
    · rw [real_inner_comm]
      exact hang j i hji'
  have habs : |⟪u i, u j⟫| ≤ 1 := by
    simpa [hunit i, hunit j] using abs_real_inner_le_norm (u i) (u j)
  have hcos_le : ⟪u i, u j⟫ ≤ 1 - (Real.arccos ⟪u i, u j⟫) ^ 2 / 5 := by
    simpa only [Real.cos_arccos (abs_le.mp habs).1 (abs_le.mp habs).2] using
      cos_le_one_sub_sq_div_five (Real.arccos_nonneg ⟪u i, u j⟫) (Real.arccos_le_pi ⟪u i, u j⟫)
  have hsq_le : 5 * T / M ^ 2 ≤ (Real.arccos ⟪u i, u j⟫) ^ 2 := by
    have hθsq : 5 * T / M ^ 2 = θ ^ 2 := by
      dsimp only [θ]
      rw [div_pow, Real.sq_sqrt (by positivity)]
    rw [hθsq]
    exact pow_le_pow_left₀ (div_nonneg (Real.sqrt_nonneg _) hM_pos.le) hθ_le 2
  have hinner : ⟪M • u i, M • u i⟫ - ⟪M • u i, M • u j⟫ = M ^ 2 * (1 - ⟪u i, u j⟫) := by
    rw [real_inner_smul_left, real_inner_smul_right, real_inner_smul_left,
      real_inner_smul_right, real_inner_self_eq_norm_sq, hunit i]
    ring
  rw [hinner]
  have h5T : M ^ 2 * (5 * T / M ^ 2 / 5) = T := by field_simp [hM_pos.ne']
  nlinarith [sq_nonneg M]

/-- **Exponential storage capacity on the sphere** ([Ramsauer2021, Section 2, Theorem 3;
Appendix A.1.6, Theorem A5], with the omitted standing assumption restored):
let `d ≥ 2`, `β > 0`, `K > 0`, `p > 0`, `M = K * √(d - 1)`, and `c = storageC d β K p`.
For every integer `N` with `2 ≤ N`, `N ≤ √p * c ^ ((d - 1) / 4)`, and `1 < 2 * N ^ 2 * β * M ^ 2`
(implied by the standing assumption `1 < 2 * (N - 1) * N * β * M ^ 2`; see
`storage_capacity_needs_assumeA`), `N` i.i.d. uniform patterns on the sphere of radius `M` in `ℝ^d`
are all simultaneously stored in `patternBall β X` with probability at least `1 - p` (and failure
probability at most `p`). -/
theorem storage_capacity {d N : ℕ} (hd : 2 ≤ d) (hN : 2 ≤ N)
    {β K p : ℝ} (hβ : 0 < β) (hK : 0 < K) (hp0 : 0 < p)
    (hN_le : (N : ℝ) ≤ Real.sqrt p * (storageC d β K p) ^ (((d : ℝ) - 1) / 4))
    (hassume : 1 < 2 * (N : ℝ) ^ 2 * β * (K * Real.sqrt ((d : ℝ) - 1)) ^ 2) :
    let M : ℝ := K * Real.sqrt ((d : ℝ) - 1)
    ENNReal.ofReal (1 - p) ≤
        scaledSpherePatterns d N M {X | ∀ i, IsPatternStored β X (patternBall β X) i} ∧
      scaledSpherePatterns d N M {X | ¬ ∀ i, IsPatternStored β X (patternBall β X) i} ≤
        ENNReal.ofReal p := by
  intro M
  have hm_pos : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hM_pos : 0 < M := mul_pos hK (Real.sqrt_pos.mpr hm_pos)
  set T : ℝ := 2 / (β * (N : ℝ)) + β⁻¹ * Real.log (2 * (N : ℝ) ^ 2 * β * M ^ 2)
  have hT_pos : 0 < T :=
    add_pos (by positivity) (mul_pos (inv_pos.mpr hβ) (Real.log_pos hassume))
  set θ : ℝ := Real.sqrt (5 * T) / M
  have hθ_nn : 0 ≤ θ := div_nonneg (Real.sqrt_nonneg _) hM_pos.le
  let E : Set (Fin N → EuclideanSpace ℝ (Fin d)) :=
    {X | (∀ i, ‖X i‖ = M) ∧ ∀ i j : Fin N, j ≠ i → T ≤ ⟪X i, X i⟫ - ⟪X i, X j⟫}
  have hE_meas : MeasurableSet E := measurableSet_storageEvent d N M T
  have hE_sub : E ⊆ {X | ∀ i, IsPatternStored β X (patternBall β X) i} := by
    rintro X ⟨hnorm, hgap⟩ i
    have : Nontrivial (Fin N) := ⟨⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp⟩⟩
    have : Nonempty (Fin N) := ⟨i⟩
    have hX : ‖X‖ = M := pi_norm_eq_of_forall_norm_eq hM_pos.le hnorm
    refine isPatternStored_of_master X i (by rwa [Fintype.card_fin, hX]) ?_
    rw [Fintype.card_fin, hX, le_patternSep_iff]
    exact hgap i
  let μu : Measure (Fin N → EuclideanSpace ℝ (Fin d)) :=
    Measure.pi fun _ : Fin N => sphereMeasure d
  have hscale_meas : Measurable (fun (u : Fin N → EuclideanSpace ℝ (Fin d)) i => M • u i) :=
    Measurable.of_eval fun i => ((continuous_apply i).const_smul M).measurable
  have hEc_le : scaledSpherePatterns d N M Eᶜ ≤ ENNReal.ofReal p := by
    rw [scaledSpherePatterns_eq_map, Measure.map_apply hscale_meas hE_meas.compl]
    calc μu ((fun u i => M • u i) ⁻¹' Eᶜ)
        ≤ μu (⋃ i : Fin N, {u | ‖u i‖ ≠ 1}) +
            μu {u | ∃ i j : Fin N, i < j ∧ Real.arccos ⟪u i, u j⟫ < θ} :=
          (measure_mono (storage_capacity_preimage_sub hM_pos hT_pos)).trans (measure_union_le _ _)
      _ = μu {u | ∃ i j : Fin N, i < j ∧ Real.arccos ⟪u i, u j⟫ < θ} := by
          rw [pi_sphereMeasure_exists_norm_ne_one (by omega), zero_add]
      _ ≤ ENNReal.ofReal (sphereCapKappa (d - 1) / 2 * (N : ℝ) ^ 2 * θ ^ (d - 1)) :=
          brauchart_min_angle_lt_le hd hθ_nn
      _ ≤ ENNReal.ofReal p :=
          ENNReal.ofReal_le_ofReal (storage_capacity_tail_le_p hd hN hβ hK hp0 hN_le hassume)
  refine ⟨?_, (measure_mono (compl_subset_compl.mpr hE_sub)).trans hEc_le⟩
  refine le_trans ?_ (measure_mono hE_sub)
  have hE_eq : scaledSpherePatterns d N M E = 1 - scaledSpherePatterns d N M Eᶜ := by
    have := prob_compl_eq_one_sub (μ := scaledSpherePatterns d N M) hE_meas.compl
    rwa [compl_compl] at this
  rw [hE_eq, ENNReal.ofReal_sub 1 hp0.le, ENNReal.ofReal_one]
  exact tsub_le_tsub_left hEc_le 1

/-- **Theorem 3 / A5 under the standing assumption `1 < 2 * (N - 1) * N * β * M ^ 2`**
([Ramsauer2021, Appendix A.1.6]). -/
theorem storage_capacity_of_assumeA {d N : ℕ} (hd : 2 ≤ d) (hN : 2 ≤ N)
    {β K p : ℝ} (hβ : 0 < β) (hK : 0 < K) (hp0 : 0 < p)
    (hN_le : (N : ℝ) ≤ Real.sqrt p * (storageC d β K p) ^ (((d : ℝ) - 1) / 4))
    (hassume : 1 < 2 * ((N : ℝ) - 1) * (N : ℝ) * β * (K * Real.sqrt ((d : ℝ) - 1)) ^ 2) :
    let M : ℝ := K * Real.sqrt ((d : ℝ) - 1)
    ENNReal.ofReal (1 - p) ≤
        scaledSpherePatterns d N M {X | ∀ i, IsPatternStored β X (patternBall β X) i} ∧
      scaledSpherePatterns d N M {X | ¬ ∀ i, IsPatternStored β X (patternBall β X) i} ≤
        ENNReal.ofReal p := by
  refine storage_capacity hd hN hβ hK hp0 hN_le ?_
  have hNr : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  have h1 : ((N : ℝ) - 1) * (N : ℝ) ≤ (N : ℝ) ^ 2 := by nlinarith
  have h2 : 0 ≤ 2 * β * (K * Real.sqrt ((d : ℝ) - 1)) ^ 2 := by positivity
  nlinarith only [hassume, h1, h2]

/-- **Floor-capacity corollary of Theorem 3 / A5** ([Ramsauer2021, Section 2, Theorem 3;
Appendix A.1.6, Theorem A5]): when `c ≥ (2 / √p) ^ (4 / (d - 1))` and `1 < 8 * β * M ^ 2`,
`N := ⌊√p * c ^ ((d - 1) / 4)⌋₊` satisfies `2 ≤ N` and `N` i.i.d. uniform patterns on the sphere of
radius `M = K * √(d - 1)` are simultaneously stored with probability at least `1 - p` (and failure
probability at most `p`). -/
theorem storage_capacity_floor {d : ℕ} (hd : 2 ≤ d)
    {β K p : ℝ} (hβ : 0 < β) (hK : 0 < K) (hp0 : 0 < p)
    (hc : (2 / Real.sqrt p) ^ (4 / ((d : ℝ) - 1)) ≤ storageC d β K p)
    (hβM : 1 < 8 * β * (K * Real.sqrt ((d : ℝ) - 1)) ^ 2) :
    let M : ℝ := K * Real.sqrt ((d : ℝ) - 1)
    let N : ℕ := ⌊Real.sqrt p * (storageC d β K p) ^ (((d : ℝ) - 1) / 4)⌋₊
    2 ≤ N ∧
      ENNReal.ofReal (1 - p) ≤
        scaledSpherePatterns d N M {X | ∀ i, IsPatternStored β X (patternBall β X) i} ∧
      scaledSpherePatterns d N M {X | ¬ ∀ i, IsPatternStored β X (patternBall β X) i} ≤
        ENNReal.ofReal p := by
  intro M N
  have hm_pos : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hsp : 0 < Real.sqrt p := Real.sqrt_pos.mpr hp0
  have h2_le : (2 : ℝ) ≤ Real.sqrt p * (storageC d β K p) ^ (((d : ℝ) - 1) / 4) := by
    have hpow := Real.rpow_le_rpow (by positivity) hc (by positivity : 0 ≤ ((d : ℝ) - 1) / 4)
    rw [← Real.rpow_mul (by positivity),
      show 4 / ((d : ℝ) - 1) * (((d : ℝ) - 1) / 4) = 1 by field_simp [hm_pos.ne'],
      Real.rpow_one] at hpow
    calc (2 : ℝ) = Real.sqrt p * (2 / Real.sqrt p) := by field_simp [hsp.ne']
      _ ≤ Real.sqrt p * (storageC d β K p) ^ (((d : ℝ) - 1) / 4) :=
          mul_le_mul_of_nonneg_left hpow hsp.le
  have hN2 : 2 ≤ N := Nat.le_floor (by exact_mod_cast h2_le)
  have hN_le : (N : ℝ) ≤ Real.sqrt p * (storageC d β K p) ^ (((d : ℝ) - 1) / 4) :=
    Nat.floor_le (by linarith)
  have hassume : 1 < 2 * (N : ℝ) ^ 2 * β * M ^ 2 := by
    have hNr2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
    have hNsq : (4 : ℝ) ≤ (N : ℝ) ^ 2 := by nlinarith
    have hnn : 0 ≤ 2 * β * M ^ 2 := by positivity
    nlinarith only [hβM, hNsq, hnn]
  exact ⟨hN2, storage_capacity hd hN2 hβ hK hp0 hN_le hassume⟩

private theorem le_sqrt_mul_rpow_of_pow_four {c₀ c p r : ℝ} {m : ℕ}
    (hc₀ : 0 ≤ c₀) (hc : c₀ ≤ c) (hp : 0 < p) (hpow : r ^ 4 ≤ p ^ 2 * c₀ ^ m) :
    r ≤ Real.sqrt p * c ^ ((m : ℝ) / 4) := by
  have h1 : r ^ 4 ≤ (Real.sqrt p * c ^ ((m : ℝ) / 4)) ^ 4 := by
    rw [mul_pow, show (Real.sqrt p) ^ 4 = ((Real.sqrt p) ^ 2) ^ 2 by ring,
      Real.sq_sqrt hp.le, ← Real.rpow_natCast (c ^ ((m : ℝ) / 4)) 4,
      ← Real.rpow_mul (hc₀.trans hc),
      show (m : ℝ) / 4 * ((4 : ℕ) : ℝ) = (m : ℝ) by push_cast; ring, Real.rpow_natCast]
    exact hpow.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hc₀ hc m) (sq_nonneg p))
  by_contra hgt
  push Not at hgt
  have hc_nn : 0 ≤ c := hc₀.trans hc
  have h2 := pow_lt_pow_left₀ hgt (by positivity) (by norm_num : 4 ≠ 0)
  linarith

private theorem cbound_of_pow {c₀ c p : ℝ} {m : ℕ} (hm : 1 ≤ m)
    (hc₀ : 0 ≤ c₀) (hc : c₀ ≤ c) (hp : 0 < p) (hpow : 16 ≤ p ^ 2 * c₀ ^ m) :
    (2 / Real.sqrt p) ^ (4 / (m : ℝ)) ≤ c := by
  have hmr : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hsp : 0 < Real.sqrt p := Real.sqrt_pos.mpr hp
  have h2 : (2 : ℝ) ≤ Real.sqrt p * c ^ ((m : ℝ) / 4) :=
    le_sqrt_mul_rpow_of_pow_four hc₀ hc hp (by linarith)
  have hdiv : 2 / Real.sqrt p ≤ c ^ ((m : ℝ) / 4) := by
    rw [div_le_iff₀' hsp]
    exact h2
  have hrp := Real.rpow_le_rpow (by positivity) hdiv (by positivity : 0 ≤ 4 / (m : ℝ))
  rwa [← Real.rpow_mul (hc₀.trans hc),
    show (m : ℝ) / 4 * (4 / (m : ℝ)) = 1 by field_simp [hmr.ne'], Real.rpow_one] at hrp

private theorem storage_capacity_needs_assumeA_c_ge_two :
    (2 : ℝ) ≤ storageC 10 (1 / 10 ^ 6) 1 (1 / 2) := by
  have hβ : (0 : ℝ) < 1 / 10 ^ 6 := by norm_num
  have hK : (0 : ℝ) < 1 := by norm_num
  rw [le_storageC_iff 10 hβ hK (1 / 2) (by norm_num)]
  have hlog_arg :
      Real.log (2 * (1 / 10 ^ 6 : ℝ) * 1 ^ 2 * (1 / 2) * ((10 : ℝ) - 1)) ≤ -16 * Real.log 2 := by
    have hle : 2 * (1 / 10 ^ 6 : ℝ) * 1 ^ 2 * (1 / 2) * ((10 : ℝ) - 1) ≤ ((2 : ℝ) ^ 16)⁻¹ := by
      norm_num
    refine (Real.log_le_log (by norm_num) hle).trans_eq ?_
    rw [Real.log_inv, Real.log_pow]
    push_cast
    ring
  have ha : storageA 10 (1 / 10 ^ 6) 1 (1 / 2) ≤ 2 / 9 * (1 + (-16 * Real.log 2)) := by
    rw [storageA_def]
    rw [show ((10 : ℕ) : ℝ) - 1 = 9 by norm_num]
    rw [show (10 : ℝ) - 1 = 9 by norm_num] at hlog_arg
    exact mul_le_mul_of_nonneg_left (add_le_add le_rfl hlog_arg) (by norm_num)
  have hb_nn : 0 ≤ storageB (1 / 10 ^ 6) 1 / 2 :=
    div_nonneg (storageB_pos hβ hK).le (by norm_num)
  linarith [Real.log_two_gt_d9, Real.log_two_lt_d9]

/-- **Source erratum witness for Theorem 3 / A5** ([Ramsauer2021, Section 2, Theorem 3;
Appendix A.1.6, Theorem A5]): without the standing assumption `1 < 2 * (N - 1) * N * β * M ^ 2`,
the printed hypotheses hold at `d = 10`, `β = 1 / 10 ^ 6`, `K = 1`, `p = 1 / 2` (so `M = 3`),
giving `c ≥ (2 / √p) ^ (4 / 9)` and `⌊√p * c ^ (9 / 4)⌋₊ ≥ 2`, yet `β * M ^ 2 < 1`, so for every
`N ≥ 2` and every `X` on the sphere of radius `M`, no family of sets `S` stores all `N` patterns
(and the storage probability under `scaledSpherePatterns 10 N M` is `0`). -/
theorem storage_capacity_needs_assumeA :
    let d : ℕ := 10
    let β : ℝ := 1 / 10 ^ 6
    let K : ℝ := 1
    let p : ℝ := 1 / 2
    let M : ℝ := K * Real.sqrt ((d : ℝ) - 1)
    let c : ℝ := storageC d β K p
    (2 / Real.sqrt p) ^ (4 / ((d : ℝ) - 1)) ≤ c ∧
      2 ≤ ⌊Real.sqrt p * c ^ (((d : ℝ) - 1) / 4)⌋₊ ∧
      β * M ^ 2 < 1 ∧
      ∀ N : ℕ, 2 ≤ N →
        (∀ (X : Fin N → EuclideanSpace ℝ (Fin d)), (∀ i, ‖X i‖ = M) →
          ∀ S, ¬ ∀ i, IsPatternStored β X S i) ∧
        scaledSpherePatterns d N M {X | ∃ S, ∀ i, IsPatternStored β X S i} = 0 := by
  intro d β K p M c
  have hβ : 0 < β := by dsimp only [β]; norm_num
  have hp : 0 < p := by dsimp only [p]; norm_num
  have hM_eq : M = 3 := by
    dsimp only [M, K, d]
    rw [one_mul, show ((10 : ℕ) : ℝ) - 1 = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h2_le_c : (2 : ℝ) ≤ c := storage_capacity_needs_assumeA_c_ge_two
  have hcbound : (2 / Real.sqrt p) ^ (4 / ((d : ℝ) - 1)) ≤ c := by
    rw [show ((d : ℝ) - 1) = ((9 : ℕ) : ℝ) by dsimp only [d]; norm_num]
    exact cbound_of_pow (by norm_num) (by norm_num) h2_le_c hp (by dsimp only [p]; norm_num)
  have hfloor : 2 ≤ ⌊Real.sqrt p * c ^ (((d : ℝ) - 1) / 4)⌋₊ := by
    refine Nat.le_floor ?_
    rw [show ((d : ℝ) - 1) = ((9 : ℕ) : ℝ) by dsimp only [d]; norm_num, Nat.cast_ofNat]
    exact le_sqrt_mul_rpow_of_pow_four (by norm_num) h2_le_c hp (by dsimp only [p]; norm_num)
  have hβM : β * M ^ 2 < 1 := by
    rw [hM_eq]
    dsimp only [β]
    norm_num
  refine ⟨hcbound, hfloor, hβM, fun N hN => ?_⟩
  have hdet : ∀ (X : Fin N → EuclideanSpace ℝ (Fin d)), (∀ i, ‖X i‖ = M) →
      ∀ S, ¬ ∀ i, IsPatternStored β X S i := by
    intro X hX S
    have : Nontrivial (Fin N) := ⟨⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp⟩⟩
    have : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
    refine not_all_patterns_stored_of_mul_sq_lt_one hβ.le X ?_ S
    rwa [pi_norm_eq_of_forall_norm_eq (by rw [hM_eq]; norm_num) hX]
  refine ⟨hdet, ?_⟩
  let B : Set (Fin N → EuclideanSpace ℝ (Fin d)) := ⋃ i : Fin N, {X | ‖X i‖ ≠ M}
  have hB_meas : MeasurableSet B :=
    MeasurableSet.iUnion fun i =>
      (isClosed_eq (continuous_apply i).norm continuous_const).measurableSet.compl
  have hsub : {X : Fin N → EuclideanSpace ℝ (Fin d) | ∃ S, ∀ i, IsPatternStored β X S i} ⊆ B := by
    rintro X ⟨S, hS⟩
    by_contra hnot
    simp only [B, mem_iUnion, mem_ofPred_eq, not_exists, not_not] at hnot
    exact hdet X hnot S hS
  refine measure_mono_null hsub ?_
  have hscale_meas : Measurable (fun (u : Fin N → EuclideanSpace ℝ (Fin d)) i => M • u i) :=
    Measurable.of_eval fun i => ((continuous_apply i).const_smul M).measurable
  rw [scaledSpherePatterns_eq_map, Measure.map_apply hscale_meas hB_meas]
  have hpre : (fun (u : Fin N → EuclideanSpace ℝ (Fin d)) i => M • u i) ⁻¹' B ⊆
      ⋃ i : Fin N, {u | ‖u i‖ ≠ 1} := by
    intro u hu
    simp only [B, mem_preimage, mem_iUnion, mem_ofPred_eq] at hu ⊢
    rcases hu with ⟨i, hi⟩
    refine ⟨i, fun h1 => hi ?_⟩
    rw [norm_smul, hM_eq, Real.norm_of_nonneg (by norm_num), h1, mul_one]
  exact measure_mono_null hpre (pi_sphereMeasure_exists_norm_ne_one (by dsimp only [d]; norm_num))

end StorageCapacity

/-- Positive non-vacuity witness for `storage_capacity_floor` (and `storage_capacity`):
at `d = 5`, `β = 1`, `K = 10`, `p = 1 / 2`, we have `2 ≤ N` and simultaneous storage probability
at least `1 / 2`. -/
example :
    let M : ℝ := 10 * Real.sqrt (((5 : ℕ) : ℝ) - 1)
    2 ≤ ⌊Real.sqrt (1 / 2 : ℝ) * (storageC 5 1 10 (1 / 2)) ^ ((((5 : ℕ) : ℝ) - 1) / 4)⌋₊ ∧
      ENNReal.ofReal (1 / 2 : ℝ) ≤
        scaledSpherePatterns 5
          ⌊Real.sqrt (1 / 2 : ℝ) * (storageC 5 1 10 (1 / 2)) ^ ((((5 : ℕ) : ℝ) - 1) / 4)⌋₊ M
          {X | ∀ i, IsPatternStored 1 X (patternBall 1 X) i} := by
  have hc4 : (4 : ℝ) ≤ storageC 5 1 10 (1 / 2) := by
    rw [le_storageC_iff 5 one_pos (by norm_num) (1 / 2) (by norm_num), storageA_def, storageB_def]
    have hexp2 : (4 : ℝ) < Real.exp 2 := by
      have h := Real.exp_one_gt_d9
      have hsq : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
        rw [← Real.exp_add]
        norm_num
      nlinarith
    have hlog4 : Real.log 4 < 2 := (Real.log_lt_iff_lt_exp (by norm_num)).mpr hexp2
    have hexp6 : (400 : ℝ) < Real.exp 6 := by
      have h1 := Real.exp_one_gt_d9
      have h6 : Real.exp 6 = Real.exp 1 ^ 6 := by
        rw [← Real.exp_natCast_mul]
        norm_num
      rw [h6]
      have h2 : (7.3 : ℝ) < Real.exp 1 ^ 2 := by nlinarith
      have h3 : (20 : ℝ) < Real.exp 1 ^ 3 := by nlinarith [pow_succ (Real.exp 1) 2]
      have h6' : Real.exp 1 ^ 6 = (Real.exp 1 ^ 3) ^ 2 := by ring
      nlinarith
    have hlog400 : Real.log 400 < 6 := (Real.log_lt_iff_lt_exp (by norm_num)).mpr hexp6
    have heq : 2 * (1 : ℝ) * 10 ^ 2 * (1 / 2) * (((5 : ℕ) : ℝ) - 1) = 400 := by norm_num
    rw [heq]
    norm_num
    linarith
  have hc_ge : (2 / Real.sqrt (1 / 2 : ℝ)) ^ (4 / (((5 : ℕ) : ℝ) - 1)) ≤
      storageC 5 1 10 (1 / 2) := by
    have hexp : (4 : ℝ) / (((5 : ℕ) : ℝ) - 1) = 1 := by norm_num
    rw [hexp, Real.rpow_one]
    have hsq : (2 / Real.sqrt (1 / 2 : ℝ)) ^ 2 = 8 := by
      rw [div_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    have hle : 2 / Real.sqrt (1 / 2 : ℝ) ≤ 4 := by
      nlinarith [div_nonneg (by norm_num : (0 : ℝ) ≤ 2) (Real.sqrt_nonneg (1 / 2 : ℝ))]
    exact hle.trans hc4
  have hβM : 1 < 8 * (1 : ℝ) * (10 * Real.sqrt (((5 : ℕ) : ℝ) - 1)) ^ 2 := by
    have h4 : (((5 : ℕ) : ℝ) - 1) = 4 := by norm_num
    rw [h4, mul_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hcap := storage_capacity_floor (d := 5) (by norm_num) (β := 1) (K := 10) (p := 1 / 2)
    one_pos (by norm_num) (by norm_num) hc_ge hβM
  refine ⟨hcap.1, ?_⟩
  simpa only [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] using hcap.2.1

end Cslib.MachineLearning.Hopfield.Modern
