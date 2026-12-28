/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.BitString.Sign
public import CslibFrontier.Foundations.Probability.Gaussian.Quadrant
public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Analysis.Convex.Basic
import CslibFrontier.Foundations.BooleanAnalysis.RademacherVariance
import CslibFrontier.Foundations.Probability.Gaussian.Multivariate
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.LinearCombination

/-!
# Gaussian comparison for the sum and difference of two independent Rademacher sums

The event that both the sum and difference lie below `t` is a half-line in
the first argument and a centered interval in the second. For any convex set the two
sections are intervals.
This allows two successive one-dimensional Berry–Esseen comparisons.

## Main results

* `rademacher_quadrant_comparison` bounds the error in a two-dimensional event by
  replacing the two independent sums in turn.
* `rademacher_convex_comparison` permits any measurable convex set.

## References

* For the application, see [R. O'Donnell, *Analysis of Boolean Functions*,
  Theorem 5.17, p. 121][ODonnell2014].
-/

public section

open MeasureTheory ProbabilityTheory Real Finset
open scoped BigOperators RealInnerProductSpace

namespace Cslib.BitString

local notation "G" => gaussianReal 0 1
local notation "Φ" => cdf G

private theorem map_gaussian_sum_sub {u v : ℝ} (huv : u ^ 2 + v ^ 2 = 1) :
    ((G).prod G).map (fun z => (u * z.1 + v * z.2, u * z.1 - v * z.2)) =
      correlatedGaussian (u ^ 2 - v ^ 2) := by
  let e := EuclideanSpace.single (𝕜 := ℝ) (0 : Fin 2) (1 : ℝ)
  let f := EuclideanSpace.single (𝕜 := ℝ) (1 : Fin 2) (1 : ℝ)
  have hef : ⟪e, f⟫ = 0 := by simp [e, f, EuclideanSpace.inner_single_left]
  have he : ‖e‖ = 1 := by simp [e]
  have hf : ‖f‖ = 1 := by simp [f]
  have h (c : ℝ) (hc : c ^ 2 = v ^ 2) : ‖u • e + c • f‖ = 1 := by
    have hz := norm_add_sq_real (u • e) (c • f)
    rw [norm_smul, norm_smul, he, hf, mul_one, mul_one, real_inner_smul_left,
      real_inner_smul_right, hef, mul_zero, mul_zero, mul_zero, add_zero,
      Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, hc] at hz
    nlinarith [norm_nonneg (u • e + c • f)]
  have hi : ⟪u • e + v • f, u • e + (-v) • f⟫ = u ^ 2 - v ^ 2 := by
    have hfe : ⟪f, e⟫ = 0 := by rw [real_inner_comm, hef]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]
    simp only [real_inner_self_eq_norm_sq, he, hf, hef, hfe]
    ring
  have hprod := stdGaussian_map_inner_prod hef
  rw [show ‖e‖₊ ^ 2 = 1 by exact NNReal.eq (by simp [he]),
    show ‖f‖₊ ^ 2 = 1 by exact NNReal.eq (by simp [hf])] at hprod
  rw [← hprod, Measure.map_map (by fun_prop) (by fun_prop), ← hi,
    ← stdGaussian_map_inner_prod_eq_correlatedGaussian (h v rfl) (h (-v) (neg_sq _))]
  simp only [Function.comp_def, inner_add_left, real_inner_smul_left, neg_mul, sub_eq_add_neg]

private theorem pair_comparison {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (A B : Ω → ℝ) {u v E F : ℝ} (huv : u ^ 2 + v ^ 2 = 1)
    {U : Set (ℝ × ℝ)} (hm : MeasurableSet U)
    (ha : ∀ b, |(𝔼 x, U.indicator (1 : ℝ × ℝ → ℝ) (A x + b, A x - b)) -
      ∫ z, U.indicator (1 : ℝ × ℝ → ℝ) (u * z + b, u * z - b) ∂G| ≤ E)
    (hb : ∀ a, |(𝔼 y, U.indicator (1 : ℝ × ℝ → ℝ) (a + B y, a - B y)) -
      ∫ w, U.indicator (1 : ℝ × ℝ → ℝ) (a + v * w, a - v * w) ∂G| ≤ F) :
    |(𝔼 y, 𝔼 x, U.indicator (1 : ℝ × ℝ → ℝ) (A x + B y, A x - B y)) -
        (correlatedGaussian (u ^ 2 - v ^ 2)).real U| ≤ E + F := by
  let D (z w : ℝ) := (z + w, z - w)
  let S := (fun z : ℝ × ℝ => D (u * z.1) (v * z.2)) ⁻¹' U
  let g (z : ℝ) (y : Ω) := U.indicator (1 : ℝ × ℝ → ℝ) (D (u * z) (B y))
  have hs : MeasurableSet S := hm.preimage (by unfold D; fun_prop)
  have hi : Integrable (S.indicator (1 : ℝ × ℝ → ℝ)) ((G).prod G) :=
    (integrable_const _).indicator hs
  have hg (y : Ω) : Integrable (fun z => g z y) G :=
    (integrable_const (1 : ℝ)).indicator
      (hm.preimage (show Measurable (fun z => D (u * z) (B y)) by unfold D; fun_prop))
  have he : Integrable (fun z => 𝔼 y, g z y) G := by
    simp_rw [Fintype.expect_eq_sum_div_card]
    exact (integrable_finsetSum _ (fun y _ => hg y)).div_const _
  refine (abs_sub_le _ (∫ z, 𝔼 y, g z y ∂G) _).trans (add_le_add ?_ ?_)
  · have hex : (∫ z, 𝔼 y, g z y ∂G) = 𝔼 y, ∫ z, g z y ∂G := by
      simp_rw [Fintype.expect_eq_sum_div_card]
      rw [integral_div, integral_finsetSum _ (fun y _ => hg y)]
    rw [hex, ← expect_sub_distrib]
    exact (abs_expect_le _ _).trans (expect_le univ_nonempty fun y _ => ha (B y))
  · rw [← map_gaussian_sum_sub huv, map_measureReal_apply (by fun_prop) hm,
      ← integral_indicator_one hs, integral_prod _ hi, ← integral_sub he hi.integral_prod_left,
      ← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le_const ?_).trans_eq (by rw [probReal_univ, mul_one])
    filter_upwards with z
    rw [Real.norm_eq_abs]
    exact hb (u * z)

private theorem rotated_section {U : Set (ℝ × ℝ)} (hc : Convex ℝ U)
    (z : ℝ) : ((fun x => (x + z, x - z)) ⁻¹' U).OrdConnected ∧
      ((fun x => (z + x, z - x)) ⁻¹' U).OrdConnected := by
  constructor <;> apply convex_iff_ordConnected.mp <;> intro x hx y hy a b ha hb h
  · have he : a • (x + z, x - z) + b • (y + z, y - z) =
        (a • x + b • y + z, a • x + b • y - z) := by
      ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      · linear_combination z * h
      · linear_combination -z * h
    rw [Set.mem_preimage, ← he]
    exact hc hx hy ha hb h
  · have he : a • (z + x, z - x) + b • (z + y, z - y) =
        (z + (a • x + b • y), z - (a • x + b • y)) := by
      ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      all_goals linear_combination z * h
    rw [Set.mem_preimage, ← he]
    exact hc hx hy ha hb h

/-- For any measurable convex set, compare the sum and difference of independent
Rademacher sums to a correlated pair of standard Gaussians. No absolute continuity
or tie convention is required of the sign sums. -/
theorem rademacher_convex_comparison {n : ℕ} {a b : Fin n → ℝ} {u v ε : ℝ}
    (hu : 0 < u) (hv : 0 < v) (huv : u ^ 2 + v ^ 2 = 1) (ha : ∀ i, |a i| ≤ ε)
    (hb : ∀ i, |b i| ≤ ε) (hε : 0 ≤ ε) {U : Set (ℝ × ℝ)} (hc : Convex ℝ U)
    (hm : MeasurableSet U) :
    let A (x : Fin n → Bool) := ∑ i, signVal (x i) * a i
    let B (y : Fin n → Bool) := ∑ i, signVal (y i) * b i
    |(𝔼 y, 𝔼 x, U.indicator (1 : ℝ × ℝ → ℝ) (A x + B y, A x - B y)) -
      (correlatedGaussian (u ^ 2 - v ^ 2)).real U| ≤
      2 * (60 * ε / u + 2 * |(∑ i, a i ^ 2) - u ^ 2| / u ^ 2) +
      2 * (60 * ε / v + 2 * |(∑ i, b i ^ 2) - v ^ 2| / v ^ 2) := by
  classical
  intro A B
  refine pair_comparison A B huv hm (fun z => ?_) (fun z => ?_)
  · simpa only [Set.indicator_apply, Pi.one_apply, Set.mem_preimage, A] using
      rademacher_interval_prescribed_scale ha hε hu (rotated_section hc z).1
  · simpa only [Set.indicator_apply, Pi.one_apply, Set.mem_preimage, B] using
      rademacher_interval_prescribed_scale hb hε hv (rotated_section hc z).2

/-- **Quadrant comparison in rotated coordinates**. The two independent sign sums
have target variances adding to one. Their actual variances can be arbitrary. -/
theorem rademacher_quadrant_comparison {n : ℕ} {a b : Fin n → ℝ} {u v ε : ℝ}
    (hu : 0 < u) (hv : 0 < v) (huv : u ^ 2 + v ^ 2 = 1) (ha : ∀ i, |a i| ≤ ε)
    (hb : ∀ i, |b i| ≤ ε) (hε : 0 ≤ ε) (t : ℝ) :
    |(𝔼 y : Fin n → Bool, 𝔼 x : Fin n → Bool,
      if (∑ i, signVal (x i) * a i) ≤ t - |∑ i, signVal (y i) * b i| then (1 : ℝ) else 0) -
      gaussianQuadrant (u ^ 2 - v ^ 2) (Φ t) (Φ t)| ≤
      60 * ε / u + 2 * |(∑ i, a i ^ 2) - u ^ 2| / u ^ 2 +
      2 * (60 * ε / v + 2 * |(∑ i, b i ^ 2) - v ^ 2| / v ^ 2) := by
  let U := {p : ℝ × ℝ | p.1 ≤ t ∧ p.2 ≤ t}
  have hm : MeasurableSet U :=
    (measurableSet_le measurable_fst (measurable_const (a := t))).inter
      (measurableSet_le measurable_snd (measurable_const (a := t)))
  have he (x y : ℝ) : U.indicator (1 : ℝ × ℝ → ℝ) (x + y, x - y) =
      if x ≤ t - |y| then 1 else 0 := by
    simp only [U, Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply, abs_eq_max_neg]
    split_ifs <;> grind
  rw [gaussianQuadrant_cdf_cdf]
  simp_rw [← he]
  refine pair_comparison (fun x : Fin n → Bool => ∑ i, signVal (x i) * a i)
    (fun y : Fin n → Bool => ∑ i, signVal (y i) * b i) huv hm (fun z => ?_) (fun z => ?_)
  · have hz : (fun w => if u * w ≤ t - |z| then (1 : ℝ) else 0) =
        (Set.Iic ((t - |z|) / u)).indicator 1 := by
      ext w
      simp [Set.indicator_apply, le_div_iff₀ hu, mul_comm u]
    simp_rw [he]
    rw [hz, integral_indicator_one measurableSet_Iic, ← cdf_eq_real]
    exact rademacher_cdf_prescribed_scale ha hε hu _
  · have hle (w : ℝ) : z ≤ t - |w| ↔ |w| ≤ t - z := le_sub_comm
    simp_rw [he, hle]
    simpa only [Set.indicator_apply, Set.mem_Icc, Pi.one_apply, ← abs_le] using
      rademacher_interval_prescribed_scale hb hε hv (s := Set.Icc (-(t - z)) (t - z))
        Set.ordConnected_Icc

end Cslib.BitString
