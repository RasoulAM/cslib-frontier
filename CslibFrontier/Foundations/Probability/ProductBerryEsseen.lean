/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
import CslibFrontier.Foundations.MeasureTheory.Integral.PiUpdate
import CslibFrontier.Foundations.Probability.BerryEsseen
import CslibFrontier.Foundations.Probability.CDF
import CslibFrontier.Foundations.Probability.Gaussian.ConvexCap

/-!
# Berry–Esseen comparison for independent coordinate sums

For product measures, a convex test set allows a coordinate-by-coordinate
comparison. Every section parallel to a coordinate axis is an interval, so
only the marginal cdf errors matter. The coordinates need not be identically
distributed and the set need not be a rectangle.

This gives a special case of the comparison in [O'Donnell, Theorem 5.38 in
Exercise 5.33][ODonnell2014]. Each coordinate is a normalized sum of independent
variables. Only the sums themselves have to be independent across coordinates.
The general theorem allows dependent coordinates and is not proved here.

## Main results

* `abs_measureReal_pi_sub_le_of_cdf` bounds the error on a measurable convex
  set by twice the sum of the marginal cdf errors.
* `berryEsseen_sum_of_iIndepFun_coordinates` compares the vector of sums to
  the standard Gaussian product with error at most 60 times the sum of the
  scalar third absolute moments.
* `berryEsseen_sum_inner_of_iIndepFun` applies this to orthonormal projections
  and gives the bound in terms of Euclidean third moments.
-/

public section

open MeasureTheory ProbabilityTheory Finset

namespace Cslib.ForMathlib.Probability

variable {ι : Type*} [Fintype ι]

omit [Fintype ι] in
private theorem ordConnected_update_preimage [DecidableEq ι] {U : Set (ι → ℝ)}
    (hc : Convex ℝ U) (v : ι → ℝ) (i : ι) :
    ((fun z => Function.update v i z) ⁻¹' U).OrdConnected := by
  apply convex_iff_ordConnected.mp
  intro x hx y hy a b ha hb h
  have he : Function.update v i (a • x + b • y) =
      a • Function.update v i x + b • Function.update v i y := by
    ext j
    by_cases hj : j = i
    · simp [hj]
    · simp [Function.update_of_ne hj, ← add_mul, h]
  rw [Set.mem_preimage, he]
  exact hc hx hy ha hb h

/-- A convex event under two product laws differs in probability by at most
twice the sum of uniform cdf errors of corresponding coordinates. -/
theorem abs_measureReal_pi_sub_le_of_cdf (μ ν : ι → Measure ℝ)
    [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)]
    {δ : ι → ℝ} (h : ∀ i z, |cdf (μ i) z - cdf (ν i) z| ≤ δ i)
    {U : Set (ι → ℝ)} (hc : Convex ℝ U) (hm : MeasurableSet U) :
    |(Measure.pi μ).real U - (Measure.pi ν).real U| ≤ 2 * ∑ i, δ i := by
  classical
  have hint (s : Finset ι) :
      Integrable (U.indicator (1 : (ι → ℝ) → ℝ)) (Measure.pi (s.piecewise ν μ)) := by
    have := isProbabilityMeasure_piecewise μ ν s
    exact (integrable_const (1 : ℝ)).indicator hm
  rw [← integral_indicator_one hm, ← integral_indicator_one hm, mul_sum]
  refine abs_integral_pi_sub_le_sum μ ν _ fun s i hi => ?_
  have := isProbabilityMeasure_piecewise μ ν s
  rw [integral_pi_piecewise_insert_sub μ ν hi hint, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const (ae_of_all _ fun v => ?_)).trans_eq
    (by rw [probReal_univ, mul_one])
  let S := (fun z => Function.update v i z) ⁻¹' U
  have hs : S.OrdConnected := ordConnected_update_preimage hc v i
  have he : (fun z => U.indicator (1 : (ι → ℝ) → ℝ) (Function.update v i z)) =
      S.indicator (1 : ℝ → ℝ) := by
    ext z
    by_cases hz : Function.update v i z ∈ U <;> simp [S, hz]
  rw [he, integral_indicator_one hs.measurableSet, integral_indicator_one hs.measurableSet,
    Real.norm_eq_abs, abs_sub_comm]
  exact Cslib.ForMathlib.ProbabilityTheory.abs_measureReal_sub_le_of_ordConnected (h i) hs

/-- **Product case of the multidimensional Berry–Esseen bound**. Assume
independence within each coordinate and independence of the coordinate sums.
Every measurable convex event has Gaussian comparison error bounded by 60
times the sum of the coordinatewise third absolute moments. -/
theorem berryEsseen_sum_of_iIndepFun_coordinates {κ Ω : Type*} [Fintype κ]
    [MeasurableSpace Ω] {P : Measure Ω} {X : ι → κ → Ω → ℝ}
    (hind : ∀ i, iIndepFun (X i) P) (hsum : iIndepFun (fun i ω => ∑ j, X i j ω) P)
    (hL3 : ∀ i j, MemLp (X i j) 3 P) (hmean : ∀ i j, ∫ ω, X i j ω ∂P = 0)
    (hvar : ∀ i, ∑ j, ∫ ω, X i j ω ^ 2 ∂P = 1)
    {U : Set (ι → ℝ)} (hc : Convex ℝ U) (hm : MeasurableSet U) :
    |P.real {ω | (fun i => ∑ j, X i j ω) ∈ U} -
      (Measure.pi (fun _ : ι => gaussianReal 0 1)).real U| ≤
        60 * ∑ i, ∑ j, ∫ ω, |X i j ω| ^ 3 ∂P := by
  have : IsProbabilityMeasure P := hsum.isProbabilityMeasure
  let S (i : ι) (ω : Ω) := ∑ j, X i j ω
  have hS (i) : AEMeasurable (S i) P :=
    (memLp_finsetSum univ fun j _ => hL3 i j).aemeasurable
  have hP (i) : IsProbabilityMeasure (P.map (S i)) :=
    (Measure.isProbabilityMeasure_map_iff (hS i)).2 inferInstance
  change |P.real ((fun ω i => S i ω) ⁻¹' U) - _| ≤ _
  rw [← map_measureReal_apply_of_aemeasurable (AEMeasurable.of_eval hS) hm,
    hsum.map_fun_eq_pi_map hS, show (60 : ℝ) = 2 * 30 by norm_num, mul_assoc, mul_sum]
  refine abs_measureReal_pi_sub_le_of_cdf _ _ (fun i z => ?_) hc hm
  rw [cdf_eq_real, map_measureReal_apply_of_aemeasurable (hS i) measurableSet_Iic]
  exact berryEsseen_sum (hind i) (hL3 i) (hmean i) (hvar i) z

open scoped RealInnerProductSpace

private theorem sum_abs_inner_cube_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {u : ι → E} (hu : Orthonormal ℝ u) (x : E) :
    ∑ i, |⟪u i, x⟫| ^ 3 ≤ ‖x‖ ^ 3 := by
  have hb := hu.sum_inner_products_le x (s := univ)
  simp only [Real.norm_eq_abs] at hb
  rw [pow_succ ‖x‖]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hb (norm_nonneg _))
  rw [sum_mul]
  refine sum_le_sum fun i _ => ?_
  rw [pow_succ]
  exact mul_le_mul_of_nonneg_left
    ((abs_real_inner_le_norm _ _).trans_eq (by rw [hu.norm_eq_one, one_mul])) (sq_nonneg _)

omit [Fintype ι] in
/-- **Convex tests of independent projections**. For independent vectors, project
the sum onto any finite orthonormal family. If the projected sums are independent
and the projected summands are centered with total variance one per direction,
the error on any convex event in these coordinates is at most 60 times the sum
of the third moments of the vector norms. A single direction gives all slabs
without any independence restriction across directions. -/
theorem berryEsseen_sum_inner_of_iIndepFun {E κ Ω : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [Fintype κ] [MeasurableSpace Ω] {P : Measure Ω}
    {X : κ → Ω → E} {u : ι → E} (hu : Orthonormal ℝ u) (hind : iIndepFun X P)
    (hsum : iIndepFun (fun i ω => ⟪u i, ∑ j, X j ω⟫) P)
    (hL3 : ∀ j, MemLp (X j) 3 P) (hmean : ∀ i j, ∫ ω, ⟪u i, X j ω⟫ ∂P = 0)
    (hvar : ∀ i, ∑ j, ∫ ω, ⟪u i, X j ω⟫ ^ 2 ∂P = 1)
    {U : Set (ι → ℝ)} (hc : Convex ℝ U) (hm : MeasurableSet U) :
    |P.real {ω | (fun i => ⟪u i, ∑ j, X j ω⟫) ∈ U} -
      (stdGaussian E).real {x | (fun i => ⟪u i, x⟫) ∈ U}| ≤
        60 * ∑ j, ∫ ω, ‖X j ω‖ ^ 3 ∂P := by
  have : Finite ι := hu.linearIndependent.finite
  let := Fintype.ofFinite ι
  let Y (i : ι) (j : κ) (ω : Ω) := ⟪u i, X j ω⟫
  have hi (i : ι) : iIndepFun (Y i) P :=
    hind.comp (fun _ x => ⟪u i, x⟫) (fun _ => by fun_prop)
  have hY (i j) : MemLp (Y i j) 3 P := (hL3 j).const_inner _
  have hmap := Cslib.ForMathlib.ProbabilityTheory.stdGaussian_map_inner_pi hu.1 hu.2
  have hm' : Measurable (fun x : E => fun i => ⟪u i, x⟫) := by fun_prop
  change |P.real _ - (stdGaussian E).real ((fun x i => ⟪u i, x⟫) ⁻¹' U)| ≤ _
  rw [← map_measureReal_apply hm' hm, hmap]
  simp only [inner_sum] at hsum ⊢
  refine (berryEsseen_sum_of_iIndepFun_coordinates hi hsum hY hmean hvar hc hm).trans ?_
  rw [sum_comm]
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun j _ => ?_) (by norm_num)
  have hInt (i) (_ : i ∈ univ) : Integrable (fun ω => |Y i j ω| ^ 3) P := by
    simpa only [Real.norm_eq_abs] using (hY i j).integrable_norm_pow (by norm_num)
  rw [← integral_finsetSum _ hInt]
  exact integral_mono (integrable_finsetSum _ hInt) ((hL3 j).integrable_norm_pow (by norm_num))
    (fun ω => sum_abs_inner_cube_le hu (X j ω))

end Cslib.ForMathlib.Probability
