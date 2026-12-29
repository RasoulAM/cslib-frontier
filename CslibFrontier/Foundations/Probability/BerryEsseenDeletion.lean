/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
import CslibFrontier.Foundations.Probability.WhitenedBerryEsseen
import Mathlib.Tactic.Linarith

/-!
# Deleting a summand in the multivariate Berry–Esseen comparison

Starting from a sum of identity covariance, remove one summand of third absolute
moment at most `1/6`. The remaining covariance is invertible and normalizing it costs
at most a factor two in the sum of the remaining third moments. This permits an
induction step toward [O'Donnell, Exercise 5.33, Theorem 5.38][ODonnell2014].
For slabs, no induction hypothesis is needed. For general measurable convex sets,
the isotropic estimate for finite systems of inequalities on one fewer summand
remains a hypothesis.
-/

public section

open MeasureTheory ProbabilityTheory Matrix Finset
open scoped RealInnerProductSpace MatrixOrder Matrix.Norms.L2Operator

namespace Cslib.ForMathlib.Probability

variable {ι κ Ω : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
  [MeasurableSpace Ω] {P : Measure Ω} {X : κ → Ω → EuclideanSpace ℝ ι}
  {S : Matrix ι ι ℝ}

private theorem inner_second_moment_le [IsProbabilityMeasure P]
    {Y : Ω → EuclideanSpace ℝ ι} (hY : MemLp Y 3 P)
    (hthird : ∫ ω, ‖Y ω‖ ^ 3 ∂P ≤ 1 / 6) (t : EuclideanSpace ℝ ι) :
    ∫ ω, ⟪t, Y ω⟫ ^ 2 ∂P ≤ ‖t‖ ^ 2 / 3 := by
  have h₂ : MemLp Y 2 P := hY.mono_exponent (by norm_num)
  have h₃ : Integrable (fun ω => ‖Y ω‖ ^ 3) P :=
    hY.integrable_norm_pow (p := 3) (by norm_num)
  calc
    _ ≤ ∫ ω, ‖t‖ ^ 2 * (‖Y ω‖ ^ 3 + 1 / 6) ∂P := by
      refine integral_mono (h₂.const_inner t).integrable_sq
        ((h₃.add (integrable_const _)).const_mul _) fun ω => ?_
      have h := abs_real_inner_le_norm t (Y ω)
      rw [← sq_abs]
      refine (pow_le_pow_left₀ (abs_nonneg _) h 2).trans ?_
      rw [mul_pow]
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      nlinarith [mul_nonneg (sq_nonneg (‖Y ω‖ - 2 / 3))
        (show 0 ≤ ‖Y ω‖ + 1 / 3 by positivity)]
    _ ≤ ‖t‖ ^ 2 / 3 := by
      rw [integral_const_mul, integral_add h₃ (integrable_const _), integral_const,
        probReal_univ, one_smul]
      linarith [mul_le_mul_of_nonneg_left hthird (sq_nonneg ‖t‖)]

private theorem covariance_erase_lower (i : κ) (hind : iIndepFun X P)
    (hL3 : ∀ j, MemLp (X j) 3 P) (hmean : ∀ j, ∫ ω, X j ω ∂P = 0)
    (hiso : ∀ t, ∑ j, ∫ ω, ⟪t, X j ω⟫ ^ 2 ∂P = ‖t‖ ^ 2)
    (hthird : ∫ ω, ‖X i ω‖ ^ 3 ∂P ≤ 1 / 6)
    (hcov : ∀ k l, cov[fun ω => (∑ j ∈ univ.erase i, X j ω) k,
      fun ω => (∑ j ∈ univ.erase i, X j ω) l; P] = S k l) :
    S.PosDef ∧ ∀ t : EuclideanSpace ℝ ι, (4 / 5 : ℝ) ^ 2 * ‖t‖ ^ 2 ≤ t ⬝ᵥ S *ᵥ t := by
  have : IsProbabilityMeasure P := hind.isProbabilityMeasure
  let s := univ.erase i
  have hsum (ω) : ∑ j : s, X j ω = ∑ j ∈ s, X j ω := sum_attach s (fun j => X j ω)
  obtain ⟨hp, hq⟩ := posSemidef_and_sum_integral_sq_inner
    (X := fun j : s => X j) (S := S) (hind.restrict s)
    (fun j => (hL3 j).mono_exponent (by norm_num)) (fun j => hmean j)
    (by simpa only [hsum] using hcov)
  have hl (t : EuclideanSpace ℝ ι) : (4 / 5 : ℝ) ^ 2 * ‖t‖ ^ 2 ≤ t ⬝ᵥ S *ᵥ t := by
    let g (j : κ) := ∫ ω, ⟪t, X j ω⟫ ^ 2 ∂P
    have he : ∑ j : s, g j + g i = ‖t‖ ^ 2 := by
      rw [show ∑ j : s, g j = ∑ j ∈ s, g j from sum_attach s g, sum_erase_add _ _ (mem_univ i)]
      exact hiso t
    rw [← hq]
    have hi : g i ≤ ‖t‖ ^ 2 / 3 := inner_second_moment_le (hL3 i) hthird t
    change _ ≤ ∑ j : s, g j
    linarith [sq_nonneg ‖t‖]
  refine ⟨posDef_iff_dotProduct_mulVec.mpr ⟨hp.isHermitian, fun x hx => ?_⟩, hl⟩
  let y : EuclideanSpace ℝ ι := WithLp.toLp 2 x
  have hy : y ≠ 0 := fun h => hx (congrArg WithLp.ofLp h)
  rw [star_trivial]
  exact lt_of_lt_of_le (by positivity) (hl y)

variable [DecidableEq ι]

private theorem integral_inv_sqrt_cube_le (hp : S.PosDef)
    (hl : ∀ t : EuclideanSpace ℝ ι, (4 / 5 : ℝ) ^ 2 * ‖t‖ ^ 2 ≤ t ⬝ᵥ S *ᵥ t)
    {Y : Ω → EuclideanSpace ℝ ι} (hY : MemLp Y 3 P) :
    ∫ ω, ‖toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S)⁻¹ (Y ω)‖ ^ 3 ∂P ≤
      2 * ∫ ω, ‖Y ω‖ ^ 3 ∂P := by
  let W := toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S)⁻¹
  rw [← integral_const_mul]
  refine integral_mono ((hY.continuousLinearMap_comp W).integrable_norm_pow (p := 3)
    (by norm_num)) ((hY.integrable_norm_pow (p := 3) (by norm_num)).const_mul 2) fun ω => ?_
  have hb : ‖W (Y ω)‖ ≤ 5 / 4 * ‖Y ω‖ := by
    have h : (4 / 5 : ℝ) * ‖W (Y ω)‖ ≤ ‖Y ω‖ := mul_norm_inv_sqrt_le hp hl _
    linarith
  refine (pow_le_pow_left₀ (norm_nonneg _) hb 3).trans ?_
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

variable (i : κ) (hind : iIndepFun X P)
  (hL3 : ∀ j, MemLp (X j) 3 P) (hmean : ∀ j, ∫ ω, X j ω ∂P = 0)
  (hiso : ∀ t, ∑ j, ∫ ω, ⟪t, X j ω⟫ ^ 2 ∂P = ‖t‖ ^ 2)
  (hthird : ∫ ω, ‖X i ω‖ ^ 3 ∂P ≤ 1 / 6)
  (hcov : ∀ k l, cov[fun ω => (∑ j ∈ univ.erase i, X j ω) k,
    fun ω => (∑ j ∈ univ.erase i, X j ω) l; P] = S k l)

include hind hL3 hmean hiso hcov

include hthird in
/-- **Deleting one summand**. For a centered independent sum of identity covariance,
if summand `i` has third absolute moment at most `1/6`, the remaining covariance
`S` is positive definite. Whitening the remaining summands at most doubles their
total third absolute moment. -/
theorem posDef_and_sum_integral_inv_sqrt_cube_le_erase :
    S.PosDef ∧
      ∑ j ∈ univ.erase i, ∫ ω, ‖toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S)⁻¹ (X j ω)‖ ^ 3 ∂P ≤
        2 * ∑ j ∈ univ.erase i, ∫ ω, ‖X j ω‖ ^ 3 ∂P := by
  obtain ⟨hp, hl⟩ := covariance_erase_lower i hind hL3 hmean hiso hthird hcov
  refine ⟨hp, ?_⟩
  rw [mul_sum]
  exact sum_le_sum fun j _ => integral_inv_sqrt_cube_le hp hl (hL3 j)

private theorem compare_erase {C : ℝ} (hC : 3 ≤ C) (U : Set (EuclideanSpace ℝ ι))
    (h : (∀ k l, cov[fun ω => (∑ j : ↥(univ.erase i), X j ω) k,
      fun ω => (∑ j : ↥(univ.erase i), X j ω) l; P] = S k l) → IsUnit S →
      |P.real {ω | ∑ j : ↥(univ.erase i), X j ω ∈ U} - (multivariateGaussian 0 S).real U| ≤
        C * ∑ j : ↥(univ.erase i), ∫ ω,
          ‖toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S)⁻¹ (X j ω)‖ ^ 3 ∂P) :
    |P.real {ω | ∑ j ∈ univ.erase i, X j ω ∈ U} - (multivariateGaussian 0 S).real U| ≤
      2 * C * ∑ j, ∫ ω, ‖X j ω‖ ^ 3 ∂P := by
  have : IsProbabilityMeasure P := hind.isProbabilityMeasure
  let s := univ.erase i
  let g (j : κ) := ∫ ω, ‖X j ω‖ ^ 3 ∂P
  have hg (j) : 0 ≤ g j := integral_nonneg fun _ => by positivity
  by_cases hsmall : g i ≤ 1 / 6
  · obtain ⟨hp, hb⟩ := posDef_and_sum_integral_inv_sqrt_cube_le_erase
      i hind hL3 hmean hiso hsmall hcov
    have hsum (ω) : ∑ j : ↥(univ.erase i), X j ω = ∑ j ∈ s, X j ω :=
      sum_attach s (fun j => X j ω)
    have h' := h (by simpa only [hsum] using hcov) hp.isUnit
    let f (j : κ) := ∫ ω, ‖toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S)⁻¹ (X j ω)‖ ^ 3 ∂P
    have he : ∑ j : s, f j = ∑ j ∈ s, f j := sum_attach s f
    change |P.real {ω | ∑ j : ↥(univ.erase i), X j ω ∈ U} - _| ≤ C * ∑ j : s, f j at h'
    simp only [hsum, he] at h'
    have hle : ∑ j ∈ s, g j ≤ ∑ j, g j :=
      sum_le_sum_of_subset_of_nonneg (subset_univ s) fun j _ _ => hg j
    rw [mul_assoc, mul_left_comm]
    exact h'.trans (mul_le_mul_of_nonneg_left
      (hb.trans (mul_le_mul_of_nonneg_left hle (by norm_num))) (by linarith))
  · have hi : 1 / 6 ≤ ∑ j, g j :=
      (le_of_not_ge hsmall).trans (single_le_sum (fun j _ => hg j) (mem_univ i))
    refine le_trans (b := 1) ?_ ?_
    · exact abs_sub_le_iff.mpr
        ⟨(sub_le_self _ measureReal_nonneg).trans measureReal_le_one,
         (sub_le_self _ measureReal_nonneg).trans measureReal_le_one⟩
    · change 1 ≤ 2 * C * ∑ j, g j
      nlinarith

/-- **Slab comparison after deletion**. For every linear projection and every
interval, compare the remaining sum with its matching Gaussian. The error is in
terms of the original third moments, even if the remaining covariance is singular. -/
theorem berryEsseen_sum_erase_mem_slab (t : EuclideanSpace ℝ ι)
    {I : Set ℝ} (hI : I.OrdConnected) :
    |P.real {ω | ⟪t, ∑ j ∈ univ.erase i, X j ω⟫ ∈ I} -
      (multivariateGaussian 0 S).real {x | ⟪t, x⟫ ∈ I}| ≤
      120 * ∑ j, ∫ ω, ‖X j ω‖ ^ 3 ∂P := by
  rw [show (120 : ℝ) = 2 * 60 by norm_num]
  refine compare_erase i hind hL3 hmean hiso hcov (by norm_num) {x | ⟪t, x⟫ ∈ I} ?_
  exact fun hc hu => berryEsseen_sum_mem_slab (X := fun j : ↥(univ.erase i) => X j)
    (hind.restrict _) (fun j => hL3 j) (fun j => hmean j) hc hu t hI

/-- **Conditional step toward the convex-set bound**. Assume the isotropic comparison on
finite intersections of closed halfspaces for families indexed by the remaining
indices. Then the actual sum with index `i` removed satisfies a comparison on
all measurable convex sets with coefficient `2 * max 3 C` in the original coordinates.
The hypothesis concerns one fewer summand and does not require its coordinates to
be independent. -/
theorem berryEsseen_sum_erase_of_isotropic_halfspaces {C : ℝ}
    (htest : ∀ Y : ↥(univ.erase i) → Ω → EuclideanSpace ℝ ι, iIndepFun Y P →
      (∀ j, MemLp (Y j) 3 P) → (∀ j, ∫ ω, Y j ω ∂P = 0) →
      (∀ u, ∑ j, ∫ ω, ⟪u, Y j ω⟫ ^ 2 ∂P = ‖u‖ ^ 2) →
      ∀ t : Finset ((EuclideanSpace ℝ ι →L[ℝ] ℝ) × ℝ),
        |P.real {ω | ∀ a ∈ t, a.1 (∑ j, Y j ω) ≤ a.2} -
          (stdGaussian _).real {x | ∀ a ∈ t, a.1 x ≤ a.2}| ≤ C * ∑ j, ∫ ω, ‖Y j ω‖ ^ 3 ∂P)
    {U : Set (EuclideanSpace ℝ ι)} (hc : Convex ℝ U) (hU : MeasurableSet U) :
    |P.real {ω | ∑ j ∈ univ.erase i, X j ω ∈ U} - (multivariateGaussian 0 S).real U| ≤
      2 * max 3 C * ∑ j, ∫ ω, ‖X j ω‖ ^ 3 ∂P := by
  refine compare_erase i hind hL3 hmean hiso hcov (le_max_left _ _) U ?_
  intro h hu
  refine (berryEsseen_sum_of_isotropic_halfspaces (X := fun j : ↥(univ.erase i) => X j)
    htest (hind.restrict _) (fun j => hL3 j) (fun j => hmean j) h hu hc hU).trans ?_
  exact mul_le_mul_of_nonneg_right (le_max_right _ _)
    (sum_nonneg fun _ _ => integral_nonneg fun _ => by positivity)

end Cslib.ForMathlib.Probability
