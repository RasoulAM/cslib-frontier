/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
import CslibFrontier.Probability.DifferentialEntropy.Maximum
import CslibFrontier.Probability.DifferentialEntropy.MultivariateGaussian
import Mathlib.Probability.Distributions.Gaussian.Fernique

/-!
# Divergence between multivariate Gaussians

The expected quadratic loss against the reference Gaussian separates into a
mean displacement and a trace term. Subtracting the entropy of the data law
then gives the divergence.

## References

* [PolyanskiyWu2025], CUP prepublication 2024-08-16, p. 23, Example 2.2, (2.8).
-/

public section

namespace Cslib.Probability

open MeasureTheory ProbabilityTheory Matrix Real Module InformationTheory
open scoped MatrixOrder RealInnerProductSpace ENNReal

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {S T : Matrix ι ι ℝ}
  (m b : EuclideanSpace ℝ ι)

/-- The expected quadratic loss splits into the trace against the covariance and
the loss at the mean. No invertibility or symmetry of the loss matrix is required. -/
theorem integral_quadratic_multivariateGaussian (hS : S.PosSemidef) (M : Matrix ι ι ℝ) :
    ∫ x, (x - b).ofLp ⬝ᵥ M *ᵥ (x - b).ofLp ∂multivariateGaussian m S =
      (M * S).trace + (m - b).ofLp ⬝ᵥ M *ᵥ (m - b).ofLp := by
  let P := multivariateGaussian m S
  have hP : MemLp id 2 P := IsGaussian.memLp_two_id
  have hi (i : ι) : MemLp (fun x => x i) 2 P := (EuclideanSpace.proj (𝕜 := ℝ) i).comp_memLp' hP
  have hc (i : ι) : MemLp (fun x => x i - b i) 2 P := (hi i).sub (memLp_const _)
  have he (i : ι) : ∫ x, (x i - b i) ∂P = m i - b i := by
    rw [integral_sub ((hi i).integrable (by norm_num)) (integrable_const _),
      integral_const, probReal_univ, one_smul]
    have h := (EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm (hP.integrable (by norm_num))
    rw [show ∫ x, id x ∂P = m from integral_id_multivariateGaussian'] at h
    exact congrArg (· - b i) h
  have hm (i j : ι) :
      ∫ x, (x j - b j) * (x i - b i) ∂P = S j i + (m j - b j) * (m i - b i) := by
    have h := covariance_eq_sub (hc j) (hc i)
    rw [covariance_sub_const_left ((hi j).integrable (by norm_num)),
      covariance_sub_const_right ((hi i).integrable (by norm_num)),
      covariance_eval_multivariateGaussian hS, he, he] at h
    exact (eq_sub_iff_add_eq.mp h).symm
  simp only [dotProduct, mulVec, Finset.mul_sum, trace, diag_apply, Matrix.mul_apply,
    PiLp.sub_apply, ← Finset.sum_add_distrib]
  have hint (i j : ι) : Integrable (fun x => (x i - b i) * (M i j * (x j - b j))) P :=
    (hc i).integrable_mul ((hc j).const_mul (M i j))
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => hint i j)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (fun j _ => hint i j)]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp_rw [show ∀ a d : ℝ, a * (M i j * d) = M i j * (d * a) by intros; ring]
  rw [integral_const_mul, hm]
  ring

private lemma inv_norm_sq (hT : T.PosDef)
    (A : EuclideanSpace ℝ ι ≃ₗ[ℝ] EuclideanSpace ℝ ι)
    (ha : A.toLinearMap = toEuclideanLin (CFC.sqrt T)) (x : EuclideanSpace ℝ ι) :
    ‖A.symm x‖ ^ 2 = x.ofLp ⬝ᵥ T⁻¹ *ᵥ x.ofLp := by
  let L := toEuclideanCLM (𝕜 := ℝ) (n := ι) (CFC.sqrt T)
  have hl (y) : L y = A y := by
    change toEuclideanLin (CFC.sqrt T) y = _
    rw [← ha]
    rfl
  have hs : IsSelfAdjoint L := (CFC.sqrt_nonneg T).isSelfAdjoint.map _
  have hi : L * L * toEuclideanCLM (𝕜 := ℝ) (n := ι) T⁻¹ = 1 := by
    unfold L
    rw [← map_mul, CFC.sqrt_mul_sqrt_self _ hT.posSemidef.nonneg,
      ← map_mul, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hT.det_pos.ne'), map_one]
  have he : L (toEuclideanCLM (𝕜 := ℝ) (n := ι) T⁻¹ x) = A.symm x := by
    apply A.injective
    rw [A.apply_symm_apply, ← hl]
    exact DFunLike.congr_fun hi x
  rw [← inner_toEuclideanCLM, ← real_inner_self_eq_norm_sq]
  conv => rhs; lhs; rw [← A.apply_symm_apply x, ← hl]
  rw [← ContinuousLinearMap.adjoint_inner_right, hs.adjoint_eq, he]

private lemma gaussian_loss (hS : S.PosSemidef) (hT : T.PosDef) :
    extendedDiffEntropy (multivariateGaussian m S) volume =
      some (((((T⁻¹ * S).trace + (m - b).ofLp ⬝ᵥ T⁻¹ *ᵥ (m - b).ofLp) / 2 +
        Fintype.card ι * (log (2 * π) / 2) + log T.det / 2 : ℝ) : EReal) -
        (klDiv (multivariateGaussian m S) (multivariateGaussian b T) : EReal)) := by
  obtain ⟨A, ha, hd, he⟩ := exists_multivariateGaussian_affine b hT
  have hpos := hT.det_pos
  have hP := IsGaussian.memLp_two_id (μ := multivariateGaussian m S)
  have hi := (A.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp_memLp'
    (hP.sub (memLp_const b))).integrable_norm_pow (p := 2) (by decide)
  rw [extendedDiffEntropy_eq_gaussian_loss_sub_klDiv A b hi, ← he,
    finrank_euclideanSpace, hd,
    abs_of_nonneg (sqrt_nonneg _), log_sqrt hpos.le]
  simp_rw [inv_norm_sq hT A ha, integral_quadratic_multivariateGaussian m b hS]

/-- Divergence in nats for real multivariate Gaussian laws [PolyanskiyWu2025, (2.8)].
The reference covariance is positive definite. A singular data covariance gives
infinite divergence, corresponding to the logarithm of a zero determinant. -/
theorem klDiv_multivariateGaussian (hS : S.PosSemidef) (hT : T.PosDef) :
    (klDiv (multivariateGaussian m S) (multivariateGaussian b T) : EReal) =
      if S.det = 0 then (⊤ : EReal) else
        (((m - b).ofLp ⬝ᵥ T⁻¹ *ᵥ (m - b).ofLp + log T.det - log S.det +
          (T⁻¹ * S - 1).trace) / 2 : ℝ) := by
  have h := gaussian_loss m b hS hT
  split
  next hs =>
    rw [extendedDiffEntropy_multivariateGaussian_of_det_zero m hS hs, Option.some.injEq] at h
    rw [EReal.coe_ennreal_eq_top_iff]
    by_contra hn
    rw [← EReal.coe_ennreal_toReal hn, ← EReal.coe_sub] at h
    exact EReal.coe_ne_bot _ h.symm
  next hs =>
    have hp := hS.posDef_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det _).mpr
      (isUnit_iff_ne_zero.mpr hs))
    have he := (gaussian_loss m m hS hp).symm.trans h
    rw [klDiv_self, EReal.coe_ennreal_zero, sub_zero, sub_self,
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hs), Matrix.trace_one,
      Option.some.injEq] at he
    by_cases hn : klDiv (multivariateGaussian m S) (multivariateGaussian b T) = ⊤
    · rw [hn, EReal.coe_ennreal_top, EReal.sub_top] at he
      exact (EReal.coe_ne_bot _ he).elim
    rw [← EReal.coe_ennreal_toReal hn, ← EReal.coe_sub] at he
    have he := congrArg EReal.toReal he
    simp only [EReal.toReal_coe] at he
    rw [← EReal.coe_ennreal_toReal hn, Matrix.trace_sub, Matrix.trace_one]
    congr 1
    simp only [WithLp.ofLp_zero, zero_dotProduct] at he
    linarith

end Cslib.Probability
