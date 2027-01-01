/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Probability.MutualInformation.Measure
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
import CslibFrontier.Probability.Divergence.MultivariateGaussian
import CslibFrontier.Probability.Divergence.Product
import CslibFrontier.Probability.MutualInformation.Projection
import Mathlib.Probability.Distributions.Gaussian.Fernique

/-!
# Mutual information of two Gaussian vectors

Separating the coordinates of a Gaussian vector into two blocks, the product
of the marginals has the same mean and diagonal covariance blocks. The trace
term in Gaussian divergence vanishes.

## References

* [PolyanskiyWu2025], CUP prepublication 2024-08-16, p. 49, Example 3.5.
-/

public section

namespace Cslib.Probability

open MeasureTheory ProbabilityTheory Matrix InformationTheory WithLp
open scoped RealInnerProductSpace ENNReal

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
local notation "E" α:max => EuclideanSpace ℝ α

private noncomputable def blocks : E(ι ⊕ κ) ≃ᵐ (E ι × E κ) :=
  let e := PiLp.sumPiLpEquivProdLpPiLp (𝕜 := ℝ) 2 (fun _ : ι ⊕ κ => ℝ)
  e.toHomeomorph.toMeasurableEquiv.trans (MeasurableEquiv.toLp 2 _).symm

variable {A : Matrix ι ι ℝ} {B : Matrix ι κ ℝ} {C : Matrix κ ι ℝ} {D : Matrix κ κ ℝ}
  (m : E(ι ⊕ κ))

private lemma joint_charFun (h : (fromBlocks A B C D).PosSemidef) (x : E ι) (y : E κ) :
    charFun (((multivariateGaussian m (fromBlocks A B C D)).map blocks).map (toLp 2))
        (toLp 2 (x, y)) =
      Complex.exp (((⟪x, (blocks m).1⟫ + ⟪y, (blocks m).2⟫ : ℝ) : ℂ) * Complex.I -
        ((x.ofLp ⬝ᵥ (A *ᵥ x.ofLp + B *ᵥ y.ofLp) +
          y.ofLp ⬝ᵥ (C *ᵥ x.ofLp + D *ᵥ y.ofLp) : ℝ) : ℂ) / 2) := by
  let e := PiLp.sumPiLpEquivProdLpPiLp (𝕜 := ℝ) 2 (fun _ : ι ⊕ κ => ℝ)
  let t := e.symm (toLp 2 (x, y))
  have ht : e t = toLp 2 (x, y) := e.apply_symm_apply _
  rw [Measure.map_map (show Measurable (toLp 2 : E ι × E κ → _) from
    (MeasurableEquiv.toLp 2 _).measurable) blocks.measurable]
  change charFun (Measure.map e _) _ = _
  have he : ∀ z, ⟪e z, toLp 2 (x, y)⟫ = ⟪z, t⟫ := by
    intro z
    rw [← ht, e.inner_map_map]
  rw [show charFun (Measure.map e (multivariateGaussian m (fromBlocks A B C D)))
      (toLp 2 (x, y)) = charFun (multivariateGaussian m (fromBlocks A B C D)) t by
        rw [charFun_apply, integral_map e.continuous.measurable.aemeasurable (by fun_prop)]
        simp_rw [he]
        rfl, charFun_multivariateGaussian h, ← e.inner_map_map t m, ht, prod_inner_apply,
    show t.ofLp = Sum.elim x.ofLp y.ofLp from rfl,
    fromBlocks_mulVec, sumElim_dotProduct_sumElim]
  rfl

private lemma independent_blocks (h : (fromBlocks A B C D).PosSemidef)
    (hd : (fromBlocks A (0 : Matrix ι κ ℝ) 0 D).PosSemidef) :
    let P := (multivariateGaussian m (fromBlocks A B C D)).map blocks
    P.fst.prod P.snd = (multivariateGaussian m (fromBlocks A 0 0 D)).map blocks := by
  intro P
  symm
  apply charFun_eq_prod_iff.mp
  intro t
  let x := t.ofLp.1
  let y := t.ofLp.2
  have hx : charFun P.fst x = charFun (P.map (toLp 2)) (toLp 2 (x, (0 : E κ))) := by
    simp only [Measure.fst, charFun, ← MeasurableEquiv.coe_toLp, integral_map_equiv,
      prod_inner_apply]
    simp only [MeasurableEquiv.coe_toLp, ofLp_toLp, inner_zero_right, add_zero]
    rw [integral_map (by fun_prop) (by fun_prop)]
  have hy : charFun P.snd y = charFun (P.map (toLp 2)) (toLp 2 ((0 : E ι), y)) := by
    simp only [Measure.snd, charFun, ← MeasurableEquiv.coe_toLp, integral_map_equiv,
      prod_inner_apply]
    simp only [MeasurableEquiv.coe_toLp, ofLp_toLp, inner_zero_right, zero_add]
    rw [integral_map (by fun_prop) (by fun_prop)]
  change charFun _ (toLp 2 (x, y)) = charFun P.fst x * charFun P.snd y
  rw [hx, hy]
  unfold P
  rw [joint_charFun m hd, joint_charFun m h, joint_charFun m h, ← Complex.exp_add]
  simp only [zero_mulVec, add_zero, ofLp_zero, mulVec_zero, zero_dotProduct, zero_add,
    inner_zero_left, Complex.ofReal_add]
  congr 1
  ring

/-- For a joint Gaussian law with nonsingular marginals, the information
in nats is half the log determinant ratio. A singular joint law gives
infinite information. -/
theorem measureMutualInfo_multivariateGaussian (ha : A.PosDef) (hd : D.PosDef)
    (h : (fromBlocks A B C D).PosSemidef) :
    (measureMutualInfo ((multivariateGaussian m (fromBlocks A B C D)).map fun z =>
      (toLp 2 (z.ofLp ∘ Sum.inl), toLp 2 (z.ofLp ∘ Sum.inr))) : EReal) =
      if (fromBlocks A B C D).det = 0 then ⊤ else
        ((Real.log (A.det * D.det / (fromBlocks A B C D).det) / 2 : ℝ) : EReal) := by
  let T := fromBlocks A (0 : Matrix ι κ ℝ) 0 D
  have ht : T.PosSemidef := by
    let := ha.isUnit.invertible
    simpa [T] using (PosDef.fromBlocks₁₁ (0 : Matrix ι κ ℝ) D ha).mpr (by simp [hd.posSemidef])
  have hu : T.det ≠ 0 := by
    rw [show T.det = A.det * D.det from det_fromBlocks_zero₂₁ _ _ _]
    exact mul_ne_zero ha.det_pos.ne' hd.det_pos.ne'
  have hi : T⁻¹ = fromBlocks A⁻¹ 0 0 D⁻¹ := by
    apply Matrix.inv_eq_right_inv
    simp [T, fromBlocks_multiply, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr ha.det_pos.ne'),
      mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hd.det_pos.ne')]
  have hz : (T⁻¹ * fromBlocks A B C D - 1).trace = 0 := by
    rw [hi, fromBlocks_multiply, trace_sub, trace_fromBlocks]
    simp [nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr ha.det_pos.ne'),
      nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hd.det_pos.ne')]
  change (measureMutualInfo ((multivariateGaussian m (fromBlocks A B C D)).map blocks) :
    EReal) = _
  rw [measureMutualInfo, independent_blocks m h ht, klDiv_map_measurableEmbedding
    blocks.measurableEmbedding, klDiv_multivariateGaussian m m h (ht.posDef_iff_det_ne_zero.mpr hu)]
  split
  · rfl
  next hs =>
    rw [Real.log_div (mul_ne_zero ha.det_pos.ne' hd.det_pos.ne') hs, hz]
    simp [T, det_fromBlocks_zero₂₁]

private lemma additive_information (a b : E ι) {N : Matrix ι ι ℝ}
    (ha : A.PosSemidef) (hn : N.PosSemidef) :
    measureMutualInfo (((multivariateGaussian a A).prod (multivariateGaussian b N)).map
      fun z => (z.1, z.1 + z.2)) =
      ∫⁻ x, klDiv (multivariateGaussian (x + b) N) (multivariateGaussian (a + b) (A + N))
        ∂multivariateGaussian a A := by
  let P := multivariateGaussian a A
  let Q := multivariateGaussian b N
  let K : Kernel (E ι) (E ι) :=
    ⟨fun x => multivariateGaussian (x + b) N,
      measurable_multivariateGaussian.comp ((measurable_id.add_const b).prodMk
        (measurable_const (a := N)))⟩
  have : IsMarkovKernel K := ⟨fun x => inferInstanceAs
    (IsProbabilityMeasure (multivariateGaussian (x + b) N))⟩
  have hk (x : E ι) : K x = Q.map (x + ·) := by
    change multivariateGaussian (x + b) N = (multivariateGaussian b N).map _
    rw [multivariateGaussian, multivariateGaussian, Measure.map_map (by fun_prop) (by fun_prop)]
    simp only [Function.comp_def, add_assoc]
  have hj : (P.prod Q).map (fun z => (z.1, z.1 + z.2)) = P ⊗ₘ K := by
    refine Measure.ext_of_lintegral _ fun f hf => ?_
    rw [lintegral_map hf (by fun_prop), lintegral_prod _ (by fun_prop),
      Measure.lintegral_compProd hf]
    refine lintegral_congr fun x => ?_
    rw [hk, lintegral_map (by fun_prop) (by fun_prop)]
  have ho : K ∘ₘ P = multivariateGaussian (a + b) (A + N) := by
    rw [← Measure.snd_compProd, ← hj, Measure.snd, Measure.map_map measurable_snd (by fun_prop)]
    apply Measure.ext_of_charFun
    funext t
    change charFun (P.conv Q) t = _
    unfold P Q
    rw [charFun_conv, charFun_multivariateGaussian ha, charFun_multivariateGaussian hn,
      charFun_multivariateGaussian (ha.add hn), ← Complex.exp_add]
    simp only [inner_add_right, Matrix.add_mulVec, dotProduct_add, Complex.ofReal_add]
    congr 1
    ring
  rw [hj, measureMutualInfo_compProd_eq_lintegral, ho]
  rfl

/-- Additive independent Gaussian noise. Only the output covariance must
be nonsingular. A singular noise law then leaves a noiseless component
with infinite information. -/
theorem measureMutualInfo_add_multivariateGaussian (a b : E ι) {N : Matrix ι ι ℝ}
    (ha : A.PosSemidef) (hn : N.PosSemidef) (ht : (A + N).PosDef) :
    (measureMutualInfo (((multivariateGaussian a A).prod (multivariateGaussian b N)).map
      fun z => (z.1, z.1 + z.2)) : EReal) =
      if N.det = 0 then ⊤ else ((Real.log ((A + N).det / N.det) / 2 : ℝ) : EReal) := by
  rw [additive_information a b ha hn]
  let T := A + N
  have hk (x : E ι) := klDiv_multivariateGaussian (x + b) (a + b) hn ht
  simp only [add_sub_add_right_eq_sub] at hk
  split
  next h =>
    simp only [ite_eq_left h, EReal.coe_ennreal_eq_top_iff] at hk
    simp [hk]
  next h =>
    simp only [ite_eq_right h] at hk
    let P := multivariateGaussian a A
    let q := fun x : E ι => (x - a).ofLp ⬝ᵥ T⁻¹ *ᵥ (x - a).ofLp
    let L := fun x => (q x + Real.log T.det - Real.log N.det + (T⁻¹ * N - 1).trace) / 2
    have he (x : E ι) : klDiv (multivariateGaussian (x + b) N)
        (multivariateGaussian (a + b) T) = ENNReal.ofReal (L x) := by
      simpa only [EReal.toENNReal_coe, EReal.real_coe_toENNReal] using
        congrArg EReal.toENNReal (hk x)
    have hp (x : E ι) : 0 ≤ L x := by
      rw [← EReal.coe_nonneg]
      exact (hk x) ▸ EReal.coe_ennreal_nonneg _
    have hi : Integrable q P := by
      let M := toEuclideanCLM (𝕜 := ℝ) (n := ι) T⁻¹
      have hx := (IsGaussian.memLp_two_id (μ := P)).sub (memLp_const a)
      unfold q
      simp_rw [← inner_toEuclideanCLM]
      exact (hx.norm.integrable_mul (M.comp_memLp' hx).norm).mono' (by fun_prop)
        (Filter.Eventually.of_forall fun x => norm_inner_le_norm _ _)
    have hj : Integrable (fun x => q x + Real.log T.det) P := hi.add (integrable_const _)
    have hl : Integrable (fun x => q x + Real.log T.det - Real.log N.det) P :=
      hj.sub (integrable_const _)
    have hu : Integrable L P := (hl.add (integrable_const _)).div_const _
    have hz : (T⁻¹ * A).trace + (T⁻¹ * N - 1).trace = 0 := by
      rw [← trace_add, ← add_sub_assoc, ← mul_add, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr
        ht.det_pos.ne'), sub_self, trace_zero]
    change ((∫⁻ x, klDiv _ (multivariateGaussian (a + b) T) ∂P : ℝ≥0∞) : EReal) = _
    simp_rw [he]
    rw [← ofReal_integral_eq_lintegral_ofReal hu (Filter.Eventually.of_forall hp),
      ← EReal.real_coe_toENNReal, EReal.coe_toENNReal (EReal.coe_nonneg.mpr
        (integral_nonneg hp))]
    congr 1
    unfold L
    rw [integral_div, integral_add hl (integrable_const _), integral_sub hj (integrable_const _),
      integral_add hi (integrable_const _)]
    simp only [P, q, integral_const, probReal_univ, one_smul,
      integral_quadratic_multivariateGaussian a a ha, sub_self, ofLp_zero, zero_dotProduct,
      add_zero, Real.log_div ht.det_pos.ne' h]
    unfold T at *
    linarith

-- The block determinant identity in Example 3.5 holds even when cancellation
-- of the input determinant in the information formula is invalid.
private example (N : Matrix ι ι ℝ) :
    (fromBlocks A A A (A + N)).det = A.det * N.det := by
  have h : fromBlocks A A A (A + N) =
      fromBlocks (1 : Matrix ι ι ℝ) 0 1 1 * fromBlocks A A 0 N := by
    simp [fromBlocks_multiply]
  rw [h, det_mul, det_fromBlocks_zero₁₂, det_fromBlocks_zero₂₁, det_one, one_mul, one_mul]

end Cslib.Probability
