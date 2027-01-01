/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-!
# Fisher information matrices

The score is the derivative of the log density with respect to the parameter.
For the categorical model, one coordinate is fixed by normalization. Its
contribution to the information matrix is a rank-one update.

## References

* [PolyanskiyWu2025], CUP prepublication 2024-08-16, (2.32), p. 38,
  Remark 2.3, (2.35)–(2.36), pp. 39–40, and Examples 2.6–2.7, (2.37)–(2.40), p. 40.
-/

public section

namespace Cslib.Probability

open MeasureTheory Matrix Real
open scoped Topology

variable {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω]

/-- Coordinate of the score for a differentiable log density at the parameter θ.
As with `fderiv`, the derivative defaults to zero at nondifferentiable points. -/
@[expose] noncomputable def score (p : (ι → ℝ) → Ω → ℝ) (θ : ι → ℝ) (x : Ω) (i : ι) : ℝ :=
  fderiv ℝ (fun t => log (p t x)) θ (Pi.single i 1)

/-- Matrix of second moments of the score, for a family of densities relative
to μ with integrable score products. The integral defaults to zero for a
nonintegrable entry. -/
@[expose] noncomputable def fisherMatrix (μ : Measure Ω) (p : (ι → ℝ) → Ω → ℝ) (θ : ι → ℝ) :
    Matrix ι ι ℝ :=
  of fun i j => ∫ x, p θ x * score p θ x i * score p θ x j ∂μ

/-- Categorical probabilities in free coordinates. The remaining mass belongs
to `none`. On the open simplex all entries are positive. -/
@[expose] def categoricalMass (θ : ι → ℝ) : Option ι → ℝ
  | none => 1 - ∑ i, θ i
  | some i => θ i

variable {θ : ι → ℝ}

section Categorical
private theorem score_none (h : ∑ i, θ i < 1) (i : ι) :
    score categoricalMass θ none i = -(1 - ∑ j, θ j)⁻¹ := by
  have hd : HasFDerivAt (fun t : ι → ℝ => ∑ j, t j)
      (∑ j, ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) j) θ := by
    convert (HasFDerivAt.sum (u := Finset.univ) fun j _ =>
      hasFDerivAt_apply (𝕜 := ℝ) j θ) using 1
    ext t
    simp only [Finset.sum_apply]
  have hl := ((hd.const_sub 1).log (sub_pos.mpr h).ne').fderiv
  simp [score, categoricalMass, hl, Pi.single_apply]

private theorem score_some (hp : ∀ i, 0 < θ i) (i j : ι) :
    score categoricalMass θ (some j) i = (θ j)⁻¹ * (Pi.single i 1 : ι → ℝ) j := by
  have hd := ((hasFDerivAt_apply (𝕜 := ℝ) j θ).log (hp j).ne').fderiv
  simp [score, categoricalMass, hd]

/-- The categorical Fisher matrix in simplex coordinates (2.37). -/
theorem fisherMatrix_categoricalMass [MeasurableSpace (Option ι)]
    [MeasurableSingletonClass (Option ι)]
    (hp : ∀ i, 0 < θ i) (h : ∑ i, θ i < 1) :
    fisherMatrix Measure.count categoricalMass θ =
      diagonal (fun i => (θ i)⁻¹) + of (fun _ _ => (1 - ∑ i, θ i)⁻¹) := by
  ext i j
  rw [fisherMatrix, of_apply, integral_count, Fintype.sum_option, Matrix.add_apply,
    Matrix.of_apply, add_comm, score_none h, score_none h]
  congr 1
  · rw [Finset.sum_eq_single i]
    · simp only [score_some hp, categoricalMass, Pi.single_eq_same, mul_one,
        mul_inv_cancel₀ (hp i).ne', one_mul, diagonal_apply, Pi.single_apply]
      split <;> simp_all
    · intro k _ hk
      simp [score_some hp, Pi.single_apply, hk]
    · simp
  · rw [categoricalMass]
    field_simp [(sub_pos.mpr h).ne']

variable [MeasurableSpace (Option ι)] [MeasurableSingletonClass (Option ι)]

/-- The inverse categorical Fisher matrix is the covariance of the free
indicator coordinates (2.38). -/
theorem inv_fisherMatrix_categoricalMass (hp : ∀ i, 0 < θ i) (h : ∑ i, θ i < 1) :
    (fisherMatrix Measure.count categoricalMass θ)⁻¹ = diagonal θ - vecMulVec θ θ := by
  rw [fisherMatrix_categoricalMass hp h]
  apply Matrix.inv_eq_right_inv
  ext i j
  rw [add_mul, Matrix.add_apply, Matrix.diagonal_mul, mul_sub, Matrix.sub_apply, Matrix.sub_apply,
    Matrix.mul_diagonal, Matrix.mul_apply]
  simp only [of_apply, vecMulVec_apply, diagonal_apply, ← mul_assoc,
    ← Finset.sum_mul, ← Finset.mul_sum]
  have hi := hp i
  have ht := sub_pos.mpr h
  by_cases he : i = j
  · subst j
    simp only [ite_true, Matrix.one_apply_eq]
    field_simp
    ring
  · rw [ite_eq_right he, Matrix.one_apply_ne he]
    field_simp
    ring

/-- The determinant includes the reciprocal of the omitted probability (2.39). -/
theorem det_fisherMatrix_categoricalMass (hp : ∀ i, 0 < θ i) (h : ∑ i, θ i < 1) :
    (fisherMatrix Measure.count categoricalMass θ).det =
      (1 - ∑ i, θ i)⁻¹ * ∏ i, (θ i)⁻¹ := by
  have he : diagonal θ - vecMulVec θ θ = diagonal θ *
      (1 + replicateCol Unit (fun _ => (-1 : ℝ)) * replicateRow Unit θ) := by
    rw [mul_add, mul_one]
    ext i j
    rw [Matrix.add_apply, Matrix.diagonal_mul]
    simp [vecMulVec_apply, Matrix.mul_apply, sub_eq_add_neg]
  have hi := congrArg Matrix.det (inv_fisherMatrix_categoricalMass hp h)
  rw [he, Matrix.det_mul, Matrix.det_diagonal, det_one_add_replicateCol_mul_replicateRow,
    Matrix.det_nonsing_inv] at hi
  simp only [Ring.inverse_eq_inv', dotProduct, mul_neg, mul_one, Finset.sum_neg_distrib] at hi
  rw [← inv_inv (fisherMatrix Measure.count categoricalMass θ).det, hi,
    _root_.mul_inv_rev, Finset.prod_inv_distrib, sub_eq_add_neg]

end Categorical

section Reparametrization

variable {κ : Type*} [Fintype κ] [DecidableEq κ] {p : (ι → ℝ) → Ω → ℝ}
  {g : (κ → ℝ) → ι → ℝ} {t : κ → ℝ}

omit [MeasurableSpace Ω] in
/-- The score in new coordinates is the transpose Jacobian applied to the old score. -/
theorem score_comp (hg : DifferentiableAt ℝ g t) {x : Ω}
    (hp : DifferentiableAt ℝ (fun θ => log (p θ x)) (g t)) (i : κ) :
    score (p ∘ g) t x i =
      ∑ j, LinearMap.toMatrix' (fderiv ℝ g t).toLinearMap j i * score p (g t) x j := by
  change fderiv ℝ ((fun θ => log (p θ x)) ∘ g) t (Pi.single i 1) = _
  rw [fderiv_comp t hp hg, ContinuousLinearMap.comp_apply]
  let y := fderiv ℝ g t (Pi.single i 1)
  have hy : y = ∑ j, y j • (Pi.single j 1 : ι → ℝ) := by
    simp only [← Pi.single_smul', smul_eq_mul, mul_one, Finset.univ_sum_single]
  rw [show fderiv ℝ g t (Pi.single i 1) = _ from hy, map_sum]
  simp only [map_smul, smul_eq_mul, score, LinearMap.toMatrix'_apply]
  rfl

/-- Change of parameter (2.35). The parameter map need only be
differentiable at the parameter. Log-density derivatives are needed almost
everywhere on points with nonzero density. -/
theorem fisherMatrix_comp (μ : Measure Ω) (hg : DifferentiableAt ℝ g t)
    (hp : ∀ᵐ x ∂μ, p (g t) x ≠ 0 → DifferentiableAt ℝ (fun θ => log (p θ x)) (g t))
    (hi : ∀ i j, Integrable (fun x => p (g t) x * score p (g t) x i * score p (g t) x j) μ) :
    let A := LinearMap.toMatrix' (fderiv ℝ g t).toLinearMap
    fisherMatrix μ (p ∘ g) t = Aᵀ * fisherMatrix μ p (g t) * A := by
  intro A
  ext i j
  let F := fun k l x => A l i * (p (g t) x * score p (g t) x l * score p (g t) x k) * A k j
  have hF (k l) : Integrable (F k l) μ := ((hi l k).const_mul _).mul_const _
  calc
    _ = ∫ x, ∑ k, ∑ l, F k l x ∂μ := by
      apply integral_congr_ae
      filter_upwards [hp] with x hx
      by_cases h : p (g t) x = 0
      · simp [F, h]
      rw [score_comp hg (hx h), score_comp hg (hx h)]
      simp only [F, A, Function.comp_apply, Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro k _
      apply Finset.sum_congr rfl
      intro l _
      ring
    _ = _ := by
      rw [integral_finsetSum _ (fun k _ => integrable_finsetSum _ fun l _ => hF k l),
        Matrix.mul_apply]
      apply Finset.sum_congr rfl
      intro k _
      rw [integral_finsetSum _ (fun l _ => hF k l), Matrix.mul_apply, Finset.sum_mul]
      simp only [F, integral_mul_const, integral_const_mul, fisherMatrix, of_apply, transpose_apply]

end Reparametrization

section Independent

omit [Fintype ι]
variable [Finite ι]

variable {p : (ι → ℝ) → Ω → ℝ} {n : ℕ}

omit [MeasurableSpace Ω] in
/-- At a sample of nonzero density, the score of independent observations
is the sum of their individual scores. -/
theorem score_prod (x : Fin n → Ω) (hx : ∀ a, p θ (x a) ≠ 0)
    (hd : ∀ a, DifferentiableAt ℝ (fun t => p t (x a)) θ) (i : ι) :
    score (fun t y => ∏ a : Fin n, p t (y a)) θ x i = ∑ a, score p θ (x a) i := by
  let := Fintype.ofFinite ι
  have he : (fun t => log (∏ a, p t (x a))) =ᶠ[𝓝 θ]
      ∑ a, (fun t => log (p t (x a))) := by
    have ha : ∀ a, ∀ᶠ t in 𝓝 θ, p t (x a) ≠ 0 := fun a =>
      (hd a).continuousAt.eventually_ne (hx a)
    filter_upwards [Filter.eventually_all.mpr ha] with t ht
    rw [Finset.sum_apply, log_prod (fun a _ => ht a)]
  have hs := HasFDerivAt.sum (u := Finset.univ) fun a _ =>
    ((hd a).log (hx a)).hasFDerivAt
  unfold score
  rw [he.fderiv_eq, hs.fderiv]
  simp

/-- Information of an i.i.d. sample (2.36). The density integrates to one,
its score has mean zero, and all density-weighted score products are integrable. -/
theorem fisherMatrix_prod (μ : Measure Ω) [SigmaFinite μ] (n : ℕ)
    (hd : ∀ᵐ x ∂μ, p θ x ≠ 0 → DifferentiableAt ℝ (fun t => p t x) θ)
    (hn : (∫ x, p θ x ∂μ) = 1)
    (hi : ∀ i, Integrable (fun x => p θ x * score p θ x i) μ)
    (hz : ∀ i, (∫ x, p θ x * score p θ x i ∂μ) = 0)
    (hij : ∀ i j, Integrable (fun x => p θ x * score p θ x i * score p θ x j) μ) :
    fisherMatrix (Measure.pi fun _ : Fin n => μ) (fun t y => ∏ a, p t (y a)) θ =
      n • fisherMatrix μ p θ := by
  classical
  have hp : Integrable (p θ) μ := by
    by_contra h
    simp [integral_undef h] at hn
  ext i j
  let F := fun (a b k : Fin n) x => p θ x * (if k = a then score p θ x i else 1) *
    (if k = b then score p θ x j else 1)
  have hF (a b k) : Integrable (F a b k) μ := by
    unfold F
    split_ifs <;> simp [hp, hi, hij]
  let ν := Measure.pi fun _ : Fin n => μ
  let G := fun (a b : Fin n) (x : Fin n → Ω) => ∏ k, F a b k (x k)
  have hG (a b) : Integrable (G a b) ν := Integrable.fintype_prod (hF a b)
  have hval (a b : Fin n) : (∫ x, G a b x ∂ν) =
      if a = b then fisherMatrix μ p θ i j else 0 := by
    unfold G ν
    rw [integral_fintype_prod_eq_prod (F a b)]
    split
    · next h =>
      subst b
      rw [Finset.prod_eq_single a]
      · simp [F, fisherMatrix]
      · intro k _ hk
        simp [F, hk, hn]
      · simp
    · next h =>
      exact Finset.prod_eq_zero (Finset.mem_univ a) (by simp [F, h, hz])
  calc
    _ = ∫ x, ∑ a, ∑ b, G a b x ∂ν := by
      rw [fisherMatrix, of_apply]
      apply integral_congr_ae
      have hd' : ∀ᵐ x ∂ν, ∀ a, p θ (x a) ≠ 0 →
          DifferentiableAt ℝ (fun t => p t (x a)) θ :=
        Filter.eventually_all.mpr fun a =>
          (Measure.tendsto_eval_ae_ae (μ := fun _ : Fin n => μ) (i := a)).eventually hd
      filter_upwards [hd'] with x hdx
      have he (a b) : G a b x = (∏ k, p θ (x k)) * score p θ (x a) i * score p θ (x b) j := by
        simp only [G, F, Finset.prod_mul_distrib]
        simp
      simp_rw [he, ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum]
      by_cases hx : ∀ a, p θ (x a) ≠ 0
      · have hs := score_prod x hx (fun a => hdx a (hx a))
        rw [hs, hs]
      · obtain ⟨a, ha⟩ := not_forall.mp hx
        have hz : ∏ k, p θ (x k) = 0 := Finset.prod_eq_zero (Finset.mem_univ a) (not_ne_iff.mp ha)
        simp [hz]
    _ = _ := by
      rw [integral_finsetSum _ (fun a _ => integrable_finsetSum _ fun b _ => hG a b)]
      simp_rw [integral_finsetSum _ (fun b _ => hG _ b), hval]
      simp

end Independent

section Location

variable {p : (ι → ℝ) → ℝ}

/-- Spatial derivative of the log density in the indicated coordinate. -/
@[expose] noncomputable def spatialScore (p : (ι → ℝ) → ℝ) (i : ι) (x : ι → ℝ) : ℝ :=
  fderiv ℝ (log ∘ p) x (Pi.single i 1)

/-- Translation does not change the information matrix. The location score
is the negative spatial score, so the two signs cancel in the product (2.40).
At points where the log density has no derivative both scores default to zero. -/
theorem fisherMatrix_location (θ : ι → ℝ) :
    fisherMatrix volume (fun t x => p (x - t)) θ =
      of fun i j => ∫ x, p x * spatialScore p i x * spatialScore p j x := by
  ext i j
  rw [fisherMatrix, of_apply, of_apply, ← integral_sub_right_eq_self
    (fun x => p x * spatialScore p i x * spatialScore p j x) θ]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro x
  have he (k : ι) : score (fun t y => p (y - t)) θ x k = -spatialScore p k (x - θ) := by
    let e : (ι → ℝ) ≃L[ℝ] (ι → ℝ) := (LinearIsometryEquiv.neg ℝ).toContinuousLinearEquiv
    change fderiv ℝ ((fun y => (log ∘ p) (x + y)) ∘ e) θ (Pi.single k 1) = _
    rw [e.comp_right_fderiv, fderiv_comp_add_left]
    exact map_neg (fderiv ℝ (log ∘ p) (x - θ)) _
  simp only [he, mul_neg, neg_mul, neg_neg]

/-- Integration by parts gives the negative expected Hessian of the log
density (2.40). The three integrability conditions concern the products in
the integration-by-parts formula. -/
theorem fisherMatrix_location_eq_neg_hessian (hp : ∀ x, 0 ≤ p x)
    (hd : Differentiable ℝ p) (θ : ι → ℝ)
    (hs : ∀ j, ∀ x ∈ tsupport p, DifferentiableAt ℝ (spatialScore p j) x)
    (hi : ∀ j, Integrable (fun x => p x * spatialScore p j x))
    (hij : ∀ i j, Integrable (fun x => p x * spatialScore p i x * spatialScore p j x))
    (hh : ∀ i j, Integrable (fun x => p x * fderiv ℝ (spatialScore p j) x (Pi.single i 1))) :
    fisherMatrix volume (fun t x => p (x - t)) θ =
      of fun i j => -∫ x, p x * fderiv ℝ (spatialScore p j) x (Pi.single i 1) := by
  rw [fisherMatrix_location]
  ext i j
  have he (x : ι → ℝ) : p x * spatialScore p i x = fderiv ℝ p x (Pi.single i 1) := by
    by_cases hx : p x = 0
    · have hmin : IsLocalMin p x := Filter.Eventually.of_forall fun y => hx ▸ hp y
      rw [hx, zero_mul, hmin.fderiv_eq_zero]
      rfl
    · change p x * fderiv ℝ (fun y => log (p y)) x (Pi.single i 1) = _
      rw [((hd x).hasFDerivAt.log hx).fderiv]
      simp [hx]
  have h := hij i j
  simp_rw [he] at h
  simp only [of_apply, he]
  rw [integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable h (hh i j) (hi j)
    (fun x _ => hd x) (hs j), neg_neg]

end Location

end Cslib.Probability
