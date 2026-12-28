/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.BooleanAnalysis.Noise
public import CslibFrontier.Foundations.Data.BitString.Sign.Rounding
public import CslibFrontier.Foundations.Probability.Gaussian.Correlated
public import Mathlib.Analysis.Convex.Basic
import CslibFrontier.Foundations.BooleanAnalysis.CorrelatedSignMoments
import CslibFrontier.Foundations.BooleanAnalysis.NoiseAffine
import CslibFrontier.Foundations.Probability.Gaussian.QuadrantMono

/-!
# From bivariate convex-set comparison to stability of homogeneous thresholds

[O'Donnell, Exercise 5.33(c)][ODonnell2014] asks for a deduction using a supplied
multidimensional Berry–Esseen theorem. Only its two-dimensional finite product
case is needed. The bound for convex sets is an explicit hypothesis here.
The separate `RegularStability` module proves Theorem 5.17 unconditionally.

Each coordinate is a fair sign together with an independent flip. The proof
computes the mean, covariance and normalized third moment of that pair, then
reindexes the product distribution to recover the Boolean noise operator.

## Main definitions

* `Cslib.BitString.FiniteBivariateBerryEsseen` states the finite comparison hypothesis.

## Main results

* `Cslib.BitString.abs_correlatedSignSum_sub_gaussian_le_of_finiteBivariateBerryEsseen`
  applies the hypothesis to a pair of correlated sign sums on any measurable convex set.
* `Cslib.BitString.abs_noiseStability_signRound_sub_arcsin_le_of_finiteBivariateBerryEsseen`
  specializes to the quadrant and gives the conditional arcsine bound.
-/

public section

namespace Cslib.BitString

open ProbabilityTheory Real Finset Matrix MeasureTheory
open scoped BigOperators

variable {n : ℕ} {a : Fin n → ℝ} {ρ ε : ℝ}

/-- Finite product case in dimension two of the hypothesis supplied in
[O'Donnell, Exercise 5.33, Theorem 5.38][ODonnell2014]. The summands may differ
at each coordinate. Their total covariance has unit diagonal and correlation
`ρ`. The constant `C` absorbs the dimensional factor `2^(1/4)`. The quadratic
form gives the squared norm after whitening. This is a proposition, and the
general convex-set theorem is not proved here. -/
@[expose] def FiniteBivariateBerryEsseen (C : ℝ) : Prop :=
  ∀ {n : ℕ} {Ω : Type} [Fintype Ω] (p : Ω → ℝ) (X : Fin n → Ω → ℝ × ℝ) {ρ : ℝ},
    (∀ u, 0 ≤ p u) → (∑ u, p u) = 1 → |ρ| < 1 →
    (∀ i, (∑ u, p u * (X i u).1) = 0) → (∀ i, (∑ u, p u * (X i u).2) = 0) →
    (∑ i, ∑ u, p u * (X i u).1 ^ 2) = 1 →
    (∑ i, ∑ u, p u * (X i u).2 ^ 2) = 1 →
    (∑ i, ∑ u, p u * ((X i u).1 * (X i u).2)) = ρ →
    ∀ U : Set (ℝ × ℝ), Convex ℝ U → MeasurableSet U →
      let m (z : ℝ × ℝ) :=
        (√(![z.1, z.2] ⬝ᵥ ((!![1, ρ; ρ, 1])⁻¹ *ᵥ ![z.1, z.2]))) ^ 3
      |(∑ w : Fin n → Ω, (∏ i, p (w i)) *
        U.indicator (fun _ => (1 : ℝ)) (∑ i, X i (w i))) -
          (correlatedGaussian ρ).real U| ≤ C * ∑ i, ∑ u, p u * m (X i u)

private noncomputable def pairMass (ρ : ℝ) (u : Bool × Bool) : ℝ :=
  (if u.2 then (1 - ρ) / 2 else 1 - (1 - ρ) / 2) / 2

private noncomputable def pairTerm (c : ℝ) (u : Bool × Bool) : ℝ × ℝ :=
  (signVal u.1 * c, signVal (u.1 ^^ u.2) * c)

private theorem pairMass_nonneg (hρ : |ρ| < 1) (u : Bool × Bool) : 0 ≤ pairMass ρ u := by
  unfold pairMass
  split <;> linarith [(abs_lt.mp hρ).1, (abs_lt.mp hρ).2]

private theorem sum_pairMass (ρ : ℝ) : ∑ u, pairMass ρ u = 1 := by
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, pairMass, Bool.false_eq_true,
    ite_false, ite_true]
  ring

private theorem sum_pairTerm (ρ c : ℝ) :
    (∑ u, pairMass ρ u * (pairTerm c u).1) = 0 ∧
    (∑ u, pairMass ρ u * (pairTerm c u).2) = 0 ∧
    (∑ u, pairMass ρ u * (pairTerm c u).1 ^ 2) = c ^ 2 ∧
    (∑ u, pairMass ρ u * (pairTerm c u).2 ^ 2) = c ^ 2 ∧
    (∑ u, pairMass ρ u * ((pairTerm c u).1 * (pairTerm c u).2)) = ρ * c ^ 2 := by
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, pairMass, pairTerm, Bool.false_eq_true,
    ite_false, ite_true, Bool.xor_true, Bool.xor_false, Bool.not_true, Bool.not_false,
    signVal_true, signVal_false]
  exact ⟨by ring, by ring, by ring, by ring, by ring⟩

private theorem sum_pairTerm_even (ρ c : ℝ) (m : ℝ → ℝ → ℝ)
    (he : ∀ x y, m (-x) (-y) = m x y) :
    ∑ u, pairMass ρ u * m (pairTerm c u).1 (pairTerm c u).2 =
      (1 + ρ) / 2 * m c c + (1 - ρ) / 2 * m c (-c) := by
  have h := he c (-c)
  rw [neg_neg] at h
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, pairMass, pairTerm, Bool.false_eq_true,
    ite_false, ite_true, Bool.xor_true, Bool.xor_false, Bool.not_true, Bool.not_false,
    signVal_true, signVal_false, one_mul, neg_one_mul, he, h]
  ring

private theorem sum_pairMass_mul (ρ : ℝ) (F : (Fin n → Bool) → (Fin n → Bool) → ℝ) :
    ∑ w : Fin n → Bool × Bool, (∏ i, pairMass ρ (w i)) *
      F (fun i => (w i).1) (fun i => (w i).1 ^^ (w i).2) =
    𝔼 x, bernoulliAverage ((1 - ρ) / 2) (fun P => F x (x + P)) := by
  let e := Equiv.arrowProdEquivProdArrow (Fin n) (fun _ => Bool) (fun _ => Bool)
  rw [← e.symm.sum_comp, Fintype.sum_prod_type, Fintype.expect_eq_sum_div_card,
    Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat,
    sum_div]
  refine sum_congr rfl fun x _ => ?_
  rw [bernoulliAverage, sum_div]
  refine sum_congr rfl fun P _ => ?_
  change (∏ i, (if P i then (1 - ρ) / 2 else 1 - (1 - ρ) / 2) / 2) * F x (x + P) = _
  rw [prod_div_distrib, prod_const, card_univ, Fintype.card_fin, div_mul_eq_mul_div]
  rfl

private theorem FiniteBivariateBerryEsseen.nonneg {C : ℝ} (hBE : FiniteBivariateBerryEsseen C) :
    0 ≤ C := by
  have hρ : |(0 : ℝ)| < 1 := by norm_num
  have hv := sum_pairTerm 0 1
  have h := hBE (n := 1) (pairMass 0) (fun _ => pairTerm 1)
    (pairMass_nonneg hρ) (sum_pairMass 0) hρ (fun _ => hv.1) (fun _ => hv.2.1)
    (by simp [hv.2.2.1]) (by simp [hv.2.2.2.1]) (by simp [hv.2.2.2.2])
    ∅ convex_empty MeasurableSet.empty
  refine nonneg_of_mul_nonneg_left ((abs_nonneg _).trans h) ?_
  rw [inv_signCorrelationMatrix hρ]
  norm_num [Fintype.sum_prod_type, Fintype.sum_bool, pairMass, pairTerm, Matrix.mul_apply,
    Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- A step of [O'Donnell, Exercise 5.33(c)][ODonnell2014], conditional on the
finite bivariate case of Theorem 5.38. The same two correlated copies of the
linear form work for every measurable convex set. -/
theorem abs_correlatedSignSum_sub_gaussian_le_of_finiteBivariateBerryEsseen
    {C : ℝ} (hBE : FiniteBivariateBerryEsseen C)
    (hρ : |ρ| < 1) (ha : ∑ i, a i ^ 2 = 1) (hr : ∀ i, |a i| ≤ ε)
    {U : Set (ℝ × ℝ)} (hc : Convex ℝ U) (hm : MeasurableSet U) :
    let L (x : Fin n → Bool) := ∑ i, signVal (x i) * a i
    |(𝔼 x, noiseOp ρ (fun y => U.indicator (fun _ => (1 : ℝ)) (L x, L y)) x) -
        (correlatedGaussian ρ).real U| ≤ 4 * C * ε / √(1 - ρ ^ 2) := by
  intro L
  have hs := hBE (pairMass ρ) (fun i => pairTerm (a i)) (pairMass_nonneg hρ) (sum_pairMass ρ)
    hρ (fun i => (sum_pairTerm ρ (a i)).1) (fun i => (sum_pairTerm ρ (a i)).2.1)
    (by simpa only [fun i => (sum_pairTerm ρ (a i)).2.2.1] using ha)
    (by simpa only [fun i => (sum_pairTerm ρ (a i)).2.2.2.1] using ha)
    (by simp only [fun i => (sum_pairTerm ρ (a i)).2.2.2.2, ← mul_sum, ha, mul_one]) U hc hm
  have he (w : Fin n → Bool × Bool) : (∑ i, pairTerm (a i) (w i)) =
      (L (fun i => (w i).1), L (fun i => (w i).1 ^^ (w i).2)) := by
    ext <;> simp only [Prod.fst_sum, Prod.snd_sum, pairTerm, L]
  simp_rw [he] at hs
  unfold noiseOp
  rw [← sum_pairMass_mul ρ (fun x y => U.indicator (fun _ => (1 : ℝ)) (L x, L y))]
  refine hs.trans ?_
  let m (x y : ℝ) := (√(![x, y] ⬝ᵥ ((!![1, ρ; ρ, 1])⁻¹ *ᵥ ![x, y]))) ^ 3
  have hm' (x y : ℝ) : m (-x) (-y) = m x y := by
    have hn : ![-x, -y] = -![x, y] := by
      ext i
      fin_cases i <;> rfl
    simp only [m, hn, mulVec_neg, neg_dotProduct, dotProduct_neg, neg_neg]
  change C * (∑ i, ∑ u, pairMass ρ u * m (pairTerm (a i) u).1 (pairTerm (a i) u).2) ≤ _
  simp_rw [fun i => sum_pairTerm_even ρ (a i) m hm']
  exact (mul_le_mul_of_nonneg_left (sum_correlatedSign_thirdMoment_le hρ ha hr) hBE.nonneg).trans_eq
    (by ring)

/-- A deduction from the finite bivariate case of Theorem 5.38, as requested in
[O'Donnell, Exercise 5.33(c)][ODonnell2014]. This does not prove the supplied
convex-set theorem. The mixed quadrant counts one orientation of disagreement,
so the estimate also holds for biased thresholds through the origin with ties.
For an unconditional result see `RegularStability`. -/
theorem abs_noiseStability_signRound_sub_arcsin_le_of_finiteBivariateBerryEsseen
    {C : ℝ} (hBE : FiniteBivariateBerryEsseen C)
    (hρ : |ρ| < 1) (ha : ∑ i, a i ^ 2 = 1) (hr : ∀ i, |a i| ≤ ε) :
    |noiseStability ρ (fun x : Fin n → Bool =>
        signVal (signRound (fun y => ∑ i, signVal (y i) * a i) x)) -
      2 / π * arcsin ρ| ≤ 16 * C * ε / √(1 - ρ ^ 2) := by
  let b := fun i => -a i
  let L (x : Fin n → Bool) := ∑ i, signVal (x i) * b i
  let f (x : Fin n → Bool) := if L x ≤ 0 then (1 : ℝ) else 0
  have he (x : Fin n → Bool) : signVal (signRound (fun y => ∑ i, signVal (y i) * a i) x) =
      -1 + 2 * f x := by
    simp only [signRound_apply, f, L, b, mul_neg, sum_neg_distrib, neg_nonpos]
    split_ifs with h
    · norm_num [not_lt.mpr h]
    · simp [not_le.mp h]
  let U := Set.Ioi (0 : ℝ) ×ˢ Set.Iic (0 : ℝ)
  have hb : ∑ i, b i ^ 2 = 1 := by simpa only [b, neg_sq] using ha
  have hr' (i) : |b i| ≤ ε := by simpa only [b, abs_neg] using hr i
  have h := abs_correlatedSignSum_sub_gaussian_le_of_finiteBivariateBerryEsseen hBE
    hρ hb hr' (U := U) ((convex_Ioi _).prod (convex_Iic _))
    (measurableSet_Ioi.prod measurableSet_Iic)
  have hid (x y) : U.indicator (fun _ => (1 : ℝ)) (L x, L y) = (1 - f x) * f y := by
    have hm : (L x, L y) ∈ U ↔ 0 < L x ∧ L y ≤ 0 := Iff.rfl
    by_cases h : 0 < L x ∧ L y ≤ 0
    · rw [Set.indicator_of_mem (hm.mpr h)]
      simp [f, not_le.mpr h.1, h.2]
    · rw [Set.indicator_of_notMem (mt hm.mp h)]
      simp only [f]
      split_ifs <;> grind
  change |(𝔼 x, noiseOp ρ (fun y => U.indicator (fun _ => (1 : ℝ)) (L x, L y)) x) -
      (correlatedGaussian ρ).real U| ≤ _ at h
  simp_rw [hid, noiseOp_const_mul] at h
  have hU : (correlatedGaussian ρ).real U = (1 - 2 / π * arcsin ρ) / 4 := by
    change (correlatedGaussian ρ).real {z | 0 < z.1 ∧ z.2 ≤ 0} = _
    rw [measureReal_correlatedGaussian_gt_and_le hρ.le, ← gaussianQuadrant_cdf_cdf,
      cdf_gaussianReal_zero_zero one_ne_zero,
      ← one_div, gaussianQuadrant_half_half hρ.le, arccos_eq_pi_div_two_sub_arcsin]
    field_simp
    ring
  simp only [sub_mul, one_mul, expect_sub_distrib, expect_noiseOp, hU, abs_le] at h
  simp_rw [he]
  rw [noiseStability_affine, abs_le]
  change _ ≤ (𝔼 x, f x) - noiseStability ρ f - _ ∧
    (𝔼 x, f x) - noiseStability ρ f - _ ≤ _ at h
  rw [show 16 * C * ε / √(1 - ρ ^ 2) = 4 * (4 * C * ε / √(1 - ρ ^ 2)) by ring]
  constructor <;> linarith

-- Evaluate the two bounds at C = 1 without assuming that this constant suffices.
private example :
    let a : Fin (25 ^ 2) → ℝ := fun _ => 1 / 25
    (∑ i, a i ^ 2) = 1 ∧ (∀ i, |a i| ≤ 1 / 25) ∧
      4 * 1 * (1 / 25) / √(1 - (3 / 5) ^ 2) = 1 / 5 ∧
      16 * 1 * (1 / 25) / √(1 - (3 / 5) ^ 2) = 4 / 5 := by
  dsimp only
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [show 1 - ((3 : ℝ) / 5) ^ 2 = (4 / 5) ^ 2 by norm_num,
    sqrt_sq (by norm_num : (0 : ℝ) ≤ 4 / 5)]
  exact ⟨by norm_num, fun _ => by norm_num, by norm_num, by norm_num⟩

end Cslib.BitString
