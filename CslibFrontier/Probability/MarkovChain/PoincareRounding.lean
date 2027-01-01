/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Probability.Hellinger
public import CslibFrontier.Probability.MarkovChain.Spectral
public import CslibFrontier.Probability.PMF.Variance

/-!
# Vector-valued Poincaré rounding via Hellinger distance

For a finite Markov chain `P : MarkovChain S`, a reference distribution `π : PMF S`, and a family
of distributions `K : S → PMF R`, lifting each `K x` to its square-root embedding
`r ↦ √(K x r).toReal` relates the summed Dirichlet form of `P` to the average edge statistical
distance of `K` via squared Hellinger distance (`sum_dirichletForm_sqrt_le_edgeDist`). Applying
the Poincaré inequality coordinatewise and normalizing the squared mean vector
`gBar r := PMF.expect π (fun x => √(K x r).toReal)` yields a single global distribution
`Ptilde : PMF R` (`sqrtMeanLaw`) whose `π`-average statistical distance to `K x` is at most
`√(2 * E_edge / lam)` whenever `0 < lam ≤ P.spectralGap π`
(`exists_global_dist_le_sqrt_two_mul_div_spectralGap`;
[Dinur, Harsha, Venkat, and Yuen, Section 2.4, Lemma 13, pp. 12-13][DinurHarshaVenkatYuen2017]).

## Main definitions

* `Cslib.Probability.MarkovChain.sqrtMeanLaw`: normalized squared-mean distribution
  `r ↦ (PMF.expect μ (fun x => √(K x r).toReal)) ^ 2 / Z` for a finite family of distributions `K`.

## Main results

* `Cslib.Probability.MarkovChain.sqrtMeanLaw_apply`,
  `Cslib.Probability.MarkovChain.sqrtMeanLaw_apply_toReal`: pointwise evaluation equations for
  `sqrtMeanLaw`.
* `Cslib.Probability.MarkovChain.sum_variance_sqrt_eq_one_sub`: total coordinatewise variance of
  `x ↦ √(K x r).toReal` equals `1 - ∑ r, (PMF.expect μ (fun x => √(K x r).toReal)) ^ 2`.
* `Cslib.Probability.MarkovChain.sum_bhattacharyya_sq_mean`: `μ`-average Bhattacharyya coefficient
  between `K x` and `sqrtMeanLaw μ K` equals `√Z`.
* `Cslib.Probability.MarkovChain.sum_dirichletForm_sqrt_le_edgeDist`: summed Dirichlet form of
  `x ↦ √(K x r).toReal` is bounded above by the `P`-edge average statistical distance of `K`.
* `Cslib.Probability.MarkovChain.sum_dist_sqrtMeanLaw_le_sqrt_two_mul_div_spectralGap`,
  `Cslib.Probability.MarkovChain.exists_global_dist_le_sqrt_two_mul_div_spectralGap`:
  constructive and existential vector-valued Poincaré rounding via Hellinger distance
  ([DinurHarshaVenkatYuen2017, Section 2.4, Lemma 13, pp. 12-13]).

## References

* [I. Dinur, P. Harsha, R. Venkat, H. Yuen, *Multiplayer Parallel Repetition for Expander
  Games*][DinurHarshaVenkatYuen2017]
* Builds on Hellinger distance (`CslibFrontier.Probability.Hellinger`, authored by Christian
  Reitwiessner and Samuel Schlesinger) and finite `PMF` variance
  (`CslibFrontier.Probability.PMF.Variance`, authored by Samuel Schlesinger, Karn Seth,
  Davide Paglieri, and Edward Lockhart).
-/

public section

namespace Cslib.Probability.MarkovChain

open Finset
open scoped BigOperators ENNReal Cslib.Probability.PMF

variable {S R : Type*} [Fintype S] [Fintype R]

/-- The squared `μ`-mean of `x ↦ √(K x r).toReal`, summed over `r : R`, is strictly positive. -/
private theorem sum_expect_sqrt_sq_pos (μ : PMF S) (K : S → PMF R) :
    0 < ∑ r : R, (PMF.expect μ fun x => Real.sqrt (K x r).toReal) ^ 2 := by
  obtain ⟨x₀, hx₀⟩ := μ.support_nonempty
  obtain ⟨r₀, hr₀⟩ := (K x₀).support_nonempty
  have hμ0 : 0 < (μ x₀).toReal :=
    ENNReal.toReal_pos ((PMF.mem_support_iff _ _).mp hx₀) (PMF.apply_ne_top _ _)
  have hK0 : 0 < (K x₀ r₀).toReal :=
    ENNReal.toReal_pos ((PMF.mem_support_iff _ _).mp hr₀) (PMF.apply_ne_top _ _)
  have hterm : 0 < (μ x₀).toReal * Real.sqrt (K x₀ r₀).toReal := by positivity
  have hexp : 0 < PMF.expect μ fun x => Real.sqrt (K x r₀).toReal :=
    hterm.trans_le (Finset.single_le_sum (f := fun x => (μ x).toReal * Real.sqrt (K x r₀).toReal)
      (fun _ _ => by positivity) (Finset.mem_univ x₀))
  exact (sq_pos_of_pos hexp).trans_le (Finset.single_le_sum
    (f := fun r => (PMF.expect μ fun x => Real.sqrt (K x r).toReal) ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ r₀))

/-- Normalized squared-mean distribution `r ↦ (PMF.expect μ (fun x => √(K x r).toReal)) ^ 2 / Z`
associated with a `μ`-weighted family of distributions `K : S → PMF R`. -/
noncomputable def sqrtMeanLaw (μ : PMF S) (K : S → PMF R) : PMF R :=
  PMF.ofFintype
    (fun r => ENNReal.ofReal
      ((PMF.expect μ fun x => Real.sqrt (K x r).toReal) ^ 2 /
        ∑ r' : R, (PMF.expect μ fun x => Real.sqrt (K x r').toReal) ^ 2))
    (by
      have hZ := sum_expect_sqrt_sq_pos μ K
      rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => div_nonneg (sq_nonneg _) hZ.le,
        ← Finset.sum_div, div_self hZ.ne', ENNReal.ofReal_one])

/-- Pointwise evaluation equation for `sqrtMeanLaw`. -/
@[scoped grind =]
theorem sqrtMeanLaw_apply (μ : PMF S) (K : S → PMF R) (r : R) :
    sqrtMeanLaw μ K r =
      ENNReal.ofReal ((PMF.expect μ fun x => Real.sqrt (K x r).toReal) ^ 2 /
        ∑ r' : R, (PMF.expect μ fun x => Real.sqrt (K x r').toReal) ^ 2) := by
  rw [sqrtMeanLaw, PMF.ofFintype_apply]

/-- Real-valued probability mass of `sqrtMeanLaw`. -/
@[simp, scoped grind =]
theorem sqrtMeanLaw_apply_toReal (μ : PMF S) (K : S → PMF R) (r : R) :
    (sqrtMeanLaw μ K r).toReal =
      (PMF.expect μ fun x => Real.sqrt (K x r).toReal) ^ 2 /
        ∑ r' : R, (PMF.expect μ fun x => Real.sqrt (K x r').toReal) ^ 2 := by
  rw [sqrtMeanLaw_apply,
    ENNReal.toReal_ofReal (div_nonneg (sq_nonneg _) (sum_expect_sqrt_sq_pos μ K).le)]

/-- Total coordinatewise variance of `x ↦ √(K x r).toReal` equals
`1 - ∑ r, (PMF.expect μ (fun x => √(K x r).toReal)) ^ 2`. -/
theorem sum_variance_sqrt_eq_one_sub (μ : PMF S) (K : S → PMF R) :
    ∑ r : R, PMF.variance μ (fun x => Real.sqrt (K x r).toReal) =
      1 - ∑ r : R, (PMF.expect μ fun x => Real.sqrt (K x r).toReal) ^ 2 := by
  simp_rw [PMF.variance_eq_expect_sq_sub_sq, Real.sq_sqrt ENNReal.toReal_nonneg,
    Finset.sum_sub_distrib, PMF.expect]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, PMF.sum_toReal, mul_one, PMF.sum_toReal]

/-- The `μ`-average Bhattacharyya coefficient between `K x` and `sqrtMeanLaw μ K` equals `√Z`. -/
theorem sum_bhattacharyya_sq_mean (μ : PMF S) (K : S → PMF R) :
    ∑ x : S, (μ x).toReal * PMF.bhattacharyya (K x) (sqrtMeanLaw μ K) =
      Real.sqrt (∑ r : R, (PMF.expect μ fun x => Real.sqrt (K x r).toReal) ^ 2) := by
  have hZ := sum_expect_sqrt_sq_pos μ K
  let gBar (r : R) : ℝ := PMF.expect μ fun x => Real.sqrt (K x r).toReal
  set Z : ℝ := ∑ r : R, gBar r ^ 2
  have hterm (x : S) (r : R) :
      Real.sqrt ((K x r).toReal * (sqrtMeanLaw μ K r).toReal) =
        Real.sqrt (K x r).toReal * (gBar r / Real.sqrt Z) := by
    have hgb : 0 ≤ gBar r := Finset.sum_nonneg fun _ _ => by positivity
    rw [sqrtMeanLaw_apply_toReal, Real.sqrt_mul ENNReal.toReal_nonneg,
      Real.sqrt_div (sq_nonneg _), Real.sqrt_sq hgb]
  simp_rw [PMF.bhattacharyya_eq_sum, hterm, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hcol (r : R) :
      ∑ x : S, (μ x).toReal * (Real.sqrt (K x r).toReal * (gBar r / Real.sqrt Z)) =
        gBar r ^ 2 / Real.sqrt Z := by
    rw [show (fun x => (μ x).toReal * (Real.sqrt (K x r).toReal * (gBar r / Real.sqrt Z))) =
        fun x => ((μ x).toReal * Real.sqrt (K x r).toReal) * (gBar r / Real.sqrt Z) from
      funext fun _ => by ring, ← Finset.sum_mul]
    change gBar r * (gBar r / Real.sqrt Z) = _
    ring
  rw [Finset.sum_congr rfl fun r _ => hcol r, ← Finset.sum_div]
  exact (div_eq_iff (Real.sqrt_ne_zero'.mpr hZ)).mpr (Real.mul_self_sqrt hZ.le).symm

/-- Summing the Dirichlet form of `x ↦ √(K x r).toReal` over `r : R` is at most the `P`-edge
average statistical distance of `K`. -/
theorem sum_dirichletForm_sqrt_le_edgeDist (P : MarkovChain S) (π : PMF S) (K : S → PMF R) :
    ∑ r : R, P.dirichletForm π (fun x => Real.sqrt (K x r).toReal) ≤
      ∑ x, ∑ y, (π x).toReal * (P x y).toReal * dist (K x) (K y) := by
  have hrew : ∑ r : R, P.dirichletForm π (fun x => Real.sqrt (K x r).toReal) =
      ∑ x, ∑ y, (π x).toReal * (P x y).toReal * PMF.hellingerSq (K x) (K y) := by
    simp_rw [dirichletForm_eq_sum, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [PMF.hellingerSq_eq_sum, ← mul_div_assoc, Finset.mul_sum, Finset.sum_div]
    exact Finset.sum_congr rfl fun r _ => by ring
  exact hrew ▸ Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ =>
    mul_le_mul_of_nonneg_left (PMF.hellingerSq_le_dist (K x) (K y)) (by positivity)

/-- **Constructive vector-valued Poincaré rounding via Hellinger distance**
([DinurHarshaVenkatYuen2017, Section 2.4, Lemma 13, pp. 12-13]): for any finite Markov chain `P`,
reference distribution `π`, kernel `K : S → PMF R`, and `0 < lam ≤ P.spectralGap π`, the normalized
squared-mean distribution `sqrtMeanLaw π K` has `π`-average statistical distance to `K x` at most
`√(2 * E_edge / lam)`. -/
theorem sum_dist_sqrtMeanLaw_le_sqrt_two_mul_div_spectralGap
    (P : MarkovChain S) (π : PMF S) (K : S → PMF R) {lam : ℝ}
    (hlam_pos : 0 < lam) (hlam : lam ≤ P.spectralGap π) :
    ∑ x, (π x).toReal * dist (K x) (sqrtMeanLaw π K) ≤
      Real.sqrt (2 * (∑ x, ∑ y, (π x).toReal * (P x y).toReal *
        dist (K x) (K y)) / lam) := by
  let gBar (r : R) : ℝ := PMF.expect π fun x => Real.sqrt (K x r).toReal
  let Z : ℝ := ∑ r, gBar r ^ 2
  let E : ℝ := ∑ x, ∑ y, (π x).toReal * (P x y).toReal * dist (K x) (K y)
  have hZ_pos : 0 < Z := sum_expect_sqrt_sq_pos π K
  have hvar := sum_variance_sqrt_eq_one_sub π K
  have h1subZ_nn : 0 ≤ 1 - Z := hvar ▸ Finset.sum_nonneg fun r _ => PMF.variance_nonneg π _
  have h1subZ_le : 1 - Z ≤ E / lam := by
    rw [le_div_iff₀ hlam_pos, mul_comm]
    refine (mul_le_mul_of_nonneg_right hlam h1subZ_nn).trans ?_
    rw [← hvar, Finset.mul_sum]
    exact (Finset.sum_le_sum fun r _ =>
      P.spectralGap_mul_le_dirichletForm π (fun x => Real.sqrt (K x r).toReal)).trans
      (P.sum_dirichletForm_sqrt_le_edgeDist π K)
  set Ptilde : PMF R := sqrtMeanLaw π K
  have hbc : ∑ x, (π x).toReal * PMF.bhattacharyya (K x) Ptilde = Real.sqrt Z :=
    sum_bhattacharyya_sq_mean π K
  have hhell : ∑ x, (π x).toReal * PMF.hellingerSq (K x) Ptilde ≤ E / lam := by
    simp_rw [PMF.hellingerSq_eq_one_sub_bhattacharyya, mul_sub, mul_one,
      Finset.sum_sub_distrib, PMF.sum_toReal, hbc]
    linarith [Real.le_sqrt_of_sq_le (by nlinarith : Z ^ 2 ≤ Z)]
  refine Real.le_sqrt_of_sq_le ?_
  calc (∑ x, (π x).toReal * dist (K x) Ptilde) ^ 2
      ≤ ∑ x, (π x).toReal * dist (K x) Ptilde ^ 2 := by
        simpa only [PMF.sum_toReal, one_mul] using
          Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
            (f := fun x => (π x).toReal) (g := fun x => (π x).toReal * dist (K x) Ptilde ^ 2)
            (fun _ _ => ENNReal.toReal_nonneg) (fun _ _ => by positivity)
            fun _ _ => le_of_eq (by ring)
    _ ≤ ∑ x, (π x).toReal * (2 * PMF.hellingerSq (K x) Ptilde) :=
        Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (by
          have hsq := pow_le_pow_left₀ dist_nonneg
            (PMF.dist_le_sqrt_two_mul_hellingerDist (K x) Ptilde) 2
          rwa [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), PMF.hellingerDist_sq] at hsq)
          ENNReal.toReal_nonneg
    _ ≤ 2 * E / lam := by
        rw [mul_div_assoc]
        have h2 : ∑ x, (π x).toReal * (2 * PMF.hellingerSq (K x) Ptilde) =
            2 * ∑ x, (π x).toReal * PMF.hellingerSq (K x) Ptilde := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ => by ring
        exact h2 ▸ mul_le_mul_of_nonneg_left hhell (by norm_num)

/-- **Vector-valued Poincaré rounding via Hellinger distance**
([DinurHarshaVenkatYuen2017, Section 2.4, Lemma 13, pp. 12-13]): for any finite Markov chain `P`,
reference distribution `π`, kernel `K : S → PMF R`, and `0 < lam ≤ P.spectralGap π`, there exists
a single global distribution `Ptilde : PMF R` whose `π`-average statistical distance to `K x` is at
most `√(2 * E_edge / lam)`. -/
theorem exists_global_dist_le_sqrt_two_mul_div_spectralGap
    (P : MarkovChain S) (π : PMF S) (K : S → PMF R) {lam : ℝ}
    (hlam_pos : 0 < lam) (hlam : lam ≤ P.spectralGap π) :
    ∃ Ptilde : PMF R,
      ∑ x, (π x).toReal * dist (K x) Ptilde ≤
        Real.sqrt (2 * (∑ x, ∑ y, (π x).toReal * (P x y).toReal *
          dist (K x) (K y)) / lam) :=
  ⟨sqrtMeanLaw π K, P.sum_dist_sqrtMeanLaw_le_sqrt_two_mul_div_spectralGap π K hlam_pos hlam⟩

end Cslib.Probability.MarkovChain
