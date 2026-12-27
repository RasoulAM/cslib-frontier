/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.DecisionTree.Basic
public import CslibFrontier.Foundations.BooleanAnalysis.Fourier
public import CslibFrontier.Foundations.Data.BitString.PartialAssignment.RandomRestriction
import CslibFrontier.Computability.DecisionTree.Fourier
import CslibFrontier.Computability.DecisionTree.SpectralNorm
import CslibFrontier.Foundations.BooleanAnalysis.FourierRestriction
import CslibFrontier.Foundations.BooleanAnalysis.RandomRestriction
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Fourier bounds from decision trees under product restrictions

A frequency contributes to the restricted spectral tail when enough of its
coordinates stay free. The generating function of the number of survivors,
evaluated at `1/2`, bounds the probability of falling below this threshold.

## Main results

* `sum_fourierCoeff_sq_le_two_mul_rpProb` bounds the Fourier tail by the probability
  of retaining a deep decision tree, up to a factor of two.
* `sum_pow_mul_abs_fourierCoeff_le` controls a weighted spectral norm by an exponential
  moment of the decision tree complexity after restriction.

## References

* [R. O'Donnell, *Analysis of Boolean Functions*][ODonnell2014], §4.4, pp. 101–102.
-/

public section

namespace Cslib.DecisionTree

open Finset BitString
open scoped BigOperators

variable {n : ℕ} {p : ℝ}

/-- At least half of the restrictions retain at least `k` coordinates of `U`
when the mean number of survivors is at least `2k`. -/
private theorem one_le_two_mul_rpProb_inter_free (hp : 0 ≤ p) (hp' : p ≤ 1)
    (U : Finset (Fin n)) (k : ℕ) (hU : 2 * (k : ℝ) ≤ p * #U) :
    1 ≤ 2 * rpProb p {ρ | k ≤ #(U ∩ ρ.free)} := by
  have ht : (1 - p / 2) ^ #U ≤ (1 / 2 : ℝ) ^ k := by
    have h : 0 < 1 - p / 2 := by linarith
    rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_pow, Real.log_pow,
      one_div, Real.log_inv]
    have h₁ := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos h) (Nat.cast_nonneg #U)
    have h₂ := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos two_pos) (Nat.cast_nonneg k)
    linarith
  let a := (1 / 2 : ℝ) ^ k
  have ha : 0 < a := by unfold a; positivity
  have h (ρ : PartialAssignment (Fin n)) :
      2 * a ≤ (1 / 2 : ℝ) ^ #(U ∩ ρ.free) + 2 * a * (if k ≤ #(U ∩ ρ.free) then 1 else 0) := by
    split_ifs with hρ
    · rw [mul_one]
      exact le_add_of_nonneg_left (by positivity)
    · have hpow := pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
        (Nat.succ_le_of_lt (lt_of_not_ge hρ))
      rw [pow_succ] at hpow
      unfold a
      linarith
  have hb := sum_le_sum (s := univ) fun ρ _ =>
    mul_le_mul_of_nonneg_left (h ρ) (rpWeight_nonneg hp hp' ρ)
  simp only [mul_add, mul_ite, mul_one, mul_zero, sum_add_distrib, ← sum_mul, sum_rpWeight,
    one_mul, sum_rpWeight_mul_pow_card_inter_free,
    show 1 - p + p * (1 / 2) = 1 - p / 2 by ring, ← sum_filter, ← sum_mul] at hb
  unfold rpProb
  apply le_of_mul_le_mul_left _ ha
  linarith only [hb, show (1 - p / 2) ^ #U ≤ a from ht]

private theorem sum_rpWeight_mul_tail_le (hp : 0 ≤ p) (hp' : p ≤ 1)
    (f : BooleanFunction n) (k : ℕ) :
    ∑ ρ, rpWeight p ρ *
        ∑ U with k ≤ #(U ∩ ρ.free), fourierCoeff (fun x => signVal (f x)) U ^ 2 ≤
      rpProb p {ρ | k ≤ complexity (fun x => f (ρ.fill x))} := by
  have h : ∑ ρ, rpWeight p ρ *
          ∑ U with k ≤ #(U ∩ ρ.free), fourierCoeff (fun x => signVal (f x)) U ^ 2 =
      ∑ ρ, rpWeight p ρ *
          ∑ S with k ≤ #S, fourierCoeff (fun x => signVal (f (ρ.fill x))) S ^ 2 := by
    rw [sum_rpWeight_mul_eq_sum_expect, sum_rpWeight_mul_eq_sum_expect]
    simp only [PartialAssignment.free_outside, PartialAssignment.fill_outside,
      Fintype.expect_const, expect_sum_fourierCoeff_piecewise_sq (fun x => signVal (f x))]
  rw [h, rpProb, sum_filter]
  refine sum_le_sum fun ρ _ => ?_
  have ht := sum_fourierCoeff_sq_le_complexity_indicator (fun x => f (ρ.fill x)) k
  simpa only [mul_ite, mul_zero, mul_one, ← not_le, ite_not] using
    mul_le_mul_of_nonneg_left ht (rpWeight_nonneg hp hp' ρ)

/-- **Lemma 4.21** [O'Donnell][ODonnell2014], with factors two in place of three.
For positive `p`, this controls even the weight at and above degree `2k / p`. -/
theorem sum_fourierCoeff_sq_le_two_mul_rpProb (hp : 0 < p) (hp' : p ≤ 1)
    (f : BooleanFunction n) (k : ℕ) :
    ∑ U with 2 * (k : ℝ) / p ≤ #U, fourierCoeff (fun x => signVal (f x)) U ^ 2 ≤
      2 * rpProb p {ρ | k ≤ complexity (fun x => f (ρ.fill x))} := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (sum_rpWeight_mul_tail_le hp.le hp' f k) zero_le_two)
  simp only [sum_filter, mul_sum]
  rw [sum_comm (s := univ) (t := univ) (f := fun ρ U =>
    2 * (rpWeight p ρ * (if k ≤ #(U ∩ ρ.free) then
      fourierCoeff (fun x => signVal (f x)) U ^ 2 else 0)))]
  refine sum_le_sum fun U _ => ?_
  split_ifs with hU
  · have h := one_le_two_mul_rpProb_inter_free hp.le hp' U k
      (by rw [mul_comm p]; exact (div_le_iff₀ hp).mp hU)
    simpa only [rpProb, sum_filter, mul_sum, sum_mul, mul_ite, ite_mul, mul_zero, zero_mul,
      mul_assoc, one_mul] using mul_le_mul_of_nonneg_right h
        (sq_nonneg (fourierCoeff (fun x => signVal (f x)) U))
  · exact sum_nonneg fun ρ _ => mul_nonneg zero_le_two
      (mul_nonneg (rpWeight_nonneg hp.le hp' ρ) (ite_nonneg (sq_nonneg _) le_rfl))

/-- **Lemma 4.23** [O'Donnell][ODonnell2014]. The expected exponential decision tree
complexity of a restriction bounds the spectral norm with weights `p ^ #S`. -/
theorem sum_pow_mul_abs_fourierCoeff_le (hp : 0 ≤ p) (hp' : p ≤ 1) (f : BooleanFunction n) :
    ∑ S, p ^ #S * |fourierCoeff (fun x => signVal (f x)) S| ≤
      ∑ ρ, rpWeight p ρ * 2 ^ complexity (fun x => f (ρ.fill x)) := by
  let g := fun x => signVal (f x)
  have h (S : Finset (Fin n)) : p ^ #S * |fourierCoeff g S| ≤
      ∑ ρ, rpWeight p ρ * |fourierCoeff (fun x => g (ρ.fill x)) S| := by
    rw [← abs_of_nonneg (pow_nonneg hp #S), ← abs_mul, ← sum_rpWeight_mul_fourierCoeff]
    simpa only [abs_mul, abs_of_nonneg (rpWeight_nonneg hp hp' _)] using
      abs_sum_le_sum_abs (fun ρ => rpWeight p ρ * fourierCoeff (fun x => g (ρ.fill x)) S) univ
  refine (sum_le_sum fun S _ => h S).trans ?_
  rw [sum_comm]
  refine sum_le_sum fun ρ _ => ?_
  rw [← mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (rpWeight_nonneg hp hp' ρ)
  obtain ⟨t, ht, hd⟩ := exists_computes_depth_eq_complexity (fun x => f (ρ.fill x))
  simpa only [id, computes_iff.mp ht, hd, g] using
    sum_abs_fourierCoeff_signVal_le_two_pow_depth id t

end Cslib.DecisionTree
