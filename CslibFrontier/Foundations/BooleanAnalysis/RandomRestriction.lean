/-
Copyright (c) 2026 Karn Seth, Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Samuel Schlesinger, Swarat Chaudhuri, Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.BooleanAnalysis.Influence
public import CslibFrontier.Foundations.Data.BitString.PartialAssignment.RandomRestriction
import CslibFrontier.Foundations.BooleanAnalysis.Bernoulli
import CslibFrontier.Foundations.BooleanAnalysis.FourierRestriction
import CslibFrontier.Foundations.Data.BitString.Support.Equiv
import Mathlib.Tactic.Ring

/-!
# Fourier analysis of independent random restrictions

A random restriction leaves each coordinate free independently with probability
`p` and fixes each remaining bit by an independent fair coin. Sampling a mask
and a full string of coins gives the same law as the product weights on partial
assignments. The extra coins on free coordinates are ignored.

## Main results

* `sum_rpWeight_mul_eq_sum_expect` separates the free set from the fixed bits.
* `sum_binomial_inter_eq` computes the distribution of the surviving part of a set.
* `sum_rpWeight_mul_fourierCoeff` and `sum_rpWeight_mul_fourierCoeff_sq` give the
  first and second moments of a restricted Fourier coefficient.
* `sum_rpWeight_mul_influence` and `sum_rpWeight_mul_totalInfluence` give the
  expected coordinate and total influences.

## References

* [R. O'Donnell, *Analysis of Boolean Functions*][ODonnell2014], §4.3, pp. 98–99.
-/

public section

namespace Cslib.BitString

open Finset
open scoped BigOperators

variable {n : ℕ}

private theorem sum_eq_bernoulliAverage (p : ℝ) (g : Finset (Fin n) → ℝ) :
    ∑ J : Finset (Fin n), p ^ #J * (1 - p) ^ (n - #J) * g J =
      bernoulliAverage p (fun x => g (supportEquiv x)) := by
  rw [← supportEquiv.sum_comp, bernoulliAverage]
  exact sum_congr rfl fun x _ => by rw [bernoulliWeight_eq_pow_mul_pow, Fintype.card_fin]; rfl

/-- **Definition 4.15** [O'Donnell][ODonnell2014]. The product distribution on partial
assignments agrees with choosing the free set first and then fixing its complement
uniformly. The identity also holds as a polynomial identity for all real `p`. -/
theorem sum_rpWeight_mul_eq_sum_expect (p : ℝ) (Φ : PartialAssignment (Fin n) → ℝ) :
    ∑ ρ : PartialAssignment (Fin n), rpWeight p ρ * Φ ρ =
      ∑ J : Finset (Fin n),
        p ^ #J * (1 - p) ^ (n - #J) * 𝔼 z : BitString n, Φ (PartialAssignment.outside J z) := by
  rw [sum_eq_bernoulliAverage]
  let g := fun a b : Bool => if a then (none : Option Bool) else some b
  have h (x z : BitString n) :
      PartialAssignment.outside (supportEquiv x) z = fun i => g (x i) (z i) := by
    funext i
    simp only [PartialAssignment.outside, mem_supportEquiv, g]
  simp_rw [h, ← bernoulliAverage_one_half]
  rw [bernoulliAverage_bernoulliAverage_eq_sum p (1 / 2) g Φ]
  refine sum_congr rfl fun ρ _ => ?_
  rw [mul_comm, rpWeight]
  refine congrArg _ (prod_congr rfl fun i _ => ?_)
  cases ρ i with
  | none => simp [rpCoordWeight, g]
  | some b => cases b <;> simp [rpCoordWeight, g] <;> ring

/-- The probability that exactly `S` survives among the coordinates of `U`. -/
theorem sum_binomial_inter_eq (p : ℝ) (U S : Finset (Fin n)) :
    ∑ J : Finset (Fin n) with U ∩ J = S, p ^ #J * (1 - p) ^ (n - #J) =
      if S ⊆ U then p ^ #S * (1 - p) ^ #(U \ S) else 0 := by
  by_cases h : S ⊆ U
  · let g := fun (i : Fin n) (b : Bool) =>
      if (i ∈ U ∧ b = true) ↔ i ∈ S then (1 : ℝ) else 0
    have hg (x : BitString n) :
        (if U ∩ supportEquiv x = S then (1 : ℝ) else 0) = ∏ i, g i (x i) := by
      simp only [g, prod_boole, mem_univ, forall_const, Finset.ext_iff, mem_inter,
        mem_supportEquiv]
    have hp := sum_eq_bernoulliAverage p (fun J => if U ∩ J = S then (1 : ℝ) else 0)
    simp only [mul_ite, mul_one, mul_zero, ← sum_filter, hg] at hp
    rw [hp, bernoulliAverage_prod p g, ite_eq_left h]
    have hi (i : Fin n) : (1 - p) * g i false + p * g i true =
        (if i ∈ S then p else 1) * (if i ∈ U \ S then 1 - p else 1) := by
      by_cases hs : i ∈ S
      · simp [g, hs, h hs]
      · by_cases hu : i ∈ U <;> simp [g, hs, hu]
    simp only [hi, prod_mul_distrib, prod_ite, prod_const, one_pow, mul_one,
      filter_mem_eq_inter, univ_inter]
  · rw [ite_eq_right h]
    exact sum_eq_zero fun J hJ => (h ((mem_filter.mp hJ).2 ▸ inter_subset_left)).elim

/-- Every coordinate of `S` is free with probability `p ^ #S`. -/
theorem sum_binomial_subset_eq_pow (p : ℝ) (S : Finset (Fin n)) :
    ∑ J : Finset (Fin n) with S ⊆ J, p ^ #J * (1 - p) ^ (n - #J) = p ^ #S := by
  simpa [inter_eq_left] using sum_binomial_inter_eq p S S

/-- **Proposition 4.17** [O'Donnell][ODonnell2014]. A coefficient survives in
expectation with a factor of `p` per coordinate. -/
theorem sum_rpWeight_mul_fourierCoeff (p : ℝ) (f : BitString n → ℝ) (S : Finset (Fin n)) :
    ∑ ρ, rpWeight p ρ * fourierCoeff (fun x => f (ρ.fill x)) S =
      p ^ #S * fourierCoeff f S := by
  rw [sum_rpWeight_mul_eq_sum_expect, ← sum_binomial_subset_eq_pow p S, sum_mul]
  simp only [PartialAssignment.fill_outside, expect_fourierCoeff_piecewise, mul_ite,
    mul_zero, sum_filter]

/-- **Proposition 4.17** [O'Donnell][ODonnell2014]. Each squared coefficient contributes
to `S` exactly according to the probability that its surviving set is `S`. -/
theorem sum_rpWeight_mul_fourierCoeff_sq (p : ℝ) (f : BitString n → ℝ) (S : Finset (Fin n)) :
    ∑ ρ, rpWeight p ρ * fourierCoeff (fun x => f (ρ.fill x)) S ^ 2 =
      ∑ U with S ⊆ U, p ^ #S * (1 - p) ^ #(U \ S) * fourierCoeff f U ^ 2 := by
  rw [sum_rpWeight_mul_eq_sum_expect]
  simp only [PartialAssignment.fill_outside, expect_fourierCoeff_piecewise_sq, sum_filter,
    mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun U _ => ?_
  simp only [mul_ite, mul_zero, ← sum_filter, ← sum_mul, sum_binomial_inter_eq, ite_mul, zero_mul]

/-- **Corollary 4.18** [O'Donnell][ODonnell2014]. A coordinate retains a fraction `p`
of its influence in expectation under a product restriction. -/
theorem sum_rpWeight_mul_influence (p : ℝ) (f : BitString n → ℝ) (i : Fin n) :
    ∑ ρ, rpWeight p ρ * influence i (fun x => f (ρ.fill x)) = p * influence i f := by
  have h (J : Finset (Fin n)) :
      𝔼 z, influence i (fun x => f (J.piecewise x z)) =
        if i ∈ J then influence i f else 0 := by
    simp only [influence_eq_sum_fourierCoeff_sq]
    rw [expect_sum_fourierCoeff_piecewise_sq_filter f J (fun S => i ∈ S)]
    by_cases hi : i ∈ J <;> simp [hi]
  rw [sum_rpWeight_mul_eq_sum_expect]
  have hs := sum_binomial_subset_eq_pow p {i}
  simp only [singleton_subset_iff, card_singleton, pow_one] at hs
  simp only [PartialAssignment.fill_outside, h, mul_ite, mul_zero, ← sum_filter, ← sum_mul, hs]

/-- **Corollary 4.18** [O'Donnell][ODonnell2014]. Expected total influence under
a product restriction is `p` times the original total influence. -/
theorem sum_rpWeight_mul_totalInfluence (p : ℝ) (f : BitString n → ℝ) :
    ∑ ρ, rpWeight p ρ * totalInfluence (fun x => f (ρ.fill x)) = p * totalInfluence f := by
  simp only [totalInfluence, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_rpWeight_mul_influence p f i

end Cslib.BitString
