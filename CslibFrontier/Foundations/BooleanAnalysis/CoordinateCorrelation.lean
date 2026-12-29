/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.BooleanAnalysis.Fourier
public import CslibFrontier.Foundations.Data.BitString.Threshold
import CslibFrontier.Foundations.BooleanAnalysis.Majority
import CslibFrontier.Foundations.BooleanAnalysis.MeanWeight
import CslibFrontier.Foundations.BooleanAnalysis.TransitiveSymmetric
import Mathlib.Algebra.BigOperators.Field

/-!
# Distilling coordinate correlations

In a single round of [O'Donnell, Exercise 5.7][ODonnell2014], the two words have
independent coordinate pairs with possibly different correlations. The correlation
of a message with a receiver parity factors into its Fourier coefficient and the
product of the corresponding correlations. Among Boolean messages with equal
singleton coefficients, the maximizers of their common value are exactly the
majority functions satisfying that constraint.

## Main results

* `sum_pair_weight_mul_mul_chi` and `sum_pair_weight_mul_signVal_mul_signVal` give
  the parity identity and its specialization to single bits.
* `fourierCoeff_singleton_le_majority_of_eq` characterizes the maximizers.

## References

* [R. O'Donnell, *Analysis of Boolean Functions*, Exercise 5.7][ODonnell2014]
-/

public section

namespace Cslib.BitString

open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem sum_pair_weight_mul_chi (ρ : ι → ℝ) (a : ι → Bool) (S : Finset ι) :
    ∑ b : ι → Bool, (∏ i, if a i = b i then (1 + ρ i) / 4 else (1 - ρ i) / 4) *
      chi ℝ S b = (∏ i ∈ S, ρ i) * chi ℝ S a / 2 ^ Fintype.card ι := by
  let μ (i : ι) := ρ i * signVal (a i)
  have hw (b : ι → Bool) :
      (∏ i, if a i = b i then (1 + ρ i) / 4 else (1 - ρ i) / 4) =
        meanWeight μ b / 2 ^ Fintype.card ι := by
    rw [meanWeight_def, show (2 : ℝ) ^ Fintype.card ι = ∏ _ : ι, (2 : ℝ) by simp,
      ← prod_div_distrib]
    refine prod_congr rfl fun i _ => ?_
    cases ha : a i <;> cases b i <;> simp [μ, ha] <;> ring
  simp_rw [hw, div_mul_eq_mul_div]
  rw [← sum_div, sum_meanWeight_mul_chi, chi_eq_prod_signVal, ← prod_mul_distrib]

/-- **Correlation with a receiver parity** [O'Donnell, Exercise 5.7(a)][ODonnell2014].
When each `ρ i ∈ [-1,1]`, the product gives the joint mass of the two words.
The identity holds algebraically for all real parameters and all real messages. -/
theorem sum_pair_weight_mul_mul_chi (ρ : ι → ℝ) (f : (ι → Bool) → ℝ) (S : Finset ι) :
    ∑ a : ι → Bool, ∑ b : ι → Bool,
      (∏ i, if a i = b i then (1 + ρ i) / 4 else (1 - ρ i) / 4) * f a * chi ℝ S b =
        fourierCoeff f S * ∏ i ∈ S, ρ i := by
  rw [fourierCoeff_eq_sum, div_mul_eq_mul_div, sum_mul, sum_div]
  refine sum_congr rfl fun a _ => ?_
  simp_rw [mul_right_comm _ (f a) (chi ℝ S _)]
  rw [← sum_mul, sum_pair_weight_mul_chi]
  ring

/-- **Correlation distillation** [O'Donnell, Exercise 5.7(a)][ODonnell2014].
A Boolean message on the first word has correlation `f̂(i)ρᵢ` with bit `i` of the second.
Each pair of fair bits has equal-outcome masses `(1+ρᵢ)/4` and unequal-outcome masses
`(1-ρᵢ)/4`. Different pairs are independent. -/
theorem sum_pair_weight_mul_signVal_mul_signVal (ρ : ι → ℝ) (f : (ι → Bool) → Bool) (i : ι) :
    ∑ a : ι → Bool, ∑ b : ι → Bool,
      (∏ j, if a j = b j then (1 + ρ j) / 4 else (1 - ρ j) / 4) *
        signVal (f a) * signVal (b i) =
          fourierCoeff (fun x => signVal (f x)) {i} * ρ i := by
  simpa only [chi_singleton, prod_singleton] using
    sum_pair_weight_mul_mul_chi ρ (fun x => signVal (f x)) {i}

/-- **Majority maximizes the common singleton coefficient**
[O'Donnell, Exercise 5.7(b)][ODonnell2014]. The canonical majority has equal singleton
coefficients. Among Boolean functions with equal singleton coefficients, equality
with this optimum holds exactly for majority rules in the sense of Definition 2.1.
The sign condition leaves ties unrestricted. -/
theorem fourierCoeff_singleton_le_majority_of_eq {n : ℕ} (i : Fin n) :
    (∀ j, fourierCoeff (fun x => signVal (majority n x)) {j} =
      fourierCoeff (fun x => signVal (majority n x)) {i}) ∧
    ∀ (f : BooleanFunction n) (c : ℝ), (∀ j, fourierCoeff (fun x => signVal (f x)) {j} = c) →
      c ≤ fourierCoeff (fun x => signVal (majority n x)) {i} ∧
      (c = fourierCoeff (fun x => signVal (majority n x)) {i} ↔
        ∀ x, 0 ≤ signVal (f x) * ∑ j, signVal (x j)) := by
  have hm (j : Fin n) : fourierCoeff (fun x => signVal (majority n x)) {j} =
      fourierCoeff (fun x => signVal (majority n x)) {i} :=
    fourierCoeff_eq_of_card_eq (fun _ _ h => congrArg signVal (isSymmetric_majority _ _ h))
      (by simp)
  refine ⟨hm, fun f c hf => ?_⟩
  have h := sum_fourierCoeff_singleton_le_majority f
  have he := sum_fourierCoeff_singleton_signVal_eq_iff f
  rw [← sum_fourierCoeff_singleton_majority n] at he
  simp_rw [hf, hm, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h he
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (Fin.pos i)
  rw [mul_right_inj' hn.ne'] at he
  exact ⟨le_of_mul_le_mul_left h hn, he⟩

end Cslib.BitString
