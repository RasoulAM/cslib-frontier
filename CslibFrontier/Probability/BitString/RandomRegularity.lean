/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.BooleanAnalysis.BernoulliPMF
public import CslibFrontier.Foundations.BooleanAnalysis.Regularity
public import CslibFrontier.Probability.PMF.Variance
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import CslibFrontier.Probability.Concentration.WeightedSum
import CslibFrontier.Probability.PMF.Coin.Moments
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.PMF.Union
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fourier concentration and regularity of `p`-biased random Boolean functions

For `p ∈ [0, 1]`, a `p`-biased random Boolean function `f : (ι → Bool) → Bool` assigns each input
independently to `true` (value `1` under `bitVal ℝ`) with probability `p` and `false` (value `0`)
with probability `1 - p`, modeled by the product distribution
`bernoulliPMF (ι := ι → Bool) p hp₀ hp₁`.

Each Fourier coefficient `f̂(S)` of `bitVal ℝ ∘ f` is a weighted sum of `2 ^ n` independent
Bernoulli random variables with weights `± 2⁻ⁿ`. It has mean `p` when `S = ∅` and `0` otherwise,
and exact variance `p (1 - p) / 2 ^ n` for every `S` [O'Donnell, Exercise 6.1][ODonnell2014].
Applying Hoeffding's inequality for bounded centered weighted sums (`L = 1`) and a union bound over
all `2 ^ n` subsets shows that except with probability at most `2⁻ⁿ`, both
`|f̂(∅) - p| ≤ 2 √n · 2⁻ⁿ/²` and `IsFourierRegular (2 √n · 2⁻ⁿ/²) (bitVal ℝ ∘ f)` hold
simultaneously [O'Donnell, Proposition 6.1][ODonnell2014]. Using the exact oscillation width `1`
for `{0, 1}`-valued outputs yields the bound for every finite coordinate type `ι` (the source's
proof uses width `2` and therefore requires `n > 1`), and whenever `ι` is nonempty the failure
probability is strictly less than `1`, guaranteeing the existence of such a regular function.

## Main results

* `Cslib.BitString.expect_bernoulliPMF_fourierCoeff_bitVal`: `𝔼[f̂(S)] = p` if `S = ∅`, else `0`.
* `Cslib.BitString.variance_bernoulliPMF_fourierCoeff_bitVal`:
  `Var[f̂(S)] = p (1 - p) / 2 ^ n` [O'Donnell, Exercise 6.1][ODonnell2014].
* `Cslib.BitString.toOuterMeasure_bernoulliPMF_abs_fourierCoeff_bitVal_sub_ge_le`: per-character
  two-sided Hoeffding tail `2 exp(-2 ε² · 2 ^ n)`.
* `Cslib.BitString.toOuterMeasure_bernoulliPMF_not_fourierCoeff_bitVal_le`: union-bound tail for
  simultaneous mean concentration and `ε`-regularity.
* `Cslib.BitString.toOuterMeasure_bernoulliPMF_not_regular_le_inv_two_pow`: except with
  probability at most `2⁻ⁿ`, `|f̂(∅) - p| ≤ 2 √n · 2⁻ⁿ/²` and `bitVal ℝ ∘ f` is
  `(2 √n · 2⁻ⁿ/²)`-regular [O'Donnell, Proposition 6.1][ODonnell2014].
* `Cslib.BitString.exists_isFourierRegular_bitVal`: existence of a `0/1` Boolean function with
  mean within `2 √n · 2⁻ⁿ/²` of `p` and `(2 √n · 2⁻ⁿ/²)`-regular spectrum on any
  positive-dimensional cube (nonempty coordinate type `ι`).

## References

* [R. O'Donnell, *Analysis of Boolean Functions*, Proposition 6.1 and Exercise 6.1][ODonnell2014]
-/

public section

namespace Cslib.BitString

open Finset
open Cslib.Probability
open scoped BigOperators

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem fourierCoeff_bitVal_sub_mean (p : ℝ) (f : (ι → Bool) → Bool) (S : Finset ι) :
    fourierCoeff (fun x => bitVal ℝ (f x)) S - (if S = ∅ then p else 0) =
      ∑ x : ι → Bool, (chi ℝ S x / (2 : ℝ) ^ Fintype.card ι) * (bitVal ℝ (f x) - p) := by
  rw [← fourierCoeff_const p S, ← fourierCoeff_sub, fourierCoeff_eq_sum, sum_div]
  exact sum_congr rfl fun x _ => by ring

private theorem sum_chi_div_two_pow_sq (S : Finset ι) :
    ∑ x : ι → Bool, (chi ℝ S x / (2 : ℝ) ^ Fintype.card ι) ^ 2 =
      1 / (2 : ℝ) ^ Fintype.card ι := by
  have hsq (x : ι → Bool) : (chi ℝ S x / (2 : ℝ) ^ Fintype.card ι) ^ 2 =
      1 / ((2 : ℝ) ^ Fintype.card ι) ^ 2 := by
    rw [div_pow, sq, chi_mul_self]
  simp only [hsq, sum_const, card_univ, Fintype.card_fun, Fintype.card_bool, nsmul_eq_mul,
    Nat.cast_pow, Nat.cast_ofNat]
  have hpos : (2 : ℝ) ^ Fintype.card ι ≠ 0 := pow_ne_zero _ two_ne_zero
  field_simp

/-- The expected Fourier coefficient `𝔼[f̂(S)]` of a `p`-biased random `{0, 1}`-valued Boolean
function is `p` for `S = ∅` and `0` for every nonempty `S`. -/
theorem expect_bernoulliPMF_fourierCoeff_bitVal (p : ℝ) (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1)
    (S : Finset ι) :
    PMF.expect (bernoulliPMF (ι := ι → Bool) p hp₀ hp₁)
        (fun f => fourierCoeff (fun x => bitVal ℝ (f x)) S) =
      if S = ∅ then p else 0 := by
  have hcoeff (f : (ι → Bool) → Bool) :
      fourierCoeff (fun x => bitVal ℝ (f x)) S =
        ∑ x : ι → Bool, (chi ℝ S x / (2 : ℝ) ^ Fintype.card ι) * bitVal ℝ (f x) := by
    rw [fourierCoeff_eq_sum, sum_div]
    exact sum_congr rfl fun x _ => by ring
  simp only [PMF.expect, hcoeff, bernoulliPMF]
  rw [PMF.sum_pi_coin_bitVal_mean ⟨p, hp₀, hp₁⟩
    (fun x => chi ℝ S x / (2 : ℝ) ^ Fintype.card ι), ← sum_div, sum_chi]
  split_ifs
  · rw [div_self (pow_ne_zero _ two_ne_zero), mul_one]
  · simp only [zero_div, mul_zero]

/-- **Variance of a Fourier coefficient of a `p`-biased random Boolean function**
[O'Donnell, Exercise 6.1][ODonnell2014]: every Fourier coefficient `f̂(S)` of `bitVal ℝ ∘ f` under
`bernoulliPMF p` has exact variance `p (1 - p) / 2 ^ n`. -/
theorem variance_bernoulliPMF_fourierCoeff_bitVal (p : ℝ) (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1)
    (S : Finset ι) :
    PMF.variance (bernoulliPMF (ι := ι → Bool) p hp₀ hp₁)
        (fun f => fourierCoeff (fun x => bitVal ℝ (f x)) S) =
      p * (1 - p) / (2 : ℝ) ^ Fintype.card ι := by
  rw [PMF.variance, expect_bernoulliPMF_fourierCoeff_bitVal]
  simp only [fourierCoeff_bitVal_sub_mean, bernoulliPMF]
  rw [PMF.sum_pi_coin_bitVal_var ⟨p, hp₀, hp₁⟩
    (fun x => chi ℝ S x / (2 : ℝ) ^ Fintype.card ι), sum_chi_div_two_pow_sq,
    mul_one_div]

/-- Per-character Hoeffding tail bound for a `p`-biased random Boolean function: for any `ε ≥ 0`,
`Pr[|f̂(S) - 𝔼[f̂(S)]| ≥ ε] ≤ 2 exp(-2 ε² · 2 ^ n)`. -/
theorem toOuterMeasure_bernoulliPMF_abs_fourierCoeff_bitVal_sub_ge_le
    (p : ℝ) (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (S : Finset ι) {ε : ℝ} (hε : 0 ≤ ε) :
    ((bernoulliPMF (ι := ι → Bool) p hp₀ hp₁).toOuterMeasure
        {f | ε ≤ |fourierCoeff (fun x => bitVal ℝ (f x)) S -
          if S = ∅ then p else 0|}).toReal ≤
      2 * Real.exp (-2 * ε ^ 2 * (2 : ℝ) ^ Fintype.card ι) := by
  have hset : {f : (ι → Bool) → Bool |
      ε ≤ |fourierCoeff (fun x => bitVal ℝ (f x)) S - if S = ∅ then p else 0|} =
      {f | ε ≤ |∑ x : ι → Bool,
        (chi ℝ S x / (2 : ℝ) ^ Fintype.card ι) * (bitVal ℝ (f x) - p)|} := by
    ext f
    simp only [Set.mem_ofPred_eq, fourierCoeff_bitVal_sub_mean]
  rw [hset, bernoulliPMF]
  have hbd := PMF.pi_abs_sum_mul_ge_le_of_centered
    (fun _ : ι → Bool => PMF.coin ⟨p, hp₀, hp₁⟩)
    (fun _ b => bitVal ℝ b - p)
    (fun x => chi ℝ S x / (2 : ℝ) ^ Fintype.card ι)
    (fun _ => PMF.sum_coin_mul_centeredBitVal ⟨p, hp₀, hp₁⟩)
    (L := 1)
    (fun _ => PMF.abs_centeredBitVal_sub_le_one p)
    (V := 1 / (2 : ℝ) ^ Fintype.card ι)
    (sum_chi_div_two_pow_sq S).le hε
  have hexp : -2 * ε ^ 2 / (1 ^ 2 * (1 / (2 : ℝ) ^ Fintype.card ι)) =
      -2 * ε ^ 2 * (2 : ℝ) ^ Fintype.card ι := by
    field_simp
  rwa [hexp] at hbd

/-- Simultaneous union-bound tail for the mean and all nonempty Fourier coefficients of a `p`-biased
random Boolean function. -/
theorem toOuterMeasure_bernoulliPMF_not_fourierCoeff_bitVal_le
    (p : ℝ) (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) {ε : ℝ} (hε : 0 ≤ ε) :
    ((bernoulliPMF (ι := ι → Bool) p hp₀ hp₁).toOuterMeasure
        {f | ¬(|fourierCoeff (fun x => bitVal ℝ (f x)) ∅ - p| ≤ ε ∧
          IsFourierRegular ε (fun x => bitVal ℝ (f x)))}).toReal ≤
      (2 : ℝ) ^ Fintype.card ι * (2 * Real.exp (-2 * ε ^ 2 * (2 : ℝ) ^ Fintype.card ι)) := by
  let B : Finset ι → Set ((ι → Bool) → Bool) := fun S =>
    {f | ε ≤ |fourierCoeff (fun x => bitVal ℝ (f x)) S - if S = ∅ then p else 0|}
  have hsub : ∀ f ∈ {f : (ι → Bool) → Bool |
      ¬(|fourierCoeff (fun x => bitVal ℝ (f x)) ∅ - p| ≤ ε ∧
        IsFourierRegular ε (fun x => bitVal ℝ (f x)))},
      ∃ S ∈ (univ : Finset (Finset ι)), f ∈ B S := by
    intro f hf
    simp only [Set.mem_ofPred_eq, not_and_or, not_le] at hf
    rcases hf with h0 | hreg
    · exact ⟨∅, mem_univ _, by simpa [B] using h0.le⟩
    · simp only [IsFourierRegular, not_forall, not_le] at hreg
      obtain ⟨S, hSne, hS⟩ := hreg
      refine ⟨S, mem_univ _, ?_⟩
      simpa only [B, Set.mem_ofPred_eq, hSne.ne_empty, ↓reduceIte, sub_zero] using hS.le
  have hbd := PMF.toOuterMeasure_toReal_le_card_mul
    (bernoulliPMF (ι := ι → Bool) p hp₀ hp₁) (univ : Finset (Finset ι)) B hsub
    (fun S _ => toOuterMeasure_bernoulliPMF_abs_fourierCoeff_bitVal_sub_ge_le p hp₀ hp₁ S hε)
  simpa only [card_univ, Fintype.card_finset, Nat.cast_pow, Nat.cast_ofNat] using hbd

/-- **Fourier regularity of a `p`-biased random Boolean function**
[O'Donnell, Proposition 6.1][ODonnell2014]: except with probability at most `2⁻ⁿ`, a `p`-biased
random function `f : (ι → Bool) → Bool` satisfies both `|f̂(∅) - p| ≤ 2 √n · 2⁻ⁿ/²` and
`IsFourierRegular (2 √n · 2⁻ⁿ/²) (bitVal ℝ ∘ f)`.

The source assumes `n > 1` because its Hoeffding step uses oscillation width `2`; using width `1`
for `{0, 1}`-valued outputs establishes the bound for all `n ≥ 1`, and at `n = 0` it holds
trivially since `2⁻⁰ = 1`. -/
theorem toOuterMeasure_bernoulliPMF_not_regular_le_inv_two_pow
    (p : ℝ) (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) :
    ((bernoulliPMF (ι := ι → Bool) p hp₀ hp₁).toOuterMeasure
        {f | ¬(|fourierCoeff (fun x => bitVal ℝ (f x)) ∅ - p| ≤
            2 * Real.sqrt (Fintype.card ι) * (2 : ℝ) ^ (-(Fintype.card ι : ℝ) / 2) ∧
          IsFourierRegular
            (2 * Real.sqrt (Fintype.card ι) * (2 : ℝ) ^ (-(Fintype.card ι : ℝ) / 2))
            (fun x => bitVal ℝ (f x)))}).toReal ≤
      1 / (2 : ℝ) ^ Fintype.card ι := by
  set n := Fintype.card ι
  set ε := 2 * Real.sqrt n * (2 : ℝ) ^ (-(n : ℝ) / 2)
  rcases Nat.eq_zero_or_pos n with hn0 | hn_pos
  · rw [hn0, pow_zero, div_one]
    exact PMF.toOuterMeasure_toReal_le_one _ _
  · have hε_nonneg : 0 ≤ ε := by positivity
    have hε_sq : ε ^ 2 * (2 : ℝ) ^ n = 4 * (n : ℝ) := by
      have htwo_pow : ((2 : ℝ) ^ (-(n : ℝ) / 2)) ^ 2 = ((2 : ℝ) ^ n)⁻¹ := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
        have hexp : -(n : ℝ) / 2 * (2 : ℕ) = -(n : ℝ) := by
          push_cast
          ring
        rw [hexp, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
      have hsqrt_sq : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt (Nat.cast_nonneg n)
      calc ε ^ 2 * (2 : ℝ) ^ n
          = 4 * Real.sqrt (n : ℝ) ^ 2 * (((2 : ℝ) ^ (-(n : ℝ) / 2)) ^ 2 * (2 : ℝ) ^ n) := by
            dsimp only [ε]; ring
        _ = 4 * (n : ℝ) * (((2 : ℝ) ^ n)⁻¹ * (2 : ℝ) ^ n) := by rw [hsqrt_sq, htwo_pow]
        _ = 4 * (n : ℝ) := by rw [inv_mul_cancel₀ (pow_ne_zero _ two_ne_zero), mul_one]
    have htail :=
      toOuterMeasure_bernoulliPMF_not_fourierCoeff_bitVal_le (ι := ι) p hp₀ hp₁ hε_nonneg
    refine htail.trans ?_
    have hexp_arg : -2 * ε ^ 2 * (2 : ℝ) ^ n = -(8 * (n : ℝ)) := by
      rw [mul_assoc, hε_sq]; ring
    rw [hexp_arg, Real.exp_neg]
    have h8_le_exp8 : (8 : ℝ) ≤ Real.exp 8 := by linarith [Real.add_one_le_exp (8 : ℝ)]
    have hpow_le : 2 * ((2 : ℝ) ^ n * (2 : ℝ) ^ n) ≤ Real.exp (8 * (n : ℝ)) := by
      calc 2 * ((2 : ℝ) ^ n * (2 : ℝ) ^ n)
          ≤ (2 : ℝ) ^ n * ((2 : ℝ) ^ n * (2 : ℝ) ^ n) := by
            have h2n : (2 : ℝ) ≤ (2 : ℝ) ^ n := by
              simpa only [pow_one] using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hn_pos
            nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) n]
        _ = (8 : ℝ) ^ n := by
            rw [← mul_pow, ← mul_pow]; norm_num
        _ ≤ Real.exp 8 ^ n := pow_le_pow_left₀ (by norm_num) h8_le_exp8 n
        _ = Real.exp (8 * (n : ℝ)) := by rw [← Real.exp_natCast_mul]; ring_nf
    rw [le_div_iff₀ (pow_pos two_pos n)]
    have hmul : (2 : ℝ) ^ n * (2 * (Real.exp (8 * (n : ℝ)))⁻¹) * (2 : ℝ) ^ n =
        (2 * ((2 : ℝ) ^ n * (2 : ℝ) ^ n)) * (Real.exp (8 * (n : ℝ)))⁻¹ := by ring
    rw [hmul, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
    exact hpow_le

/-- Existence corollary of [O'Donnell, Proposition 6.1][ODonnell2014]: on every
positive-dimensional finite Boolean cube (nonempty coordinate type `ι`) and for every `p ∈ [0, 1]`,
there exists a Boolean function `f : (ι → Bool) → Bool` with `|f̂(∅) - p| ≤ 2 √n · 2⁻ⁿ/²` and
`(2 √n · 2⁻ⁿ/²)`-regular spectrum. -/
theorem exists_isFourierRegular_bitVal [Nonempty ι] (p : ℝ) (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) :
    ∃ f : (ι → Bool) → Bool,
      |fourierCoeff (fun x => bitVal ℝ (f x)) ∅ - p| ≤
        2 * Real.sqrt (Fintype.card ι) * (2 : ℝ) ^ (-(Fintype.card ι : ℝ) / 2) ∧
      IsFourierRegular
        (2 * Real.sqrt (Fintype.card ι) * (2 : ℝ) ^ (-(Fintype.card ι : ℝ) / 2))
        (fun x => bitVal ℝ (f x)) := by
  by_contra hall
  push Not at hall
  set ε := 2 * Real.sqrt (Fintype.card ι) * (2 : ℝ) ^ (-(Fintype.card ι : ℝ) / 2)
  have huniv : {f : (ι → Bool) → Bool |
      ¬(|fourierCoeff (fun x => bitVal ℝ (f x)) ∅ - p| ≤ ε ∧
        IsFourierRegular ε (fun x => bitVal ℝ (f x)))} = Set.univ := by
    ext f
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true, not_and_or]
    by_cases h0 : |fourierCoeff (fun x => bitVal ℝ (f x)) ∅ - p| ≤ ε
    · exact Or.inr (hall f h0)
    · exact Or.inl h0
  have hbd := toOuterMeasure_bernoulliPMF_not_regular_le_inv_two_pow (ι := ι) p hp₀ hp₁
  rw [huniv, ((bernoulliPMF (ι := ι → Bool) p hp₀ hp₁).toOuterMeasure_apply_eq_one_iff
    Set.univ).2 (Set.subset_univ _), ENNReal.toReal_one] at hbd
  have h2_le : (2 : ℝ) ≤ (2 : ℝ) ^ Fintype.card ι := by
    simpa only [pow_one] using
      pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) Fintype.card_pos
  have hlt : 1 / (2 : ℝ) ^ Fintype.card ι < 1 := by
    rw [div_lt_one (by positivity)]
    linarith
  linarith

end Cslib.BitString
