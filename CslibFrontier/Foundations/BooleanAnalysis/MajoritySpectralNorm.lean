/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.BooleanAnalysis.Fourier
public import CslibFrontier.Foundations.Data.BitString.Threshold
public import CslibFrontier.Foundations.Data.BitString.Weight
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import CslibFrontier.Foundations.BooleanAnalysis.Bernoulli
import CslibFrontier.Foundations.BooleanAnalysis.MajorityFourier
import CslibFrontier.Foundations.BooleanAnalysis.MajorityPeres
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Spectral 1-norm of majority

For an odd number `n = 2 m + 1` of bits, the level-`(2 j + 1)` Fourier `ℓ₁` norm of majority is
`C(m, j) * (1 / (2 j + 1)) * ((2 m + 1) / 2 ^ (2 m) * C(2 m, m))`
(`BitString.sum_abs_fourierCoeff_signVal_majority_of_card_eq`). Summing over odd levels expresses
the spectral 1-norm `‖Maĵ_{2m+1}‖₁` as `𝔼[1 / (2 X + 1)] * ((2 m + 1) / 2 ^ m * C(2 m, m))`
where `X = weight x ~ Binomial(m, 1/2)` (`BitString.sum_abs_fourierCoeff_signVal_majority`)
[O'Donnell, Exercise 5.26(a)–(b)][ODonnell2014].

Squeezing `1 / (2 j + 1)` between `1 / (2 j + 2)` and `1 / (2 j + 2) + 1 / ((j + 1) (j + 2))` shows
`(m + 1) * 𝔼[1 / (2 X + 1)] → 1`; combining this with the central binomial asymptotic from
`BitString.fourierCoeff_signVal_majority_singleton_isEquivalent` yields
`‖Maĵ_n‖₁ ∼ (2 / √π) * (1 / √n) * 2 ^ (n / 2)` along odd `n = 2 m + 1`
(`BitString.sum_abs_fourierCoeff_signVal_majority_isEquivalent`)
[O'Donnell, Exercise 5.26(c)][ODonnell2014].

## Main results

* `Cslib.BitString.sum_abs_fourierCoeff_signVal_majority_of_card_eq`: Exercise 5.26(a), exact
  level-`(2 j + 1)` spectral `ℓ₁` norm of `Maj_{2m+1}`.
* `Cslib.BitString.sum_abs_fourierCoeff_signVal_majority`: Exercise 5.26(b), exact spectral
  1-norm of `Maj_{2m+1}` via `𝔼[1 / (2 X + 1)]` for `X ~ Binomial(m, 1/2)`.
* `Cslib.BitString.sum_abs_fourierCoeff_signVal_majority_isEquivalent`: Exercise 5.26(c),
  `‖Maĵ_{2m+1}‖₁ ∼ (2 / √π) * (1 / √(2m+1)) * 2 ^ ((2m+1) / 2)`.

## References

* [R. O'Donnell, *Analysis of Boolean Functions*][ODonnell2014], §5.6, Exercise 5.26, p. 137.
-/

public section

namespace Cslib.BitString

open Asymptotics Filter Finset Real Topology
open scoped BigOperators

/-- **Exercise 5.26(a)** [ODonnell2014]: for every `m, j : ℕ`, the level-`(2 j + 1)` Fourier `ℓ₁`
norm of `Maj_{2m+1}` equals `C(m, j) * (1 / (2 j + 1)) * ((2 m + 1) / 2 ^ (2 m) * C(2 m, m))`. -/
theorem sum_abs_fourierCoeff_signVal_majority_of_card_eq (m j : ℕ) :
    ∑ S : Finset (Fin (2 * m + 1)) with #S = 2 * j + 1,
        |fourierCoeff (fun x => signVal (majority (2 * m + 1) x)) S| =
      (m.choose j : ℝ) * (1 / (2 * j + 1 : ℝ)) *
        ((2 * m + 1 : ℝ) / 2 ^ (2 * m) * ((2 * m).choose m : ℝ)) := by
  by_cases hj : j ≤ m
  · have hterm (S : Finset (Fin (2 * m + 1))) (hS : S ∈ univ.filter (fun S => #S = 2 * j + 1)) :
        |fourierCoeff (fun x => signVal (majority (2 * m + 1) x)) S| =
          (m.choose j : ℝ) / (2 * m).choose (2 * j) * ((2 * m).choose m / 4 ^ m) := by
      rw [fourierCoeff_signVal_majority_of_card_eq m j (mem_filter.mp hS).2, abs_mul, abs_div,
        abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (Nat.cast_nonneg _),
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((2 * m).choose m : ℝ) / 4 ^ m)]
    have hcard : #{S : Finset (Fin (2 * m + 1)) | #S = 2 * j + 1} =
        (2 * m + 1).choose (2 * j + 1) := by
      rw [← powerset_univ, ← powersetCard_eq_filter, card_powersetCard, card_univ, Fintype.card_fin]
    have hchoose : ((2 * m + 1).choose (2 * j + 1) : ℝ) * (2 * j + 1 : ℝ) =
        (2 * m + 1 : ℝ) * ((2 * m).choose (2 * j) : ℝ) := by
      exact_mod_cast (Nat.add_one_mul_choose_eq (2 * m) (2 * j)).symm
    have hden : ((2 * m).choose (2 * j) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
    have hfour : (4 : ℝ) ^ m = (2 : ℝ) ^ (2 * m) := by
      rw [pow_mul]
      norm_num
    rw [sum_congr rfl hterm, sum_const, hcard, nsmul_eq_mul, hfour]
    field_simp [hden]
    linear_combination (m.choose j : ℝ) * ((2 * m).choose m : ℝ) * hchoose
  · have hemp : (univ.filter fun S : Finset (Fin (2 * m + 1)) => #S = 2 * j + 1) = ∅ := by
      rw [filter_eq_empty_iff]
      intro S _ hS
      have hle := S.card_le_univ.trans_eq (Fintype.card_fin (2 * m + 1))
      omega
    rw [hemp, sum_empty, Nat.choose_eq_zero_of_lt (by omega : m < j)]
    simp

/-- Uniform expectation of a function of Hamming weight on `Fin m → Bool`, derived from
`bernoulliAverage_comp_weight` at `p = 1 / 2`. -/
private theorem expect_comp_weight (m : ℕ) (g : ℕ → ℝ) :
    𝔼 x : Fin m → Bool, g (weight x) =
      (∑ j ∈ range (m + 1), (m.choose j : ℝ) * g j) / 2 ^ m := by
  rw [← bernoulliAverage_one_half, bernoulliAverage_comp_weight, Fintype.card_fin, sum_div]
  refine sum_congr rfl fun j hj => ?_
  have hle : j ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hj)
  have hhalf : (1 / 2 : ℝ) ^ j * (1 - 1 / 2 : ℝ) ^ (m - j) = 1 / 2 ^ m := by
    rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num, ← pow_add, Nat.add_sub_of_le hle, one_div_pow]
  rw [mul_assoc (m.choose j : ℝ), hhalf]
  ring

/-- **Exercise 5.26(b)** [ODonnell2014]: the spectral 1-norm of `Maj_{2m+1}` equals
`𝔼[1 / (2 X + 1)] * ((2 m + 1) / 2 ^ m * C(2 m, m))`, where `X = weight x ~ Binomial(m, 1/2)`. -/
theorem sum_abs_fourierCoeff_signVal_majority (m : ℕ) :
    ∑ S : Finset (Fin (2 * m + 1)),
        |fourierCoeff (fun x => signVal (majority (2 * m + 1) x)) S| =
      (𝔼 x : Fin m → Bool, 1 / (2 * (weight x : ℝ) + 1)) *
        ((2 * m + 1 : ℝ) / 2 ^ m * ((2 * m).choose m : ℝ)) := by
  have hlevels :
      ∑ S : Finset (Fin (2 * m + 1)),
          |fourierCoeff (fun x => signVal (majority (2 * m + 1) x)) S| =
        ∑ k ∈ range (2 * (m + 1)),
          ∑ S : Finset (Fin (2 * m + 1)) with #S = k,
            |fourierCoeff (fun x => signVal (majority (2 * m + 1) x)) S| :=
    (sum_fiberwise_of_maps_to (fun S _ => mem_range.mpr (by
      have := S.card_le_univ.trans_eq (Fintype.card_fin (2 * m + 1))
      omega)) _).symm
  have hsplit : ∀ n (g : ℕ → ℝ),
      ∑ k ∈ range (2 * n), g k = ∑ j ∈ range n, (g (2 * j) + g (2 * j + 1)) := by
    intro n g
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.mul_succ, sum_range_succ, sum_range_succ, ih, sum_range_succ, add_assoc]
  rw [hlevels, hsplit]
  have hterm (j : ℕ) :
      (∑ S : Finset (Fin (2 * m + 1)) with #S = 2 * j,
          |fourierCoeff (fun x => signVal (majority (2 * m + 1) x)) S|) +
        (∑ S : Finset (Fin (2 * m + 1)) with #S = 2 * j + 1,
          |fourierCoeff (fun x => signVal (majority (2 * m + 1) x)) S|) =
        ((m.choose j : ℝ) * (1 / (2 * j + 1 : ℝ))) *
          ((2 * m + 1 : ℝ) / 2 ^ (2 * m) * ((2 * m).choose m : ℝ)) := by
    have heven : ∑ S : Finset (Fin (2 * m + 1)) with #S = 2 * j,
        |fourierCoeff (fun x => signVal (majority (2 * m + 1) x)) S| = 0 :=
      sum_eq_zero fun S hS => by
        rw [fourierCoeff_signVal_majority_of_even m ⟨j, by
          have := (mem_filter.mp hS).2
          omega⟩, abs_zero]
    rw [heven, zero_add, sum_abs_fourierCoeff_signVal_majority_of_card_eq]
  have hpow : (2 : ℝ) ^ (2 * m) = 2 ^ m * 2 ^ m := by rw [two_mul, pow_add]
  rw [sum_congr rfl fun j _ => hterm j, ← sum_mul,
    expect_comp_weight m (fun j => 1 / (2 * (j : ℝ) + 1)), hpow]
  ring

/-- Exact binomial identity `∑_{j=0}^m C(m, j) / (j + 1) = (2 ^ (m + 1) - 1) / (m + 1)`. -/
private theorem sum_choose_div_add_one (m : ℕ) :
    ∑ j ∈ range (m + 1), (m.choose j : ℝ) / ((j : ℝ) + 1) =
      ((2 : ℝ) ^ (m + 1) - 1) / ((m : ℝ) + 1) := by
  have hterm (j : ℕ) :
      (m.choose j : ℝ) / ((j : ℝ) + 1) =
        (((m + 1).choose (j + 1) : ℕ) : ℝ) / ((m : ℝ) + 1) := by
    have h : ((m + 1) * m.choose j : ℝ) = (((m + 1).choose (j + 1) : ℝ) * (j + 1)) := by
      exact_mod_cast Nat.add_one_mul_choose_eq m j
    field_simp
    linarith
  rw [sum_congr rfl fun j _ => hterm j, ← sum_div]
  congr 1
  have htot : (∑ k ∈ range (m + 2), ((m + 1).choose k : ℝ)) = (2 : ℝ) ^ (m + 1) := by
    exact_mod_cast Nat.sum_range_choose (m + 1)
  rw [sum_range_succ'] at htot
  simp only [Nat.choose_zero_right, Nat.cast_one] at htot
  linarith

/-- Normalized inverse-odd-binomial limit: `(m + 1) * 𝔼[1 / (2 X + 1)] → 1` for
`X ~ Binomial(m, 1/2)`. -/
private theorem tendsto_mul_expect_inv_two_mul_weight_add_one :
    Tendsto (fun m : ℕ => ((m : ℝ) + 1) * 𝔼 x : Fin m → Bool, 1 / (2 * (weight x : ℝ) + 1))
      atTop (𝓝 1) := by
  have hlow (m : ℕ) : 1 - (1 / 2 : ℝ) ^ (m + 1) ≤
      ((m : ℝ) + 1) * 𝔼 x : Fin m → Bool, 1 / (2 * (weight x : ℝ) + 1) := by
    rw [expect_comp_weight m (fun j => 1 / (2 * (j : ℝ) + 1)), ← mul_div_assoc,
      le_div_iff₀ (by positivity : (0 : ℝ) < 2 ^ m)]
    calc (1 - (1 / 2 : ℝ) ^ (m + 1)) * 2 ^ m
        = ((m : ℝ) + 1) * ∑ j ∈ range (m + 1), (m.choose j : ℝ) / ((j : ℝ) + 1) / 2 := by
            rw [← sum_div, sum_choose_div_add_one, one_div, inv_pow, pow_succ]
            field_simp
      _ ≤ ((m : ℝ) + 1) * ∑ j ∈ range (m + 1), (m.choose j : ℝ) * (1 / (2 * j + 1 : ℝ)) := by
            gcongr with j _
            rw [mul_one_div, div_div]
            exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) (by linarith)
  have hup (m : ℕ) : ((m : ℝ) + 1) * 𝔼 x : Fin m → Bool, 1 / (2 * (weight x : ℝ) + 1) ≤
      1 + 4 / ((m : ℝ) + 2) := by
    rw [expect_comp_weight m (fun j => 1 / (2 * (j : ℝ) + 1)), ← mul_div_assoc,
      div_le_iff₀ (by positivity : (0 : ℝ) < 2 ^ m)]
    have hpt (j : ℕ) : (m.choose j : ℝ) * (1 / (2 * j + 1 : ℝ)) ≤
        (m.choose j : ℝ) / ((j : ℝ) + 1) / 2 +
          (((m + 2).choose (j + 2) : ℕ) : ℝ) / (((m : ℝ) + 1) * ((m : ℝ) + 2)) := by
      have h1 : ((m + 1) * m.choose j : ℝ) = ((m + 1).choose (j + 1) : ℝ) * (j + 1) := by
        exact_mod_cast Nat.add_one_mul_choose_eq m j
      have h2 : ((m + 2) * (m + 1).choose (j + 1) : ℝ) =
          ((m + 2).choose (j + 2) : ℝ) * (j + 2) := by
        exact_mod_cast Nat.add_one_mul_choose_eq (m + 1) (j + 1)
      calc (m.choose j : ℝ) * (1 / (2 * j + 1 : ℝ))
          ≤ (m.choose j : ℝ) * (1 / (2 * ((j : ℝ) + 1)) + 1 / (((j : ℝ) + 1) * ((j : ℝ) + 2))) := by
            gcongr
            rw [div_add_div _ _ (by positivity) (by positivity),
              div_le_div_iff₀ (by positivity) (by positivity)]
            nlinarith
        _ = _ := by
            field_simp
            nlinarith
    calc ((m : ℝ) + 1) * ∑ j ∈ range (m + 1), (m.choose j : ℝ) * (1 / (2 * j + 1 : ℝ))
        ≤ ((m : ℝ) + 1) * (((2 : ℝ) ^ (m + 1) - 1) / ((m : ℝ) + 1) / 2 +
            (2 : ℝ) ^ (m + 2) / (((m : ℝ) + 1) * ((m : ℝ) + 2))) := by
          gcongr
          refine (sum_le_sum fun j _ => hpt j).trans ?_
          rw [sum_add_distrib, ← sum_div, ← sum_div, sum_choose_div_add_one]
          gcongr
          have htot : (∑ k ∈ range (m + 3), ((m + 2).choose k : ℝ)) = (2 : ℝ) ^ (m + 2) := by
            exact_mod_cast Nat.sum_range_choose (m + 2)
          rw [sum_range_succ', sum_range_succ'] at htot
          linarith [show (0 : ℝ) ≤ ((m + 2).choose 0 : ℝ) + ((m + 2).choose 1 : ℝ) by positivity]
      _ = (1 + 4 / ((m : ℝ) + 2)) * 2 ^ m - 1 / 2 := by
          rw [pow_succ, pow_succ, pow_succ]
          field_simp
          ring
      _ ≤ (1 + 4 / ((m : ℝ) + 2)) * 2 ^ m := by linarith
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le ?_ ?_ hlow hup
  · simpa only [sub_zero, Function.comp_def] using tendsto_const_nhds.sub
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).comp
        (tendsto_add_atTop_nat 1))
  · simpa only [add_zero, div_eq_mul_inv, mul_zero, Function.comp_def] using
      tendsto_const_nhds.add ((tendsto_const_nhds (x := (4 : ℝ))).mul
        (tendsto_inv_atTop_zero.comp
          (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (2 : ℝ))))))

/-- **Exercise 5.26(c)** [ODonnell2014]: along odd dimensions `n = 2 m + 1`, the spectral 1-norm
of majority satisfies `‖Maĵ_n‖₁ ∼ (2 / √π) * (1 / √n) * 2 ^ (n / 2)`. -/
theorem sum_abs_fourierCoeff_signVal_majority_isEquivalent :
    (fun m : ℕ =>
      ∑ S : Finset (Fin (2 * m + 1)),
        |fourierCoeff (fun x => signVal (majority (2 * m + 1) x)) S|) ~[atTop]
      fun m : ℕ =>
        (2 / √π) * (1 / √((2 * m + 1 : ℕ) : ℝ)) *
          (2 : ℝ) ^ (((2 * m + 1 : ℕ) : ℝ) / 2) := by
  have hsing := (isEquivalent_iff_tendsto_one (Eventually.of_forall fun m : ℕ => by positivity)).mp
    (fourierCoeff_signVal_majority_singleton_isEquivalent fun _ => 0)
  have hratio : Tendsto (fun m : ℕ => (2 * (m : ℝ) + 1) / (2 * ((m : ℝ) + 1))) atTop (𝓝 1) := by
    have hinv : Tendsto (fun m : ℕ => (1 : ℝ) / (2 * ((m : ℝ) + 1))) atTop (𝓝 0) := by
      simpa only [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp
        ((tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ)))).const_mul_atTop
          (by norm_num : (0 : ℝ) < 2))
    refine (by simpa only [sub_zero] using tendsto_const_nhds.sub hinv :
      Tendsto (fun m : ℕ => 1 - 1 / (2 * ((m : ℝ) + 1))) atTop (𝓝 1)).congr fun m => by
      field_simp
      ring
  rw [isEquivalent_iff_tendsto_one (Eventually.of_forall fun m => by positivity)]
  have hprod := (tendsto_mul_expect_inv_two_mul_weight_add_one.mul hratio).mul hsing
  simp only [one_mul] at hprod
  refine hprod.congr fun m => ?_
  simp only [Pi.div_apply, sum_abs_fourierCoeff_signVal_majority,
    fourierCoeff_signVal_majority_singleton]
  have hexp : ((2 * m + 1 : ℕ) : ℝ) / 2 = (m : ℝ) + 1 / 2 := by
    push_cast
    ring
  have hpow : (2 : ℝ) ^ (((2 * m + 1 : ℕ) : ℝ) / 2) = (2 : ℝ) ^ m * √2 := by
    rw [hexp, Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_natCast, Real.sqrt_eq_rpow]
  have hfour : (4 : ℝ) ^ m = (2 : ℝ) ^ m * (2 : ℝ) ^ m := by
    rw [← mul_pow]
    norm_num
  rw [hpow, hfour, Real.sqrt_div (by norm_num) π]
  have hsq2 : √2 ≠ 0 := by positivity
  have hsqpi : √π ≠ 0 := by positivity
  have hsqn : √((2 * m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp [hsq2, hsqpi, hsqn]

end Cslib.BitString
