/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.BooleanAnalysis.Regularity
import CslibFrontier.Foundations.Algebra.BigOperators.ZPowSum
import Mathlib.Basic.Complex.BigOperators

/-!
# Exact Fourier expansion and exponential regularity of `mod₃`

The Boolean function `mod₃ : {-1, 1}ⁿ → {0, 1}` outputs `1` if and only if the sum of the input
signs `∑ i, signVal (x i)` is divisible by `3` (`Cslib.BitString.mod3`)
[O'Donnell, Exercise 6.21][ODonnell2014].

Using a primitive cube root of unity `ω = -1 / 2 + (√3 / 2) i ∈ ℂ`, the `{0, 1}` indicator of
divisibility by `3` is `(1 + 2 * Re (ω ^ (∑ i, signVal (x i)))) / 3`. Expanding
`∏ i, (-1 / 2 + (√3 / 2) i * signVal (x i))` yields the exact Fourier expansion
(`Cslib.BitString.bitVal_mod3_eq_sum`, `Cslib.BitString.fourierCoeff_bitVal_mod3_empty`,
`Cslib.BitString.fourierCoeff_bitVal_mod3_of_nonempty`):
`mod₃(x) = 1 / 3 + (2 / 3) * (-1 / 2) ^ n *`
`∑_{|S| even} (-1) ^ ((|S| mod 4) / 2) * √3 ^ |S| * χ_S(x)`.
Since `√3 ≥ 1` and `|S| ≤ n`, every nonempty Fourier coefficient has magnitude at most
`(2 / 3) * (√3 / 2) ^ n`, proving that `mod₃` is `(2 / 3) * (√3 / 2) ^ n`-regular
(`Cslib.BitString.isFourierRegular_bitVal_mod3`).

## Main definitions

* `Cslib.BitString.mod3`: indicator of `3 ∣ ∑ i, signVal (x i)` on the Boolean cube.

## Main results

* `Cslib.BitString.bitVal_mod3_eq_sum`: exact Fourier expansion of `bitVal ℝ ∘ mod3`.
* `Cslib.BitString.fourierCoeff_bitVal_mod3_empty`,
  `Cslib.BitString.fourierCoeff_bitVal_mod3_of_nonempty`: exact Fourier coefficients of
  `bitVal ℝ ∘ mod3`.
* `Cslib.BitString.isFourierRegular_bitVal_mod3`: `mod3` is `(2 / 3) * (√3 / 2) ^ n`-regular.

## References

* [R. O'Donnell, *Analysis of Boolean Functions*, Exercise 6.21][ODonnell2014]
-/

@[expose] public section

namespace Cslib.BitString

open Finset
open scoped BigOperators

variable {ι : Type*} [Fintype ι]

/-- The Boolean function `mod₃` on `ι → Bool` [O'Donnell, Exercise 6.21][ODonnell2014]: `true`
if and only if the sum of the `±1` signs of the input coordinates is divisible by `3`. -/
def mod3 (x : ι → Bool) : Bool :=
  decide ((3 : ℤ) ∣ ∑ i : ι, if x i then (-1 : ℤ) else 1)

private noncomputable def omega3 : ℂ :=
  ⟨-1 / 2, Real.sqrt 3 / 2⟩

private theorem omega3_ne_zero : omega3 ≠ 0 := by
  intro h
  have hre : omega3.re = 0 := congrArg Complex.re h
  norm_num [omega3] at hre

private theorem omega3_sq : omega3 ^ 2 = ⟨-1 / 2, -(Real.sqrt 3 / 2)⟩ := by
  apply Complex.ext
  · simp only [sq, Complex.mul_re, omega3]
    have hsq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
    nlinarith
  · simp only [sq, Complex.mul_im, omega3]
    ring

private theorem omega3_cube : omega3 ^ 3 = 1 := by
  rw [pow_succ, omega3_sq]
  apply Complex.ext
  · simp only [Complex.mul_re, Complex.one_re, omega3]
    have hsq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
    nlinarith
  · simp only [Complex.mul_im, Complex.one_im, omega3]
    ring

private theorem omega3_inv : omega3⁻¹ = ⟨-1 / 2, -(Real.sqrt 3 / 2)⟩ := by
  rw [← one_mul omega3⁻¹, ← omega3_cube, pow_succ, mul_inv_cancel_right₀ omega3_ne_zero, omega3_sq]

private theorem one_add_two_mul_omega3_zpow_re (k : ℤ) :
    (1 + 2 * (omega3 ^ k).re) / 3 = if (3 : ℤ) ∣ k then 1 else 0 := by
  have hpow : omega3 ^ k = omega3 ^ (k % 3) := by
    conv_lhs => rw [← Int.mul_ediv_add_emod k 3]
    rw [zpow_add₀ omega3_ne_zero, zpow_mul,
      show omega3 ^ (3 : ℤ) = 1 from by simpa using omega3_cube, one_zpow, one_mul]
  rw [hpow]
  have hmod_ge : 0 ≤ k % 3 := Int.emod_nonneg k (by norm_num)
  have hmod_lt : k % 3 < 3 := Int.emod_lt_of_pos k (by norm_num)
  have hcases : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
  rcases hcases with h0 | h1 | h2
  · rw [h0, zpow_zero, ite_eq_left (Int.dvd_of_emod_eq_zero h0)]
    norm_num
  · rw [h1, zpow_one, ite_eq_right fun h => by have := Int.emod_eq_zero_of_dvd h; omega]
    norm_num [omega3]
  · rw [h2, show omega3 ^ (2 : ℤ) = omega3 ^ 2 from rfl, omega3_sq,
      ite_eq_right fun h => by have := Int.emod_eq_zero_of_dvd h; omega]
    norm_num

private theorem omega3_zpow_sign (b : Bool) :
    omega3 ^ (if b then (-1 : ℤ) else 1) =
      (-1 / 2 : ℂ) * (1 + (-Complex.I * (Real.sqrt 3 : ℂ)) * (signVal b : ℂ)) := by
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, zpow_one, signVal_false, Complex.ofReal_one, mul_one]
    apply Complex.ext
    · simp [omega3]
    · simp [omega3]
      ring
  · simp only [↓reduceIte, zpow_neg_one, omega3_inv, signVal_true, Complex.ofReal_neg,
      Complex.ofReal_one, mul_neg, mul_one]
    apply Complex.ext
    · simp
    · simp
      ring

private theorem re_neg_I_pow (k : ℕ) :
    ((-Complex.I) ^ k).re = if Even k then (-1 : ℝ) ^ (k / 2) else 0 := by
  have hsq : (-Complex.I) ^ 2 = (-1 : ℂ) := by
    rw [neg_sq, Complex.I_sq]
  rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · rw [← two_mul, pow_mul, hsq, ite_eq_left ⟨m, two_mul m⟩, Nat.mul_div_right m (by decide)]
    have hcast : (-1 : ℂ) ^ m = (((-1 : ℝ) ^ m : ℝ) : ℂ) := by
      push_cast
      rfl
    rw [hcast, Complex.ofReal_re]
  · have hodd : ¬Even (2 * m + 1) := Nat.not_even_iff_odd.2 ⟨m, rfl⟩
    rw [pow_succ, pow_mul, hsq, ite_eq_right hodd]
    have hcast : (-1 : ℂ) ^ m = (((-1 : ℝ) ^ m : ℝ) : ℂ) := by
      push_cast
      rfl
    rw [hcast, Complex.re_ofReal_mul]
    simp

private theorem re_omega3_zpow_sum (x : ι → Bool) :
    (omega3 ^ (∑ i : ι, if x i then (-1 : ℤ) else 1)).re =
      (-1 / 2 : ℝ) ^ Fintype.card ι *
        ∑ S : Finset ι with Even #S,
          (-1 : ℝ) ^ (#S / 2) * Real.sqrt 3 ^ #S * chi ℝ S x := by
  classical
  have hprod : omega3 ^ (∑ i : ι, if x i then (-1 : ℤ) else 1) =
      (-1 / 2 : ℂ) ^ Fintype.card ι *
        ∑ S : Finset ι, (-Complex.I) ^ #S * ((Real.sqrt 3 ^ #S * chi ℝ S x : ℝ) : ℂ) := by
    rw [Cslib.ForMathlib.Finset.zpow_sum_eq_prod _ _ omega3_ne_zero,
      prod_congr rfl fun i _ => omega3_zpow_sign (x i), prod_mul_distrib, prod_const,
      card_univ, prod_one_add, powerset_univ]
    congr 1
    refine sum_congr rfl fun S _ => ?_
    rw [prod_mul_distrib, prod_mul_distrib, prod_const, prod_const, chi_eq_prod_signVal,
      ← Complex.ofReal_prod, Complex.ofReal_mul, Complex.ofReal_pow]
    ring
  have h1 : (-1 / 2 : ℂ) ^ Fintype.card ι = (((-1 / 2 : ℝ) ^ Fintype.card ι : ℝ) : ℂ) := by
    push_cast
    rfl
  rw [hprod, h1, Complex.re_ofReal_mul]
  congr 1
  rw [Complex.re_sum, sum_filter]
  refine sum_congr rfl fun S _ => ?_
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, re_neg_I_pow]
  split_ifs <;> ring

/-- **Exact Fourier expansion of `mod₃`** [O'Donnell, Exercise 6.21][ODonnell2014]:
`mod₃(x) = 1 / 3 + (2 / 3) * (-1 / 2) ^ n * ∑_{|S| even} (-1) ^ (|S| / 2) * √3 ^ |S| * χ_S(x)`
(noting `(-1) ^ (|S| / 2) = (-1) ^ ((|S| mod 4) / 2)` for even `|S|`). -/
theorem bitVal_mod3_eq_sum (x : ι → Bool) :
    bitVal ℝ (mod3 x) =
      1 / 3 + 2 / 3 * (-1 / 2 : ℝ) ^ Fintype.card ι *
        ∑ S : Finset ι with Even #S,
          (-1 : ℝ) ^ (#S / 2) * Real.sqrt 3 ^ #S * chi ℝ S x := by
  have hbit : bitVal ℝ (mod3 x) =
      if (3 : ℤ) ∣ ∑ i : ι, if x i then (-1 : ℤ) else 1 then 1 else 0 := by
    simp only [mod3, bitVal]
    split_ifs <;> simp_all
  rw [hbit, ← one_add_two_mul_omega3_zpow_re, re_omega3_zpow_sum]
  ring

private theorem fourierCoeff_bitVal_mod3 [DecidableEq ι] (S : Finset ι) :
    fourierCoeff (fun x : ι → Bool => bitVal ℝ (mod3 x)) S =
      (if S = ∅ then (1 / 3 : ℝ) else 0) +
        if Even #S then
          2 / 3 * (-1 / 2 : ℝ) ^ Fintype.card ι * (-1 : ℝ) ^ (#S / 2) * Real.sqrt 3 ^ #S
        else 0 := by
  let c : Finset ι → ℝ := fun T =>
    if Even #T then
      2 / 3 * (-1 / 2 : ℝ) ^ Fintype.card ι * (-1 : ℝ) ^ (#T / 2) * Real.sqrt 3 ^ #T
    else 0
  have hexp : (fun x : ι → Bool => bitVal ℝ (mod3 x)) =
      fun x => (1 / 3 : ℝ) + ∑ T : Finset ι, c T * chi ℝ T x := by
    funext x
    rw [bitVal_mod3_eq_sum, mul_sum, sum_filter]
    congr 1
    refine sum_congr rfl fun T _ => ?_
    dsimp only [c]
    split_ifs <;> ring
  rw [hexp, fourierCoeff_add, fourierCoeff_const, fourierCoeff_sum_mul_chi]

/-- The empty Fourier coefficient (expectation) of `mod₃` is `1 / 3 + (2 / 3) * (-1 / 2) ^ n`. -/
theorem fourierCoeff_bitVal_mod3_empty [DecidableEq ι] :
    fourierCoeff (fun x : ι → Bool => bitVal ℝ (mod3 x)) ∅ =
      1 / 3 + 2 / 3 * (-1 / 2 : ℝ) ^ Fintype.card ι := by
  rw [fourierCoeff_bitVal_mod3]
  simp only [↓reduceIte, card_empty, Even.zero, Nat.zero_div, pow_zero, mul_one]

/-- The nonempty Fourier coefficients of `mod₃` [O'Donnell, Exercise 6.21][ODonnell2014]:
for `S.Nonempty`, `mod₃^(S)` is `(2 / 3) * (-1 / 2) ^ n * (-1) ^ (|S| / 2) * √3 ^ |S|`
when `|S|` is even and `0` when `|S|` is odd. -/
theorem fourierCoeff_bitVal_mod3_of_nonempty [DecidableEq ι] {S : Finset ι} (hS : S.Nonempty) :
    fourierCoeff (fun x : ι → Bool => bitVal ℝ (mod3 x)) S =
      if Even #S then
        2 / 3 * (-1 / 2 : ℝ) ^ Fintype.card ι * (-1 : ℝ) ^ (#S / 2) * Real.sqrt 3 ^ #S
      else 0 := by
  rw [fourierCoeff_bitVal_mod3, ite_eq_right hS.ne_empty, zero_add]

/-- **Exponential regularity of `mod₃`** [O'Donnell, Exercise 6.21][ODonnell2014]:
`bitVal ℝ ∘ mod3` is `(2 / 3) * (√3 / 2) ^ n`-regular. -/
theorem isFourierRegular_bitVal_mod3 [DecidableEq ι] :
    IsFourierRegular (2 / 3 * (Real.sqrt 3 / 2) ^ Fintype.card ι)
      (fun x : ι → Bool => bitVal ℝ (mod3 x)) := by
  intro S hS
  rw [fourierCoeff_bitVal_mod3_of_nonempty hS]
  split_ifs with hev
  · have hsqrt1 : (1 : ℝ) ≤ Real.sqrt 3 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by norm_num)
    have hpow_le : Real.sqrt 3 ^ #S ≤ Real.sqrt 3 ^ Fintype.card ι :=
      pow_le_pow_right₀ hsqrt1 (card_le_univ S)
    have habs :
        |2 / 3 * (-1 / 2 : ℝ) ^ Fintype.card ι * (-1 : ℝ) ^ (#S / 2) * Real.sqrt 3 ^ #S| =
          2 / 3 * (1 / 2 : ℝ) ^ Fintype.card ι * Real.sqrt 3 ^ #S := by
      rw [abs_mul, abs_mul, abs_mul, abs_pow, abs_pow, abs_pow]
      have h1 : |(2 / 3 : ℝ)| = 2 / 3 := by norm_num
      have h2 : |(-1 / 2 : ℝ)| = 1 / 2 := by norm_num
      have h3 : |(-1 : ℝ)| = 1 := by norm_num
      have h4 : |Real.sqrt 3| = Real.sqrt 3 := abs_of_nonneg (Real.sqrt_nonneg 3)
      rw [h1, h2, h3, h4, one_pow, mul_one]
    have hrhs : 2 / 3 * (Real.sqrt 3 / 2) ^ Fintype.card ι =
        2 / 3 * (1 / 2 : ℝ) ^ Fintype.card ι * Real.sqrt 3 ^ Fintype.card ι := by
      rw [mul_assoc, ← mul_pow, show (1 / 2 : ℝ) * Real.sqrt 3 = Real.sqrt 3 / 2 by ring]
    rw [habs, hrhs]
    exact mul_le_mul_of_nonneg_left hpow_le (by positivity)
  · rw [abs_zero]
    positivity

end Cslib.BitString
