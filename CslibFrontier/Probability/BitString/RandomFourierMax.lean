/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.BooleanAnalysis.Fourier
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import CslibFrontier.Probability.BitString.Rademacher.Tail
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Maximum Fourier coefficient of a random Boolean function

For a uniformly random Boolean function `f : (ι → Bool) → Bool` on `n = |ι|` bits, each Fourier
coefficient `f̂(S) = ∑ x, (χ_S(x) / 2 ^ n) * signVal (f x)` is a Rademacher sum of variance
`2 ^ (-n)`. Applying the two-sided sub-Gaussian tail bound
(`BitString.dens_abs_sum_mul_signVal_ge_le`) at threshold `t = 2 * √n * 2 ^ (-n / 2)` and taking a
union bound over all `2 ^ n` subsets `S ⊆ ι` yields `Pr[∃ S, |f̂(S)| ≥ 2 √n 2^(-n/2)] ≤ 2^(-n)`
for `n ≥ 2`, while `n = 0` holds trivially (`dens ≤ 1`) and `n = 1` has `t = √2 > 1 ≥ |f̂(S)|`
(`BitString.dens_exists_abs_fourierCoeff_signVal_ge_le`) [O'Donnell, Exercise 5.8][ODonnell2014].

## Main results

* `Cslib.BitString.dens_exists_abs_fourierCoeff_signVal_ge_le`: Exercise 5.8, for any finite
  coordinate type `ι`, a uniformly random Boolean function satisfies
  `‖f̂‖_∞ < 2 √|ι| 2 ^ (-|ι| / 2)` (hence `‖f̂‖_∞ ≤ 2 √|ι| 2 ^ (-|ι| / 2)`) except with
  probability at most `1 / 2 ^ |ι|`.

## References

* [R. O'Donnell, *Analysis of Boolean Functions*][ODonnell2014], §5.6, Exercise 5.8, p. 135.
-/

public section

namespace Cslib.BitString

open Finset Real
open scoped BigOperators

open Classical in
/-- **Maximum Fourier coefficient of a random Boolean function**
[O'Donnell, Exercise 5.8][ODonnell2014]: for any finite coordinate type `ι`, the fraction of Boolean
functions `f : (ι → Bool) → Bool` having some Fourier coefficient of magnitude at least
`2 * √|ι| * 2 ^ (-|ι| / 2)` is at most `1 / 2 ^ |ι|` (in particular, `‖f̂‖_∞ ≤ 2 √n 2^(-n/2)` except
with probability at most `2 ^ (-n)`, including all `n ≥ 2` as stated in the exercise). -/
theorem dens_exists_abs_fourierCoeff_signVal_ge_le {ι : Type*} [Fintype ι] [DecidableEq ι] :
    (dens ({f : (ι → Bool) → Bool | ∃ S : Finset ι,
      2 * √(Fintype.card ι : ℝ) * (2 : ℝ) ^ (-(Fintype.card ι : ℝ) / 2) ≤
        |fourierCoeff (fun x => signVal (f x)) S|} : Finset _) : ℝ) ≤
      1 / (2 : ℝ) ^ Fintype.card ι := by
  set n := Fintype.card ι
  set t : ℝ := 2 * √(n : ℝ) * (2 : ℝ) ^ (-(n : ℝ) / 2)
  by_cases hn0 : n = 0
  · simp only [hn0, pow_zero, div_one]
    exact_mod_cast dens_le_one
  have hpow : ((2 : ℝ) ^ (-(n : ℝ) / 2)) ^ 2 = 1 / (2 : ℝ) ^ n := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      show -(n : ℝ) / 2 * (2 : ℕ) = -(n : ℝ) by push_cast; ring,
      Real.rpow_neg (by norm_num), Real.rpow_natCast, one_div]
  have ht2 : t ^ 2 = 4 * (n : ℝ) / (2 : ℝ) ^ n := by
    rw [show t = 2 * √(n : ℝ) * (2 : ℝ) ^ (-(n : ℝ) / 2) from rfl,
      mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n), hpow]
    ring
  by_cases hn1 : n = 1
  · have ht1 : (1 : ℝ) < t := by
      have hsq : t ^ 2 = 2 := by rw [ht2, hn1]; norm_num
      nlinarith [show (0 : ℝ) ≤ t by positivity]
    have hemp : ({f : (ι → Bool) → Bool | ∃ S : Finset ι,
        t ≤ |fourierCoeff (fun x => signVal (f x)) S|} : Finset _) = ∅ :=
      filter_eq_empty_iff.mpr fun f _ ⟨S, hS⟩ =>
        (ht1.trans_le hS).not_ge (abs_fourierCoeff_signVal_le_one f S)
    rw [hemp, dens_empty, NNRat.cast_zero]
    positivity
  have hsingle (S : Finset ι) :
      (dens ({f : (ι → Bool) → Bool |
        t ≤ |fourierCoeff (fun x => signVal (f x)) S|} : Finset _) : ℝ) ≤
        2 * exp (-(2 * (n : ℝ))) := by
    let a : (ι → Bool) → ℝ := fun x => chi ℝ S x / (2 : ℝ) ^ n
    have hfc (f : (ι → Bool) → Bool) :
        fourierCoeff (fun x => signVal (f x)) S = ∑ x, a x * signVal (f x) := by
      rw [fourierCoeff_eq_sum, sum_div]
      exact sum_congr rfl fun x _ => by dsimp only [a]; ring
    have hva : ∑ x : ι → Bool, a x ^ 2 ≤ 1 / (2 : ℝ) ^ n := by
      have hsq (x : ι → Bool) : a x ^ 2 = 1 / ((2 : ℝ) ^ n) ^ 2 := by
        dsimp only [a]; rw [div_pow, sq, chi_mul_self]
      rw [sum_congr rfl fun x _ => hsq x, sum_const, card_univ, Fintype.card_fun,
        Fintype.card_bool, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
      field_simp
      exact le_rfl
    have hexp : -(t ^ 2) / (2 * (1 / (2 : ℝ) ^ n)) = -(2 * (n : ℝ)) := by
      rw [ht2]
      field_simp
      ring
    simpa only [hfc, hexp] using dens_abs_sum_mul_signVal_ge_le a
      (by positivity : (0 : ℝ) < 1 / (2 : ℝ) ^ n) hva (by positivity : 0 ≤ t)
  have hsub :
      ({f : (ι → Bool) → Bool | ∃ S : Finset ι,
        t ≤ |fourierCoeff (fun x => signVal (f x)) S|} : Finset _) ⊆
      univ.biUnion fun S : Finset ι =>
        ({f : (ι → Bool) → Bool | t ≤ |fourierCoeff (fun x => signVal (f x)) S|} : Finset _) :=
    fun f hf => let ⟨S, hS⟩ := (mem_filter.mp hf).2
      mem_biUnion.mpr ⟨S, mem_univ S, mem_filter.mpr ⟨mem_univ f, hS⟩⟩
  have hbound : (2 : ℝ) ^ n * (2 * exp (-(2 * (n : ℝ)))) ≤ 1 / (2 : ℝ) ^ n := by
    have hn' : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 2 ≤ n)
    have hexp := exp_le_exp.mpr (by nlinarith [log_two_lt_d9] : (2 * (n : ℝ) + 1) * log 2 ≤ 2 * n)
    rw [add_mul, one_mul, exp_add, exp_log (by norm_num : (0 : ℝ) < 2),
      show (2 * (n : ℝ)) * log 2 = ((2 * n : ℕ) : ℝ) * log 2 by push_cast; ring,
      exp_natCast_mul, exp_log (by norm_num : (0 : ℝ) < 2), two_mul, pow_add] at hexp
    rw [exp_neg, le_div_iff₀ (by positivity)]
    field_simp
    linarith
  calc (dens ({f : (ι → Bool) → Bool | ∃ S : Finset ι,
          t ≤ |fourierCoeff (fun x => signVal (f x)) S|} : Finset _) : ℝ)
      ≤ ∑ S : Finset ι,
          (dens ({f : (ι → Bool) → Bool |
            t ≤ |fourierCoeff (fun x => signVal (f x)) S|} : Finset _) : ℝ) :=
        (NNRat.cast_le.mpr ((dens_le_dens hsub).trans dens_biUnion_le)).trans_eq
          (map_sum (NNRat.castHom ℝ) _ univ)
    _ ≤ ∑ _S : Finset ι, (2 * exp (-(2 * (n : ℝ)))) := sum_le_sum fun S _ => hsingle S
    _ = (2 : ℝ) ^ n * (2 * exp (-(2 * (n : ℝ)))) := by
        rw [sum_const, card_univ, Fintype.card_finset, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    _ ≤ 1 / (2 : ℝ) ^ n := hbound

end Cslib.BitString
