/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.BooleanAnalysis.DerandomizedBLR
public import CslibFrontier.Probability.Fooling
import CslibFrontier.Foundations.BooleanAnalysis.Affinity
import CslibFrontier.Foundations.BooleanAnalysis.SpectralNorm
import CslibFrontier.Foundations.Probability.FourierFooling
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Sharpened small-bias fooling and derandomized BLR bounds

Because the bias of any distribution at the empty set is `1`, the constant Fourier coefficient
cancels before applying the `ε`-bias bound: an `ε`-biased distribution fools any real function `f`
up to `(‖f̂‖₁ - |f̂(∅)|) ε` (`Cslib.Probability.fools_nonempty_L1_of_isSmallBias` in
`CslibFrontier/Foundations/Probability/FourierFooling.lean`), and consequently fools `f²` up to
`(‖f̂‖₁² - ‖f‖₂²) ε` (`BitString.IsSmallBias.fools_sq_sub_expect_sq`, with no separate `0 ≤ ε`
hypothesis) [O'Donnell, Exercise 6.32(a)][ODonnell2014].

Applying the sharpened square bound to `G = F ∗ F` in the proof of Theorem 6.44 improves the
soundness of the derandomized BLR test from `θ² - ε ≤ F̂(S)²` to `θ² - ε ≤ (1 - ε) F̂(S)²`
(`BitString.exists_sq_sub_le_one_sub_mul_fourierCoeff_sq_derandomizedBLR`),
and hence `√(θ² - ε) / √(1 - ε) ≤ |F̂(S)|` for `ε < 1`
(`BitString.exists_sqrt_div_sqrt_le_abs_fourierCoeff_of_le_derandomizedBLRAcceptance`)
[O'Donnell, Exercise 6.32(b)][ODonnell2014].

By contrast, while the first sentence of [O'Donnell, Exercise 6.33][ODonnell2014] restricts to
acceptance probability near `1`, its second ("Specifically") clause states without restricting `δ`
that acceptance probability `1 - δ` yields `∃ γ^*, |f̂(γ^*)| ≥ √(1 - 2δ - ε) / √(1 - ε)`. That
unrestricted clause is false even at `ε = 0` (the uniform distribution): on `Fin 4 → Bool`, the
function `f(x) = (weight x = 1 ∨ weight x = 4)` passes the uniform BLR test with probability
`83 / 128 = 1 - 45 / 128`, so `√(1 - 2δ) = √(19 / 64) = √19 / 8`, whereas every Fourier
coefficient of `signVal ∘ f` has magnitude at most `3 / 8` (`9 / 64 < 19 / 64`)
(`BitString.exists_counterexample_odonnell_exercise_6_33`), leaving the near-`1` (`δ → 0`) regime
untouched.

## Main results

* `Cslib.BitString.IsSmallBias.fools_sq_sub_expect_sq`: Exercise 6.32(a) (square bound; the linear
  bound is `Cslib.Probability.fools_nonempty_L1_of_isSmallBias`).
* `Cslib.BitString.exists_sq_sub_le_one_sub_mul_fourierCoeff_sq_derandomizedBLR`
  and `Cslib.BitString.exists_sqrt_div_sqrt_le_abs_fourierCoeff_of_le_derandomizedBLRAcceptance`:
  Exercise 6.32(b).
* `Cslib.BitString.exists_counterexample_odonnell_exercise_6_33`: formal refutation of the
  unrestricted "Specifically" clause of Exercise 6.33 at acceptance probability `83 / 128`.

## Usage

Open `Cslib.BitString`. All theorems reuse `Fools`, `IsSmallBias`, and `derandomizedBLRAcceptance`
from `CslibFrontier.Probability.Fooling` and
`CslibFrontier.Foundations.BooleanAnalysis.DerandomizedBLR`. No `0 ≤ ε` hypothesis is needed (on
nonempty `ι`, `IsSmallBias ε X` implies `0 ≤ ε`, while on empty `ι` both sides reduce to `0` or
`1 - ε`); the division form of Exercise 6.32(b) requires only `ε < 1` so `√(1 - ε) > 0`.

## References

* [R. O'Donnell, *Analysis of Boolean Functions*][ODonnell2014], §6.6, Exercises 6.32–6.33, p. 168.
-/

public section

namespace Cslib.BitString

open Finset Probability
open scoped BigOperators

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Exercise 6.32(a): Sharpened Corollary 6.39 -/

/-- **Sharpened Corollary 6.39** [O'Donnell, Exercise 6.32(a)][ODonnell2014]: an `ε`-biased
distribution `X` fools `f²` up to `(‖f̂‖₁² - ‖f‖₂²) ε`. -/
theorem IsSmallBias.fools_sq_sub_expect_sq {ε : ℝ} {X : PMF (ι → Bool)}
    (hX : IsSmallBias ε X) (f : (ι → Bool) → ℝ) :
    Fools X (((∑ S, |fourierCoeff f S|) ^ 2 - 𝔼 x, f x ^ 2) * ε) fun x => f x ^ 2 := by
  have hbase := fools_nonempty_L1_of_isSmallBias hX (fun x => f x ^ 2)
  rcases isEmpty_or_nonempty ι with hEmpty | hne
  · have huniv : (univ : Finset (Finset ι)) = {∅} := by
      ext S
      simp only [mem_univ, mem_singleton, true_iff, eq_empty_iff_forall_notMem]
      exact fun i _ => hEmpty.elim i
    have hcoeff : ∑ S, |fourierCoeff f S| = |fourierCoeff f ∅| := by
      rw [huniv, sum_singleton]
    have hsq : 𝔼 x, f x ^ 2 = fourierCoeff f ∅ ^ 2 := by
      rw [expect_sq_eq_sum_fourierCoeff_sq, huniv, sum_singleton]
    have hzero : ((∑ S, |fourierCoeff f S|) ^ 2 - 𝔼 x, f x ^ 2) * ε =
        ε * ∑ S ∈ (univ : Finset (Finset ι)).erase ∅, |fourierCoeff (fun x => f x ^ 2) S| := by
      rw [hcoeff, hsq, sq_abs, sub_self, zero_mul, huniv, erase_singleton, sum_empty, mul_zero]
    rwa [hzero]
  · obtain ⟨i₀⟩ := hne
    have hε : 0 ≤ ε := (abs_nonneg _).trans (hX {i₀} (singleton_nonempty i₀))
    rw [mul_comm, sum_erase_eq_sub (mem_univ ∅)] at hbase
    refine hbase.mono (mul_le_mul_of_nonneg_right ?_ hε)
    have hempty : |fourierCoeff (fun x => f x ^ 2) ∅| = 𝔼 x, f x ^ 2 := by
      rw [fourierCoeff_empty]
      exact abs_of_nonneg (expect_nonneg fun _ _ => sq_nonneg _)
    rw [hempty]
    exact sub_le_sub_right (sum_abs_fourierCoeff_sq_le_sq f) _

/-! ### Exercise 6.32(b): Sharpened Theorem 6.44 -/

/-- **Sharpened derandomized BLR soundness, spectral form**
[O'Donnell, Exercise 6.32(b)][ODonnell2014]: if `X` is `ε`-biased and accepts `f` with
probability `1 / 2 + θ / 2`, then `θ² - ε ≤ (1 - ε) F̂(S)²` for some `S`. -/
theorem exists_sq_sub_le_one_sub_mul_fourierCoeff_sq_derandomizedBLR
    {ε : ℝ} {X : PMF (ι → Bool)} (hX : IsSmallBias ε X) (f : (ι → Bool) → Bool) :
    ∃ S, (2 * derandomizedBLRAcceptance X f - 1) ^ 2 - ε ≤
      (1 - ε) * fourierCoeff (fun x => signVal (f x)) S ^ 2 := by
  set F : (ι → Bool) → ℝ := fun x => signVal (f x)
  set G := convolution F F
  obtain ⟨hcs, hnorm, hG4⟩ := derandomizedBLRAcceptance_spectral_bounds X f
  have hfool := hX.fools_sq_sub_expect_sq G
  rw [Fools, hnorm, one_pow, hG4] at hfool
  obtain ⟨S, hS⟩ := exists_sum_fourierCoeff_signVal_pow_four_le f
  refine ⟨S, ?_⟩
  have hbound : ∑ y, (X y).toReal * G y ^ 2 - ∑ T, fourierCoeff F T ^ 4 ≤
      (1 - ∑ T, fourierCoeff F T ^ 4) * ε := (abs_le.1 hfool).right
  rcases le_or_gt 0 (1 - ε) with h1m | h1m
  · have hmul : (1 - ε) * ∑ T, fourierCoeff F T ^ 4 ≤ (1 - ε) * fourierCoeff F S ^ 2 :=
      mul_le_mul_of_nonneg_left hS h1m
    linarith
  · have hFsq_le : fourierCoeff F S ^ 2 ≤ 1 := by
      rw [← sum_fourierCoeff_sq_signVal f]
      exact single_le_sum (fun _ _ => sq_nonneg _) (mem_univ S)
    have h0 : 0 ≤ derandomizedBLRAcceptance X f := by
      rw [derandomizedBLRAcceptance_def]
      exact expect_nonneg fun _ _ => sum_nonneg fun _ _ =>
        mul_nonneg ENNReal.toReal_nonneg (by split_ifs <;> norm_num)
    have h1 : derandomizedBLRAcceptance X f ≤ 1 := by
      rw [derandomizedBLRAcceptance_def]
      exact (expect_le_expect fun _ _ => (sum_le_sum fun _ _ =>
        mul_le_of_le_one_right ENNReal.toReal_nonneg (by split_ifs <;> norm_num)).trans_eq
          (Probability.PMF.sum_toReal X)).trans_eq (Fintype.expect_const _)
    nlinarith

/-- **Sharpened Theorem 6.44, correlation form** [O'Donnell, Exercise 6.32(b)][ODonnell2014]: if `X`
is `ε`-biased with `ε < 1` and `|θ| ≤ |2 * derandomizedBLRAcceptance X f - 1|`, then some
Fourier coefficient of `signVal ∘ f` satisfies `√(θ² - ε) / √(1 - ε) ≤ |F̂(S)|`. -/
theorem exists_sqrt_div_sqrt_le_abs_fourierCoeff_of_le_derandomizedBLRAcceptance {ε θ : ℝ}
    (hε₁ : ε < 1) {X : PMF (ι → Bool)} (hX : IsSmallBias ε X)
    {f : (ι → Bool) → Bool} (h : |θ| ≤ |2 * derandomizedBLRAcceptance X f - 1|) :
    ∃ S, Real.sqrt (θ ^ 2 - ε) / Real.sqrt (1 - ε) ≤
      |fourierCoeff (fun x => signVal (f x)) S| := by
  obtain ⟨S, hS⟩ := exists_sq_sub_le_one_sub_mul_fourierCoeff_sq_derandomizedBLR hX f
  refine ⟨S, ?_⟩
  have h1m : 0 < 1 - ε := sub_pos.2 hε₁
  have hsq : θ ^ 2 - ε ≤ (1 - ε) * fourierCoeff (fun x => signVal (f x)) S ^ 2 := by
    have hθsq : θ ^ 2 ≤ (2 * derandomizedBLRAcceptance X f - 1) ^ 2 := sq_le_sq.2 h
    linarith
  rw [div_le_iff₀ (Real.sqrt_pos.2 h1m), Real.sqrt_le_iff]
  refine ⟨mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _), ?_⟩
  rw [mul_pow, sq_abs, Real.sq_sqrt h1m.le, mul_comm]
  exact hsq

/-! ### Exercise 6.33: Formal counterexample to the printed bound -/

/-- Counterexample function for O'Donnell Exercise 6.33: true on inputs of Hamming weight `1` or
`4` in `Fin 4 → Bool`. -/
private def ex633Fun (x : Fin 4 → Bool) : Bool :=
  decide (weight x = 1 ∨ weight x = 4)

/-- Integer-scaled Fourier sum `16 · F̂(S)` of `ex633Fun`. -/
private def ex633CoeffInt (S : Finset (Fin 4)) : ℤ :=
  ∑ x : Fin 4 → Bool, (if ex633Fun x then (-1 : ℤ) else 1) * chi ℤ S x

private theorem fourierCoeff_ex633Fun (S : Finset (Fin 4)) :
    fourierCoeff (fun x => signVal (ex633Fun x)) S = (ex633CoeffInt S : ℝ) / 16 := by
  rw [fourierCoeff, Fintype.expect_eq_sum_div_card]
  have hcard : (Fintype.card (Fin 4 → Bool) : ℝ) = 16 := by norm_num
  rw [hcard, ex633CoeffInt]
  congr 1
  push_cast
  refine sum_congr rfl fun x _ => ?_
  have hsign : signVal (ex633Fun x) = if ex633Fun x then (-1 : ℝ) else 1 := by
    cases ex633Fun x <;> norm_num
  have hchi : ((chi ℤ S x : ℤ) : ℝ) = chi ℝ S x := by
    simp only [chi, Int.cast_prod, Int.cast_pow, Int.cast_neg, Int.cast_one]
  rw [hsign, hchi]

/-- **Formal counterexample to O'Donnell Exercise 6.33**
[O'Donnell, Exercise 6.33][ODonnell2014]: on `Fin 4 → Bool`, with the uniform (`0`-biased)
distribution `X`, the symmetric function `f(x) = (weight x = 1 ∨ weight x = 4)` passes the
derandomized BLR test with probability `1 - 45 / 128`, yet every Fourier coefficient of
`signVal ∘ f` has magnitude at most `3 / 8 < √(19 / 64) = √(1 - 2 · (45 / 128) - 0) / √(1 - 0)`.
-/
theorem exists_counterexample_odonnell_exercise_6_33 :
    ∃ (f : (Fin 4 → Bool) → Bool) (X : PMF (Fin 4 → Bool)),
      IsSmallBias 0 X ∧
        derandomizedBLRAcceptance X f = 1 - 45 / 128 ∧
        ∀ S : Finset (Fin 4),
          |fourierCoeff (fun x => signVal (f x)) S| <
            Real.sqrt (1 - 2 * (45 / 128 : ℝ) - 0) / Real.sqrt (1 - 0) := by
  refine ⟨ex633Fun, PMF.uniformOfFintype (Fin 4 → Bool), isSmallBias_uniformOfFintype, ?_, ?_⟩
  · rw [derandomizedBLRAcceptance_uniformOfFintype, blrAcceptance_eq_sum_fourierCoeff_pow_three]
    simp_rw [fourierCoeff_ex633Fun, div_pow, ← sum_div]
    have hsum_int : ∑ S : Finset (Fin 4), ex633CoeffInt S ^ 3 = 1216 := by decide
    have hsum_real : ∑ S : Finset (Fin 4), (ex633CoeffInt S : ℝ) ^ 3 = 1216 := by
      exact_mod_cast hsum_int
    rw [hsum_real]
    norm_num
  · intro S
    have hle_int : |ex633CoeffInt S| ≤ 6 := by
      revert S
      decide
    have hle_real : |(ex633CoeffInt S : ℝ)| ≤ 6 := by exact_mod_cast hle_int
    rw [fourierCoeff_ex633Fun, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 16),
      show (1 - 0 : ℝ) = 1 by norm_num, Real.sqrt_one, div_one,
      show (1 - 2 * (45 / 128 : ℝ) - 0) = 19 / 64 by norm_num]
    have hlt_sq : (|(ex633CoeffInt S : ℝ)| / 16) ^ 2 < 19 / 64 := by
      have h1 : |(ex633CoeffInt S : ℝ)| / 16 ≤ 3 / 8 := by linarith
      have h0 : 0 ≤ |(ex633CoeffInt S : ℝ)| / 16 := by positivity
      nlinarith
    exact Real.lt_sqrt_of_sq_lt hlt_sq

end Cslib.BitString
