/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.BooleanAnalysis.Peres
public import CslibFrontier.Foundations.BooleanAnalysis.StableInfluence
public import Mathlib.Analysis.Complex.Exponential
import CslibFrontier.Foundations.Analysis.SpecialFunctions.ExpBounds
import CslibFrontier.Foundations.BooleanAnalysis.Concentration
import CslibFrontier.Foundations.BooleanAnalysis.NoiseSensitivityInfluence
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Derivative and converse bounds for PTF noise sensitivity

This module formalizes [O'Donnell, Exercises 5.39 and 5.40][ODonnell2014] on the noise sensitivity
of linear and polynomial threshold functions.

1. **Derivative bound for LTF noise sensitivity (Exercise 5.39).** Since
   `NS_δ[f] = (1 - Stab_{1 - 2 δ}[F]) / 2`, the derivative of `δ ↦ NS_δ[f]` is the total stable
   influence `I^{(1 - 2 δ)}[F]` (`BitString.hasDerivAt_noiseSensitivity`). Following the book's
   hint, any real function whose Fourier tails satisfy `W^{≥k}[f] ≤ C / √k` for all `k ≥ 1`
   satisfies the low-degree influence bound `∑_{|S| ≤ k₀} |S| f̂(S) ^ 2 ≤ 2 C √k₀` and hence
   `I^{(1 - 2 δ)}[f] ≤ (3 √2 / 2) C / √δ` for `0 < δ ≤ 1 / 2`
   (`BitString.totalStableInfluence_le_of_sum_fourierCoeff_sq_ge_le`), by splitting at
   `k₀ = ⌊(2 δ)⁻¹⌋₊` and applying `natCast_mul_mul_pow_le_one` above `k₀`. Combining
   Proposition 3.3 with Peres's theorem gives `W^{≥k}[f] ≤ 3 √(3 / 2) / √k` for every linear
   threshold function `f` (`BitString.IsPTF.sum_fourierCoeff_sq_ge_le`), yielding
   `(d/dδ) NS_δ[f] ≤ 8 / √δ` for `0 < δ ≤ 1 / 2` (`BitString.IsPTF.deriv_noiseSensitivity_le`).

2. **Necessity of total influence bounds for PTF noise sensitivity (Exercise 5.40).** For every
   Boolean function `f` on any finite cube of `n` bits, concavity of `m ↦ 1 - (1 - 2 / n) ^ m`
   implies `I[f] ≤ (2 / (1 - e⁻²)) n NS_{1 / n}[f] ≤ 3 n NS_{1 / n}[f]`
   (`BitString.totalInfluence_le_mul_noiseSensitivity_inv`,
   `BitString.totalInfluence_le_three_mul_card_mul_noiseSensitivity_inv`). Pairing this converse
   with Theorem 5.35 (`noiseSensitivity_le_div_of_comp_add_comp_mem`) shows that any class `B`
   closed under variable negation, identification, and dummy variables is uniformly noise-stable
   iff `I[f] = o(n)` uniformly over `B n`
   (`BitString.isUniformlyNoiseStable_iff_exists_tendsto_totalInfluence_div`), in particular for
   degree-`k` PTFs (`BitString.isUniformlyNoiseStable_isPTF_iff`), and that
   `NS_δ[f] ≤ O(k √δ)` for all degree-`k` PTFs iff `I[f] ≤ O(k √n)` for all degree-`k` PTFs
   (`BitString.exists_isPTF_noiseSensitivity_le_mul_sqrt_iff`).

## Main results

* `Cslib.BitString.hasDerivAt_noiseSensitivity`: `d/dδ NS_δ[f] = I^{(1 - 2 δ)}[f]`.
* `Cslib.BitString.totalStableInfluence_le_of_sum_fourierCoeff_sq_ge_le`:
  `W^{≥k}[f] ≤ C / √k` implies `I^{(1 - 2 δ)}[f] ≤ (3 √2 / 2) C / √δ`.
* `Cslib.BitString.IsPTF.sum_fourierCoeff_sq_ge_le`: `W^{≥k}[f] ≤ 3 √(3 / 2) / √k` for LTFs.
* `Cslib.BitString.IsPTF.deriv_noiseSensitivity_le`: Exercise 5.39, `d/dδ NS_δ[f] ≤ 8 / √δ` for
  every LTF and `0 < δ ≤ 1 / 2`.
* `Cslib.BitString.totalInfluence_le_mul_noiseSensitivity_inv`,
  `Cslib.BitString.totalInfluence_le_three_mul_card_mul_noiseSensitivity_inv`: quantitative
  converse `I[f] ≤ (2 / (1 - e⁻²)) n NS_{1 / n}[f] ≤ 3 n NS_{1 / n}[f]`.
* `Cslib.BitString.isUniformlyNoiseStable_iff_exists_tendsto_totalInfluence_div`,
  `Cslib.BitString.isUniformlyNoiseStable_isPTF_iff`: Exercise 5.40, uniform noise stability iff
  `I[f] = o(n)`.
* `Cslib.BitString.exists_isPTF_noiseSensitivity_le_mul_sqrt_iff`: Exercise 5.40,
  `NS_δ[f] ≤ O(k √δ)` iff `I[f] ≤ O(k √n)` for degree-`k` PTFs.

## References

* [R. O'Donnell, *Analysis of Boolean Functions*][ODonnell2014], §5.6, Exercises 5.39 and 5.40,
  p. 139.
-/

public section

namespace Cslib.BitString

open Finset Filter Topology
open scoped BigOperators

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Exercise 5.39: Derivative bound on LTF noise sensitivity -/

/-- **Derivative of noise sensitivity**: for every Boolean function `f` and every `δ : ℝ`,
`d/dδ NS_δ[f] = I^{(1 - 2 δ)}[f]`. -/
theorem hasDerivAt_noiseSensitivity (f : (ι → Bool) → Bool) (δ : ℝ) :
    HasDerivAt (fun r => noiseSensitivity r f)
      (totalStableInfluence (1 - 2 * δ) fun x => signVal (f x)) δ := by
  have hfun : (fun r => noiseSensitivity r f) =
      fun r => 1 / 2 - 1 / 2 * noiseStability (1 - 2 * r) fun x => signVal (f x) :=
    funext fun r => noiseSensitivity_eq_noiseStability r f
  rw [hfun]
  have hlin : HasDerivAt (fun r : ℝ => 1 - 2 * r) (-2) δ := by
    simpa only [mul_one] using ((hasDerivAt_id' δ).const_mul 2).const_sub 1
  have hcomp : HasDerivAt (fun r => noiseStability (1 - 2 * r) fun x => signVal (f x))
      ((totalStableInfluence (1 - 2 * δ) fun x => signVal (f x)) * (-2)) δ :=
    HasDerivAt.comp (h₂ := fun r => noiseStability r fun x => signVal (f x)) δ
      (hasDerivAt_noiseStability (fun x => signVal (f x)) (1 - 2 * δ)) hlin
  have hfull := (hcomp.const_mul (1 / 2)).const_sub (1 / 2)
  convert hfull using 1
  ring

/-- **Low-degree influence bound from `O(1 / √k)` Fourier tails**: if
`W^{≥k}[f] ≤ C / √k` for all `k ≥ 1`, then `∑_{|S| ≤ k₀} |S| f̂(S) ^ 2 ≤ 2 C √k₀`. -/
private theorem sum_filter_card_le_mul_fourierCoeff_sq_le {f : (ι → Bool) → ℝ} {C : ℝ}
    (k₀ : ℕ) (hW : ∀ k : ℕ, 1 ≤ k → ∑ S with k ≤ #S, fourierCoeff f S ^ 2 ≤ C / √(k : ℝ)) :
    ∑ S with #S ≤ k₀, (#S : ℝ) * fourierCoeff f S ^ 2 ≤ 2 * C * √(k₀ : ℝ) := by
  have hC : 0 ≤ C := by
    have h1 := hW 1 le_rfl
    simp only [Nat.cast_one, Real.sqrt_one, div_one] at h1
    exact (sum_nonneg fun _ _ => sq_nonneg _).trans h1
  have hstep (j : ℕ) : (1 : ℝ) / √((j + 1 : ℕ) : ℝ) ≤ 2 * √((j + 1 : ℕ) : ℝ) - 2 * √(j : ℝ) := by
    have hpos : 0 < √((j + 1 : ℕ) : ℝ) := Real.sqrt_pos.2 (by positivity)
    have hle : √(j : ℝ) ≤ √((j + 1 : ℕ) : ℝ) := Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_succ j)
    have hsq1 : √((j + 1 : ℕ) : ℝ) ^ 2 = (j : ℝ) + 1 := by
      rw [Real.sq_sqrt (by positivity), Nat.cast_add, Nat.cast_one]
    have hsq0 : √(j : ℝ) ^ 2 = (j : ℝ) := Real.sq_sqrt (by positivity)
    rw [div_le_iff₀ hpos]
    nlinarith
  have hcard (S : Finset ι) (hS : #S ≤ k₀) :
      (#S : ℝ) = ∑ j ∈ range k₀, if j + 1 ≤ #S then (1 : ℝ) else 0 := by
    rw [sum_boole]
    have hfilt : (range k₀).filter (fun j => j + 1 ≤ #S) = range #S := by
      ext j
      simp only [mem_filter, mem_range]
      omega
    rw [hfilt, card_range]
  calc ∑ S with #S ≤ k₀, (#S : ℝ) * fourierCoeff f S ^ 2
      = ∑ S with #S ≤ k₀, ∑ j ∈ range k₀, if j + 1 ≤ #S then fourierCoeff f S ^ 2 else 0 :=
        sum_congr rfl fun S hS => by
          rw [hcard S (mem_filter.1 hS).2, sum_mul]
          exact sum_congr rfl fun j _ => by split_ifs <;> ring
    _ = ∑ j ∈ range k₀, ∑ S with #S ≤ k₀ ∧ j + 1 ≤ #S, fourierCoeff f S ^ 2 := by
        rw [sum_comm]
        exact sum_congr rfl fun j _ => by rw [← sum_filter, filter_filter]
    _ ≤ ∑ j ∈ range k₀, ∑ S with j + 1 ≤ #S, fourierCoeff f S ^ 2 :=
        sum_le_sum fun j _ => sum_le_sum_of_subset_of_nonneg
          (fun S hS => mem_filter.2 ⟨mem_univ S, (mem_filter.1 hS).2.2⟩) fun _ _ _ => sq_nonneg _
    _ ≤ ∑ j ∈ range k₀, C / √((j + 1 : ℕ) : ℝ) :=
        sum_le_sum fun j _ => hW (j + 1) (Nat.succ_pos j)
    _ = C * ∑ j ∈ range k₀, (1 : ℝ) / √((j + 1 : ℕ) : ℝ) := by
        rw [mul_sum]
        exact sum_congr rfl fun j _ => by ring
    _ ≤ C * ∑ j ∈ range k₀, (2 * √((j + 1 : ℕ) : ℝ) - 2 * √(j : ℝ)) :=
        mul_le_mul_of_nonneg_left (sum_le_sum fun j _ => hstep j) hC
    _ = 2 * C * √(k₀ : ℝ) := by
        rw [sum_range_sub (fun j => 2 * √(j : ℝ)) k₀, Nat.cast_zero, Real.sqrt_zero, mul_zero,
          sub_zero]
        ring

/-- **Tail-to-derivative bound** [O'Donnell, Exercise 5.39 hint][ODonnell2014]: if a real function
`f` has Fourier tails `W^{≥k}[f] ≤ C / √k` for every `k ≥ 1`, then for every `0 < δ ≤ 1 / 2`,
`I^{(1 - 2 δ)}[f] ≤ (3 √2 / 2) C / √δ`. -/
theorem totalStableInfluence_le_of_sum_fourierCoeff_sq_ge_le {f : (ι → Bool) → ℝ} {C δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2)
    (hW : ∀ k : ℕ, 1 ≤ k → ∑ S with k ≤ #S, fourierCoeff f S ^ 2 ≤ C / √(k : ℝ)) :
    totalStableInfluence (1 - 2 * δ) f ≤ 3 * √2 / 2 * C / √δ := by
  have hC : 0 ≤ C := by
    have h1 := hW 1 le_rfl
    simp only [Nat.cast_one, Real.sqrt_one, div_one] at h1
    exact (sum_nonneg fun _ _ => sq_nonneg _).trans h1
  set r := 1 - 2 * δ
  set k₀ := ⌊(2 * δ)⁻¹⌋₊
  have hr0 : 0 ≤ r := by linarith
  have hr1 : r ≤ 1 := by linarith
  have hsqrt_inv : √((2 * δ)⁻¹) = √2 / (2 * √δ) := by
    rw [Real.sqrt_inv, Real.sqrt_mul (by norm_num), mul_inv]
    have hsq2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hne2 : √2 ≠ 0 := by positivity
    field_simp
    nlinarith
  have hlow : ∑ S with #S ≤ k₀, (#S : ℝ) * r ^ (#S - 1) * fourierCoeff f S ^ 2 ≤ √2 * C / √δ := by
    have h2 : √(k₀ : ℝ) ≤ √((2 * δ)⁻¹) := Real.sqrt_le_sqrt (Nat.floor_le (by positivity))
    calc ∑ S with #S ≤ k₀, (#S : ℝ) * r ^ (#S - 1) * fourierCoeff f S ^ 2
        ≤ ∑ S with #S ≤ k₀, (#S : ℝ) * fourierCoeff f S ^ 2 :=
          sum_le_sum fun S _ => mul_le_mul_of_nonneg_right
            (mul_le_of_le_one_right (Nat.cast_nonneg _) (pow_le_one₀ hr0 hr1)) (sq_nonneg _)
      _ ≤ 2 * C * √(k₀ : ℝ) := sum_filter_card_le_mul_fourierCoeff_sq_le k₀ hW
      _ ≤ 2 * C * (√2 / (2 * √δ)) := by
          rw [← hsqrt_inv]
          exact mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = √2 * C / √δ := by ring
  have hterm (m : ℕ) : (m : ℝ) * r ^ (m - 1) ≤ (2 * δ)⁻¹ := by
    rw [← one_div, le_div_iff₀ (by positivity)]
    have := natCast_mul_mul_pow_le_one (δ := 2 * δ) (by linarith) m
    linarith
  have hhigh : ∑ S with ¬#S ≤ k₀, (#S : ℝ) * r ^ (#S - 1) * fourierCoeff f S ^ 2 ≤
      √2 / 2 * C / √δ := by
    have hfilt : (univ.filter fun S : Finset ι => ¬#S ≤ k₀) =
        univ.filter fun S : Finset ι => k₀ + 1 ≤ #S := by
      ext S
      simp only [mem_filter, mem_univ, true_and, not_le, Nat.succ_le_iff]
    rw [hfilt]
    have hsqrt_le : √((2 * δ)⁻¹) ≤ √((k₀ + 1 : ℕ) : ℝ) :=
      Real.sqrt_le_sqrt (by exact_mod_cast (Nat.lt_floor_add_one (2 * δ)⁻¹).le)
    calc ∑ S with k₀ + 1 ≤ #S, (#S : ℝ) * r ^ (#S - 1) * fourierCoeff f S ^ 2
        ≤ (2 * δ)⁻¹ * ∑ S with k₀ + 1 ≤ #S, fourierCoeff f S ^ 2 := by
          rw [mul_sum]
          exact sum_le_sum fun S _ => mul_le_mul_of_nonneg_right (hterm #S) (sq_nonneg _)
      _ ≤ (2 * δ)⁻¹ * (C / √((k₀ + 1 : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left (hW (k₀ + 1) (Nat.succ_pos k₀)) (by positivity)
      _ ≤ (2 * δ)⁻¹ * (C / √((2 * δ)⁻¹)) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hC (by positivity) hsqrt_le)
            (by positivity)
      _ = C * √((2 * δ)⁻¹) := by
          rw [← mul_div_assoc, mul_comm _ C, mul_div_assoc, Real.div_sqrt]
      _ = √2 / 2 * C / √δ := by
          rw [hsqrt_inv]
          ring
  rw [totalStableInfluence_eq_sum,
    ← sum_filter_add_sum_filter_not univ (fun S : Finset ι => #S ≤ k₀)]
  calc _ ≤ √2 * C / √δ + √2 / 2 * C / √δ := add_le_add hlow hhigh
    _ = 3 * √2 / 2 * C / √δ := by ring

/-- **Peres Fourier-tail corollary for LTFs** [O'Donnell, Exercise 5.39 hint][ODonnell2014]: every
linear threshold function `f` satisfies `W^{≥k}[f] ≤ 3 √(3 / 2) / √k` for all `k ≥ 1`. -/
theorem IsPTF.sum_fourierCoeff_sq_ge_le {f : (ι → Bool) → Bool} (hf : IsPTF 1 f)
    {k : ℕ} (hk : 1 ≤ k) :
    ∑ S with k ≤ #S, fourierCoeff (fun x => signVal (f x)) S ^ 2 ≤ 3 * √(3 / 2) / √(k : ℝ) := by
  rcases Nat.eq_or_lt_of_le hk with rfl | hk2
  · have hsum : ∑ S with 1 ≤ #S, fourierCoeff (fun x => signVal (f x)) S ^ 2 ≤ 1 := by
      rw [← sum_fourierCoeff_sq_signVal f]
      exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => sq_nonneg _
    have hconst : (1 : ℝ) ≤ 3 * √(3 / 2) := by
      have : (1 : ℝ) ≤ √(3 / 2) := Real.sqrt_one ▸ Real.sqrt_le_sqrt (by norm_num)
      linarith
    simpa only [Nat.cast_one, Real.sqrt_one, div_one] using hsum.trans hconst
  · have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
    have hδ1 : (k : ℝ)⁻¹ ≤ 1 / 2 := by
      rw [inv_le_comm₀ hk_pos (by norm_num)]
      cast_linarith
    have hfilt : (univ.filter fun S : Finset ι => k ≤ #S) =
        univ.filter fun S : Finset ι => k - 1 < #S := by
      ext S
      simp only [mem_filter, mem_univ, true_and]
      omega
    rw [hfilt]
    have ht : (1 : ℝ) ≤ (k : ℝ)⁻¹ * (((k - 1 : ℕ) : ℝ) + 1) := by
      rw [show ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) by exact_mod_cast Nat.sub_add_cancel hk,
        inv_mul_cancel₀ hk_pos.ne']
    calc ∑ S with k - 1 < #S, fourierCoeff (fun x => signVal (f x)) S ^ 2
        ≤ 3 * noiseSensitivity (k : ℝ)⁻¹ f :=
          sum_fourierCoeff_sq_le_three_mul_noiseSensitivity hδ1 ht f
      _ ≤ 3 * (√(3 / 2) * √((k : ℝ)⁻¹)) :=
          mul_le_mul_of_nonneg_left
            (hf.noiseSensitivity_le_sqrt_three_div_two_mul (by positivity) hδ1) (by norm_num)
      _ = 3 * √(3 / 2) / √(k : ℝ) := by rw [Real.sqrt_inv, ← mul_assoc, ← div_eq_mul_inv]

/-- **Exercise 5.39** [ODonnell2014]: every linear threshold function `f` satisfies
`d/dδ NS_δ[f] ≤ 8 / √δ` for `0 < δ ≤ 1 / 2`. -/
theorem IsPTF.deriv_noiseSensitivity_le {f : (ι → Bool) → Bool} (hf : IsPTF 1 f)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) :
    deriv (fun r => noiseSensitivity r f) δ ≤ 8 / √δ := by
  rw [(hasDerivAt_noiseSensitivity f δ).deriv]
  have h1 := totalStableInfluence_le_of_sum_fourierCoeff_sq_ge_le (f := fun x => signVal (f x))
    hδ0 hδ1 fun k hk => hf.sum_fourierCoeff_sq_ge_le hk
  have hconst : 3 * √2 / 2 * (3 * √(3 / 2)) ≤ 8 := by
    have hsq2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hsq32 : √(3 / 2) ^ 2 = 3 / 2 := Real.sq_sqrt (by norm_num)
    have hprod_sq : (3 * √2 / 2 * (3 * √(3 / 2))) ^ 2 ≤ 8 ^ 2 := by nlinarith
    nlinarith [mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3) (Real.sqrt_nonneg 2))
      (Real.sqrt_nonneg (3 / 2))]
  exact h1.trans (div_le_div_of_nonneg_right hconst (Real.sqrt_nonneg δ))

/-! ### Exercise 5.40: Necessity of total influence bounds for PTF noise sensitivity -/

/-- On a `1`-bit cube, `NS_δ[f] = δ · I[f]` for every `δ : ℝ`. -/
private theorem noiseSensitivity_of_card_eq_one (hcard : Fintype.card ι = 1) (δ : ℝ)
    (f : (ι → Bool) → Bool) :
    noiseSensitivity δ f = δ * totalInfluence (fun x => signVal (f x)) := by
  rw [noiseSensitivity_eq_sum, totalInfluence_eq_sum_card_mul_fourierCoeff_sq, mul_sum]
  refine sum_congr rfl fun S _ => ?_
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 (by simpa [hcard] using card_le_univ S) with h | h
  · simp [h]
  · simp only [h, pow_one, Nat.cast_one, one_mul]
    ring

/-- Concavity inequality `m (1 - r ^ n) ≤ n (1 - r ^ m)` for `0 ≤ r ≤ 1` and `m ≤ n`. -/
private theorem mul_one_sub_pow_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) {m n : ℕ} (hmn : m ≤ n) :
    (m : ℝ) * (1 - r ^ n) ≤ (n : ℝ) * (1 - r ^ m) := by
  have hup : ∑ j ∈ Ico m n, r ^ j ≤ ((n - m : ℕ) : ℝ) * r ^ m := by
    simpa only [sum_const, Nat.card_Ico, nsmul_eq_mul] using
      sum_le_sum fun j hj => pow_le_pow_of_le_one hr0 hr1 (mem_Ico.1 hj).1
  have hlo : (m : ℝ) * r ^ m ≤ ∑ j ∈ range m, r ^ j := by
    simpa only [sum_const, card_range, nsmul_eq_mul] using
      sum_le_sum fun j hj => pow_le_pow_of_le_one hr0 hr1 (mem_range.1 hj).le
  have hm1 := mul_le_mul_of_nonneg_left hup (Nat.cast_nonneg (α := ℝ) m)
  have hm2 := mul_le_mul_of_nonneg_left hlo (Nat.cast_nonneg (α := ℝ) (n - m))
  rw [Nat.cast_sub hmn] at hm1 hm2
  have hsum : (m : ℝ) * ∑ j ∈ range n, r ^ j ≤ (n : ℝ) * ∑ j ∈ range m, r ^ j := by
    rw [← sum_range_add_sum_Ico _ hmn]
    linarith
  have hg (k : ℕ) : (∑ j ∈ range k, r ^ j) * (1 - r) = 1 - r ^ k := by
    linarith [geom_sum_mul_neg r k]
  simpa only [mul_assoc, hg] using mul_le_mul_of_nonneg_right hsum (sub_nonneg.2 hr1)

/-- **Quantitative converse (sharp constant)** [O'Donnell, Exercise 5.40][ODonnell2014]: for every
Boolean function `f` on any finite cube of `n` bits,
`I[f] ≤ (2 / (1 - e⁻²)) n NS_{1 / n}[f]`. -/
theorem totalInfluence_le_mul_noiseSensitivity_inv (f : (ι → Bool) → Bool) :
    totalInfluence (fun x => signVal (f x)) ≤
      2 / (1 - Real.exp (-2)) * (Fintype.card ι : ℝ) *
        noiseSensitivity (Fintype.card ι : ℝ)⁻¹ f := by
  have h1e_pos : 0 < 1 - Real.exp (-2) := by linarith [Real.exp_neg_two_le_one_third]
  rcases hn : Fintype.card ι with _ | _ | n
  · have : IsEmpty ι := Fintype.card_eq_zero_iff.mp hn
    simp [totalInfluence]
  · rw [Nat.cast_one, inv_one, mul_one, noiseSensitivity_of_card_eq_one hn, one_mul]
    have hge1 : (1 : ℝ) ≤ 2 / (1 - Real.exp (-2)) := by
      rw [one_le_div h1e_pos]
      linarith [Real.exp_pos (-2 : ℝ)]
    exact le_mul_of_one_le_left (totalInfluence_nonneg _) hge1
  · set m := n + 2
    have hm_pos : (0 : ℝ) < m := by positivity
    set r := 1 - 2 * (m : ℝ)⁻¹
    have h2_inv : 2 * (m : ℝ)⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one hm_pos]
      exact_mod_cast Nat.le_add_left 2 n
    have hr0 : 0 ≤ r := by linarith
    have hr1 : r ≤ 1 := by
      have : 0 ≤ 2 * (m : ℝ)⁻¹ := by positivity
      linarith
    have hexp : r ^ m ≤ Real.exp (-2) := by
      have hmul2 : (m : ℝ) * (2 * (m : ℝ)⁻¹) = 2 := by field_simp
      simpa [r, hmul2] using Real.one_sub_pow_le_exp h2_inv (le_of_eq hmul2.symm)
    rw [show 2 / (1 - Real.exp (-2)) * (m : ℝ) * noiseSensitivity (m : ℝ)⁻¹ f =
        (2 * (m : ℝ) * noiseSensitivity (m : ℝ)⁻¹ f) / (1 - Real.exp (-2)) by ring,
      le_div_iff₀ h1e_pos, totalInfluence_eq_sum_card_mul_fourierCoeff_sq, noiseSensitivity_eq_sum,
      sum_mul, mul_sum]
    refine sum_le_sum fun S _ => ?_
    have hcard_mul : (#S : ℝ) * (1 - Real.exp (-2)) ≤ (m : ℝ) * (1 - r ^ #S) :=
      (mul_le_mul_of_nonneg_left (sub_le_sub_left hexp 1) (Nat.cast_nonneg _)).trans
        (mul_one_sub_pow_le hr0 hr1 (hn ▸ card_le_univ S))
    calc (#S : ℝ) * fourierCoeff (fun x => signVal (f x)) S ^ 2 * (1 - Real.exp (-2))
        = (#S : ℝ) * (1 - Real.exp (-2)) * fourierCoeff (fun x => signVal (f x)) S ^ 2 := by ring
      _ ≤ (m : ℝ) * (1 - r ^ #S) * fourierCoeff (fun x => signVal (f x)) S ^ 2 :=
          mul_le_mul_of_nonneg_right hcard_mul (sq_nonneg _)
      _ = 2 * (m : ℝ) * ((1 - (1 - 2 * (m : ℝ)⁻¹) ^ #S) / 2 *
            fourierCoeff (fun x => signVal (f x)) S ^ 2) := by ring

/-- **Quantitative converse (clean constant `3`)** [O'Donnell, Exercise 5.40][ODonnell2014]: for
every Boolean function `f` on any finite cube of `n` bits, `I[f] ≤ 3 n NS_{1 / n}[f]`. -/
theorem totalInfluence_le_three_mul_card_mul_noiseSensitivity_inv (f : (ι → Bool) → Bool) :
    totalInfluence (fun x => signVal (f x)) ≤
      3 * (Fintype.card ι : ℝ) * noiseSensitivity (Fintype.card ι : ℝ)⁻¹ f := by
  have h3 : 2 / (1 - Real.exp (-2)) ≤ 3 := by
    rw [div_le_iff₀ (by linarith [Real.exp_neg_two_le_one_third])]
    linarith [Real.exp_neg_two_le_one_third]
  have hNS0 : 0 ≤ noiseSensitivity (Fintype.card ι : ℝ)⁻¹ f := by
    rcases hn : Fintype.card ι with _ | n
    · simp
    · exact (noiseSensitivity_mem_Icc (by positivity)
        (inv_le_one_of_one_le₀ (by exact_mod_cast Nat.succ_pos n)) f).1
  exact (totalInfluence_le_mul_noiseSensitivity_inv f).trans (by gcongr)

/-- **Uniform noise stability iff `I[f] = o(n)`** [O'Donnell, Exercise 5.40][ODonnell2014]: any
class `B` of Boolean functions closed under variable negation, identification, and dummy variables
is uniformly noise-stable if and only if `I[f] ≤ α(n) n` for some `α(n) → 0`. -/
theorem isUniformlyNoiseStable_iff_exists_tendsto_totalInfluence_div
    {B : ∀ n : ℕ, ((Fin n → Bool) → Bool) → Prop}
    (hB : ∀ {n m : ℕ} {f : (Fin n → Bool) → Bool} (z : Fin n → Bool) (π : Fin n → Fin m),
      B n f → B m fun w => f (z + fun i => w (π i))) :
    IsUniformlyNoiseStable B ↔
      ∃ α : ℕ → ℝ, Tendsto α atTop (𝓝 0) ∧
        ∀ n (f : (Fin n → Bool) → Bool), B n f →
          totalInfluence (fun x => signVal (f x)) ≤ α n * n := by
  constructor
  · rintro ⟨ε, hε, hbound⟩
    refine ⟨fun n => if n < 2 then 1 else 3 * ε (n : ℝ)⁻¹, ?_, fun n f hf => ?_⟩
    · have hinv : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝[>] 0) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
          (eventually_atTop.2 ⟨1, fun n hn => Set.mem_Ioi.2 (by positivity)⟩)
      have h3ε : Tendsto (fun n : ℕ => 3 * ε (n : ℝ)⁻¹) atTop (𝓝 0) := by
        simpa only [Function.comp_def, mul_zero] using (hε.comp hinv).const_mul 3
      exact h3ε.congr' (eventually_atTop.2 ⟨2, fun n hn => by simp [not_lt.2 hn]⟩)
    · dsimp only
      by_cases hn : n < 2
      · rw [ite_eq_left hn, one_mul]
        calc totalInfluence (fun x => signVal (f x))
            ≤ ∑ _i : Fin n, (1 : ℝ) := sum_le_sum fun i _ => influence_signVal_le_one f i
          _ = n := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      · rw [ite_eq_right hn]
        have hn_pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
        have hδ : (n : ℝ)⁻¹ ∈ Set.Ioc (0 : ℝ) (1 / 2) := by
          refine ⟨inv_pos.2 hn_pos, ?_⟩
          rw [inv_le_comm₀ hn_pos (by norm_num)]
          cast_linarith
        calc totalInfluence (fun x => signVal (f x))
            ≤ 3 * (n : ℝ) * noiseSensitivity (n : ℝ)⁻¹ f := by
              simpa only [Fintype.card_fin] using
                totalInfluence_le_three_mul_card_mul_noiseSensitivity_inv f
          _ ≤ 3 * (n : ℝ) * ε (n : ℝ)⁻¹ :=
              mul_le_mul_of_nonneg_left (hbound _ hδ n f hf) (by positivity)
          _ = 3 * ε (n : ℝ)⁻¹ * n := by ring
  · rintro ⟨α, hα, hbound⟩
    refine ⟨fun δ => α ⌊δ⁻¹⌋₊, ?_, fun δ hδ n f hf => ?_⟩
    · have hfloor : Tendsto (fun x : ℝ => ⌊x⌋₊) atTop atTop :=
        tendsto_atTop.2 fun N => eventually_atTop.2 ⟨N, fun x hx => Nat.le_floor hx⟩
      exact hα.comp (hfloor.comp tendsto_inv_nhdsGT_zero)
    · set m := ⌊δ⁻¹⌋₊
      have hm2 : 2 ≤ m := Nat.le_floor (by
        rw [Nat.cast_ofNat, le_inv_comm₀ two_pos hδ.1]
        linarith [hδ.2])
      have hm_pos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
      calc noiseSensitivity δ f
          ≤ (α m * m) / m :=
            noiseSensitivity_le_div_of_comp_add_comp_mem hB (fun {k} {g} hg => hbound k g hg)
              hδ.1 hδ.2 hf
        _ = α m := mul_div_cancel_right₀ _ hm_pos.ne'

/-- **Exercise 5.40 (uniform noise stability characterization for PTFs)** [ODonnell2014]: the class
`𝒫_k` of degree-`k` polynomial threshold functions is uniformly noise-stable if and only if
`I[f] = o(n)` uniformly over `f ∈ 𝒫_{n,k}`. -/
theorem isUniformlyNoiseStable_isPTF_iff (k : ℕ) :
    IsUniformlyNoiseStable (fun _ => IsPTF k) ↔
      ∃ α : ℕ → ℝ, Tendsto α atTop (𝓝 0) ∧
        ∀ n (f : (Fin n → Bool) → Bool), IsPTF k f →
          totalInfluence (fun x => signVal (f x)) ≤ α n * n :=
  isUniformlyNoiseStable_iff_exists_tendsto_totalInfluence_div fun z π hf => hf.comp_add_comp z π

/-- **Exercise 5.40 (`O(k √δ)` ↔ `O(k √n)` equivalence for PTFs)** [ODonnell2014]: degree-`k`
PTFs satisfy `NS_δ[f] ≤ O(k √δ)` across all `k` and `δ ∈ (0, 1 / 2]` if and only if they satisfy
`I[f] ≤ O(k √n)` across all `k` and `n`. -/
theorem exists_isPTF_noiseSensitivity_le_mul_sqrt_iff :
    (∃ C : ℝ, ∀ k n (f : (Fin n → Bool) → Bool), IsPTF k f →
        ∀ δ ∈ Set.Ioc (0 : ℝ) (1 / 2), noiseSensitivity δ f ≤ C * k * √δ) ↔
      (∃ C : ℝ, ∀ k n (f : (Fin n → Bool) → Bool), IsPTF k f →
        totalInfluence (fun x => signVal (f x)) ≤ C * k * √(n : ℝ)) := by
  constructor
  · rintro ⟨C, hC⟩
    have hC0 : 0 ≤ C := by
      have h1 := hC 1 1 _ (isPTF_one_xor (ι := Fin 1) false 0) (1 / 2) ⟨by norm_num, le_rfl⟩
      have hns0 := (noiseSensitivity_mem_Icc (δ := 1 / 2) (by norm_num) (by norm_num)
        (fun x : Fin 1 → Bool => false ^^ x 0)).1
      nlinarith [Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 1 / 2)]
    refine ⟨3 * C, fun k n f hf => ?_⟩
    rcases n with _ | _ | n
    · simp [totalInfluence]
    · have hNS := noiseSensitivity_of_card_eq_one (Fintype.card_fin 1) (1 / 2) f
      have h1 := hC k 1 f hf (1 / 2) ⟨by norm_num, le_rfl⟩
      have hsq : √(1 / 2 : ℝ) ≤ 1 := Real.sqrt_one ▸ Real.sqrt_le_sqrt (by norm_num)
      rw [Nat.cast_one, Real.sqrt_one, mul_one]
      nlinarith [mul_nonneg hC0 (Nat.cast_nonneg (α := ℝ) k)]
    · have hδ : ((n + 2 : ℕ) : ℝ)⁻¹ ∈ Set.Ioc (0 : ℝ) (1 / 2) :=
        ⟨by positivity, (inv_le_comm₀ (by positivity) (by norm_num)).2 (by cast_linarith)⟩
      calc totalInfluence (fun x => signVal (f x))
          ≤ 3 * ((n + 2 : ℕ) : ℝ) * noiseSensitivity ((n + 2 : ℕ) : ℝ)⁻¹ f := by
            simpa only [Fintype.card_fin] using
              totalInfluence_le_three_mul_card_mul_noiseSensitivity_inv f
        _ ≤ 3 * ((n + 2 : ℕ) : ℝ) * (C * k * √(((n + 2 : ℕ) : ℝ)⁻¹)) :=
            mul_le_mul_of_nonneg_left (hC k (n + 2) f hf _ hδ) (by positivity)
        _ = 3 * C * k * √((n + 2 : ℕ) : ℝ) := by
            rw [Real.sqrt_inv, ← mul_assoc, mul_comm (3 * ((n + 2 : ℕ) : ℝ)) _,
              show C * k * (3 * ((n + 2 : ℕ) : ℝ)) * (√((n + 2 : ℕ) : ℝ))⁻¹ =
                3 * C * k * (((n + 2 : ℕ) : ℝ) / √((n + 2 : ℕ) : ℝ)) by ring, Real.div_sqrt]
  · rintro ⟨C, hC⟩
    have hC0 : 0 ≤ C := by
      have h1 := hC 1 1 _ (isPTF_one_xor (ι := Fin 1) false 0)
      have hi0 := totalInfluence_nonneg (fun x : Fin 1 → Bool => signVal (false ^^ x 0))
      simp only [Nat.cast_one, Real.sqrt_one, mul_one] at h1
      linarith
    refine ⟨C * √(3 / 2), fun k n f hf δ hδ => ?_⟩
    calc noiseSensitivity δ f
        ≤ (C * k * √(⌊δ⁻¹⌋₊ : ℝ)) / ⌊δ⁻¹⌋₊ :=
          noiseSensitivity_le_div_of_comp_add_comp_mem (B := fun _ => IsPTF k)
            (fun z π hg => hg.comp_add_comp z π) (fun {l} {g} hg => hC k l g hg) hδ.1 hδ.2 hf
      _ = C * k * (1 / √(⌊δ⁻¹⌋₊ : ℝ)) := by rw [mul_div_assoc, Real.sqrt_div_self', one_div]
      _ ≤ C * k * (√(3 / 2) * √δ) :=
          mul_le_mul_of_nonneg_left (inv_sqrt_floor_le_sqrt_three_div_two_mul hδ.1 hδ.2)
            (mul_nonneg hC0 (Nat.cast_nonneg k))
      _ = C * √(3 / 2) * k * √δ := by ring

end Cslib.BitString
