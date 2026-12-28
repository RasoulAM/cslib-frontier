/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.BooleanAnalysis.Influence
public import CslibFrontier.Foundations.BooleanAnalysis.LevelWeight
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import CslibFrontier.Foundations.BooleanAnalysis.Affinity
import CslibFrontier.Foundations.BooleanAnalysis.FriedgutKalaiNaor
import CslibFrontier.Foundations.BooleanAnalysis.LowDegreeTailAndLevelOne
import CslibFrontier.Foundations.BooleanAnalysis.MaxInfluence
import CslibFrontier.Foundations.BooleanAnalysis.Monotone
import CslibFrontier.Foundations.BooleanAnalysis.Variance
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Improving the Friedgut–Kalai–Naor bound

For a literal `h` at distance `p` from a Boolean function `f`, use signs and put
`g = (f - h) / 2`. Since `h` lives entirely at level one, expanding squares gives
`W¹[f] = 1 - 4p + 4W¹[g]`. The signed Level-1 Inequality controls the error term
in terms of `𝔼|g| = p`. This works directly for the original literal, even for biased `f`.

## Main results

* `hammingDist_xor_div_le_of_le_levelWeight_one_of_close` improves any given linear bound.
* `exists_hammingDist_xor_div_le_improved_of_le_levelWeight_one` applies it to FKN.
* `exists_hammingDist_xor_div_le_of_totalInfluence_le` proves robust edge isoperimetry
  for balanced functions.
* `exists_tendsto_zero_levelWeight_one_ge_log` witnesses the sharp error order by
  changing the value of a dictator at one input.

## References

* [R. O'Donnell, *Analysis of Boolean Functions*, Theorem 5.33 and Exercises 5.35–36][ODonnell2014]
-/

public section

namespace Cslib.BitString

open Filter Finset Real
open scoped BigOperators

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem signed_error_le {p t : ℝ} (hp : 0 ≤ p) (hpt : p ≤ t) :
    2 * p ^ 2 * log (2 / p) ≤ 4 * t ^ 2 * max (logb 2 (1 / t)) 1 := by
  set M := max (logb 2 (1 / t)) 1
  have hM : 1 ≤ M := le_max_right _ _
  have hM0 : 0 ≤ M := zero_le_one.trans hM
  rcases hp.eq_or_lt with rfl | hp
  · simp only [zero_pow two_ne_zero, mul_zero, zero_mul]
    positivity
  have ht := hp.trans_le hpt
  have h2 := log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
  have hlog : log (1 / t) ≤ M := by
    have h : logb 2 (1 / t) ≤ M := le_max_left _ _
    rw [logb, div_le_iff₀ (log_pos (by norm_num))] at h
    nlinarith
  have hratio : p ^ 2 * (log (2 / p) - log 2 - log (1 / t)) ≤ p * (t - p) := by
    rw [show log (2 / p) - log 2 - log (1 / t) = log (t / p) by
      rw [log_div two_ne_zero hp.ne', log_div ht.ne' hp.ne', one_div, log_inv]; ring]
    refine (mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos ht hp))
      (sq_nonneg p)).trans_eq ?_
    field_simp
  have hsq := pow_le_pow_left₀ hp.le hpt 2
  linarith [mul_le_mul_of_nonneg_left h2 (sq_nonneg p),
    mul_le_mul_of_nonneg_left hlog (sq_nonneg p),
    mul_le_mul_of_nonneg_right hsq hM0, mul_le_mul_of_nonneg_right hpt ht.le,
    mul_le_mul_of_nonneg_left hM (sq_nonneg t)]

/-- **FKN improvement** [O'Donnell, Theorem 5.33][ODonnell2014]. Any literal already
within distance `C δ` has distance at most `δ/4 + 4 (C δ)² max(log₂(1/(C δ)), 1)`.
This improves the printed constant `16` and does not require `C ≥ 1`. -/
theorem hammingDist_xor_div_le_of_le_levelWeight_one_of_close
    {f : (ι → Bool) → Bool} {δ C : ℝ} {i : ι} {b : Bool}
    (hW : 1 - δ ≤ levelWeight 1 (fun x => signVal (f x)))
    (hc : (hammingDist f (fun x => b ^^ x i) : ℝ) / 2 ^ Fintype.card ι ≤ C * δ) :
    (hammingDist f (fun x => b ^^ x i) : ℝ) / 2 ^ Fintype.card ι ≤
      δ / 4 + 4 * (C * δ) ^ 2 * max (logb 2 (1 / (C * δ))) 1 := by
  let h := fun x : ι → Bool => b ^^ x i
  let g := fun x => (1 / 2 : ℝ) * (signVal (f x) - signVal (h x))
  set p := (hammingDist f h : ℝ) / 2 ^ Fintype.card ι
  have hg (x) : |g x| ≤ 1 := by
    unfold g
    cases f x <;> cases h x <;> norm_num [signVal]
  have hp : (𝔼 x, |g x|) = p := by
    have he (x) : |g x| = 1 / 2 * (1 - signVal (f x) * signVal (h x)) := by
      unfold g
      cases f x <;> cases h x <;> norm_num [signVal]
    simp only [he, ← mul_expect, expect_sub_distrib, expect_const univ_nonempty,
      expect_signVal_mul_signVal]
    unfold p
    ring
  have hcorr := fourierCoeff_signVal_eq_signVal_mul f b {i}
  simp only [parityOn_singleton, mul_div_assoc] at hcorr
  change fourierCoeff (fun x => signVal (f x)) {i} = signVal b * (1 - 2 * p) at hcorr
  have hwt : 4 * levelWeight 1 g = levelWeight 1 (fun x => signVal (f x)) + (4 * p - 1) := by
    rw [levelWeight_one, levelWeight_one, mul_sum,
      ← sum_ite_eq' univ i (fun _ => 4 * p - 1) |>.trans (ite_eq_left (mem_univ i)),
      ← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    simp only [g, h, fourierCoeff_const_mul, fourierCoeff_sub, fourierCoeff_signVal_xor,
      singleton_inj]
    by_cases hj : j = i
    · subst j
      rw [hcorr, ite_eq_left rfl, ite_eq_left rfl]
      cases b <;> norm_num [signVal] <;> ring
    · rw [ite_eq_right (Ne.symm hj), ite_eq_right hj]
      ring
  have hbound := levelWeight_one_le_two_mul_sq_mul_log_two_div hg
  rw [hp] at hbound
  have he := signed_error_le (p := p) (by positivity) hc
  linarith only [hW, hwt, hbound, he]

/-- Unconditional FKN with leading constant `1/4`, using the existing `1601 δ` bound. -/
theorem exists_hammingDist_xor_div_le_improved_of_le_levelWeight_one [Nonempty ι]
    {f : (ι → Bool) → Bool} {δ : ℝ} (hW : 1 - δ ≤ levelWeight 1 (fun x => signVal (f x))) :
    ∃ (i : ι) (b : Bool), (hammingDist f (fun x => b ^^ x i) : ℝ) / 2 ^ Fintype.card ι ≤
      δ / 4 + 4 * (1601 * δ) ^ 2 * max (logb 2 (1 / (1601 * δ))) 1 := by
  obtain ⟨i, b, h⟩ := exists_hammingDist_xor_div_le_of_le_levelWeight_one hW
  exact ⟨i, b, hammingDist_xor_div_le_of_le_levelWeight_one_of_close hW h⟩

/-- **Robust edge isoperimetry at volume one half** [O'Donnell, Exercise 5.35][ODonnell2014].
A balanced Boolean function of total influence at most `1 + δ` is `δ`-close to a literal. -/
theorem exists_hammingDist_xor_div_le_of_totalInfluence_le
    {f : (ι → Bool) → Bool} {δ : ℝ} (hf : 𝔼 x, signVal (f x) = 0)
    (hI : totalInfluence (fun x => signVal (f x)) ≤ 1 + δ) :
    ∃ (i : ι) (b : Bool), (hammingDist f (fun x => b ^^ x i) : ℝ) / 2 ^ Fintype.card ι ≤ δ := by
  let F := fun x => signVal (f x)
  obtain ⟨j, _⟩ := exists_one_div_card_le_influence_of_expect_eq_zero f hf
  have : Nonempty ι := ⟨j⟩
  obtain ⟨i, hi⟩ := Finite.exists_max fun i => |fourierCoeff F {i}|
  have hW : 2 - levelWeight 1 F ≤ totalInfluence F := by
    have h := two_mul_expect_sub_expect_sq_sub_levelWeight_one_le_totalInfluence F
    rwa [expect_sub_expect_sq_signVal, hf, zero_pow two_ne_zero, sub_zero, mul_one] at h
  have hM : levelWeight 1 F ≤ |fourierCoeff F {i}| * totalInfluence F := by
    rw [levelWeight_one, totalInfluence, mul_sum]
    refine sum_le_sum fun j _ => ?_
    rw [← sq_abs, sq]
    exact mul_le_mul (hi j) (abs_fourierCoeff_singleton_le_influence f j)
      (abs_nonneg _) (abs_nonneg _)
  have hlarge : 1 - 2 * δ ≤ |fourierCoeff F {i}| := by
    change totalInfluence F ≤ 1 + δ at hI
    have hδ : 0 ≤ δ := by
      linarith [hM.trans (mul_le_of_le_one_left (totalInfluence_nonneg F)
        (abs_fourierCoeff_signVal_le_one f {i}))]
    nlinarith [mul_le_mul_of_nonneg_left hI (abs_nonneg (fourierCoeff F {i}))]
  obtain ⟨b, hb⟩ := exists_hammingDist_xor_parityOn_le_of_le_abs_fourierCoeff (f := f) hlarge
  simp only [parityOn_singleton] at hb
  exact ⟨i, b, hb.trans (by linarith)⟩

/-- **Sharp order of the FKN error** [O'Donnell, Exercise 5.36][ODonnell2014].
Flip a dictator at the all-positive input in dimension `n + 2`, taking `δ = 2⁻ⁿ`.
Each singleton coefficient drops by `δ/2`. -/
theorem exists_tendsto_zero_levelWeight_one_ge_log :
    ∃ δ : ℕ → ℝ, (∀ n, 0 < δ n) ∧ Tendsto δ atTop (nhds 0) ∧
      ∀ n, ∃ f : (Fin (n + 2) → Bool) → Bool,
        fourierCoeff (fun x => signVal (f x)) {0} = 1 - δ n / 2 ∧
        1 - δ n + (δ n) ^ 2 * logb 2 (1 / δ n) / 4 ≤
          levelWeight 1 (fun x => signVal (f x)) := by
  let δ : ℕ → ℝ := fun n => (1 / 2 : ℝ) ^ n
  refine ⟨δ, fun n => by unfold δ; positivity,
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num), ?_⟩
  intro n
  let a : Fin (n + 2) → Bool := fun _ => false
  let f := fun x : Fin (n + 2) → Bool => if x = a then true else x 0
  have he : (fun x => signVal (f x)) = fun x =>
      chi ℝ {0} x - 2 * (if x = a then 1 else 0) := by
    funext x
    rw [chi_singleton]
    by_cases hx : x = a <;> norm_num [f, hx, a, signVal]
  have hc (i : Fin (n + 2)) : fourierCoeff (fun x => signVal (f x)) {i} =
      (if 0 = i then 1 else 0) - δ n / 2 := by
    rw [he, fourierCoeff_sub, fourierCoeff_chi, fourierCoeff_const_mul, fourierCoeff_ite_eq,
      chi_singleton, Fintype.card_fin]
    simp only [singleton_inj, a, signVal_false, δ, div_pow, one_pow, pow_add]
    ring
  refine ⟨f, by simpa using hc 0, ?_⟩
  have hl : logb 2 (1 / δ n) = n := by
    simp only [δ, one_div, ← inv_pow, inv_inv, logb_pow,
      logb_self_eq_one (show (1 : ℝ) < 2 by norm_num), mul_one]
  have hw (i : Fin (n + 2)) : fourierCoeff (fun x => signVal (f x)) {i} ^ 2 =
      (if 0 = i then 1 - δ n else 0) + δ n ^ 2 / 4 := by
    rw [hc]
    split <;> ring
  simp only [levelWeight_one, hw, sum_add_distrib, sum_ite_eq, mem_univ, ite_true,
    sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_ofNat, hl]
  nlinarith [sq_nonneg (δ n)]

end Cslib.BitString
