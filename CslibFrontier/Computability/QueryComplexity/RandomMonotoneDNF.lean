/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.Propositional.DNF.RandomMonotone
public import CslibFrontier.Foundations.Data.BitString.Sign
public import CslibFrontier.Foundations.Data.BitString.Threshold
public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Analysis.Real.Sqrt
import CslibFrontier.Computability.DecisionTree.Influence
import CslibFrontier.Computability.QueryComplexity.Threshold
import CslibFrontier.Foundations.BooleanAnalysis.Majority
import CslibFrontier.Foundations.Data.BitString.Balanced
import CslibFrontier.Probability.BitString.Rademacher

/-!
# Monotone functions with sensitivity on a constant fraction of the cube

The central band occupies at least three quarters of the cube. Averaging the
conditional sensitivity estimate over that band gives one positive DNF with
many sensitive coordinates on a constant fraction of inputs.

## Main results

* `Cslib.Logic.PL.DNF.RandomMonotone.central_band_ge` gives the central-band estimate.
* `Cslib.Logic.PL.DNF.RandomMonotone.exists_sensitive_dnf` constructs the monotone example.
* `Cslib.Logic.PL.DNF.RandomMonotone.sensitivity_comparison` contrasts this example with majority.

## References

* [R. O'Donnell, *Analysis of Boolean Functions*][ODonnell2014], Exercise 4.18, pp. 109–110.
-/

public section

namespace Cslib.Logic.PL.DNF.RandomMonotone

open BitString Finset Real
open scoped BigOperators

variable {n w : ℕ}

/-- Exercise 4.18(e). The normalized sign sum lies between −2 and 2 on
at least three quarters of the cube. -/
theorem central_band_ge (n : ℕ) :
    (3 : ℝ) / 4 ≤ 𝔼 x : BitString n,
      if |(∑ i, signVal (x i)) / √(n : ℝ)| ≤ 2 then (1 : ℝ) else 0 := by
  let u (x : BitString n) := (∑ i, signVal (x i)) / √(n : ℝ)
  have he : 𝔼 x, (u x) ^ 2 ≤ 1 := by
    simpa only [u, Fintype.card_fin, div_eq_inv_mul] using
      expect_sq_inv_sqrt_card_mul_sum_signVal_le (ι := Fin n)
  have h : 𝔼 x, (1 - (u x) ^ 2 / 4) ≤ 𝔼 x, if |u x| ≤ 2 then (1 : ℝ) else 0 := by
    refine expect_le_expect fun x _ => ?_
    split_ifs with hx
    · linarith [sq_nonneg (u x)]
    · nlinarith [sq_abs (u x)]
  rw [expect_sub_distrib, Fintype.expect_const, ← expect_div] at h
  exact le_trans (by linarith : (3 : ℝ) / 4 ≤ 1 - (𝔼 x, (u x) ^ 2) / 4) h

/-- For a square input length, the central-band condition in terms of
the fraction of true bits equals the book's normalized sign-sum condition. -/
theorem central_iff (x : BitString n) (hn : n = w ^ 2) :
    |1 - 2 * ((weight x : ℝ) / n)| * w ≤ 2 ↔ |(∑ i, signVal (x i)) / √(n : ℝ)| ≤ 2 := by
  rw [sum_signVal_eq_card_sub_two_mul_weight, Fintype.card_fin,
    show (n : ℝ) = (w : ℝ) ^ 2 by exact_mod_cast hn, Real.sqrt_sq (by positivity)]
  by_cases hw : w = 0
  · simp [hw]
  · have he : ((w : ℝ) ^ 2 - 2 * weight x) / w =
        (1 - 2 * ((weight x : ℝ) / (w : ℝ) ^ 2)) * w := by
      field_simp
    rw [he, abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) w)]


private theorem fixed_input_ge (x : BitString n) (hw : 2592 * 10 ^ 10 ≤ w)
    (hn : n = w ^ 2) (h : |1 - 2 * ((weight x : ℝ) / n)| * w ≤ 2) :
    3 / (4 * (10 : ℝ) ^ 9) ≤ 𝔼 R : Fin (2 ^ w) → Fin w → Fin n,
      if (w : ℝ) / 1296 ≤ sensitivityAt (formula R).eval x then (1 : ℝ) else 0 := by
  have hw8 : 8 ≤ w := by omega
  have hn' : 0 < n := by rw [hn]; exact pow_pos (by omega) _
  have hf := central_false_ge hw8 h
  rw [← false_probability w (2 ^ w) x hn'] at hf
  have hg := conditional_sensitivity_ge x hw hn h
  have hpos : 0 < (#{R : Fin (2 ^ w) → Fin w → Fin n | (formula R).eval x = false} : ℝ) :=
    lt_of_lt_of_le (by positivity) ((le_div_iff₀ (by positivity)).mp hf)
  have hu := mul_le_mul hg hf (by positivity) (by positivity)
  rw [div_mul_div_cancel₀ hpos.ne'] at hu
  rw [Fintype.expect_eq_sum_div_card, sum_boole, Fintype.card_fun, Fintype.card_fun,
    Fintype.card_fin, Fintype.card_fin, Fintype.card_fin, Nat.cast_pow, Nat.cast_pow]
  refine le_trans (le_trans (by norm_num) hu) (div_le_div_of_nonneg_right
    (Nat.cast_le.mpr (card_le_card ?_)) (by positivity))
  intro R hR
  exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hR).2.2⟩


/-- Exercise 4.18(f). A single positive DNF has sensitivity at least
`√n / 1296` on a fraction `1 / (2 · 10⁹)` of inputs. In particular the
smaller of these constants works in both places. -/
theorem exists_sensitive_dnf (hw : 2592 * 10 ^ 10 ≤ w) (hn : n = w ^ 2) :
    ∃ R : Fin (2 ^ w) → Fin w → Fin n, Monotone (formula R).eval ∧
      1 / (2 * (10 : ℝ) ^ 9) ≤ 𝔼 x : BitString n,
        if √(n : ℝ) / 1296 ≤ sensitivityAt (formula R).eval x then (1 : ℝ) else 0 := by
  have hn' : 0 < n := by rw [hn]; exact pow_pos (by omega) _
  let : NeZero n := ⟨hn'.ne'⟩
  let Y (x : BitString n) (R : Fin (2 ^ w) → Fin w → Fin n) : ℝ :=
    if (w : ℝ) / 1296 ≤ sensitivityAt (formula R).eval x then 1 else 0
  have ht := mul_le_mul_of_nonneg_left (central_band_ge n)
    (show (0 : ℝ) ≤ 3 / (4 * 10 ^ 9) by norm_num)
  rw [mul_expect] at ht
  have hu : 1 / (2 * (10 : ℝ) ^ 9) ≤ 𝔼 R, 𝔼 x, Y x R := by
    rw [expect_comm]
    refine le_trans (le_trans (by norm_num) ht) (expect_le_expect fun x _ => ?_)
    split_ifs with hx
    · rw [mul_one]
      exact fixed_input_ge x hw hn ((central_iff x hn).mpr hx)
    · rw [mul_zero]
      exact expect_nonneg fun _ _ => by unfold Y; split <;> norm_num
  obtain ⟨R, _, hR⟩ := exists_le_of_le_expect univ_nonempty hu
  refine ⟨R, (positive R).monotone, ?_⟩
  rwa [show √(n : ℝ) = w by rw [hn, Nat.cast_pow, Real.sqrt_sq (by positivity)]]

/-- Majority has nonzero sensitivity only on the two layers adjacent to its
threshold. There it has at least `n/2` sensitive coordinates, so the fraction
of inputs on these layers is at most `2/√n`. -/
theorem majority_sensitive_le (hn : 0 < n) :
    (𝔼 x, if 0 < sensitivityAt (majority n) x then (1 : ℝ) else 0) ≤ 2 / √(n : ℝ) := by
  have hupper := totalInfluence_le_sqrt_card_of_monotone (monotone_majority (n := n))
  rw [totalInfluence_eq_expect_sensitivityAt, Fintype.card_fin] at hupper
  have h : (n : ℝ) * (𝔼 x, if 0 < sensitivityAt (majority n) x then (1 : ℝ) else 0) ≤
      2 * √(n : ℝ) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hupper (by norm_num : (0 : ℝ) ≤ 2))
    rw [mul_expect, mul_expect]
    refine expect_le_expect fun x _ => ?_
    split_ifs with hx
    · rw [mul_one]
      obtain ⟨i, hi⟩ := card_pos.mp hx
      have h' : n ≤ 2 * sensitivityAt (majority n) x := by
        unfold majority at *
        rcases (isSensitiveCoord_threshold_iff x i).mp (mem_sensitiveCoords.mp hi) with h | h
        · rw [sensitivityAt_threshold_of_weight_eq h.2]
          omega
        · rw [sensitivityAt_threshold_of_weight_add_one_eq h.2]
          omega
      exact_mod_cast h'
    · rw [mul_zero]
      positivity
  rw [le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ (show 0 < √(n : ℝ) by positivity)
  rw [mul_assoc, Real.mul_self_sqrt (by positivity), mul_comm]
  exact h


/-- Exercise 4.18(g). Both average sensitivities lie between constant
multiples of `√n`. The monotone example is sensitive on a constant fraction
of inputs, whereas majority is sensitive on a vanishing fraction. -/
theorem sensitivity_comparison (hw : 2592 * 10 ^ 10 ≤ w) (hn : n = w ^ 2) :
    ∃ f : BooleanFunction n, Monotone f ∧
      1 / (2 * (10 : ℝ) ^ 9) ≤ (𝔼 x,
        if √(n : ℝ) / 1296 ≤ sensitivityAt f x then (1 : ℝ) else 0) ∧
      (𝔼 x, if 0 < sensitivityAt (majority n) x then (1 : ℝ) else 0) ≤ 2 / √(n : ℝ) ∧
      √(n : ℝ) / (2592 * 10 ^ 9) ≤ (𝔼 x, (sensitivityAt f x : ℝ)) ∧
      (𝔼 x, (sensitivityAt f x : ℝ)) ≤ (𝔼 x, (sensitivityAt (majority n) x : ℝ)) ∧
      (𝔼 x, (sensitivityAt (majority n) x : ℝ)) ≤ √(n : ℝ) := by
  obtain ⟨R, hm, hp⟩ := exists_sensitive_dnf hw hn
  have hn' : 0 < n := by rw [hn]; exact pow_pos (by omega) _
  refine ⟨(formula R).eval, hm, hp, majority_sensitive_le hn', ?_, ?_, ?_⟩
  · have hl := mul_le_mul_of_nonneg_left hp (show 0 ≤ √(n : ℝ) / 1296 by positivity)
    rw [mul_expect] at hl
    refine le_trans (le_trans (by apply le_of_eq; ring) hl) (expect_le_expect fun x _ => ?_)
    split_ifs with hx
    · rwa [mul_one]
    · rw [mul_zero]
      positivity
  · simpa only [totalInfluence_eq_expect_sensitivityAt] using
      totalInfluence_le_majority_of_monotone hm
  · simpa only [totalInfluence_eq_expect_sensitivityAt, Fintype.card_fin] using
      totalInfluence_le_sqrt_card_of_monotone (monotone_majority (n := n))

end Cslib.Logic.PL.DNF.RandomMonotone
