/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.BooleanAnalysis.LevelWeight
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import CslibFrontier.Foundations.BooleanAnalysis.LowDegreeTailAndLevelOne
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Monotone
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Level-one weight for signed and nearly constant functions

We give an explicit cutoff for the asymptotic signed level-one bound. For a nearly
constant Boolean function we use the sharp level-one inequality on the less frequent
of the two output values.

## References

* [R. O'Donnell, *Analysis of Boolean Functions*, §5.4, pp. 126–129][ODonnell2014]
-/

public section

namespace Cslib.BitString

open Finset Real
open scoped BigOperators

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The signed Level-1 Inequality with an explicit small-volume cutoff for the
`2 + o(1)` constant in the proof following [O'Donnell, Remark 5.28][ODonnell2014]. -/
theorem levelWeight_one_le_of_expect_abs_le_exp {f : (ι → Bool) → ℝ}
    (hf : ∀ x, |f x| ≤ 1) {ε : ℝ} (hε : 0 < ε)
    (hsmall : (𝔼 x, |f x|) ≤ exp (-(2 * log 2 / ε))) :
    levelWeight 1 f ≤ (2 + ε) * (𝔼 x, |f x|) ^ 2 * log (𝔼 x, |f x|)⁻¹ := by
  refine (levelWeight_one_le_two_mul_sq_mul_log_two_div hf).trans ?_
  set α := 𝔼 x, |f x|
  have hα : 0 ≤ α := expect_nonneg fun x _ => abs_nonneg _
  rcases hα.eq_or_lt with h | h
  · simp [← h]
  have hlog := (log_le_iff_le_exp h).mpr hsmall
  have hmul : 2 * log 2 ≤ -log α * ε :=
    (div_le_iff₀ hε).mp (by linarith)
  rw [log_div two_ne_zero h.ne', log_inv]
  linarith [mul_le_mul_of_nonneg_left hmul (sq_nonneg α)]

-- Apply monotonicity of x log x to the squared masses.
private theorem sq_mul_log_inv_le {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1 / 2) :
    a ^ 2 * log a⁻¹ ≤ b ^ 2 * log b⁻¹ := by
  have hab₂ := pow_le_pow_left₀ ha hab 2
  have hb₂ : b ^ 2 ≤ exp (-1) := by
    rw [exp_neg, ← one_div, le_div_iff₀ (exp_pos _)]
    have hb' : b ^ 2 ≤ 1 / 4 := by nlinarith [ha.trans hab]
    nlinarith [exp_one_lt_d9, mul_le_mul_of_nonneg_right hb' (exp_pos 1).le]
  have h := mul_log_strictAntiOn.antitoneOn
    ⟨sq_nonneg _, hab₂.trans hb₂⟩ ⟨sq_nonneg _, hb₂⟩ hab₂
  simp only [log_pow, Nat.cast_ofNat] at h
  rw [log_inv, log_inv]
  linarith

/-- Near a constant, even a real-valued function bounded by one has small level-one weight.
The mean of `(1 - c f)/2` for `c` the sign of the mean of `f` is at most `δ/2`.
For Boolean signs this is the minority mass. At `δ = 0` both sides vanish. -/
theorem levelWeight_one_le_of_one_sub_le_abs_expect {f : (ι → Bool) → ℝ}
    (hf : ∀ x, |f x| ≤ 1) {δ : ℝ} (hδ : 1 - δ ≤ |𝔼 x, f x|) (hδ' : 0 ≤ 1 - δ) :
    levelWeight 1 f ≤ 2 * δ ^ 2 * log (2 / δ) := by
  obtain ⟨c, hc, he⟩ : ∃ c : ℝ, c ^ 2 = 1 ∧ c * (𝔼 x, f x) = |𝔼 x, f x| := by
    rcases le_total 0 (𝔼 x, f x) with h | h
    · exact ⟨1, by norm_num, by rw [one_mul, abs_of_nonneg h]⟩
    · exact ⟨-1, by norm_num, by rw [neg_one_mul, abs_of_nonpos h]⟩
  let g := fun x => (1 / 2 : ℝ) * (1 - c * f x)
  have hg (x) : 0 ≤ g x ∧ g x ≤ 1 := by
    have hx : |c * f x| ≤ 1 := by
      rw [abs_mul, ← sqrt_sq_eq_abs, hc, sqrt_one, one_mul]
      exact hf x
    unfold g
    constructor <;> linarith [(abs_le.mp hx).1, (abs_le.mp hx).2]
  have hμ : (𝔼 x, g x) ≤ δ / 2 := by
    unfold g
    rw [← mul_expect, expect_sub_distrib, expect_const univ_nonempty, ← mul_expect, he]
    linarith
  have hwt : levelWeight 1 f = 4 * levelWeight 1 g := by
    rw [levelWeight_one, levelWeight_one, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    simp only [g, fourierCoeff_const_mul, fourierCoeff_sub, fourierCoeff_const,
      (singleton_nonempty i).ne_empty, ite_false, zero_sub, mul_pow, neg_sq, hc]
    ring
  rw [hwt]
  have hm := sq_mul_log_inv_le (expect_nonneg fun x _ => (hg x).1) hμ (by linarith)
  have h := levelWeight_one_le_of_mem_Icc (g := g) (fun x => (hg x).1) fun x => (hg x).2
  rw [inv_div] at hm
  linarith

/-- **Degree-one weight of a nearly constant Boolean function**
[O'Donnell, Corollary 5.32][ODonnell2014], with the printed base-two logarithm. -/
theorem levelWeight_one_signVal_le_of_one_sub_le_abs_expect (f : (ι → Bool) → Bool)
    {δ : ℝ} (hδ : 1 - δ ≤ |𝔼 x, signVal (f x)|) (hδ' : 0 ≤ 1 - δ) :
    levelWeight 1 (fun x => signVal (f x)) ≤ 4 * δ ^ 2 * logb 2 (2 / δ) := by
  have h := levelWeight_one_le_of_one_sub_le_abs_expect
    (f := fun x => signVal (f x)) (by simp) hδ hδ'
  have hp := (levelWeight_nonneg _ _).trans h
  refine h.trans ?_
  rw [logb, ← mul_div_assoc, le_div_iff₀ (log_pos (by norm_num))]
  have hlog := log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
  linarith [mul_le_mul_of_nonneg_left hlog hp]

end Cslib.BitString
