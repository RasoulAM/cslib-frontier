/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate (Mathlib, Mathlib/Analysis/SpecialFunctions/Trigonometric/Series.lean)

public import CslibFrontier.Init
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Elementary bounds for hyperbolic functions

These are companions of Mathlib's `Real.cosh_le_exp_half_sq`, proved the same way by comparing
power series term by term.

## Main results

* `Real.sinh_le_mul_exp_half_sq`: `sinh x ≤ x · exp (x² / 2)` for `x ≥ 0`.
* `Real.cosh_add_mul_sinh_le_exp`: `cosh s + m · sinh s ≤ exp (m s + s² / 2)` for `m, s ≥ 0`.
* `Cslib.ForMathlib.Real.exp_abs_div_two_le_cosh`: `exp |x| / 2 ≤ cosh x`.
* `Cslib.ForMathlib.Real.tendsto_tanh_atTop`: `tanh x → 1` as `x → ∞`.
* `Cslib.ForMathlib.Real.tanh_nonneg_iff`: `0 ≤ tanh x ↔ 0 ≤ x`.
* `Real.sinh_le_mul_cosh`, `Cslib.ForMathlib.Real.tanh_le_self`: `sinh x ≤ x · cosh x` and
  `tanh x ≤ x` for `x ≥ 0`.
* `Real.tanh_half_eq_exp_sub_one_div`: `tanh (x / 2) = (exp x - 1) / (exp x + 1)`.
* `Real.tanh_half_le_exp_sub_one`: `tanh (x / 2) ≤ exp x - 1` for `x ≥ 0`.
* `Cslib.ForMathlib.Real.cosh_mul_div_cosh_le`: for `|b| ≤ |a|`, the even ratio
  `cosh (a · x) / cosh (b · x)` is nondecreasing in `|x|`.
-/

public section

namespace Real

/-- `sinh x ≤ x · exp (x² / 2)` for `x ≥ 0`, the odd companion of `Real.cosh_le_exp_half_sq`. -/
theorem sinh_le_mul_exp_half_sq {x : ℝ} (hx : 0 ≤ x) : sinh x ≤ x * exp (x ^ 2 / 2) := by
  rw [sinh_eq_tsum, exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum ℝ, ← tsum_mul_left]
  refine x.hasSum_sinh.summable.tsum_le_tsum (fun i ↦ ?_)
    ((NormedSpace.expSeries_summable' (x ^ 2 / 2)).mul_left x)
  have hfac : ((2 ^ i * i.factorial : ℕ) : ℝ) ≤ ((2 * i + 1).factorial : ℕ) := by
    norm_cast
    calc 2 ^ i * i.factorial ≤ (2 * i).factorial :=
          Nat.two_pow_mul_factorial_le_factorial_two_mul _
      _ ≤ (2 * i + 1).factorial := Nat.factorial_le (Nat.le_succ _)
  have hpos : (0 : ℝ) < ((2 ^ i * i.factorial : ℕ) : ℝ) := by positivity
  rw [smul_eq_mul, div_pow, pow_succ, ← pow_mul]
  push_cast at hfac hpos ⊢
  rw [show x * ((i.factorial : ℝ)⁻¹ * (x ^ (2 * i) / 2 ^ i)) =
    x ^ (2 * i) * x / (2 ^ i * i.factorial) by field_simp]
  gcongr

/-- `cosh s + m · sinh s ≤ exp (m s + s² / 2)` for `m, s ≥ 0`. -/
theorem cosh_add_mul_sinh_le_exp {m s : ℝ} (hm : 0 ≤ m) (hs : 0 ≤ s) :
    cosh s + m * sinh s ≤ exp (m * s + s ^ 2 / 2) := by
  calc cosh s + m * sinh s ≤ exp (s ^ 2 / 2) + m * (s * exp (s ^ 2 / 2)) :=
        add_le_add (cosh_le_exp_half_sq s)
          (mul_le_mul_of_nonneg_left (sinh_le_mul_exp_half_sq hs) hm)
    _ = (1 + m * s) * exp (s ^ 2 / 2) := by ring
    _ ≤ exp (m * s) * exp (s ^ 2 / 2) :=
        mul_le_mul_of_nonneg_right (by linarith [add_one_le_exp (m * s)]) (exp_nonneg _)
    _ = exp (m * s + s ^ 2 / 2) := (exp_add _ _).symm

/-- `sinh x ≤ x · cosh x` for `x ≥ 0`. -/
theorem sinh_le_mul_cosh {x : ℝ} (hx : 0 ≤ x) : sinh x ≤ x * cosh x := by
  rw [sinh_eq_tsum, cosh_eq_tsum, ← tsum_mul_left]
  refine x.hasSum_sinh.summable.tsum_le_tsum (fun i ↦ ?_) (x.hasSum_cosh.summable.mul_left x)
  have hfac : ((2 * i).factorial : ℝ) ≤ ((2 * i + 1).factorial : ℝ) := by
    exact_mod_cast Nat.factorial_le (Nat.le_succ _)
  have hpos : (0 : ℝ) < ((2 * i).factorial : ℝ) := by positivity
  rw [pow_succ, mul_div_assoc', mul_comm x]
  gcongr

end Real

open Real

namespace Cslib.ForMathlib.Real

/-- `tanh x` is nonnegative exactly when `x` is. -/
theorem tanh_nonneg_iff {x : ℝ} : 0 ≤ tanh x ↔ 0 ≤ x := by
  rw [tanh_eq_sinh_div_cosh, le_div_iff₀ (cosh_pos x), zero_mul, sinh_eq, le_div_iff₀ two_pos,
    zero_mul, sub_nonneg, exp_le_exp]
  constructor <;> intro h <;> linarith

/-- `tanh x ≤ x` for `x ≥ 0`. -/
theorem tanh_le_self {x : ℝ} (hx : 0 ≤ x) : tanh x ≤ x := by
  rw [tanh_eq_sinh_div_cosh, div_le_iff₀ (cosh_pos x)]
  exact sinh_le_mul_cosh hx

/-- `exp |x| / 2 ≤ cosh x` for every `x : ℝ`. -/
theorem exp_abs_div_two_le_cosh (x : ℝ) : exp |x| / 2 ≤ cosh x := by
  rw [← cosh_abs, cosh_eq]
  linarith [exp_pos (-|x|)]

end Cslib.ForMathlib.Real

namespace Real

/-- `tanh (x / 2) = (exp x - 1) / (exp x + 1)`. -/
theorem tanh_half_eq_exp_sub_one_div (x : ℝ) : tanh (x / 2) = (exp x - 1) / (exp x + 1) := by
  have h : exp x = exp (x / 2) * exp (x / 2) := by rw [← exp_add, add_halves]
  rw [tanh_eq_sinh_div_cosh, sinh_eq, cosh_eq, h, exp_neg]
  field_simp

/-- `tanh (x / 2) ≤ exp x - 1` for `x ≥ 0`. -/
theorem tanh_half_le_exp_sub_one {x : ℝ} (hx : 0 ≤ x) : tanh (x / 2) ≤ exp x - 1 := by
  rw [tanh_half_eq_exp_sub_one_div]
  exact div_le_self (by linarith [one_le_exp hx]) (by linarith [exp_pos x])

end Real

namespace Cslib.ForMathlib.Real

/-- `tanh x` tends to `1` as `x → ∞`. -/
theorem tendsto_tanh_atTop : Filter.Tendsto tanh Filter.atTop (nhds 1) := by
  have hlim : Filter.Tendsto
      (fun x : ℝ => (1 - exp (-(2 * x))) / (1 + exp (-(2 * x)))) Filter.atTop (nhds 1) := by
    have hexp : Filter.Tendsto (fun x : ℝ => exp (-(2 * x))) Filter.atTop (nhds 0) :=
      tendsto_exp_atBot.comp (Filter.tendsto_neg_atBot_iff.mpr
        (Filter.tendsto_id.const_mul_atTop zero_lt_two))
    simpa [Pi.div_def] using (tendsto_const_nhds.sub hexp).div (tendsto_const_nhds.add hexp)
      (show (1 + 0 : ℝ) ≠ 0 by simp)
  refine hlim.congr fun x => ?_
  simpa [mul_div_cancel_left₀ _ (two_ne_zero : (2 : ℝ) ≠ 0), exp_neg] using
    (show (1 - (exp (2 * x))⁻¹) / (1 + (exp (2 * x))⁻¹) =
        (exp (2 * x) - 1) / (exp (2 * x) + 1) by
      field_simp [(exp_pos (2 * x)).ne']).trans (tanh_half_eq_exp_sub_one_div (2 * x)).symm

/-- For `|b| ≤ |a|`, the even ratio `cosh (a · x) / cosh (b · x)` is nondecreasing in `|x|`. -/
theorem cosh_mul_div_cosh_le {a b u v : ℝ} (hba : |b| ≤ |a|) (huv : |u| ≤ |v|) :
    cosh (a * u) / cosh (b * u) ≤ cosh (a * v) / cosh (b * v) := by
  have hcosh (x y : ℝ) (hxy : |x| ≤ |y|) : cosh x ≤ cosh y := by
    rw [← cosh_abs x, ← cosh_abs y, cosh_eq, cosh_eq]
    have hprod : 0 ≤ (exp |y| - exp |x|) * (1 - exp (-(|x| + |y|))) :=
      mul_nonneg (sub_nonneg.mpr (exp_le_exp.mpr hxy))
        (sub_nonneg.mpr (exp_le_one_iff.mpr (by linarith [abs_nonneg x, abs_nonneg y])))
    have h1 : exp |y| * exp (-(|x| + |y|)) = exp (-|x|) := by
      rw [← exp_add]
      congr 1
      ring
    have h2 : exp |x| * exp (-(|x| + |y|)) = exp (-|y|) := by
      rw [← exp_add]
      congr 1
      ring
    linarith
  have habs (c x : ℝ) : cosh (c * x) = cosh (|c| * x) := by
    rcases le_or_gt 0 c with hc | hc
    · rw [abs_of_nonneg hc]
    · rw [abs_of_neg hc, neg_mul, cosh_neg]
  rw [habs a u, habs b u, habs a v, habs b v,
    ← cosh_abs (|a| * v), ← cosh_abs (|b| * v), abs_mul, abs_mul,
    abs_of_nonneg (abs_nonneg a), abs_of_nonneg (abs_nonneg b),
    div_le_div_iff₀ (cosh_pos _) (cosh_pos _)]
  have hprod (x y : ℝ) : cosh x * cosh y = (cosh (x + y) + cosh (x - y)) / 2 := by
    rw [cosh_add, cosh_sub]
    ring
  rw [hprod, hprod]
  have ⟨hu1, hu2⟩ := abs_le.mp huv
  have ha0 : 0 ≤ |a| := abs_nonneg a
  have hb0 : 0 ≤ |b| := abs_nonneg b
  have h1 : |(|a|) * u + |b| * (|v|)| ≤ |(|a|) * (|v|) + |b| * u| :=
    (abs_le.mpr ⟨by nlinarith, by nlinarith⟩).trans (le_abs_self _)
  have h2 : |(|a|) * u - |b| * (|v|)| ≤ |(|a|) * (|v|) - |b| * u| :=
    (abs_le.mpr ⟨by nlinarith, by nlinarith⟩).trans (le_abs_self _)
  gcongr
  · exact hcosh _ _ h1
  · exact hcosh _ _ h2

end Cslib.ForMathlib.Real
