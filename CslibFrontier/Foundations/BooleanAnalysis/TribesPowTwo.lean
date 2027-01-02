/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.BooleanAnalysis.Tribes
public import CslibFrontier.Foundations.BooleanAnalysis.Influence
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import CslibFrontier.Foundations.Analysis.SpecialFunctions.ExpBounds
import CslibFrontier.Foundations.Analysis.SpecialFunctions.ExpOneSubInvPow
import CslibFrontier.Foundations.BooleanAnalysis.Monotone
import CslibFrontier.Foundations.BooleanAnalysis.TribesInfluence
import CslibFrontier.Foundations.BooleanAnalysis.Variance
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact formulas and asymptotics for `Tribes_{w, 2^w}`

This module formalizes [O'Donnell, Exercise 2.13][ODonnell2014] for the tribes function
`f = Tribes_{w, 2^w}` on `n = w 2^w` bits:

* **Part (a) — Expectation and variance:**
  * `BitString.expect_signVal_tribes` and `BitString.variance_signVal_tribes` compute the exact
    expectation `𝔼[f] = 2 (1 - 2^{-w})^s - 1` and variance
    `Var[f] = 4 (1 - 2^{-w})^s (1 - (1 - 2^{-w})^s)` for general `Tribes_{w, s}`.
  * Combining the explicit approximation `0 ≤ e^{-1} - (1 - 2^{-w})^{2^w} ≤ e^{-1} 2^{-w}`
    with `Tribes.lean` yields `BitString.tendsto_expect_signVal_tribes_two_pow`
    (`𝔼[f] → 2 e^{-1} - 1`), `BitString.tendsto_variance_signVal_tribes_two_pow`
    (`Var[f] → 4 e^{-1} (1 - e^{-1})`), and explicit `O((log n) / n)` error bounds in
    `n = w 2^w` (`BitString.abs_expect_signVal_tribes_two_pow_sub_le`,
    `BitString.abs_variance_signVal_tribes_two_pow_sub_le`).
* **Part (b) — Discrete derivative:**
  * `BitString.derivative_finProdFinEquiv_tribes` characterizes `D_{(j₀, i₀)} Tribes_{w, s}(x)` as
    the `{0, 1}` indicator that all other bits in tribe `j₀` are `true` and every other tribe has
    at least one `false` bit.
* **Part (c) — Coordinate and total influences:**
  * Pairing the exact formulas `TribesInfluence.influence_tribes` and
    `TribesInfluence.totalInfluence_tribes` with `n = 2^w w` (`log₂ n / w → 1`),
    `BitString.tendsto_totalInfluence_tribes_two_pow_div_logb` proves
    `I[Tribes_{w, 2^w}] / log₂ n → 2 e^{-1}` (equivalently
    `BitString.tendsto_totalInfluence_tribes_two_pow_div_log`, `I[f] / ln n → 2 e^{-1} / ln 2`),
    and `BitString.eventually_influence_tribes_two_pow_div_logb` proves
    `Inf_i[Tribes_{w, 2^w}] = (2 e^{-1} ± o(1)) (log₂ n) / n` uniformly in `i`.

## Main results

* `Cslib.BitString.expect_signVal_tribes`, `Cslib.BitString.variance_signVal_tribes`,
  `Cslib.BitString.tendsto_expect_signVal_tribes_two_pow`,
  `Cslib.BitString.tendsto_variance_signVal_tribes_two_pow`,
  `Cslib.BitString.abs_expect_signVal_tribes_two_pow_sub_le`,
  `Cslib.BitString.abs_variance_signVal_tribes_two_pow_sub_le`: Exercise 2.13(a).
* `Cslib.BitString.derivative_finProdFinEquiv_tribes`: Exercise 2.13(b).
* `Cslib.BitString.tendsto_totalInfluence_tribes_two_pow_div_logb`,
  `Cslib.BitString.tendsto_totalInfluence_tribes_two_pow_div_log`,
  `Cslib.BitString.eventually_influence_tribes_two_pow_div_logb`: Exercise 2.13(c).

## References

* [R. O'Donnell, *Analysis of Boolean Functions*][ODonnell2014], §2.6, Exercise 2.13, p. 62.
-/

public section

namespace Cslib.BitString

open Filter Real
open scoped Topology BigOperators

/-! ### Part (a): Exact expectation, variance, and asymptotics -/

/-- **Exact sign expectation of `Tribes_{w, s}`** [O'Donnell, Exercise 2.13(a)][ODonnell2014]:
`𝔼[Tribes_{w, s}] = 2 (1 - 2^{-w})^s - 1` (under `signVal`: `false ↦ +1`, `true ↦ -1`). -/
theorem expect_signVal_tribes (w s : ℕ) :
    (𝔼 x : BitString (s * w), signVal (tribes w s x)) = 2 * (1 - (2⁻¹ : ℝ) ^ w) ^ s - 1 := by
  rw [← fourierCoeff_empty, fourierCoeff_signVal_tribes_empty]

/-- **Exact variance of `Tribes_{w, s}`** [O'Donnell, Exercise 2.13(a)][ODonnell2014]:
`Var[Tribes_{w, s}] = 4 (1 - 2^{-w})^s (1 - (1 - 2^{-w})^s)`. -/
theorem variance_signVal_tribes (w s : ℕ) :
    (𝔼 x : BitString (s * w),
        (signVal (tribes w s x) - 𝔼 y : BitString (s * w), signVal (tribes w s y)) ^ 2) =
      4 * (1 - (2⁻¹ : ℝ) ^ w) ^ s * (1 - (1 - (2⁻¹ : ℝ) ^ w) ^ s) := by
  rw [expect_sub_expect_sq_signVal, expect_signVal_tribes]
  ring

private theorem exp_neg_one_sub_pow_two_pow_bounds (w : ℕ) :
    0 ≤ exp (-1) - (1 - (2⁻¹ : ℝ) ^ w) ^ (2 ^ w) ∧
      exp (-1) - (1 - (2⁻¹ : ℝ) ^ w) ^ (2 ^ w) ≤ exp (-1) * (2⁻¹ : ℝ) ^ w := by
  have hprod : ((2 ^ w : ℕ) : ℝ) * (2⁻¹ : ℝ) ^ w = 1 := by
    rw [Nat.cast_pow, Nat.cast_ofNat, ← mul_pow, mul_inv_cancel₀ two_ne_zero, one_pow]
  have hu_le : (2⁻¹ : ℝ) ^ w ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hup : (1 - (2⁻¹ : ℝ) ^ w) ^ (2 ^ w) ≤ exp (-1) := by
    simpa [hprod] using Real.one_sub_pow_le_exp (c := 1) hu_le (by linarith)
  have hlo : exp (-1) ≤ (1 - (2⁻¹ : ℝ) ^ w) ^ (2 ^ w - 1) := by
    have ha : ((2 ^ w - 1 : ℕ) : ℝ) + 1 ≤ (2 : ℝ) ^ w := by
      have hnat : (2 ^ w - 1) + 1 = 2 ^ w := Nat.sub_add_cancel Nat.one_le_two_pow
      exact_mod_cast hnat.le
    simpa [inv_pow] using Real.exp_neg_one_le_one_sub_inv_pow ha
  have hmul := mul_le_mul_of_nonneg_right hlo (sub_nonneg.2 hu_le)
  rw [← pow_succ, Nat.sub_add_cancel Nat.one_le_two_pow] at hmul
  constructor <;> linarith

private theorem tendsto_pow_two_pow_tribes :
    Tendsto (fun w : ℕ => (1 - (2⁻¹ : ℝ) ^ w) ^ (2 ^ w)) atTop (𝓝 (exp (-1))) := by
  have hinv : Tendsto (fun w : ℕ => (2⁻¹ : ℝ) ^ w) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hlo : Tendsto (fun w : ℕ => exp (-1) - exp (-1) * (2⁻¹ : ℝ) ^ w)
      atTop (𝓝 (exp (-1))) := by
    simpa using (tendsto_const_nhds (x := exp (-1))).sub (hinv.const_mul (exp (-1)))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlo tendsto_const_nhds
    (fun w => by linarith [(exp_neg_one_sub_pow_two_pow_bounds w).2])
    (fun w => by linarith [(exp_neg_one_sub_pow_two_pow_bounds w).1])

/-- **Asymptotic expectation of `Tribes_{w, 2^w}`** [O'Donnell, Exercise 2.13(a)][ODonnell2014]:
`𝔼[Tribes_{w, 2^w}] → 2 e^{-1} - 1` as `w → ∞`. -/
theorem tendsto_expect_signVal_tribes_two_pow :
    Tendsto (fun w : ℕ => 𝔼 x : BitString (2 ^ w * w), signVal (tribes w (2 ^ w) x))
      atTop (𝓝 (2 * exp (-1) - 1)) := by
  simpa only [expect_signVal_tribes] using (tendsto_pow_two_pow_tribes.const_mul 2).sub_const 1

/-- **Asymptotic variance of `Tribes_{w, 2^w}`** [O'Donnell, Exercise 2.13(a)][ODonnell2014]:
`Var[Tribes_{w, 2^w}] → 4 e^{-1} (1 - e^{-1})` as `w → ∞`. -/
theorem tendsto_variance_signVal_tribes_two_pow :
    Tendsto (fun w : ℕ => 𝔼 x : BitString (2 ^ w * w),
        (signVal (tribes w (2 ^ w) x) -
          𝔼 y : BitString (2 ^ w * w), signVal (tribes w (2 ^ w) y)) ^ 2)
      atTop (𝓝 (4 * exp (-1) * (1 - exp (-1)))) := by
  simpa only [variance_signVal_tribes] using
    (tendsto_pow_two_pow_tribes.const_mul 4).mul (tendsto_pow_two_pow_tribes.const_sub 1)

private theorem inv_two_pow_le_logb_div {w : ℕ} (hw : 1 ≤ w) :
    (2⁻¹ : ℝ) ^ w ≤ logb 2 ((2 ^ w * w : ℕ) : ℝ) / ((2 ^ w * w : ℕ) : ℝ) := by
  have h1 : (2 : ℝ) ^ w ≤ ((2 ^ w * w : ℕ) : ℝ) := by
    have : 2 ^ w ≤ 2 ^ w * w := Nat.le_mul_of_pos_right _ hw
    exact_mod_cast this
  have hlog : (w : ℝ) ≤ logb 2 ((2 ^ w * w : ℕ) : ℝ) := by
    have hlog2 : logb 2 ((2 : ℝ) ^ w) = (w : ℝ) := by
      rw [logb_pow, logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one]
    rw [← hlog2]
    exact logb_le_logb_of_le (by norm_num) (by positivity) h1
  have hn_pos : (0 : ℝ) < ((2 ^ w * w : ℕ) : ℝ) := by positivity
  rw [le_div_iff₀ hn_pos]
  calc (2⁻¹ : ℝ) ^ w * ((2 ^ w * w : ℕ) : ℝ)
      = ((2⁻¹ : ℝ) ^ w * (2 : ℝ) ^ w) * w := by push_cast; ring
    _ = w := by rw [← mul_pow, inv_mul_cancel₀ two_ne_zero, one_pow, one_mul]
    _ ≤ logb 2 ((2 ^ w * w : ℕ) : ℝ) := hlog

/-- **Quantitative error bound for `𝔼[Tribes_{w, 2^w}]` in terms of `n = w 2^w`**
[O'Donnell, Exercise 2.13(a)][ODonnell2014]:
`|𝔼[Tribes_{w, 2^w}] - (2 e^{-1} - 1)| ≤ 2 e^{-1} (log₂ n) / n` for all `w ≥ 1`. -/
theorem abs_expect_signVal_tribes_two_pow_sub_le {w : ℕ} (hw : 1 ≤ w) :
    |(𝔼 x : BitString (2 ^ w * w), signVal (tribes w (2 ^ w) x)) - (2 * exp (-1) - 1)| ≤
      2 * exp (-1) * (logb 2 ((2 ^ w * w : ℕ) : ℝ) / ((2 ^ w * w : ℕ) : ℝ)) := by
  obtain ⟨hlo, hhi⟩ := exp_neg_one_sub_pow_two_pow_bounds w
  rw [expect_signVal_tribes, show 2 * (1 - (2⁻¹ : ℝ) ^ w) ^ (2 ^ w) - 1 - (2 * exp (-1) - 1) =
    -(2 * (exp (-1) - (1 - (2⁻¹ : ℝ) ^ w) ^ (2 ^ w))) by ring, abs_neg,
    abs_of_nonneg (by linarith)]
  calc 2 * (exp (-1) - (1 - (2⁻¹ : ℝ) ^ w) ^ (2 ^ w))
      ≤ 2 * (exp (-1) * (2⁻¹ : ℝ) ^ w) := by linarith
    _ = 2 * exp (-1) * (2⁻¹ : ℝ) ^ w := by ring
    _ ≤ 2 * exp (-1) * (logb 2 ((2 ^ w * w : ℕ) : ℝ) / ((2 ^ w * w : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_left (inv_two_pow_le_logb_div hw) (by positivity)

/-- **Quantitative error bound for `Var[Tribes_{w, 2^w}]` in terms of `n = w 2^w`**
[O'Donnell, Exercise 2.13(a)][ODonnell2014]:
`|Var[Tribes_{w, 2^w}] - 4 e^{-1}(1 - e^{-1})| ≤ 4 e^{-1} (log₂ n) / n` for all `w ≥ 1`. -/
theorem abs_variance_signVal_tribes_two_pow_sub_le {w : ℕ} (hw : 1 ≤ w) :
    |(𝔼 x : BitString (2 ^ w * w),
          (signVal (tribes w (2 ^ w) x) -
            𝔼 y : BitString (2 ^ w * w), signVal (tribes w (2 ^ w) y)) ^ 2) -
        4 * exp (-1) * (1 - exp (-1))| ≤
      4 * exp (-1) * (logb 2 ((2 ^ w * w : ℕ) : ℝ) / ((2 ^ w * w : ℕ) : ℝ)) := by
  obtain ⟨hlo, hhi⟩ := exp_neg_one_sub_pow_two_pow_bounds w
  set p : ℝ := (1 - (2⁻¹ : ℝ) ^ w) ^ (2 ^ w)
  have hp0 : 0 ≤ p := pow_nonneg (sub_nonneg.2 (pow_le_one₀ (by norm_num) (by norm_num))) _
  have he1 : exp (-1) ≤ 1 / 2 := exp_neg_one_lt_half.le
  rw [variance_signVal_tribes]
  have hfac : 4 * p * (1 - p) - 4 * exp (-1) * (1 - exp (-1)) =
      -(4 * (1 - (p + exp (-1))) * (exp (-1) - p)) := by ring
  have h1sub : 0 ≤ 1 - (p + exp (-1)) := by linarith
  have h1le : 1 - (p + exp (-1)) ≤ 1 := by linarith [exp_pos (-1)]
  rw [hfac, abs_neg, abs_of_nonneg (mul_nonneg (mul_nonneg (by norm_num) h1sub) hlo)]
  calc 4 * (1 - (p + exp (-1))) * (exp (-1) - p)
      ≤ 4 * 1 * (exp (-1) * (2⁻¹ : ℝ) ^ w) := by gcongr
    _ = 4 * exp (-1) * (2⁻¹ : ℝ) ^ w := by ring
    _ ≤ 4 * exp (-1) * (logb 2 ((2 ^ w * w : ℕ) : ℝ) / ((2 ^ w * w : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_left (inv_two_pow_le_logb_div hw) (by positivity)

/-! ### Part (b): Explicit discrete derivative of `Tribes_{w, s}` -/

/-- **Exercise 2.13(b) (discrete derivative of `Tribes_{w, s}`)**:
`D_{(j₀, i₀)} Tribes_{w, s}(x)` equals `1` if every other bit in tribe `j₀` is `true` and every
other tribe contains a `false` bit, and `0` otherwise [O'Donnell, Exercise 2.13(b)][ODonnell2014].
-/
theorem derivative_finProdFinEquiv_tribes (w s : ℕ) (j₀ : Fin s) (i₀ : Fin w)
    (x : BitString (s * w)) :
    derivative (finProdFinEquiv (j₀, i₀)) (fun y => signVal (tribes w s y)) x =
      if (∀ i ≠ i₀, x (finProdFinEquiv (j₀, i)) = true) ∧
          ∀ j ≠ j₀, ∃ i, x (finProdFinEquiv (j, i)) = false then 1 else 0 := by
  let k := finProdFinEquiv (j₀, i₀)
  have h0 : 0 ≤ derivative k (fun y => signVal (tribes w s y)) x :=
    derivative_signVal_nonneg_of_monotone (monotone_tribes w s) k x
  have hsq : derivative k (fun y => signVal (tribes w s y)) x =
      derivative k (fun y => signVal (tribes w s y)) x ^ 2 := by
    rw [sq_derivative_signVal, abs_of_nonneg h0]
  rw [hsq, sq_derivative_signVal_eq_ite]
  by_cases h : tribes w s (Function.update x k (!x k)) = tribes w s x
  · have hneg : ¬((∀ i ≠ i₀, x (finProdFinEquiv (j₀, i)) = true) ∧
        ∀ j ≠ j₀, ∃ i, x (finProdFinEquiv (j, i)) = false) := by
      rw [← tribes_update_ne_iff]
      exact not_not.2 h
    rw [ite_eq_left h, ite_eq_right hneg]
  · have hpos : (∀ i ≠ i₀, x (finProdFinEquiv (j₀, i)) = true) ∧
        ∀ j ≠ j₀, ∃ i, x (finProdFinEquiv (j, i)) = false :=
      (tribes_update_ne_iff x j₀ i₀).1 h
    rw [ite_eq_right h, ite_eq_left hpos]

/-! ### Part (c): Asymptotic influences and total influence of `Tribes_{w, 2^w}` -/

private theorem tendsto_log_two_pow_mul_div :
    Tendsto (fun w : ℕ => log ((2 ^ w * w : ℕ) : ℝ) / w) atTop (𝓝 (log 2)) := by
  have h1 := Cslib.ForMathlib.Real.tendsto_log_pow_div_natCast 1
  simp only [pow_one] at h1
  have h := h1.add_const (log 2)
  rw [zero_add] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with w hw
  have hwp : (0 : ℝ) < w := Nat.cast_pos.2 hw
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, log_mul (by positivity) hwp.ne', log_pow]
  field_simp
  ring

private theorem tendsto_logb_two_pow_mul_div :
    Tendsto (fun w : ℕ => logb 2 ((2 ^ w * w : ℕ) : ℝ) / w) atTop (𝓝 1) := by
  have hlog2 : (0 : ℝ) < log 2 := log_pos (by norm_num)
  have h := tendsto_log_two_pow_mul_div.div_const (log 2)
  rw [div_self hlog2.ne'] at h
  exact h.congr fun w => by simp [logb, div_div, mul_comm]

/-- **Exercise 2.13(c) (total influence of `Tribes_{w, 2^w}` in base-2 log)**:
with `n = w 2^w`, `I[Tribes_{w, 2^w}] / log₂ n → 2 e^{-1}` as `w → ∞`
[O'Donnell, Exercise 2.13(c)][ODonnell2014]. -/
theorem tendsto_totalInfluence_tribes_two_pow_div_logb :
    Tendsto (fun w : ℕ =>
        totalInfluence (fun x => signVal (tribes w (2 ^ w) x)) /
          logb 2 ((2 ^ w * w : ℕ) : ℝ))
      atTop (𝓝 (2 * exp (-1))) := by
  have hinv : Tendsto (fun w : ℕ => (2⁻¹ : ℝ) ^ w) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hbase : Tendsto (fun w : ℕ => 1 - (2⁻¹ : ℝ) ^ w) atTop (𝓝 1) := by
    simpa using hinv.const_sub 1
  have hnum := (tendsto_pow_two_pow_tribes.const_mul 2).div hbase one_ne_zero
  rw [div_one] at hnum
  have h := hnum.div tendsto_logb_two_pow_mul_div one_ne_zero
  rw [div_one] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with w hw
  have hw1 : 1 ≤ w := by omega
  have hwp : (0 : ℝ) < w := Nat.cast_pos.2 hw1
  have h1u : 0 < 1 - (2⁻¹ : ℝ) ^ w :=
    sub_pos.2 (pow_lt_one₀ (by norm_num) (by norm_num) (by omega))
  have hlog_pos : 0 < logb 2 ((2 ^ w * w : ℕ) : ℝ) := by
    have hgt : (1 : ℝ) < ((2 ^ w * w : ℕ) : ℝ) := by
      have : 1 < 2 ^ w * w := by
        have h2 : 2 ≤ 2 ^ w := by
          calc 2 = 2 ^ 1 := by norm_num
            _ ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hw1
        nlinarith
      exact_mod_cast this
    exact logb_pos (by norm_num) hgt
  have he1 : (2⁻¹ : ℝ) ^ (w - 1) = 2 * (2⁻¹ : ℝ) ^ w := by
    conv_rhs => rw [← Nat.sub_add_cancel hw1, pow_succ]
    ring
  have he2 : (1 - (2⁻¹ : ℝ) ^ w) ^ (2 ^ w) / (1 - (2⁻¹ : ℝ) ^ w) =
      (1 - (2⁻¹ : ℝ) ^ w) ^ (2 ^ w - 1) := by
    rw [div_eq_iff h1u.ne', ← pow_succ, Nat.sub_add_cancel Nat.one_le_two_pow]
  have hcancel : (2 : ℝ) ^ w * (2⁻¹ : ℝ) ^ w = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ two_ne_zero, one_pow]
  simp only [Pi.div_apply]
  rw [totalInfluence_tribes, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, he1,
    mul_div_assoc 2, he2]
  have hI : (2 : ℝ) ^ w * (w : ℝ) * (2 * (2⁻¹ : ℝ) ^ w * (1 - (2⁻¹ : ℝ) ^ w) ^ (2 ^ w - 1)) =
      (w : ℝ) * (2 * (1 - (2⁻¹ : ℝ) ^ w) ^ (2 ^ w - 1)) := by
    calc (2 : ℝ) ^ w * (w : ℝ) * (2 * (2⁻¹ : ℝ) ^ w * (1 - (2⁻¹ : ℝ) ^ w) ^ (2 ^ w - 1))
        = ((2 : ℝ) ^ w * (2⁻¹ : ℝ) ^ w) * ((w : ℝ) * (2 * (1 - (2⁻¹ : ℝ) ^ w) ^ (2 ^ w - 1))) := by
          ring
      _ = (w : ℝ) * (2 * (1 - (2⁻¹ : ℝ) ^ w) ^ (2 ^ w - 1)) := by rw [hcancel, one_mul]
  rw [hI]
  field_simp

/-- **Exercise 2.13(c) (total influence of `Tribes_{w, 2^w}` in natural log)**:
with `n = w 2^w`, `I[Tribes_{w, 2^w}] / ln n → 2 e^{-1} / ln 2` as `w → ∞`
[O'Donnell, Exercise 2.13(c)][ODonnell2014]. -/
theorem tendsto_totalInfluence_tribes_two_pow_div_log :
    Tendsto (fun w : ℕ =>
        totalInfluence (fun x => signVal (tribes w (2 ^ w) x)) /
          log ((2 ^ w * w : ℕ) : ℝ))
      atTop (𝓝 (2 * exp (-1) / log 2)) := by
  have hlog2 : log 2 ≠ 0 := (log_pos (by norm_num)).ne'
  have h := tendsto_totalInfluence_tribes_two_pow_div_logb.div_const (log 2)
  exact h.congr fun w => by
    simp only [logb]
    field_simp

/-- **Exercise 2.13(c) (individual coordinate influences of `Tribes_{w, 2^w}`)**:
with `n = w 2^w`, `Inf_i[Tribes_{w, 2^w}] = (2 e^{-1} ± o(1)) (log₂ n) / n` uniformly in `i`
[O'Donnell, Exercise 2.13(c)][ODonnell2014]. -/
theorem eventually_influence_tribes_two_pow_div_logb {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ w : ℕ in atTop, ∀ i : Fin (2 ^ w * w),
      |influence i (fun x => signVal (tribes w (2 ^ w) x)) /
          (logb 2 ((2 ^ w * w : ℕ) : ℝ) / ((2 ^ w * w : ℕ) : ℝ)) - 2 * exp (-1)| < ε := by
  filter_upwards [(Metric.tendsto_nhds.mp tendsto_totalInfluence_tribes_two_pow_div_logb) ε hε]
    with w hw i
  rw [Real.dist_eq, totalInfluence_tribes] at hw
  rw [influence_tribes, div_div_eq_mul_div, mul_comm]
  exact hw

end Cslib.BitString
