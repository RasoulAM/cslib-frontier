/-
Copyright (c) 2026-2027 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate (Mathlib)

public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Real.Sqrt

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Ratio inequalities on the unit interval

Collects two elementary real ratio inequalities used in analytical parallel repetition:

* `Cslib.ForMathlib.Real.div_two_sub_sum_le`: convexity (Jensen) inequality for `t ↦ t / (2 - t)`
  on `(-∞, 2)` via Cauchy–Schwarz.
* `Cslib.ForMathlib.Real.two_sqrt_div_one_add_mono`: monotonicity of `x ↦ 2 * √x / (1 + x)` on
  `[0, 1]`.

## Main results

* `Cslib.ForMathlib.Real.div_two_sub_sum_le`: `(∑ i ∈ s, p i * t i) / (2 - ∑ i ∈ s, p i * t i) ≤
  ∑ i ∈ s, p i * (t i / (2 - t i))` for nonnegative weights summing to `1` and `t i < 2`.
* `Cslib.ForMathlib.Real.two_sqrt_div_one_add_mono`: `2 * √x / (1 + x) ≤ 2 * √y / (1 + y)` for
  `0 ≤ x ≤ y ≤ 1`.
-/

public section

namespace Cslib.ForMathlib.Real

open Finset
open scoped BigOperators

/-- Convexity (Jensen) inequality for `t ↦ t / (2 - t)` on `(-∞, 2)`: for nonnegative weights
summing to `1` and values `t i < 2`,
`(∑ i ∈ s, p i * t i) / (2 - ∑ i ∈ s, p i * t i) ≤ ∑ i ∈ s, p i * (t i / (2 - t i))`. -/
theorem div_two_sub_sum_le {ι : Type*} (s : Finset ι) {p t : ι → ℝ} (hp : ∀ i ∈ s, 0 ≤ p i)
    (hsum : ∑ i ∈ s, p i = 1) (ht : ∀ i ∈ s, t i < 2) :
    (∑ i ∈ s, p i * t i) / (2 - ∑ i ∈ s, p i * t i) ≤
      ∑ i ∈ s, p i * (t i / (2 - t i)) := by
  have h2t : ∀ i ∈ s, 0 < 2 - t i := fun i hi => by linarith [ht i hi]
  have hsub_eq : 2 - ∑ i ∈ s, p i * t i = ∑ i ∈ s, p i * (2 - t i) := by
    simp_rw [mul_sub, sum_sub_distrib, ← sum_mul, hsum, one_mul]
  have h2avg : 0 < 2 - ∑ i ∈ s, p i * t i := by
    rw [hsub_eq]
    have ⟨i₀, hi₀, hp₀⟩ : ∃ i ∈ s, 0 < p i := by
      by_contra h
      push Not at h
      linarith [sum_eq_zero fun i hi => le_antisymm (h i hi) (hp i hi)]
    exact (mul_pos hp₀ (h2t i₀ hi₀)).trans_le
      (single_le_sum (fun i hi => mul_nonneg (hp i hi) (h2t i hi).le) hi₀)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq s
    (fun i => Real.sqrt (p i * (2 - t i))) (fun i => Real.sqrt (p i / (2 - t i)))
  rw [(sum_congr rfl fun i hi => by
      rw [← Real.sqrt_mul (mul_nonneg (hp i hi) (h2t i hi).le),
        show p i * (2 - t i) * (p i / (2 - t i)) = p i ^ 2 by field_simp [(h2t i hi).ne'],
        Real.sqrt_sq (hp i hi)]).trans hsum, one_pow,
    show ∑ i ∈ s, Real.sqrt (p i * (2 - t i)) ^ 2 = 2 - ∑ i ∈ s, p i * t i by
      rw [hsub_eq]
      exact sum_congr rfl fun i hi => Real.sq_sqrt (mul_nonneg (hp i hi) (h2t i hi).le),
    sum_congr rfl fun i hi => Real.sq_sqrt (div_nonneg (hp i hi) (h2t i hi).le)] at hcs
  have hinv : 1 / (2 - ∑ i ∈ s, p i * t i) ≤ ∑ i ∈ s, p i / (2 - t i) :=
    (div_le_iff₀ h2avg).mpr (by linarith)
  rw [show (∑ i ∈ s, p i * t i) / (2 - ∑ i ∈ s, p i * t i) =
        2 * (1 / (2 - ∑ i ∈ s, p i * t i)) - 1 by field_simp [h2avg.ne']; ring,
    show ∑ i ∈ s, p i * (t i / (2 - t i)) = 2 * (∑ i ∈ s, p i / (2 - t i)) - 1 by
      rw [show ∑ i ∈ s, p i * (t i / (2 - t i)) = ∑ i ∈ s, (2 * (p i / (2 - t i)) - p i) from
        sum_congr rfl fun i hi => by field_simp [(h2t i hi).ne']; ring,
        sum_sub_distrib, ← mul_sum, hsum]]
  linarith

/-- Monotonicity of `x ↦ 2 * √x / (1 + x)` on `[0, 1]`. -/
theorem two_sqrt_div_one_add_mono {x y : ℝ} (hx0 : 0 ≤ x) (hxy : x ≤ y) (hy1 : y ≤ 1) :
    2 * Real.sqrt x / (1 + x) ≤ 2 * Real.sqrt y / (1 + y) := by
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  have hprod : Real.sqrt x * Real.sqrt y ≤ 1 := by
    nlinarith [Real.sqrt_nonneg x, Real.sqrt_le_sqrt hxy, Real.sqrt_le_one.mpr hy1]
  have halg : 2 * Real.sqrt y * (1 + Real.sqrt x ^ 2) - 2 * Real.sqrt x * (1 + Real.sqrt y ^ 2) =
      2 * ((Real.sqrt y - Real.sqrt x) * (1 - Real.sqrt x * Real.sqrt y)) := by ring
  rw [Real.sq_sqrt hx0, Real.sq_sqrt (hx0.trans hxy)] at halg
  linarith [mul_nonneg (sub_nonneg.mpr (Real.sqrt_le_sqrt hxy)) (sub_nonneg.mpr hprod)]

end Cslib.ForMathlib.Real
