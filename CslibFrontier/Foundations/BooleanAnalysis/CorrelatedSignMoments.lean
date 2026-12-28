/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Analysis.Real.Sqrt
import CslibFrontier.Foundations.BooleanAnalysis.RademacherBerryEsseen

/-!
# Normalized third moments of correlated signs

For the two-dimensional application of the Berry–Esseen inequality in
[O'Donnell, Exercise 5.33][ODonnell2014], whitening a summand multiplies its
squared magnitude by a factor depending only on whether the signs agree.
The rare large factor near a singular correlation is compensated by its probability.

## Main results

* `Cslib.BitString.inv_signCorrelationMatrix` factors the inverse covariance.
* `Cslib.BitString.dotProduct_inv_signCorrelationMatrix` computes the quadratic form.
* `Cslib.BitString.sum_correlatedSign_thirdMoment_le` bounds the normalized third moments.
-/

public section

namespace Cslib.BitString

open Matrix Real Finset

local notation "Σ₂" => fun ρ : ℝ => !![1, ρ; ρ, 1]

/-- The inverse covariance of two standard signs with correlation `ρ`,
factored as in [O'Donnell, Exercise 5.33(a)][ODonnell2014]. -/
theorem inv_signCorrelationMatrix {ρ : ℝ} (hρ : |ρ| < 1) :
    (Σ₂ ρ)⁻¹ = !![1, -ρ; 0, 1] * !![1, 0; 0, (1 - ρ ^ 2)⁻¹] * !![1, 0; -ρ, 1] := by
  have h : 0 < 1 - ρ ^ 2 := by nlinarith [sq_abs ρ, abs_nonneg ρ]
  apply Matrix.inv_eq_right_inv
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp <;> ring

/-- For two coordinates of the same absolute size, only their relative sign
matters [O'Donnell, Exercise 5.33(b)][ODonnell2014]. -/
theorem dotProduct_inv_signCorrelationMatrix {ρ : ℝ} (hρ : |ρ| < 1)
    {x y : ℝ} (h : |x| = |y|) :
    ![x, y] ⬝ᵥ ((Σ₂ ρ)⁻¹ *ᵥ ![x, y]) =
      2 * x ^ 2 / (if x = y then 1 + ρ else 1 - ρ) := by
  have hp : 0 < 1 + ρ := by linarith [(abs_lt.mp hρ).1]
  have hm : 0 < 1 - ρ := by linarith [(abs_lt.mp hρ).2]
  rw [inv_signCorrelationMatrix hρ, show 1 - ρ ^ 2 = (1 - ρ) * (1 + ρ) by ring]
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.mul_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.of_apply]
  split
  · subst y
    field_simp
    ring
  · rw [(abs_eq_abs.mp h).resolve_left (by assumption)]
    field_simp
    ring

private theorem weighted_cube_le {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (hq2 : q ≤ 2)
    (x : ℝ) :
    p / 2 * (√(2 * x ^ 2 / p)) ^ 3 ≤ 2 * |x| ^ 3 / √(p * q) := by
  have h : √(2 * x ^ 2 / p) * √(p * q) ≤ 2 * |x| := by
    rw [← sqrt_mul (by positivity), sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    field_simp
    nlinarith [mul_le_mul_of_nonneg_right hq2 (sq_nonneg x), sq_abs x]
  rw [pow_succ _ 2, sq_sqrt (by positivity), le_div_iff₀ (by positivity)]
  calc
    _ = x ^ 2 * (√(2 * x ^ 2 / p) * √(p * q)) := by field_simp
    _ ≤ x ^ 2 * (2 * |x|) := mul_le_mul_of_nonneg_left h (sq_nonneg _)
    _ = _ := by
      rw [pow_succ |x| 2, sq_abs]
      ring

/-- **Third-moment estimate for the correlated-sign application of Berry–Esseen**
[O'Donnell, Exercise 5.33(c)][ODonnell2014]. For a fixed first sign the second
agrees with probability `(1 + ρ) / 2`. Simultaneously reversing both signs
preserves the quadratic form. Thus one representative per case suffices. -/
theorem sum_correlatedSign_thirdMoment_le {ι : Type*} [Fintype ι] {a : ι → ℝ}
    {ε ρ : ℝ} (hρ : |ρ| < 1) (ha : ∑ i, a i ^ 2 = 1) (hreg : ∀ i, |a i| ≤ ε) :
    let m (x y : ℝ) := (√(![x, y] ⬝ᵥ ((Σ₂ ρ)⁻¹ *ᵥ ![x, y]))) ^ 3
    ∑ i, ((1 + ρ) / 2 * m (a i) (a i) + (1 - ρ) / 2 * m (a i) (-a i)) ≤
      4 * ε / √(1 - ρ ^ 2) := by
  intro m
  have hp : 0 < 1 + ρ := by linarith [(abs_lt.mp hρ).1]
  have hm : 0 < 1 - ρ := by linarith [(abs_lt.mp hρ).2]
  have hd : 0 < 1 - ρ ^ 2 := by nlinarith [sq_abs ρ, abs_nonneg ρ]
  refine le_trans (b := ∑ i, 4 * |a i| ^ 3 / √(1 - ρ ^ 2)) (sum_le_sum ?_) ?_
  · intro i _
    by_cases hi : a i = 0
    · simp [hi, m]
    have hn : a i ≠ -a i := fun he => hi (by linarith)
    simp only [m, dotProduct_inv_signCorrelationMatrix hρ (rfl : |a i| = |a i|),
      dotProduct_inv_signCorrelationMatrix hρ (abs_neg (a i)).symm, ite_true, ite_eq_right hn]
    have h₁ := weighted_cube_le hp hm (by linarith) (a i)
    have h₂ := weighted_cube_le hm hp (by linarith) (a i)
    rw [show (1 + ρ) * (1 - ρ) = 1 - ρ ^ 2 by ring] at h₁
    rw [show (1 - ρ) * (1 + ρ) = 1 - ρ ^ 2 by ring] at h₂
    exact (add_le_add h₁ h₂).trans_eq (by ring)
  · rw [← sum_div, ← mul_sum]
    gcongr
    exact sum_abs_cube_le_of_sum_sq_eq_one ha hreg

end Cslib.BitString
