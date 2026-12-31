/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Will Oursler
-/

module
-- upstream: candidate (Mathlib)

public import CslibFrontier.Init
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Tangent projection onto the unit sphere and sphere invariance of tangent ODEs

Defines the orthogonal projection `sphereProj x w = w - ⟪x, w⟫ • x` onto the tangent space
`T_x S = xᗮ` at a unit vector `x` in any real inner product space `E`, and proves its algebraic,
metric, and ODE invariance properties:

* **Orthogonality and Pythagorean identities:** `inner_sphereProj_self`,
  `inner_sphereProj_eq_norm_sq`, `norm_sphereProj_sq`, `norm_sphereProj_le`.
* **Unit-sphere inner-product and Lipschitz stability:** `abs_inner_sub_inner_le_of_unit`,
  `norm_sphereProj_sub_le`
  (`‖sphereProj x w - sphereProj y v‖ ≤ 2 * ‖w - v‖ + (‖w‖ + ‖v‖) * ‖x - y‖`).
* **Sphere invariance of ODEs:** `norm_eq_one_of_orthogonal_ode` (any curve with
  `⟪x(t), x'(t)⟫ = 0` and `‖x(0)‖ = 1` stays on the unit sphere) and
  `norm_eq_one_of_tangent_ode` (any curve solving `x'(t) = sphereProj (x t) (w t)` with continuous
  `w` and `‖x(0)‖ = 1` stays on the unit sphere for all `t ∈ ℝ`, via Grönwall's inequality).

## Main definitions

* `Cslib.ForMathlib.sphereProj`: tangent projection `w - ⟪x, w⟫ • x`.

## Main results

* `Cslib.ForMathlib.norm_sphereProj_sq`, `Cslib.ForMathlib.norm_sphereProj_le`,
  `Cslib.ForMathlib.norm_sphereProj_sub_le`: Pythagorean identity, nonexpansiveness, and
  stability of `sphereProj`.
* `Cslib.ForMathlib.norm_eq_one_of_orthogonal_ode`,
  `Cslib.ForMathlib.norm_eq_one_of_tangent_ode`: global unit-sphere invariance of orthogonal and
  tangent-projected ODEs.
-/

public noncomputable section

namespace Cslib.ForMathlib

open Set
open scoped RealInnerProductSpace BigOperators

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Orthogonal projection of `w` onto the tangent space `xᗮ` at a unit vector `x`:
`sphereProj x w = w - ⟪x, w⟫ • x`. -/
@[expose] def sphereProj (x w : E) : E :=
  w - ⟪x, w⟫ • x

/-- For a unit vector `x`, `sphereProj x w` is orthogonal to `x`. -/
theorem inner_sphereProj_self {x : E} (hx : ‖x‖ = 1) (w : E) :
    ⟪x, sphereProj x w⟫ = 0 := by
  simp only [sphereProj, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hx]
  ring

/-- Symmetry form: `⟪sphereProj x w, x⟫ = 0` for `‖x‖ = 1`. -/
theorem inner_sphereProj_self' {x : E} (hx : ‖x‖ = 1) (w : E) :
    ⟪sphereProj x w, x⟫ = 0 := by
  rw [real_inner_comm]
  exact inner_sphereProj_self hx w

/-- `sphereProj x` annihilates every scalar multiple of a unit vector `x`. -/
theorem sphereProj_self_smul {x : E} (hx : ‖x‖ = 1) (c : ℝ) :
    sphereProj x (c • x) = 0 := by
  simp [sphereProj, real_inner_smul_right, hx]

/-- `sphereProj x` is homogeneous in its second argument. -/
theorem sphereProj_smul (x w : E) (c : ℝ) :
    sphereProj x (c • w) = c • sphereProj x w := by
  simp only [sphereProj, real_inner_smul_right, smul_sub, mul_smul]

/-- `sphereProj x` is additive in its second argument. -/
theorem sphereProj_add (x w₁ w₂ : E) :
    sphereProj x (w₁ + w₂) = sphereProj x w₁ + sphereProj x w₂ := by
  simp only [sphereProj, inner_add_right, add_smul]
  abel

/-- `sphereProj x` commutes with finite sums in its second argument. -/
theorem sphereProj_sum {ι : Type*} (s : Finset ι) (x : E) (f : ι → E) :
    sphereProj x (∑ i ∈ s, f i) = ∑ i ∈ s, sphereProj x (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [sphereProj]
  | insert a t hat ih =>
    rw [Finset.sum_insert hat, Finset.sum_insert hat, sphereProj_add, ih]

/-- For `‖x‖ = 1`, `⟪sphereProj x w, w⟫ = ‖sphereProj x w‖ ^ 2`. -/
theorem inner_sphereProj_eq_norm_sq {x : E} (hx : ‖x‖ = 1) (w : E) :
    ⟪sphereProj x w, w⟫ = ‖sphereProj x w‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq]
  nth_rw 3 [sphereProj]
  rw [inner_sub_right, real_inner_smul_right, inner_sphereProj_self' hx w, mul_zero, sub_zero]

/-- Pythagorean identity for `sphereProj`: `‖sphereProj x w‖ ^ 2 = ‖w‖ ^ 2 - ⟪x, w⟫ ^ 2`
when `‖x‖ = 1`. -/
theorem norm_sphereProj_sq {x : E} (hx : ‖x‖ = 1) (w : E) :
    ‖sphereProj x w‖ ^ 2 = ‖w‖ ^ 2 - ⟪x, w⟫ ^ 2 := by
  rw [← inner_sphereProj_eq_norm_sq hx w, sphereProj, inner_sub_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq, sq ⟪x, w⟫]

/-- For `‖x‖ = 1`, `sphereProj x` is nonexpansive: `‖sphereProj x w‖ ≤ ‖w‖`. -/
theorem norm_sphereProj_le {x : E} (hx : ‖x‖ = 1) (w : E) :
    ‖sphereProj x w‖ ≤ ‖w‖ := by
  have hsq : ‖sphereProj x w‖ ^ 2 ≤ ‖w‖ ^ 2 := by
    rw [norm_sphereProj_sq hx w]
    linarith [sq_nonneg ⟪x, w⟫]
  nlinarith [norm_nonneg (sphereProj x w), norm_nonneg w]

/-- Lipschitz estimate for inner products on the unit sphere:
`|⟪x₁, x₂⟫ - ⟪y₁, y₂⟫| ≤ ‖x₁ - y₁‖ + ‖x₂ - y₂‖` whenever `‖x₂‖ = 1` and `‖y₁‖ = 1`. -/
theorem abs_inner_sub_inner_le_of_unit {x₁ x₂ y₁ y₂ : E}
    (hx₂ : ‖x₂‖ = 1) (hy₁ : ‖y₁‖ = 1) :
    |⟪x₁, x₂⟫ - ⟪y₁, y₂⟫| ≤ ‖x₁ - y₁‖ + ‖x₂ - y₂‖ := by
  have heq : ⟪x₁, x₂⟫ - ⟪y₁, y₂⟫ = ⟪x₁ - y₁, x₂⟫ + ⟪y₁, x₂ - y₂⟫ := by
    simp only [inner_sub_left, inner_sub_right]
    ring
  rw [heq]
  have h1 : |⟪x₁ - y₁, x₂⟫| ≤ ‖x₁ - y₁‖ := by
    calc |⟪x₁ - y₁, x₂⟫| ≤ ‖x₁ - y₁‖ * ‖x₂‖ := abs_real_inner_le_norm _ _
      _ = ‖x₁ - y₁‖ := by rw [hx₂, mul_one]
  have h2 : |⟪y₁, x₂ - y₂⟫| ≤ ‖x₂ - y₂‖ := by
    calc |⟪y₁, x₂ - y₂⟫| ≤ ‖y₁‖ * ‖x₂ - y₂‖ := abs_real_inner_le_norm _ _
      _ = ‖x₂ - y₂‖ := by rw [hy₁, one_mul]
  linarith [abs_add_le ⟪x₁ - y₁, x₂⟫ ⟪y₁, x₂ - y₂⟫]

/-- Stability estimate for `sphereProj` across two unit vectors `x, y`. -/
theorem norm_sphereProj_sub_le {x y : E} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (w v : E) :
    ‖sphereProj x w - sphereProj y v‖ ≤
      2 * ‖w - v‖ + (‖w‖ + ‖v‖) * ‖x - y‖ := by
  have hdecomp : ⟪x, w⟫ • x - ⟪y, v⟫ • y =
      ⟪x - y, w⟫ • x + ⟪y, w - v⟫ • x + ⟪y, v⟫ • (x - y) := by
    simp only [inner_sub_left, inner_sub_right, sub_smul, smul_sub]
    abel
  have h1 : ‖⟪x - y, w⟫ • x‖ ≤ ‖x - y‖ * ‖w‖ := by
    rw [norm_smul, Real.norm_eq_abs, hx, mul_one]
    exact abs_real_inner_le_norm (x - y) w
  have h2 : ‖⟪y, w - v⟫ • x‖ ≤ ‖w - v‖ := by
    rw [norm_smul, Real.norm_eq_abs, hx, mul_one]
    calc |⟪y, w - v⟫| ≤ ‖y‖ * ‖w - v‖ := abs_real_inner_le_norm y (w - v)
      _ = ‖w - v‖ := by rw [hy, one_mul]
  have h3 : ‖⟪y, v⟫ • (x - y)‖ ≤ ‖v‖ * ‖x - y‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    have h4 : |⟪y, v⟫| ≤ ‖v‖ := by
      calc |⟪y, v⟫| ≤ ‖y‖ * ‖v‖ := abs_real_inner_le_norm y v
        _ = ‖v‖ := by rw [hy, one_mul]
    exact mul_le_mul_of_nonneg_right h4 (norm_nonneg _)
  have hsub : sphereProj x w - sphereProj y v =
      (w - v) - (⟪x, w⟫ • x - ⟪y, v⟫ • y) := by
    unfold sphereProj; abel
  rw [hsub]
  have ht1 := norm_sub_le (w - v) (⟪x, w⟫ • x - ⟪y, v⟫ • y)
  have ht2 : ‖⟪x, w⟫ • x - ⟪y, v⟫ • y‖ ≤
      ‖⟪x - y, w⟫ • x‖ + ‖⟪y, w - v⟫ • x‖ + ‖⟪y, v⟫ • (x - y)‖ := by
    rw [hdecomp]
    exact (norm_add_le _ _).trans (by linarith [norm_add_le (⟪x - y, w⟫ • x) (⟪y, w - v⟫ • x)])
  linarith

/-- **Sphere invariance for orthogonal velocity fields:** if `x'(t) = v(t)` with `⟪x(t), v(t)⟫ = 0`
for all `t` and `‖x(0)‖ = 1`, then `‖x(t)‖ = 1` for all `t`. -/
theorem norm_eq_one_of_orthogonal_ode {x v : ℝ → E}
    (hx : ∀ t, HasDerivAt x (v t) t) (horth : ∀ t, ⟪x t, v t⟫ = 0)
    (h0 : ‖x 0‖ = 1) (t : ℝ) :
    ‖x t‖ = 1 := by
  have hd (s : ℝ) : HasDerivAt (fun τ => ⟪x τ, x τ⟫) 0 s := by
    have h := (hx s).inner ℝ (hx s)
    rw [real_inner_comm (x s) (v s), horth s, add_zero] at h
    exact h
  have hconst : ⟪x t, x t⟫ = ⟪x 0, x 0⟫ :=
    is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt) (fun s => (hd s).deriv) t 0
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, h0, one_pow] at hconst
  nlinarith [norm_nonneg (x t)]

/-- **Sphere invariance for tangent-projected ODEs:** if `x'(t) = sphereProj (x t) (w t)` for all
`t` with `w` continuous and `‖x(0)‖ = 1`, then `‖x(t)‖ = 1` for all `t ∈ ℝ`. -/
theorem norm_eq_one_of_tangent_ode {x w : ℝ → E}
    (hx : ∀ t, HasDerivAt x (sphereProj (x t) (w t)) t)
    (hw : Continuous w) (h0 : ‖x 0‖ = 1) (t : ℝ) :
    ‖x t‖ = 1 := by
  let h : ℝ → ℝ := fun s => ⟪x s, x s⟫ - 1
  have hh0 : h 0 = 0 := by simp [h, h0]
  have hh_deriv (s : ℝ) : HasDerivAt h ((-2 * ⟪x s, w s⟫) * h s) s := by
    refine (((hx s).inner ℝ (hx s)).sub_const (1 : ℝ)).congr_deriv ?_
    rw [real_inner_comm (x s) (sphereProj (x s) (w s))]
    simp only [sphereProj, inner_sub_right, real_inner_smul_right, h]
    ring
  have hx_cont : Continuous x :=
    (show Differentiable ℝ x from fun s => (hx s).differentiableAt).continuous
  have hh_cont : Continuous h := (hx_cont.inner hx_cont).sub continuous_const
  have ha_cont : Continuous (fun s => -2 * ⟪x s, w s⟫) :=
    continuous_const.mul (hx_cont.inner hw)
  have hh_zero : h t = 0 := by
    rcases le_total 0 t with ht | ht
    · obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
        (ha_cont.continuousOn (s := Icc 0 t))
      exact eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right
        hh_cont.continuousOn
        (fun s _ => (hh_deriv s).hasDerivWithinAt)
        hh0
        (fun s hs => by
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_right (hC s (Ico_subset_Icc_self hs)) (norm_nonneg _))
        t ⟨ht, le_rfl⟩
    · let g : ℝ → ℝ := fun s => h (-s)
      have hg_deriv (s : ℝ) : HasDerivAt g ((2 * ⟪x (-s), w (-s)⟫) * g s) s :=
        ((hh_deriv (-s)).comp s (hasDerivAt_neg s)).congr_deriv (by dsimp only [g]; ring)
      have hb_cont : Continuous (fun s => 2 * ⟪x (-s), w (-s)⟫) :=
        continuous_const.mul ((hx_cont.comp continuous_neg).inner (hw.comp continuous_neg))
      obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
        (hb_cont.continuousOn (s := Icc 0 (-t)))
      have hg_zero : g (-t) = 0 :=
        eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right (a := 0) (b := -t)
          (hh_cont.comp continuous_neg).continuousOn
          (fun s _ => (hg_deriv s).hasDerivWithinAt)
          (by simpa [g] using hh0)
          (fun s hs => by
            rw [norm_mul]
            exact mul_le_mul_of_nonneg_right (hC s (Ico_subset_Icc_self hs)) (norm_nonneg _))
          (-t) ⟨by linarith, le_rfl⟩
      simpa [g] using hg_zero
  have hsq : ‖x t‖ ^ 2 = 1 := by
    have : ⟪x t, x t⟫ - 1 = 0 := hh_zero
    rw [real_inner_self_eq_norm_sq] at this
    linarith
  nlinarith [norm_nonneg (x t)]

/-! ### Non-vacuity witness -/

/-- Witness: on `ℝ`, the tangent projection at the unit vector `1` annihilates every vector. -/
private example (w : ℝ) : sphereProj (1 : ℝ) w = 0 := by
  simpa using sphereProj_self_smul (x := (1 : ℝ)) (by simp) w

end Cslib.ForMathlib
