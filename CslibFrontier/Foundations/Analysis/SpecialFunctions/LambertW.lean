/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Will Oursler
-/

module
-- upstream: candidate (Mathlib, `Mathlib/Analysis/SpecialFunctions/LambertW.lean`)

public import CslibFrontier.Init
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Principal branch of the Lambert `W` function

Defines the principal (upper) real branch `Cslib.ForMathlib.lambertW0 : ℝ → ℝ` of the Lambert `W`
function, mapping `x ∈ [-exp (-1), ∞)` to the unique `w ≥ -1` satisfying `w * exp w = x` (with
out-of-domain fallback `-1` for `x < -exp (-1)`), and proves its defining equation, uniqueness,
special values (`0`, `exp 1`, `-exp (-1)`), strict monotonicity on `[-exp (-1), ∞)`, positivity on
`(0, ∞)`, and order equivalence `lambertW0 x ≤ w ↔ x ≤ w * exp w`.

## Main definitions

* `Cslib.ForMathlib.lambertW0`: principal real branch `W₀` of the Lambert `W` function.

## Main results

* `Cslib.ForMathlib.exists_mul_exp_eq`: existence of `w ≥ -1` with `w * exp w = x` for
  `x ≥ -exp (-1)`.
* `Cslib.ForMathlib.neg_one_le_lambertW0`: `-1 ≤ lambertW0 x` for all `x : ℝ`.
* `Cslib.ForMathlib.lambertW0_mul_exp`: `lambertW0 x * exp (lambertW0 x) = x` for `x ≥ -exp (-1)`.
* `Cslib.ForMathlib.lambertW0_eq_of_mul_exp_eq`: uniqueness on `[-1, ∞)`.
* `Cslib.ForMathlib.lambertW0_strictMonoOn`: strict monotonicity on `[-exp (-1), ∞)`.
* `Cslib.ForMathlib.lambertW0_le_iff`: `lambertW0 x ≤ w ↔ x ≤ w * exp w` for `x ≥ -exp (-1)` and
  `w ≥ -1`.

## References

* [R. M. Corless, G. H. Gonnet, D. E. G. Hare, D. J. Jeffrey, and D. E. Knuth, *On the Lambert W
  Function*](https://doi.org/10.1007/BF02124750), Advances in Computational Mathematics 5 (1996),
  329–359.
-/

public noncomputable section

namespace Cslib.ForMathlib

open Set

private theorem mul_exp_strictMonoOn :
    StrictMonoOn (fun w : ℝ => w * Real.exp w) (Ici (-1 : ℝ)) := by
  intro u hu v hv huv
  have hu' : (-1 : ℝ) ≤ u := hu
  have hexp_u : 0 < Real.exp u := Real.exp_pos u
  have hexp_v : 0 < Real.exp v := Real.exp_pos v
  by_cases hv0 : 0 ≤ v
  · have hlt : v - u + 1 < Real.exp (v - u) := Real.add_one_lt_exp (sub_ne_zero.mpr huv.ne')
    have hmul : u < v * Real.exp (v - u) := by nlinarith
    have h1 : u * Real.exp u < v * Real.exp (v - u) * Real.exp u :=
      mul_lt_mul_of_pos_right hmul hexp_u
    rwa [mul_assoc, ← Real.exp_add, sub_add_cancel] at h1
  · push Not at hv0
    have hlt : u - v + 1 < Real.exp (u - v) := Real.add_one_lt_exp (sub_ne_zero.mpr huv.ne)
    have hmul : u * Real.exp (u - v) < v := by nlinarith
    have h1 : u * Real.exp (u - v) * Real.exp v < v * Real.exp v :=
      mul_lt_mul_of_pos_right hmul hexp_v
    rwa [mul_assoc, ← Real.exp_add, sub_add_cancel] at h1

/-- Existence of a solution `w ≥ -1` to `w * exp w = x` for every `x ≥ -exp (-1)`. -/
theorem exists_mul_exp_eq {x : ℝ} (hx : -Real.exp (-1) ≤ x) :
    ∃ w : ℝ, -1 ≤ w ∧ w * Real.exp w = x := by
  set b : ℝ := max 0 x
  have hb0 : 0 ≤ b := le_max_left 0 x
  have hab : (-1 : ℝ) ≤ b := by linarith
  have hcont : ContinuousOn (fun w : ℝ => w * Real.exp w) (Icc (-1) b) :=
    (continuous_id.mul Real.continuous_exp).continuousOn
  have hlo : (-1 : ℝ) * Real.exp (-1) ≤ x := by linarith
  have hhi : x ≤ b * Real.exp b := by
    have hexp : (1 : ℝ) ≤ Real.exp b := Real.one_le_exp hb0
    exact (le_max_right 0 x).trans (by nlinarith)
  obtain ⟨w, hw, hweq⟩ := intermediate_value_Icc hab hcont ⟨hlo, hhi⟩
  exact ⟨w, hw.1, hweq⟩

/-- Principal (upper) real branch `W₀` of the Lambert `W` function, mapping `x ∈ [-exp (-1), ∞)`
to the unique `w ≥ -1` satisfying `w * exp w = x`. For `x < -exp (-1)`, returns `-1`. -/
def lambertW0 (x : ℝ) : ℝ :=
  if h : -Real.exp (-1) ≤ x then Classical.choose (exists_mul_exp_eq h) else -1

/-- `-1 ≤ lambertW0 x` for every `x : ℝ` (including the out-of-domain fallback). -/
theorem neg_one_le_lambertW0 (x : ℝ) : -1 ≤ lambertW0 x := by
  rw [lambertW0]
  split_ifs with h
  · exact (Classical.choose_spec (exists_mul_exp_eq h)).1
  · exact le_rfl

/-- Defining equation `lambertW0 x * exp (lambertW0 x) = x` for `x ≥ -exp (-1)`. -/
theorem lambertW0_mul_exp {x : ℝ} (hx : -Real.exp (-1) ≤ x) :
    lambertW0 x * Real.exp (lambertW0 x) = x := by
  rw [lambertW0, dite_eq_left hx]
  exact (Classical.choose_spec (exists_mul_exp_eq hx)).2

/-- Uniqueness characterization of `lambertW0`: if `-1 ≤ w` and `w * exp w = x`, then
`lambertW0 x = w`. -/
theorem lambertW0_eq_of_mul_exp_eq {x w : ℝ} (hw : -1 ≤ w) (heq : w * Real.exp w = x) :
    lambertW0 x = w := by
  have hx : -Real.exp (-1) ≤ x := by
    rw [← heq, show -Real.exp (-1) = (-1 : ℝ) * Real.exp (-1) by ring]
    exact mul_exp_strictMonoOn.monotoneOn (mem_Ici.mpr le_rfl) hw hw
  exact mul_exp_strictMonoOn.injOn (neg_one_le_lambertW0 x) hw
    ((lambertW0_mul_exp hx).trans heq.symm)

/-- `lambertW0 (w * exp w) = w` for every `w ≥ -1`. -/
theorem lambertW0_mul_exp_self {w : ℝ} (hw : -1 ≤ w) : lambertW0 (w * Real.exp w) = w :=
  lambertW0_eq_of_mul_exp_eq hw rfl

/-- `lambertW0 0 = 0`. -/
@[simp]
theorem lambertW0_zero : lambertW0 0 = 0 :=
  lambertW0_eq_of_mul_exp_eq (by norm_num) (by simp)

/-- `lambertW0 (exp 1) = 1`. -/
@[simp]
theorem lambertW0_exp_one : lambertW0 (Real.exp 1) = 1 :=
  lambertW0_eq_of_mul_exp_eq (by norm_num) (by simp)

/-- `lambertW0 (-exp (-1)) = -1`. -/
@[simp]
theorem lambertW0_neg_exp_neg_one : lambertW0 (-Real.exp (-1)) = -1 :=
  lambertW0_eq_of_mul_exp_eq le_rfl (by ring)

/-- `lambertW0` is strictly increasing on `[-exp (-1), ∞)`. -/
theorem lambertW0_strictMonoOn : StrictMonoOn lambertW0 (Ici (-Real.exp (-1))) := by
  intro x hx y hy hxy
  by_contra hge
  push Not at hge
  have hle := mul_exp_strictMonoOn.monotoneOn (neg_one_le_lambertW0 y)
    (neg_one_le_lambertW0 x) hge
  rw [lambertW0_mul_exp hx, lambertW0_mul_exp hy] at hle
  linarith

/-- For `0 < x`, `0 < lambertW0 x`. -/
theorem lambertW0_pos {x : ℝ} (hx : 0 < x) : 0 < lambertW0 x := by
  have h0 : (-Real.exp (-1) : ℝ) ≤ 0 := neg_nonpos.mpr (Real.exp_pos _).le
  rw [← lambertW0_zero]
  exact lambertW0_strictMonoOn h0 (h0.trans hx.le) hx

/-- Order equivalence `lambertW0 x ≤ w ↔ x ≤ w * exp w` for `x ≥ -exp (-1)` and `w ≥ -1`. -/
theorem lambertW0_le_iff {x w : ℝ} (hx : -Real.exp (-1) ≤ x) (hw : -1 ≤ w) :
    lambertW0 x ≤ w ↔ x ≤ w * Real.exp w := by
  constructor
  · intro h
    have hle := mul_exp_strictMonoOn.monotoneOn (neg_one_le_lambertW0 x) hw h
    rwa [lambertW0_mul_exp hx] at hle
  · intro h
    by_contra hgt
    push Not at hgt
    have hlt : w * Real.exp w < lambertW0 x * Real.exp (lambertW0 x) :=
      mul_exp_strictMonoOn hw (neg_one_le_lambertW0 x) hgt
    rw [lambertW0_mul_exp hx] at hlt
    linarith

/-- Strict order equivalence `lambertW0 x < w ↔ x < w * exp w` for `x ≥ -exp (-1)` and `w ≥ -1`. -/
theorem lambertW0_lt_iff {x w : ℝ} (hx : -Real.exp (-1) ≤ x) (hw : -1 ≤ w) :
    lambertW0 x < w ↔ x < w * Real.exp w := by
  constructor
  · intro h
    have hlt := mul_exp_strictMonoOn (neg_one_le_lambertW0 x) hw h
    dsimp only at hlt
    rwa [lambertW0_mul_exp hx] at hlt
  · intro h
    by_contra hge
    push Not at hge
    have hle := mul_exp_strictMonoOn.monotoneOn hw (neg_one_le_lambertW0 x) hge
    rw [lambertW0_mul_exp hx] at hle
    linarith

end Cslib.ForMathlib
