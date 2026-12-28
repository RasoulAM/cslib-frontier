/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/
module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The error rate estimate of a speech decoder

The Project 25 vocoders estimate the error rate of the channel by a recursion of the form
`x ← a * x + g r`, where `g r` is proportional to the number of errors corrected in the received
frame `r`. This file bounds the estimate after a list of frames.

## Main results

* `Cslib.foldl_affine_le`: if `0 ≤ a` and `g r ≤ (1 - a) * L` for each frame, the estimate is at
  most `L + a ^ n * (x - L)` after `n` frames.
* `Cslib.foldl_affine_eq`: with equality for each frame, it is equal to this.
-/

public section

namespace Cslib

variable {ρ : Type*} {a L : ℝ} {g : ρ → ℝ}

/-- If `0 ≤ a` and each input is at most `(1 - a) * L`, the value after `n` steps from `x` is at
most `L + a ^ n * (x - L)`. -/
theorem foldl_affine_le (ha : 0 ≤ a) (rs : List ρ) (h : ∀ r ∈ rs, g r ≤ (1 - a) * L) (x : ℝ) :
    rs.foldl (fun x r => a * x + g r) x ≤ L + a ^ rs.length * (x - L) := by
  induction rs generalizing x with
  | nil => simp
  | cons r rs ih =>
    have hr := h r List.mem_cons_self
    refine (ih (fun r' h' => h r' (List.mem_cons_of_mem r h')) _).trans ?_
    have := mul_le_mul_of_nonneg_left hr (pow_nonneg ha rs.length)
    rw [List.length_cons, pow_succ]
    linarith

/-- If each input is `(1 - a) * L`, the value after `n` steps from `x` is `L + a ^ n * (x - L)`, for
any `a`. -/
theorem foldl_affine_eq (rs : List ρ) (h : ∀ r ∈ rs, g r = (1 - a) * L) (x : ℝ) :
    rs.foldl (fun x r => a * x + g r) x = L + a ^ rs.length * (x - L) := by
  induction rs generalizing x with
  | nil => simp
  | cons r rs ih =>
    rw [List.foldl_cons, ih fun r' h' => h r' (List.mem_cons_of_mem r h'),
      h r List.mem_cons_self, List.length_cons, pow_succ]
    ring

end Cslib
