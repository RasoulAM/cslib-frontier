/-
Copyright (c) 2026 Richard Dodson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Richard Dodson
-/

module
-- upstream: candidate

public import CslibFrontier.GameTheory.Debate.SAT.KernelRatio
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Positivity
import CslibFrontier.Foundations.Data.Nat.CeilDiv

/-!
# Certified rounding of the finite kernel sum

The recurrence `KernelBound.loopOn` computes an upper bound for any selection of
kernel terms. The bound `KernelBound.sum_le_loopOn` justifies separate left and
right tails in the finite computation for [HeckettCostaWaldchen2026, p. 36].

Block certificates use two selections of indices with the same rounding rule.

## Main definitions

* `KernelBound.loopOn`

## Main results

* `KernelBound.sum_le_loopOn`

## References

* [HeckettCostaWaldchen2026, A.6, (8), p. 36]
-/

public section

namespace Cslib.GameTheory.Debate.SAT

open Finset

noncomputable section

variable {N t : ℕ}

namespace KernelBound

private theorem next_le {D e : ℕ} (ht : 3 * (t + 1) ≤ N)
    (he : D * kernelTerm N t ≤ (e : ℚ)) :
    D * kernelTerm N (t + 1) ≤
      (((e * kernelNum N t + kernelDen N t - 1) / kernelDen N t : ℕ) : ℚ) := by
  have hd := kernelDen_pos (show 2 * t + 2 ≤ N by omega)
  rw [(eq_div_iff (by exact_mod_cast hd.ne')).mpr (kernelTerm_succ N t),
    ← mul_div_assoc, ← mul_assoc]
  apply (div_le_iff₀ (by exact_mod_cast hd)).2
  refine (mul_le_mul_of_nonneg_right he (by positivity : (0 : ℚ) ≤ kernelNum N t)).trans ?_
  exact_mod_cast Nat.le_ceilDiv_mul (a := e * kernelNum N t) hd

section

variable (keep : ℕ → Prop) [DecidablePred keep]

private def subtotal (N m : ℕ) : ℚ :=
  ∑ i ∈ (Icc 1 m).filter keep, kernelTerm N i

private theorem subtotal_step (N t : ℕ) :
    subtotal keep N (t + 1) = subtotal keep N t +
      if keep (t + 1) then kernelTerm N (t + 1) else 0 := by
  simp only [subtotal, sum_filter, sum_Icc_succ_top (by omega : 1 ≤ t + 1)]

/-- The loop takes `n` steps from index `t` with scaled term `e` and subtotal `v`.
It rounds every term up and adds precisely the terms at indices selected by `keep`. -/
@[expose] def loopOn (N : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, v => v
  | n + 1, t, e, v =>
    let d := kernelDen N t
    let w := (e * kernelNum N t + d - 1) / d
    loopOn N n (t + 1) w (if keep (t + 1) then v + w else v)

private theorem loop_le {D n e v : ℕ} (hs : 3 * (t + n) ≤ N)
    (he : D * kernelTerm N t ≤ (e : ℚ)) (hv : D * subtotal keep N t ≤ (v : ℚ)) :
    D * subtotal keep N (t + n) ≤ (loopOn keep N n t e v : ℚ) := by
  induction n generalizing t e v with
  | zero => exact hv
  | succ n ih =>
    have hw := next_le (by omega : 3 * (t + 1) ≤ N) he
    rw [loopOn, show t + (n + 1) = t + 1 + n by omega]
    apply ih (by omega) hw
    rw [subtotal_step, mul_add]
    split
    · rw [Nat.cast_add]
      exact add_le_add hv hw
    · simpa using hv

/-- The rounded subtotal bounds the selected exact terms multiplied by the scale `D`. -/
theorem sum_le_loopOn (N D : ℕ) :
    D * (∑ t ∈ (Icc 1 (N / 3)).filter keep, kernelTerm N t) ≤
      (loopOn keep N (N / 3) 0 D 0 : ℚ) := by
  have h := loop_le keep (N := N) (D := D) (n := N / 3) (t := 0) (e := D) (v := 0)
    (by omega) (by simp [kernelTerm]) (by simp [subtotal])
  rwa [zero_add] at h

end

end KernelBound

end

end Cslib.GameTheory.Debate.SAT
