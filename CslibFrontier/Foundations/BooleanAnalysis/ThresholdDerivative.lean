/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.BooleanAnalysis.Influence
public import CslibFrontier.Foundations.Data.BitString.Threshold

/-!
# Discrete derivative of threshold functions

This lightweight module characterizes the coordinate derivative `BitString.derivative` of any
threshold function `Cslib.threshold n j` (for `1 ≤ j`) as the `{0, 1}`-valued indicator that
exactly `j - 1` of the remaining `n - 1` bits are `true`. Placing this identity directly above
`Influence` and `Threshold` lets `MajorityFourier`, `PeresSharpGlobal`, `AverageSensitivity`, and
other Boolean-analysis clients share it independently of the majority Fourier-coefficient
development.

## Main results

* `Cslib.BitString.derivative_signVal_threshold`: discrete derivative of `threshold n j` (`1 ≤ j`).
-/

public section

namespace Cslib.BitString

open Finset Function

/-- **The derivative of any threshold function `Th^n_j`** in coordinate `i`, read as signs: for
`1 ≤ j`, flipping `i` is pivotal exactly when `j - 1` of the remaining `n - 1` bits are true. -/
theorem derivative_signVal_threshold {n j : ℕ} (hj1 : 1 ≤ j) (i : Fin n) (x : BitString n) :
    derivative i (fun y => signVal (threshold n j y)) x =
      if #{l ∈ univ.erase i | x l = true} = j - 1 then 1 else 0 := by
  have ht : weight (update x i true) = weight (update x i false) + 1 := by
    rw [← weight_update_true (x := update x i false) (i := i) (by simp), update_idem]
  rw [derivative, card_filter_erase_eq_weight_update_false, threshold_apply, threshold_apply, ht]
  simp only [signVal, decide_eq_true_eq]
  split_ifs <;> first | omega | norm_num

end Cslib.BitString
