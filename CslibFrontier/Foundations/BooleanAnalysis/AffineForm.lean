/-
Copyright (c) 2026 Alexej Hörner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexej Hörner
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.BitString.Sign
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Fintype.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring

/-!
# Affine forms on the Boolean cube

`affineForm b a` evaluates an affine form on signs. The identity
`affineForm_update_not` gives its change along one edge of the cube.
-/

public section

namespace Cslib.BitString

open Finset Function

variable {ι : Type*} [Fintype ι]

/-- The affine form `x ↦ b + ∑ₖ aₖ xₖ` on the cube, reading bit `false` as the sign `1` and bit
`true` as `-1` (`signVal`). -/
@[expose] noncomputable def affineForm (b : ℝ) (a : ι → ℝ) (x : ι → Bool) : ℝ :=
  b + ∑ k, a k * signVal (x k)

variable [DecidableEq ι]

/-- Flipping bit `i` changes an affine form by `-2 aᵢ xᵢ`. -/
theorem affineForm_update_not (b : ℝ) (a : ι → ℝ) (i : ι) (x : ι → Bool) :
    affineForm b a (update x i (!x i)) = affineForm b a x - 2 * a i * signVal (x i) := by
  unfold affineForm
  rw [← add_sum_erase _ _ (mem_univ i), ← add_sum_erase _ _ (mem_univ i)]
  have : ∑ k ∈ univ.erase i, a k * signVal (update x i (!x i) k) =
      ∑ k ∈ univ.erase i, a k * signVal (x k) :=
    sum_congr rfl fun k hk => by rw [update_of_ne (ne_of_mem_erase hk)]
  rw [this, update_self, signVal_not]
  ring

end Cslib.BitString
