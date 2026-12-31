/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate (Mathlib, `Mathlib/Data/Fintype/BigOperators.lean`)

public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Expanding finite sums over `Fin 2 → α`

Rewrites a finite sum over `Fin 2 → α` as an iterated sum over pair vectors `![a, b]` using
`finTwoArrowEquiv`.

## Main results

* `Cslib.ForMathlib.Fintype.sum_finTwoArrow`:
  `∑ x : Fin 2 → α, f x = ∑ a : α, ∑ b : α, f ![a, b]`.
-/

public section

namespace Cslib.ForMathlib.Fintype

/-- Expand a finite sum over `Fin 2 → α` into an iterated sum over pair vectors `![a, b]`. -/
theorem sum_finTwoArrow {α M : Type*} [Fintype α] [AddCommMonoid M] (f : (Fin 2 → α) → M) :
    ∑ x : Fin 2 → α, f x = ∑ a : α, ∑ b : α, f ![a, b] := by
  rw [← Equiv.sum_comp (finTwoArrowEquiv α).symm, Fintype.sum_prod_type]
  simp only [finTwoArrowEquiv_symm_apply]

end Cslib.ForMathlib.Fintype
