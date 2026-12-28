/-
Copyright (c) 2026 Tim Huber. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tim Huber
-/

module
-- upstream: candidate (Mathlib, `Mathlib/Algebra/Group/Subgroup/Defs.lean`)

public import CslibFrontier.Init
public import Mathlib.Algebra.Group.Subgroup.Defs

/-!
# Additive subgroup obtained by translating a Maltsev-closed subset

Given a subset `R` of an additive group `β` closed under the ternary Maltsev operation
`(t, u, v) ↦ t - u + v` and a basepoint `r₀ ∈ R`, the left-translate `{z : β | r₀ + z ∈ R}` forms
an `AddSubgroup β`.

## Main definitions

* `Cslib.ForMathlib.AddSubgroup.shiftAddSubgroup`: the `AddSubgroup β` with carrier
  `{z : β | r₀ + z ∈ R}` for a Maltsev-closed subset `R ⊆ β` and basepoint `r₀ ∈ R`.

## Main results

* `Cslib.ForMathlib.AddSubgroup.mem_shiftAddSubgroup`: membership characterization
  `z ∈ shiftAddSubgroup hM hr₀ ↔ r₀ + z ∈ R`.
-/

public section

namespace Cslib.ForMathlib.AddSubgroup

/-- Translate a Maltsev-closed subset `R ⊆ β` of an additive group by a basepoint `r₀ ∈ R` to
obtain the additive subgroup `{z : β | r₀ + z ∈ R}`. -/
def shiftAddSubgroup {β : Type*} [AddGroup β] {R : Set β}
    (hM : ∀ t u v : β, t ∈ R → u ∈ R → v ∈ R → t - u + v ∈ R)
    {r₀ : β} (hr₀ : r₀ ∈ R) : AddSubgroup β where
  carrier := {z | r₀ + z ∈ R}
  zero_mem' := show r₀ + 0 ∈ R by rwa [add_zero]
  add_mem' {a b} ha hb := by
    have h := hM (r₀ + a) r₀ (r₀ + b) ha hr₀ hb
    rwa [← add_assoc (r₀ + a - r₀), sub_add_cancel, add_assoc] at h
  neg_mem' {a} ha := by
    have h := hM r₀ (r₀ + a) r₀ hr₀ ha hr₀
    rwa [sub_eq_add_neg, neg_add_rev, ← add_assoc r₀, add_assoc (r₀ + -a), neg_add_cancel,
      add_zero] at h

/-- Membership in `shiftAddSubgroup hM hr₀`: `z` lies in the shifted subgroup iff
`r₀ + z ∈ R`. -/
@[simp]
theorem mem_shiftAddSubgroup {β : Type*} [AddGroup β] {R : Set β}
    {hM : ∀ t u v : β, t ∈ R → u ∈ R → v ∈ R → t - u + v ∈ R}
    {r₀ : β} {hr₀ : r₀ ∈ R} {z : β} :
    z ∈ shiftAddSubgroup hM hr₀ ↔ r₀ + z ∈ R :=
  Iff.rfl

end Cslib.ForMathlib.AddSubgroup
