/-
Copyright (c) 2026 Samuel Schlesinger, Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Init
import Mathlib.Data.Pi.Interval

/-!
# Edge monotonicity and coordinatewise sorting on the Boolean cube

A function `f : (ι → Bool) → β` on a finite Boolean cube into a preorder `β` is `Monotone`
(for the coordinatewise order with `false < true`) iff it does not decrease along any edge
(`BitString.monotone_iff_forall_update_le`), and `Antitone` iff it does not increase along any
edge (`BitString.antitone_iff_forall_update_le`).

For Boolean functions `f : (ι → Bool) → Bool`, `BitString.sortAlong i f` sorts the values of `f`
along every edge in direction `i` — placing `&&` at the lower endpoint `x i = false` and `||` at
the upper endpoint `x i = true` [Roughgarden, §8.3.1][Roughgarden2015CC] — and
`BitString.sortList L f` iterates `sortAlong` from left to right along a list of coordinates `L`.

## Main definitions

* `Cslib.BitString.sortAlong`: sorting a Boolean function along edges in one direction.
* `Cslib.BitString.sortList`: iterated `sortAlong` along a list of coordinates.

## Main results

* `Cslib.BitString.monotone_iff_forall_update_le`,
  `Cslib.BitString.antitone_iff_forall_update_le`: edgewise characterizations of `Monotone` and
  `Antitone` on finite Boolean cubes.
* `Cslib.BitString.sortAlong_update_false`, `Cslib.BitString.sortAlong_update_true`: endpoint
  formulas for `sortAlong`.
* `Cslib.BitString.sortList_append`: composition law for `sortList`.

## References

* [T. Roughgarden, *Communication Complexity (for Algorithm Designers)*][Roughgarden2015CC]
-/

public section

namespace Cslib.BitString

open Function

variable {ι : Type*}

/-! ### Monotonicity and antitonicity along edges -/

/-- A function on a finite cube is monotone exactly when it does not decrease along any edge: for
every point `x` and direction `i`, its value at `update x i false` is at most its value at
`update x i true`. -/
theorem monotone_iff_forall_update_le [Finite ι] [DecidableEq ι] {β : Type*} [Preorder β]
    {f : (ι → Bool) → β} :
    Monotone f ↔ ∀ x i, f (update x i false) ≤ f (update x i true) := by
  classical
  have := Fintype.ofFinite ι
  refine ⟨fun hf x i => hf (update_le_update_iff'.2 (Bool.false_le true)), fun h => ?_⟩
  let _ : LocallyFiniteOrder (ι → Bool) := Fintype.toLocallyFiniteOrder
  rw [monotone_iff_forall_covBy]
  intro a b hab
  obtain ⟨i, c, hc, rfl⟩ := Pi.covBy_iff_exists_right_eq.1 hab
  obtain ⟨ha, rfl⟩ := Bool.lt_iff.1 hc.lt
  simpa [(update_eq_self_iff (f := a) (a := i)).2 ha.symm] using h a i

/-- A function on a finite cube is antitone exactly when it does not increase along any edge: for
every point `x` and direction `i`, its value at `update x i true` is at most its value at
`update x i false`. -/
theorem antitone_iff_forall_update_le [Finite ι] [DecidableEq ι] {β : Type*} [Preorder β]
    {f : (ι → Bool) → β} :
    Antitone f ↔ ∀ x i, f (update x i true) ≤ f (update x i false) :=
  monotone_iff_forall_update_le (β := βᵒᵈ)

/-! ### Sorting along a direction and along a list -/

variable [DecidableEq ι]

/-- **Sorting along direction `i`**: on every edge in direction `i`, the lower endpoint gets the
smaller and the upper endpoint the larger of the two values of `f`. On a violated edge this swaps
the two values, and elsewhere it changes nothing [Roughgarden, §8.3.1][Roughgarden2015CC]. -/
def sortAlong (i : ι) (f : (ι → Bool) → Bool) (x : ι → Bool) : Bool :=
  if x i then f (update x i false) || f (update x i true)
  else f (update x i false) && f (update x i true)

/-- Pointwise formula for `sortAlong i f`. -/
theorem sortAlong_apply (i : ι) (f : (ι → Bool) → Bool) (x : ι → Bool) :
    sortAlong i f x =
      if x i then f (update x i false) || f (update x i true)
      else f (update x i false) && f (update x i true) := by
  rfl

/-- At the lower endpoint of an edge, sorting takes the smaller value. -/
@[simp]
theorem sortAlong_update_false (i : ι) (f : (ι → Bool) → Bool) (x : ι → Bool) :
    sortAlong i f (update x i false) = (f (update x i false) && f (update x i true)) := by
  simp only [sortAlong, update_self, update_idem, Bool.false_eq_true, ite_false]

/-- At the upper endpoint of an edge, sorting takes the larger value. -/
@[simp]
theorem sortAlong_update_true (i : ι) (f : (ι → Bool) → Bool) (x : ι → Bool) :
    sortAlong i f (update x i true) = (f (update x i false) || f (update x i true)) := by
  simp only [sortAlong, update_self, update_idem, ite_true]

/-- Iterated sorting `sortAlong` from left to right along a list of coordinates. -/
def sortList (L : List ι) (f : (ι → Bool) → Bool) : (ι → Bool) → Bool :=
  L.foldl (fun g i => sortAlong i g) f

/-- Defining equation for `sortList`. -/
theorem sortList_apply (L : List ι) (f : (ι → Bool) → Bool) :
    sortList L f = L.foldl (fun g i => sortAlong i g) f := by
  rfl

/-- Sorting along the empty list leaves `f` unchanged. -/
@[simp]
theorem sortList_nil (f : (ι → Bool) → Bool) : sortList [] f = f := by
  rfl

/-- Sorting along `i :: L` sorts along `i` first and then along `L`. -/
theorem sortList_cons (i : ι) (L : List ι) (f : (ι → Bool) → Bool) :
    sortList (i :: L) f = sortList L (sortAlong i f) := by
  rfl

/-- Sorting along `L₁ ++ L₂` sorts along `L₁` first and then along `L₂`. -/
theorem sortList_append (L₁ L₂ : List ι) (f : (ι → Bool) → Bool) :
    sortList (L₁ ++ L₂) f = sortList L₂ (sortList L₁ f) := by
  exact List.foldl_append

end Cslib.BitString
