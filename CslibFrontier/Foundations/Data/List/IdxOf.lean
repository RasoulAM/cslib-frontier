/-
Copyright (c) 2026 Samuel Schlesinger, Jonathan Katz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Jonathan Katz
-/

module
-- upstream: candidate

public import CslibFrontier.Init
import Mathlib.Logic.Function.Basic

/-!
# First indices and maps

Mapping a list through an injective function does not move the first occurrence of any element.

## Main results

* `Cslib.ForMathlib.List.idxOf_map_of_injective`: `(l.map f).idxOf (f a) = l.idxOf a` for injective
  `f`.
* `Cslib.ForMathlib.List.getD_map_idxOf`: `l.map f` has the entry `f a` at the first index of a
  member `a` of `l`.
-/

public section

namespace Cslib.ForMathlib.List

/-- Mapping a list through an injective function preserves the first index of every element. -/
theorem idxOf_map_of_injective {α β : Type*} [BEq α] [LawfulBEq α] [BEq β] [LawfulBEq β]
    {f : α → β} (hf : Function.Injective f) (l : List α) (a : α) :
    (l.map f).idxOf (f a) = l.idxOf a := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    have hbeq : (f x == f a) = (x == a) := by
      rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq, hf.eq_iff]
    simp only [List.map_cons, List.idxOf_cons, ih, hbeq]

/-- The entry of `l.map f` at the first index of a member `a` of `l` is `f a`. -/
theorem getD_map_idxOf {α β : Type*} [BEq α] [LawfulBEq α] (f : α → β) {l : List α} {a : α}
    (h : a ∈ l) (d : β) : (l.map f).getD (l.idxOf a) d = f a := by
  have hl := List.idxOf_lt_length_of_mem h
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]

end Cslib.ForMathlib.List
