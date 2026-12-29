/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.ListArray

/-!
# Slices of represented lists

## Main results

* `Block.HoldsList.drop_take`: a slice of a represented list is represented at the address of its
  first entry.

This narrow topic module keeps slice lemmas out of the high-fan-in hub `ListArray`.
-/

public section

namespace Cslib.WordRAM.Block

/-- A slice of a represented list is represented at the address of its first entry. -/
theorem HoldsList.drop_take {base : ℕ} {xs : List ℕ} {mem : ℕ → ℕ}
    (h : HoldsList base xs mem) (i len : ℕ) :
    HoldsList (base + i) ((xs.drop i).take len) mem := by
  rcases le_or_gt i xs.length with hi | hi
  · rw [← List.take_append_drop i xs, holdsList_append_iff, List.length_take_of_le hi] at h
    exact h.2.take len
  · rw [List.drop_eq_nil_of_le hi.le, List.take_nil]
    exact holdsList_nil _ _

end Cslib.WordRAM.Block
