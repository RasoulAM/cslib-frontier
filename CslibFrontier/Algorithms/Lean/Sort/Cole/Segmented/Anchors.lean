/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.Lean.Sort.Cole.Segmented.Layout

/-!
# Locating the first slot of each block

Given a link to the preceding position at each noninitial slot, a single
doubling pass computes the slot at the start of every dyadic block.
The right child representatives can then write to parent representatives
without collisions.
-/

public section

namespace Cslib.Algorithms.Cole.Segmented.Layout

variable {D R h i j : ℕ} {A : Layout D R} {f : ℕ → ℕ}

/-- The pointer may leave the segment at position zero. Every other pointer
goes back one position in the same segment. -/
structure Backward (A : Layout D R) (f : ℕ → ℕ) : Prop where
  /-- All pointers are valid slots. -/
  closed : ∀ i < D, f i < D
  /-- Positive positions count down within their segment. -/
  back : ∀ i < D, 0 < A.pos i → A.group (f i) = A.group i ∧ A.pos (f i) + 1 = A.pos i

theorem Backward.iterate_lt (B : A.Backward f) (hi : i < D) (k : ℕ) : f^[k] i < D :=
  Set.MapsTo.iterate (s := Set.Iio D) B.closed k hi

theorem Backward.iterate (B : A.Backward f) (hi : i < D) {k : ℕ} (hk : k ≤ A.pos i) :
    A.group (f^[k] i) = A.group i ∧ A.pos (f^[k] i) + k = A.pos i := by
  induction k with
  | zero => exact ⟨rfl, rfl⟩
  | succ k ih =>
    obtain ⟨hg, hp⟩ := ih (by omega)
    obtain ⟨g, p⟩ := B.back _ (B.iterate_lt hi k) (by omega)
    rw [Function.iterate_succ_apply']
    exact ⟨g.trans hg, by omega⟩

theorem Backward.anchor_next (B : A.Backward f) (hi : i < D) (h : ℕ) :
    A.anchor (h + 1) i =
      if A.side h i then f^[2 ^ h] (A.anchor h i) else A.anchor h i := by
  split
  · rename_i hb
    have hl := A.anchor_lt hi h
    obtain ⟨hg, hp⟩ : A.group (A.anchor h i) = A.group i ∧
        A.pos (A.anchor h i) = (A.node h i).start h := A.inverse _ _ hl
    rw [← A.node_eq, hb, Node.start_right] at hp
    obtain ⟨fg, fp⟩ := B.iterate hl (show 2 ^ h ≤ A.pos (A.anchor h i) by omega)
    have eq : A.pos (f^[2 ^ h] (A.anchor h i)) = (A.node (h + 1) i).start (h + 1) := by
      omega
    have he := A.locate _ (B.iterate_lt hl (2 ^ h))
    rw [fg, hg, eq] at he
    exact he
  · rename_i hb
    exact ((A.anchor_step h i).trans (ite_eq_right hb)).symm

/-- At a live slot, this tests whether the slot starts a right child. -/
@[expose] def RightSlot (A : Layout D R) (h i : ℕ) : Prop :=
  A.side h i = true ∧ A.anchor h i = i

private theorem RightSlot.value (H : A.RightSlot h i) :
    A.first h ((A.node (h + 1) (A.anchor (h + 1) i)).child true) = i := by
  have val : A.first h ((A.node (h + 1) i).child true) = i :=
    (ite_eq_left H.1).symm.trans ((A.anchor_step h i).symm.trans H.2)
  suffices same : A.node (h + 1) (A.anchor (h + 1) i) = A.node (h + 1) i by
    rw [same]
    exact val
  rcases lt_or_ge (A.anchor (h + 1) i) D with live | miss
  · exact A.node_first live
  have missing : A.first h ((A.node (h + 1) i).child true) = D := by
    rw [first, Node.start_right]
    exact A.absent _ _ miss _ (Nat.le_add_right ..)
  have eq : A.anchor (h + 1) i = D := A.absent _ _ miss _ le_rfl
  exact congrArg _ (eq.trans (missing.symm.trans val))

theorem RightSlot.unique (H : A.RightSlot h i) (J : A.RightSlot h j)
    (eq : A.anchor (h + 1) i = A.anchor (h + 1) j) : i = j := by
  have v := H.value
  rw [eq] at v
  exact v.symm.trans J.value

/-- A live right child has a sender at its first slot. -/
theorem right_exists (A : Layout D R) (self : A.anchor (h + 1) i = i)
    (live : A.first h ((A.node (h + 1) i).child true) < D) :
    ∃ j < D, A.RightSlot h j ∧ A.anchor (h + 1) j = i := by
  obtain ⟨hp, hb⟩ := A.parent_of_node (A.node_first live)
  exact ⟨_, live, ⟨hb, A.anchor_self live⟩, by rw [anchor, hp]; exact self⟩

end Cslib.Algorithms.Cole.Segmented.Layout
