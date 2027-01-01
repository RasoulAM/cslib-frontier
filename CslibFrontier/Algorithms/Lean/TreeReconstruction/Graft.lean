/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Data.List.Perm.Basic
import Mathlib.Tactic.Abel

/-!
# Grafting a pair of leaves onto a weighted tree

An independent construction for the converse direction of [MaclaganSturmfels2014],
Lemma 4.3.6, p. 173. Instead of subdividing an existing edge, we expect the
recursive call to have already moved the retained leaf to the attachment point.
The two new edges may have length zero. The recursive construction appears in
`Reconstruct`.
-/

public section

namespace Cslib.Algorithms.Lean.TreeReconstruction

/-- A rooted binary tree with labelled leaves and nonnegative rational edge lengths.
The root only orients the edges. A reconstruction uses distinct leaf labels. -/
inductive WeightedTree (α : Type*) where
  /-- A single labelled vertex. -/
  | leaf (label : α)
  /-- Join the roots of two trees to a fresh root by edges of lengths `x` and `y`. -/
  | fork (x : ℚ≥0) (left : WeightedTree α) (y : ℚ≥0) (right : WeightedTree α)

namespace WeightedTree

variable {α : Type*}

/-- Leaf labels in traversal order, retaining multiplicities. -/
@[expose] def leaves : WeightedTree α → List α
  | leaf a => [a]
  | fork _ l _ r => l.leaves ++ r.leaves

variable [DecidableEq α]

/-- An edge of length `w` above the leaves `s` contributes exactly when it separates
the endpoints. -/
@[expose] def crossing (w : ℚ≥0) (s : List α) (a b : α) : ℚ :=
  if decide (a ∈ s) = decide (b ∈ s) then 0 else w

/-- Sum the lengths of edges separating `a` from `b`. For distinct leaf labels these
are exactly the edges of their unique path. Absent labels are placed at the root. -/
@[expose] def pathLength : WeightedTree α → α → α → ℚ
  | leaf _, _, _ => 0
  | fork x l y r, a, b =>
    l.pathLength a b + r.pathLength a b + crossing x l.leaves a b + crossing y r.leaves a b

/-- Replace each leaf labelled `j` with a fork carrying the new leaf `i` and the
retained leaf `j`, in that order. -/
def graft (t : WeightedTree α) (i j : α) (x y : ℚ≥0) : WeightedTree α :=
  match t with
  | leaf a => if a = j then fork x (leaf i) y (leaf j) else leaf a
  | fork u l v r => fork u (l.graft i j x y) v (r.graft i j x y)

private theorem graft_missing (t : WeightedTree α) {i j : α} {x y : ℚ≥0}
    (h : j ∉ t.leaves) : t.graft i j x y = t := by
  induction t with
  | leaf a => simp [leaves] at h; simp [graft, Ne.symm h]
  | fork u l v r ihl ihr =>
    simp only [leaves, List.mem_append, not_or] at h
    rw [graft, ihl h.1, ihr h.2]

private theorem crossing_project {s s' : List α} {i j : α} (hi : i ∉ s)
    (h : ∀ a, a ∈ s' ↔ (a = i ∧ j ∈ s) ∨ a ∈ s) (w : ℚ≥0) (a b : α) :
    crossing w s' a b = crossing w s (if a = i then j else a) (if b = i then j else b) := by
  have mem (z : α) : z ∈ s' ↔ (if z = i then j else z) ∈ s := by
    by_cases hz : z = i <;> simp [h, hz, hi]
  simp only [crossing, mem]

private theorem path_missing (t : WeightedTree α) {i j : α}
    (hi : i ∉ t.leaves) (hj : j ∉ t.leaves) (a b : α) :
    t.pathLength a b = t.pathLength (if a = i then j else a) (if b = i then j else b) := by
  induction t with
  | leaf => rfl
  | fork u l v r ihl ihr =>
    simp only [leaves, List.mem_append, not_or] at hi hj
    rw [pathLength, pathLength, ihl hi.1 hj.1, ihr hi.2 hj.2,
      crossing_project (j := j) (s' := l.leaves) hi.1 (fun z => by simp [hj.1]),
      crossing_project (j := j) (s' := r.leaves) hi.2 (fun z => by simp [hj.2])]

/-- Grafting adds exactly one label. Every old edge sees the new label as `j`,
and only the two new pendant edges can contribute additional length. This also
covers coincident endpoints and zero limbs. -/
theorem graft_spec (t : WeightedTree α) {i j : α} (x y : ℚ≥0)
    (hn : t.leaves.Nodup) (hi : i ∉ t.leaves) (hj : j ∈ t.leaves) :
    (t.graft i j x y).leaves.Perm (i :: t.leaves) ∧
    ∀ a b, (t.graft i j x y).pathLength a b =
      t.pathLength (if a = i then j else a) (if b = i then j else b) +
        crossing x [i] a b + crossing y [j] a b := by
  induction t with
  | leaf z =>
    simp only [leaves, List.mem_singleton] at hj
    subst z
    simp [graft, leaves, pathLength]
  | fork u l v r ihl ihr =>
    simp only [leaves, List.nodup_append, List.mem_append, not_or] at hn hi hj
    obtain ⟨nl, nr, disj⟩ := hn
    rw [graft, leaves, leaves]
    rcases hj with hl | hr
    · have hr : j ∉ r.leaves := fun h => disj j hl j h rfl
      obtain ⟨p, d⟩ := ihl nl hi.1 hl
      rw [graft_missing r hr]
      refine ⟨p.append_right _, fun a b => ?_⟩
      rw [pathLength, pathLength, d,
        crossing_project (j := j) (s' := (l.graft i j x y).leaves) hi.1
          (fun z => by simp [p.mem_iff, hl]),
        path_missing r hi.2 hr a b,
        crossing_project (j := j) (s' := r.leaves) hi.2 (fun z => by simp [hr])]
      abel
    · have hl : j ∉ l.leaves := fun h => disj j h j hr rfl
      obtain ⟨p, d⟩ := ihr nr hi.2 hr
      rw [graft_missing l hl]
      refine ⟨(p.append_left _).trans List.perm_middle, fun a b => ?_⟩
      rw [pathLength, pathLength, d,
        path_missing l hi.1 hl a b,
        crossing_project (j := j) (s' := l.leaves) hi.1 (fun z => by simp [hl]),
        crossing_project (j := j) (s' := (r.graft i j x y).leaves) hi.2
          (fun z => by simp [p.mem_iff, hr])]
      abel

-- Graft on the right with a zero retained limb. The left sibling path is unchanged.
private def sample : WeightedTree ℕ :=
  (fork 2 (fork 1 (leaf 0) 3 (leaf 1)) 4 (leaf 2)).graft 3 2 5 0

example : sample.leaves = [0, 1, 3, 2] := by decide +kernel
example : sample.pathLength 0 1 = 4 := by decide +kernel
example : sample.pathLength 0 3 = 12 := by decide +kernel
example : sample.pathLength 3 2 = 5 := by decide +kernel
example : sample.pathLength 3 3 = 0 := by decide +kernel
example : ((leaf 0 : WeightedTree ℕ).graft 1 0 0 0).pathLength 0 1 = 0 := by decide +kernel

end WeightedTree

end Cslib.Algorithms.Lean.TreeReconstruction
