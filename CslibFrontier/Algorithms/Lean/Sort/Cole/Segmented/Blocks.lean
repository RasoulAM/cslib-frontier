/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.Lean.Sort.Cole.LinkSample
public import CslibFrontier.Algorithms.Lean.Sort.Cole.Segmented.Layout

/-!
# Local equations for a segmented merge

At height `h + 1` a slot belongs to exactly one child. For that slot the next
working set is the union of the two samples, with its own side listed first.
The density of the samples bounds the search from a parent pivot in either child.
-/

public section

namespace Cslib.Algorithms.Cole.Segmented

open Links Finset

namespace Layout

variable {D R h : ℕ} {n : Node} (A : Layout D R)

/-- The working set at height `h` and stage `s`. -/
@[expose] def work (h s : ℕ) (n : Node) : Finset ℕ :=
  ((A.tree h n).up s).filter (2 ^ R ≤ ·)

/-- The sample transmitted upwards. -/
@[expose] def sent (h s : ℕ) (n : Node) : Finset ℕ :=
  sample (A.work h s n) (stride h s) (stride_pos h s)

private theorem sent_eq (h s : ℕ) (n : Node) :
    A.sent h s n = ((A.tree h n).send s).filter (2 ^ R ≤ ·) := sample_filter _ _ _

theorem sent_density (hn : n.Fits R h) (s : ℕ) :
    HasDensity (A.sent h s n) (A.sent h (s + 1) n) := by
  rw [sent_eq, sent_eq]
  exact density_filter ((A.tree h n).send_density (A.distinct hn) s) _

theorem work_sub (h s : ℕ) (n : Node) : A.work h s n ⊆ A.all h n :=
  filter_subset_filter _ ((A.tree h n).up_subset s)

theorem sent_sub (h s : ℕ) (n : Node) : A.sent h s n ⊆ A.work h s n := sample_subset ..

theorem sent_all (h s : ℕ) (n : Node) : A.sent h s n ⊆ A.all h n :=
  (A.sent_sub ..).trans (A.work_sub ..)

theorem work_start (n : Node) (h : ℕ) : A.work (h + 1) 0 n = ∅ := by
  rw [work, tree_succ, MergeTree.up, filter_empty]

theorem sent_start (n : Node) (h : ℕ) : A.sent h 0 n = ∅ := by
  rw [sent_eq, MergeTree.send_initial, filter_empty]

theorem work_step (n : Node) (h s : ℕ) (b : Bool) :
    A.work (h + 1) (s + 1) n = A.sent h s (n.child b) ∪ A.sent h s (n.child (!b)) := by
  rw [work, tree_succ, MergeTree.up, filter_union, sent_eq, sent_eq]
  cases b
  · rfl
  · exact union_comm _ _

/-- In each child, four links reach every new key in a pivot interval.
The same bound suffices to recover its cut in the other child. -/
theorem sent_gap (hn : n.Fits R (h + 1)) (s x : ℕ) (b : Bool) :
    gap (A.sent h s (n.child b)) (cut (A.work (h + 1) s n) x) x ≤ 4 := by
  cases s with
  | zero =>
    rw [sent_start, work_start, gap_zero.2 le_rfl]
    decide
  | succ s =>
    rw [work_step _ _ _ _ b]
    exact gap_le_four (A.sent_density (hn.child b) s)
      subset_union_left x

end Layout

end Cslib.Algorithms.Cole.Segmented
