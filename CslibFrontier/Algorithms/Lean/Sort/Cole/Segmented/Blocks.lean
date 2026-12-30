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
This gives a single set of merge and refresh equations for both sides.
-/

public section

namespace Cslib.Algorithms.Cole.Segmented

open Links Finset

/-- Zero marks absence. At a member store its one-based rank from the right. -/
@[expose] def count (B : Finset ℕ) (x : ℕ) : ℕ := if x ∈ B then remaining B x else 0

theorem count_ne_zero {B : Finset ℕ} {x : ℕ} : count B x ≠ 0 ↔ x ∈ B := by
  by_cases hx : x ∈ B
  · rw [count, ite_eq_left hx]
    exact iff_of_true (Nat.sub_pos_of_lt (Cslib.ForMathlib.Finset.orderedRank_lt_card hx)).ne' hx
  simp [count, hx]

theorem count_sample (B : Finset ℕ) (x : ℕ) {d : ℕ} (hd : 0 < d) :
    count (sample B d hd) x =
      if count B x % d = 0 then count B x / d else 0 := by
  by_cases hx : x ∈ B
  · simp only [count, hx, mem_sample_iff hx hd, ↓reduceIte, remaining_sample]
  · have hn : x ∉ sample B d hd := fun h => hx (sample_subset _ _ _ h)
    simp [count, hx, hn]

namespace Layout

variable {D R h s i : ℕ} {n : Node} (A : Layout D R)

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

theorem sent_of_stride_one (n : Node) (one : stride h s = 1) :
    A.sent h s n = A.work h s n := by
  apply Finset.eq_of_subset_of_card_le (A.sent_sub ..)
  rw [sent, sample_card, one, Nat.div_one]

theorem sent_all (h s : ℕ) (n : Node) : A.sent h s n ⊆ A.all h n :=
  (A.sent_sub ..).trans (A.work_sub ..)

theorem not_zero {x : ℕ} (hx : x ∈ A.all h n) : x ≠ 0 :=
  (lt_of_lt_of_le (Nat.pow_pos (by decide : 0 < 2)) (mem_filter.1 hx).2).ne'

theorem card_le (hn : n.Fits R h) : (A.all h n).card ≤ D := by
  refine le_trans ?_ (card_range D).le
  apply card_le_card_of_injOn (fun x => x % D)
  · exact fun _ hx => mem_range.2 (A.key_of_mem hn hx).1
  · intro x hx y hy eq
    exact (A.key_of_mem hn hx).2.1.symm.trans
      ((congrArg A.key eq).trans (A.key_of_mem hn hy).2.1)

theorem work_zero (hi : i < D) (s : ℕ) :
    A.work 0 s (A.node 0 i) = {A.key i} := by
  simp [work, A.tree_zero hi, MergeTree.up, A.lower i hi]

theorem work_start (n : Node) (h : ℕ) : A.work (h + 1) 0 n = ∅ := by
  rw [work, tree_succ, MergeTree.up, filter_empty]

theorem sent_start (n : Node) (h : ℕ) : A.sent h 0 n = ∅ := by
  rw [sent_eq, MergeTree.send_initial, filter_empty]

theorem work_done (n : Node) (h : ℕ) (done : 3 * h ≤ s) : A.work h s n = A.all h n := by
  rw [work, MergeTree.up_full _ done, all]

theorem work_step (n : Node) (h s : ℕ) (b : Bool) :
    A.work (h + 1) (s + 1) n = A.sent h s (n.child b) ∪ A.sent h s (n.child (!b)) := by
  rw [work, tree_succ, MergeTree.up, filter_union, sent_eq, sent_eq]
  cases b
  · rfl
  · exact union_comm _ _

/-- A sparse working list never exceeds its unpadded Cole capacity.
This bound also holds at logical addresses outside the layout. -/
private theorem work_card_le (n : Node) (h s : ℕ) :
    (A.work h s n).card ≤ upCount h s := by
  induction h generalizing n s with
  | zero =>
    rw [work]
    apply (card_filter_le ..).trans
    cases tree : A.tree 0 n
    simp [MergeTree.up, upCount]
  | succ h ih =>
    cases s with
    | zero => simp [A.work_start]
    | succ s =>
      rw [A.work_step _ _ _ false, upCount_succ_height, Nat.two_mul]
      have child (b : Bool) : (A.sent h s (n.child b)).card ≤ sampleCount h s := by
        rw [sent, sample_card, sampleCount]
        exact Nat.div_le_div_right (ih _ _)
      exact (card_union_le ..).trans (Nat.add_le_add (child _) (child _))

theorem work_early (n : Node) (hh : 0 < h) (hs : s ≤ 2 * h) : A.work h s n = ∅ := by
  have le := A.work_card_le n h s
  simp only [upCount, ite_eq_right (by omega : ¬3 * h ≤ s), ite_eq_right (not_lt.mpr hs)] at le
  exact card_eq_zero.mp (Nat.eq_zero_of_le_zero le)

theorem sent_early (n : Node) (hs : s ≤ 2 * h + 1) : A.sent h s n = ∅ := by
  have le : (A.work h s n).card / stride h s ≤ upCount h s / stride h s :=
    Nat.div_le_div_right (A.work_card_le n h s)
  have zero := upCount_succ_height h s
  rw [upCount, ite_eq_right (by omega : ¬3 * (h + 1) ≤ s + 1),
    ite_eq_right (by omega : ¬2 * (h + 1) < s + 1), sampleCount] at zero
  rw [sent, ← card_eq_zero, sample_card]
  exact Nat.eq_zero_of_le_zero (le.trans (by omega))

theorem sent_done (n : Node) (hs : 3 * h + 2 ≤ s) : A.sent h s n = A.all h n := by
  rw [A.sent_of_stride_one _ (by rw [stride, ite_eq_left hs]), A.work_done _ _ (by omega)]

theorem disjoint (hn : n.Fits R (h + 1)) (s : ℕ) (b : Bool) :
    Disjoint (A.sent h s (n.child b)) (A.sent h s (n.child (!b))) := by
  have hd := A.distinct hn
  rw [tree_succ] at hd
  have sub (c : Bool) : A.sent h s (n.child c) ⊆ (A.tree h (n.child c)).keys :=
    (A.sent_all ..).trans (filter_subset ..)
  cases b
  · exact hd.2.2.mono (sub false) (sub true)
  · exact hd.2.2.symm.mono (sub true) (sub false)

theorem active_iff (hi : i < D) (hh : h < R) :
    A.key i ∈ A.work (h + 1) (s + 1) (A.node (h + 1) i) ↔
      A.key i ∈ A.sent h s (A.node h i) := by
  have hn := A.node_fits hi hh
  rw [work_step _ _ _ _ (A.side h i), A.node_eq, mem_union]
  refine or_iff_left ?_
  intro H
  have hs := (A.parent_of_node (A.key_of_mem (hn.child _) (A.sent_all _ _ _ H)).2.2).2
  rw [A.decode _ hi] at hs
  revert hs
  cases A.side h i <;> decide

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
