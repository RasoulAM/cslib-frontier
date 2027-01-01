/-
Copyright (c) 2027 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.Lean.TreeReconstruction.Graft
import Mathlib.Tactic.Linarith

/-!
# Four-point necessity for the reconstruction output type

For [MaclaganSturmfels2014], Lemma 4.3.6, p. 173, we need the inequality
also for trees with zero-length edges. Two clusters of leaves below edges are
nested or disjoint. Thus at least one of the two alternative pairings costs
at least as much as the given pairing on every edge simultaneously.

## Main results

`WeightedTree.pathLength_fourPoint` proves the ordered four-point inequality
for trees with distinct leaf labels. The queried labels may repeat.
-/

public section

namespace Cslib.Algorithms.Lean.TreeReconstruction.WeightedTree

variable {α : Type*} {t : WeightedTree α} {s u : List α}

private inductive Cluster : List α → WeightedTree α → Prop where
  | root (t : WeightedTree α) : Cluster t.leaves t
  | left {s x l y r} : Cluster s l → Cluster s (fork x l y r)
  | right {s x l y r} : Cluster s r → Cluster s (fork x l y r)

private theorem Cluster.subset (h : Cluster s t) : s ⊆ t.leaves := by
  induction h with
  | root => exact List.Subset.refl _
  | left _ ih => exact ih.trans (List.subset_append_left _ _)
  | right _ ih => exact ih.trans (List.subset_append_right _ _)

private theorem nested (hn : t.leaves.Nodup) (hs : Cluster s t) (hu : Cluster u t)
    {a : α} (ha : a ∈ s) (hb : a ∈ u) : s ⊆ u ∨ u ⊆ s := by
  induction t with
  | leaf => cases hs; exact .inr hu.subset
  | fork x l y r ihl ihr =>
    obtain ⟨hl, hr, hd⟩ := List.nodup_append.mp hn
    cases hs with
    | root => exact .inr hu.subset
    | left h =>
      cases hu with
      | root => exact .inl (Cluster.left h).subset
      | left k => exact ihl hl h k
      | right k => exact (hd a (h.subset ha) a (k.subset hb) rfl).elim
    | right h =>
      cases hu with
      | root => exact .inl (Cluster.right h).subset
      | left k => exact (hd a (k.subset hb) a (h.subset ha) rfl).elim
      | right k => exact ihr hr h k

private def Split (s : List α) (a b c e : α) : Prop :=
  (a ∈ s ∧ c ∈ s ∧ b ∉ s ∧ e ∉ s) ∨ (b ∈ s ∧ e ∈ s ∧ a ∉ s ∧ c ∉ s)

private theorem compatible (hn : t.leaves.Nodup) (hs : Cluster s t) (hu : Cluster u t)
    {a b c e : α} (h : Split s a b c e) (k : Split u a b e c) : False := by
  rcases h with ⟨ha, hc, hb, he⟩ | ⟨hb, he, ha, hc⟩ <;>
    rcases k with ⟨ha', he', hb', hc'⟩ | ⟨hb', hc', ha', he'⟩
  · exact (nested hn hs hu ha ha').elim (fun i => hc' (i hc)) (fun i => he (i he'))
  · exact (nested hn hs hu hc hc').elim (fun i => ha' (i ha)) (fun i => hb (i hb'))
  · exact (nested hn hs hu he he').elim (fun i => hb' (i hb)) (fun i => ha (i ha'))
  · exact (nested hn hs hu hb hb').elim (fun i => he' (i he)) (fun i => hc (i hc'))

variable [DecidableEq α]

private theorem edge_le (w : ℚ≥0) {a b c e : α} (h : ¬ Split s a b c e) :
    crossing w s a b + crossing w s c e ≤ crossing w s a c + crossing w s b e := by
  by_cases ha : a ∈ s <;> by_cases hb : b ∈ s <;> by_cases hc : c ∈ s <;>
    by_cases he : e ∈ s <;> simp [Split, crossing, ha, hb, hc, he] at h ⊢

private theorem pair_le {a b c e : α} (h : ∀ s, Cluster s t → ¬ Split s a b c e) :
    t.pathLength a b + t.pathLength c e ≤ t.pathLength a c + t.pathLength b e := by
  induction t with
  | leaf => simp [pathLength]
  | fork x l y r ihl ihr =>
    simp only [pathLength]
    linarith only [ihl fun _ k => h _ (.left k), ihr fun _ k => h _ (.right k),
      edge_le x (h _ (.left (.root l))), edge_le y (h _ (.right (.root r)))]

/-- No edge separates a label from itself. -/
@[simp] theorem pathLength_self (t : WeightedTree α) (a : α) : t.pathLength a a = 0 := by
  induction t <;> simp_all [pathLength, crossing]

/-- Swapping the endpoints preserves the set of separating edges. -/
theorem pathLength_comm (t : WeightedTree α) (a b : α) :
    t.pathLength a b = t.pathLength b a := by
  induction t with
  | leaf => rfl
  | fork x l y r ihl ihr =>
    simp only [pathLength, ihl, ihr, crossing, eq_comm]

/-- Every ordered quartet satisfies the four-point inequality, even with repeated labels. -/
theorem pathLength_fourPoint (hn : t.leaves.Nodup) (a b c e : α) :
    t.pathLength a b + t.pathLength c e ≤
      max (t.pathLength a c + t.pathLength b e) (t.pathLength a e + t.pathLength b c) := by
  by_cases h : ∃ s, Cluster s t ∧ Split s a b c e
  · obtain ⟨s, hs, h⟩ := h
    rw [pathLength_comm t c e]
    exact le_max_of_le_right (pair_le fun _ k => compatible hn hs k h)
  · exact le_max_of_le_left (pair_le fun u k p => h ⟨u, k, p⟩)

end Cslib.Algorithms.Lean.TreeReconstruction.WeightedTree
