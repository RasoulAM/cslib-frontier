/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Languages.LambdaCalculus.HindleyMilner.Trim
public import CslibFrontier.Languages.LambdaCalculus.LocallyNameless.Stlc.ContextLayout

/-!
# A compact signature fits in any one of its instance trees

A descriptor reachable from the root is visited at least once by the
unfolding of a type assigned to that root. Several paths may end at the
same descriptor. Counting the occurrences in an instance therefore gives
an upper bound even if a graph has distinct copies of identical subtrees.

## Main results

* `Signature.Admits.size_le` bounds the number of reachable descriptors.
* `Signature.Admits.size_le_depth` uses only the arrow depth of an instance.
-/

public section

namespace Cslib.LambdaCalculus.HindleyMilner

open LocallyNameless.Stlc

universe u v

namespace Signature

variable {Base : Type u} {X : Type v} {s : Signature} {a : Mono Base X}

/-- Visit each descriptor along each path from `i`. A leaf of the graph may
represent a nontrivial type, so the traversal can stop early. -/
private theorem cover {τ : Fin s.size → Mono Base X} (ok : s.Holds τ)
    {i : Fin s.size} (hi : s.Reachable i) :
    ∃ xs : List (Fin s.size), i ∈ xs ∧ xs.length ≤ (τ i).subtrees.length ∧
      ∀ j ∈ xs, ∀ l r, s.edges j = some (l, r) → l ∈ xs ∧ r ∈ xs := by
  induction type : τ i generalizing i with
  | base x =>
    refine ⟨[i], List.mem_singleton_self _, le_rfl, ?_⟩
    intro j hit l r edge
    obtain rfl := List.mem_singleton.mp hit
    rw [ok _ hi _ _ edge] at type
    contradiction
  | arrow a b left right =>
    cases eq : s.edges i with
    | none =>
      refine ⟨[i], List.mem_singleton_self _, by simp [Ty.subtrees], ?_⟩
      intro j hit l r edge
      obtain rfl := List.mem_singleton.mp hit
      simp [eq] at edge
    | some pair =>
      obtain ⟨x, y⟩ := pair
      rw [ok _ hi _ _ eq] at type
      obtain ⟨hx, hy⟩ := Ty.arrow.inj type
      obtain ⟨xs, first, sizeX, closedX⟩ := left (.child hi eq (.inl rfl)) hx
      obtain ⟨ys, second, sizeY, closedY⟩ := right (.child hi eq (.inr rfl)) hy
      refine ⟨i :: (xs ++ ys), List.mem_cons_self .., ?_, ?_⟩
      · simp only [Ty.subtrees, List.length_cons, List.length_append]
        exact Nat.succ_le_succ (Nat.add_le_add sizeX sizeY)
      · intro j hit l r edge
        simp only [List.mem_cons, List.mem_append] at hit ⊢
        rcases hit with rfl | mem | mem
        · cases Option.some.inj (eq.symm.trans edge)
          exact ⟨.inr (.inl first), .inr (.inr second)⟩
        · obtain ⟨l, r⟩ := closedX j mem _ _ edge
          exact ⟨.inr (.inl l), .inr (.inl r)⟩
        · obtain ⟨l, r⟩ := closedY j mem _ _ edge
          exact ⟨.inr (.inr l), .inr (.inr r)⟩

theorem Admits.size_le (h : s.Admits a) : s.trim.size ≤ a.subtrees.length := by
  obtain ⟨τ, ok, rfl⟩ := h
  obtain ⟨xs, root, bound, closed⟩ := cover ok .root
  rw [trim_size_eq]
  refine (s.visible_nodup.length_le_of_subset (l₂ := xs) ?_).trans bound
  intro i hit
  rw [s.visible_iff] at hit
  induction hit with
  | root => exact root
  | child _ edge choice ih =>
    rcases choice with rfl | rfl
    · exact (closed _ ih _ _ edge).1
    · exact (closed _ ih _ _ edge).2

private theorem tree_le (t : Ty X) : t.subtrees.length + 1 ≤ 2 ^ (t.arrowDepth + 1) := by
  induction t with
  | base => exact le_rfl
  | arrow a b left right =>
    have x := left.trans (Nat.pow_le_pow_right (by decide)
      (Nat.succ_le_succ (le_max_left a.arrowDepth b.arrowDepth)))
    have y := right.trans (Nat.pow_le_pow_right (by decide)
      (Nat.succ_le_succ (le_max_right a.arrowDepth b.arrowDepth)))
    rw [Ty.subtrees, Ty.arrowDepth, List.length_cons, List.length_append, pow_succ,
      Nat.add_comm 1 (max a.arrowDepth b.arrowDepth)]
    omega

theorem Admits.size_le_depth (h : s.Admits a) :
    s.trim.size + 1 ≤ 2 ^ (a.arrowDepth + 1) :=
  (Nat.succ_le_succ h.size_le).trans (tree_le a)

end Signature

end Cslib.LambdaCalculus.HindleyMilner
