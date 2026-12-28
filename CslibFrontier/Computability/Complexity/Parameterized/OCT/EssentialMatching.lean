/-
Copyright (c) 2026 SiliconRaven. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SiliconRaven
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Parameterized.OCT.Paths
public import Mathlib.Order.Minimal

/-!
# Matching tests for vertices forced into minimum separators

An active source enters both its original vertex and a sink-only copy through a
separately deletable port. A blocker projects to a separator in the original graph.
If the blocker must also exclude a copy, its original can be spared unless it is
a source or the blocker deletes the copy itself.

## Main definitions

* `Cslib.Complexity.OCT.Essential.pattern` allows one source port per vertex and
  one incoming arc per predecessor at both rows, in addition to the diagonal.

## Main results

* `Cslib.Complexity.OCT.Essential.matchable` matches the originals of any minimum separator.
* `Cslib.Complexity.OCT.Essential.matchable_extra` also matches the copy of a non-source
  forced into every minimum separator.
* `Cslib.Complexity.OCT.Essential.blocked` blocks the extra copy of a vertex outside
  a separator in at least one orientation, using just the separator's original vertices.

## References

Adapted from SiliconRaven's [OCT/Essential.lean][original].

[original]: https://github.com/SiliconRaven/odd-cycle-transversal/blob/8be4150a4016b828457e43c7ce3eda03986eff50/OCT/Essential.lean
-/

public section

namespace Cslib.Complexity.OCT.Essential

open Finset Cslib.ForMathlib.Digraph

variable {V : Type*}

/-- A row and its sink-only copy have the same entrances from the original graph
and the same source port. A copy column can only match its own row. -/
@[expose] def pattern (E : V → V → Bool) :=
  copyPattern (fun i j => E i j = true) Eq

instance [DecidableEq V] (E : V → V → Bool) : DecidableRel (pattern E)
  | _, .inl (.inl _) => inferInstanceAs (Decidable (_ ∨ _))
  | _, .inl (.inr _) => inferInstanceAs (Decidable (_ ∨ _))
  | _, .inr _ => inferInstanceAs (Decidable (_ ∨ _))

variable {E : V → V → Bool} {A B X : Finset V} {v : V}

-- Count deleted copies separately. At an undeleted target copy, every incoming
-- edge from the source side is forbidden, so there is no need to delete its
-- original unless the vertex can itself start a path.
private theorem project (cut : (Digraph.mk' E).IsSeparator A B X) {C : Finset V} {Y}
    (b : Blocked (pattern E) (X.disjSum C) A Y) :
    ∃ D : Finset V, (Digraph.mk' E).IsSeparator A B D ∧
      D.card + Y.toLeft.toRight.card ≤ Y.card ∧
      ∀ w ∈ C, w ∉ A → w ∉ Y.toLeft.toRight → w ∉ D := by
  classical
  obtain ⟨R, hp, he, ht⟩ := blocked_iff.mp b
  let D := (Y.toLeft.toLeft ∪ Y.toRight).filter
    fun w => w ∈ A ∨ w ∉ C ∨ w ∈ Y.toLeft.toRight
  have blocks : (Digraph.mk' E).IsSeparator A X D := by
    refine Digraph.isSeparator_of_forall_adj (fun w => R (.inl (.inl w))) ?_ ?_
      (fun w hw _ => ht (.inl w) (inl_mem_disjSum.mpr hw))
    · intro u w e r hd
      refine he (.inl (.inl u)) (.inl w) (.inr e) r fun hy => hd (mem_filter.mpr
        ⟨mem_union_left _ (mem_toLeft.mpr (mem_toLeft.mpr hy)), Or.inr ?_⟩)
      by_cases hc : w ∈ Y.toLeft.toRight
      · exact Or.inr hc
      exact Or.inl fun hw => ht (.inr w) (inr_mem_disjSum.mpr hw)
        (he (.inl (.inl u)) (.inr w) (.inr e) r (by simpa using hc))
    · intro u ha hd
      have free : u ∉ Y.toLeft.toLeft ∪ Y.toRight :=
        fun h => hd (mem_filter.mpr ⟨h, Or.inl ha⟩)
      exact he (.inr u) (.inl u) (.inr rfl)
        (hp u ha (fun h => free (mem_union_right _ (mem_toRight.mpr h))))
        (fun h => free (mem_union_left _ (mem_toLeft.mpr (mem_toLeft.mpr h))))
  refine ⟨D, isSeparator_iff_not_reachAvoiding.mpr fun _ r =>
    isSeparator_iff_not_reachAvoiding.mp cut _ (r.of_isSeparator blocks), ?_, ?_⟩
  · have le : D.card ≤ Y.toLeft.toLeft.card + Y.toRight.card :=
      (card_le_card (filter_subset _ _)).trans (card_union_le _ _)
    apply (Nat.add_le_add_right le _).trans
    rw [add_right_comm, card_toLeft_add_card_toRight, card_toLeft_add_card_toRight]
  · intro w hw ha hc hd
    exact (mem_filter.mp hd).2.elim ha fun h => h.elim (fun hn => hn hw) hc

/-- Every minimum separator admits a simultaneous matching from the active ports. -/
theorem matchable [Finite V] [DecidableEq V]
    (h : MinimalFor (fun X : Finset V => (Digraph.mk' E).IsSeparator A B X) card X) :
    Paths.Matchable (pattern E) (X.disjSum ∅) A := by
  apply (Paths.matchable_iff_le_blocker (fun _ => Or.inl rfl)).mpr
  intro Y b
  obtain ⟨D, cut, size, _⟩ := project h.1 b
  simpa using (h.le (j := D) cut).trans ((Nat.le_add_right _ _).trans size)

/-- A non-source in every minimum separator can be matched twice, once at
its original and once at its copy, alongside the remaining separator rows. -/
theorem matchable_extra [Finite V] [DecidableEq V]
    (h : MinimalFor (fun X : Finset V => (Digraph.mk' E).IsSeparator A B X) card X)
    (hf : ∀ Y, MinimalFor (fun X : Finset V => (Digraph.mk' E).IsSeparator A B X) card Y → v ∈ Y)
    (hv : v ∉ A) :
    Paths.Matchable (pattern E) (X.disjSum {v}) A := by
  apply (Paths.matchable_iff_le_blocker (fun _ => Or.inl rfl)).mpr
  intro Y b
  obtain ⟨D, cut, size, omitCopy⟩ := project h.1 b
  have low := h.le (j := D) cut
  rw [card_disjSum, card_singleton]
  by_contra! bad
  have le : D.card ≤ X.card := by omega
  have hx := hf D ⟨cut, fun _ hz _ => le.trans (h.le hz)⟩
  have noCopy : Y.toLeft.toRight = ∅ := card_eq_zero.mp (by omega)
  exact omitCopy v (mem_singleton_self _) hv (noCopy ▸ notMem_empty _) hx

private theorem blocked_of_unreachable (hv : v ∉ X)
    (h : ¬ ReachAvoiding (Digraph.mk' E) A X v) :
    Blocked (pattern E) (X.disjSum {v}) A ((X.disjSum ∅).disjSum ∅) := by
  refine blocked_copyPattern (ReachAvoiding (Digraph.mk' E) A X) hv h
    (fun _ _ r e live => .step r e live) ?_
  exact fun _ hp _ e live => .start (e ▸ hp) live

/-- For a vertex outside a separator, deleting only the original separator rows
blocks both those rows and the extra copy in at least one orientation. -/
theorem blocked (h : (Digraph.mk' E).IsSeparator A B X) (hv : v ∉ X) :
    Blocked (pattern E) (X.disjSum {v}) A ((X.disjSum ∅).disjSum ∅) ∨
    Blocked (pattern (flip E)) (X.disjSum {v}) B ((X.disjSum ∅).disjSum ∅) := by
  by_cases r : ReachAvoiding (Digraph.mk' E) A X v
  · exact Or.inr (blocked_of_unreachable hv (not_reachAvoiding_flip h r))
  · exact Or.inl (blocked_of_unreachable hv r)

end Cslib.Complexity.OCT.Essential
