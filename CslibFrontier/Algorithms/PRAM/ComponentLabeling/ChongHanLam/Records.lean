/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.PRAM.ComponentLabeling
public import CslibFrontier.Foundations.Combinatorics.Multigraph.MinimumSpanningForest

/-!
# From a partition and flagged records to an undirected graph

Project each endpoint through its current label. A disabled record becomes
a loop. Every walk from a representative stays among representatives, so
applying the new labels to the old ones gives a flat map on all vertices.
-/

public section

namespace Cslib.PRAM.ComponentLabeling.ChongHanLam

open Relation Multigraph

variable {n e M w : ℕ} {layout : Layout n e M} {memory : Memory M w}

namespace Records

variable (ok : layout.ValidEdges memory) (label : Fin n → Fin n)

/-- First vertex of a supplied record. -/
@[expose] def first (j : Fin e) : Fin n := ⟨_, (ok j).1⟩

/-- Last vertex, or the source again if disabled. -/
@[expose] def last (j : Fin e) : Fin n :=
  if (memory (layout.flags.cell j)).val = 1 then ⟨_, (ok j).2.1⟩ else first ok j

/-- One record per slot on the old representatives. -/
@[expose] def ends (j : Fin e) := s(label (first ok j), label (last ok j))

private def rel (layout : Layout n e M) (memory : Memory M w) (a b : Fin n) : Prop :=
  label a = b ∨ layout.EnabledEdge memory a b

private theorem related (j : Fin e) :
    EqvGen (rel label layout memory)
      (label (first ok j)) (label (last ok j)) := by
  refine .trans _ (first ok j) _ (.symm _ _ (.rel _ _ (.inl rfl))) ?_
  refine .trans _ (last ok j) _ ?_ (.rel _ _ (.inl rfl))
  rw [last]
  split
  · rename_i on
    exact .rel _ _ (.inr ⟨j, on, rfl, rfl⟩)
  · exact .refl _

variable (flat : ∀ x, label (label x) = label x)
include flat

private theorem follow {x y : Fin n}
    (path : Joins (ends ok label) (Finset.univ : Finset (Fin e)) (label x) y) :
    EqvGen (rel label layout memory) x y ∧ label y = y := by
  induction path with
  | refl => exact ⟨.rel _ _ (.inl rfl), flat x⟩
  | tail _ step ih =>
    obtain ⟨j, _, he⟩ := step
    rw [ends, Sym2.eq_iff] at he
    rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨.trans _ _ _ ih.1 (related ok label j), flat _⟩
    · exact ⟨.trans _ _ _ ih.1 (.symm _ _ (related ok label j)), flat _⟩

/-- Pull back the representatives of the projected graph to the original vertices. -/
theorem compose {next : Fin n → Fin n} (done : ∀ v, next (next v) = next v)
    (same : ∀ x y, next x = next y ↔ Joins (ends ok label) (Finset.univ : Finset (Fin e)) x y) :
    (∀ v, next (label (next (label v))) = next (label v)) ∧
      Setoid.ker (next ∘ label) = EqvGen.setoid
        (fun a b => label a = b ∨ layout.EnabledEdge memory a b) := by
  constructor
  · intro v
    have step := (same (label v) (next (label v))).mp (done _).symm
    rw [(follow ok label flat step).2, done]
  refine Setoid.ext fun x y => ⟨fun h => ?_, fun h => ?_⟩
  · exact EqvGen.trans _ (label y) _ (follow ok label flat ((same _ _).mp h)).1
      (.symm _ _ (.rel _ _ (.inl rfl)))
  · apply (Setoid.ker (next ∘ label)).iseqv.eqvGen_iff.mp
    refine EqvGen.mono ?_ x y h
    intro a b edge
    change next (label a) = next (label b)
    rcases edge with rfl | ⟨j, on, l, r⟩
    · rw [flat]
    · have hl : first ok j = a := Fin.ext l
      have hr : last ok j = b := by rw [last, ite_eq_left on]; exact Fin.ext r
      exact (same _ _).mpr (Joins.of_mem (Finset.mem_univ j) (by rw [ends, hl, hr]))

end Records

end Cslib.PRAM.ComponentLabeling.ChongHanLam
