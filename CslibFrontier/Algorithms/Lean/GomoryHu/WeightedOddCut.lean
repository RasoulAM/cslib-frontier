/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.Lean.GomoryHu.Basic
public import CslibFrontier.Foundations.Combinatorics.WeightedCut
import CslibFrontier.Algorithms.Lean.GomoryHu.Existence
import CslibFrontier.Algorithms.Lean.GomoryHu.OddCut
import CslibFrontier.Foundations.Combinatorics.WeightedCut.MinCutBetween

/-!
# Minimum odd-terminal cuts for symmetric weights

The paragraph before Theorem 4.1 in [LetchfordReineltTheis2008], Section 4, credits
Padberg–Rao for odd-cut separation and Rizzi for extending the argument to cut trees on
all vertices. Here we give an independent weighted formulation by applying
`IsGomoryHuTree.exists_min_odd_edgeSide` to the cut function of a symmetric weight matrix.

## Main results

* `exists_min_odd_cutWeight_edgeSide` gives a minimum odd-terminal fundamental side and
  a strict threshold criterion at every weight.
-/

public section

namespace Cslib.Algorithms.Lean.GomoryHu

open Cslib.ForMathlib.SimpleGraph (edgeSide)
open Cslib.WeightedCut (cutWeight cutWeight_compl_of_symm
  cutWeight_union_add_cutWeight_inter_le_of_nonneg)

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- For symmetric weights nonnegative off the diagonal and a nonempty even terminal set
`U`, there is a Gomory–Hu tree with a fundamental side of minimum weight among vertex sets
whose intersection with `U` has odd cardinality. For every threshold `b`, this side has
weight below `b` exactly when some such set has weight below `b`. -/
theorem exists_min_odd_cutWeight_edgeSide {M : Type*} [AddCommMonoid M]
    [LinearOrder M] [IsOrderedCancelAddMonoid M] {W : V → V → M}
    (hWs : ∀ u v, W u v = W v u) (hWn : ∀ u v, u ≠ v → 0 ≤ W u v)
    {U : Finset V} (hU : Even U.card) (hne : U.Nonempty) :
    ∃ (T : SimpleGraph V) (d : T.Dart), IsGomoryHuTree (cutWeight W) T ∧
      Odd (edgeSide T d.fst d.snd ∩ U).card ∧
      (∀ X : Finset V, Odd (X ∩ U).card →
        cutWeight W (edgeSide T d.fst d.snd) ≤ cutWeight W X) ∧
      (∀ b : M, cutWeight W (edgeSide T d.fst d.snd) < b ↔
        ∃ X : Finset V, Odd (X ∩ U).card ∧ cutWeight W X < b) := by
  have : Nonempty V := by
    obtain ⟨u, _⟩ := hne
    exact ⟨u⟩
  obtain ⟨T, hT⟩ := exists_isGomoryHuTree (cutWeight_compl_of_symm hWs)
    (cutWeight_union_add_cutWeight_inter_le_of_nonneg W hWn)
  obtain ⟨d, hodd, hmin⟩ := hT.exists_min_odd_edgeSide hU hne
  exact ⟨T, d, hT, hodd, hmin, fun _ ↦
    ⟨fun h ↦ ⟨_, hodd, h⟩, fun ⟨X, hX, hlt⟩ ↦ (hmin X hX).trans_lt hlt⟩⟩

end Cslib.Algorithms.Lean.GomoryHu
