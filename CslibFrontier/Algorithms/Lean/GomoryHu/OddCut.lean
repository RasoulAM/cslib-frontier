/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.Lean.GomoryHu.Basic
import CslibFrontier.Foundations.Combinatorics.SimpleGraph.OddEdgeSide
import Mathlib.Data.Fintype.Lattice

/-!
# Minimum odd-terminal cuts from Gomory–Hu trees

The classical background in weighted graphs is the Padberg–Rao odd-cut reduction and Rizzi's
extension to cut trees on all vertices, as described by Letchford, Reinelt and Theis
([LetchfordReineltTheis2008], Section 4, Theorem 4.1 and the preceding paragraph).

This independent formulation uses a supplied Gomory–Hu tree with oriented minimum-cut
certificates for a set function valued in an arbitrary linear order. For an even, nonempty
terminal set, the parity lemma supplies a crossing tree edge with an odd side. The oriented
certificate bounds the value of that side by the value of the original cut.

## Main results

* `Cslib.Algorithms.Lean.GomoryHu.IsGomoryHuTree.exists_min_odd_edgeSide`: given a Gomory–Hu tree
  certified for the cut function and an even, nonempty terminal set, some oriented fundamental
  side contains an odd number of terminals and minimizes the function over all odd-terminal cuts.
-/

public section

namespace Cslib.Algorithms.Lean.GomoryHu

open Finset SimpleGraph
open Cslib.ForMathlib.SimpleGraph (edgeSide exists_crossing_odd_edgeSide)

variable {V : Type*} [Fintype V] [DecidableEq V] {T : SimpleGraph V}

/-- For an even, nonempty terminal set `U`, a Gomory–Hu tree has an oriented edge whose side
has odd intersection with `U` and minimizes `f` over all cuts with this property. -/
theorem IsGomoryHuTree.exists_min_odd_edgeSide {β : Type*} [LinearOrder β]
    {f : Finset V → β} (hT : IsGomoryHuTree f T) {U : Finset V}
    (hU : Even U.card) (hne : U.Nonempty) :
    ∃ d : T.Dart, Odd (edgeSide T d.fst d.snd ∩ U).card ∧
      ∀ X : Finset V, Odd (X ∩ U).card → f (edgeSide T d.fst d.snd) ≤ f X := by
  obtain ⟨u, hu⟩ := hne
  have : Nonempty {X : Finset V // Odd (X ∩ U).card} :=
    ⟨⟨{u}, by simp [singleton_inter_of_mem hu]⟩⟩
  obtain ⟨⟨X, hX⟩, hmin⟩ := Finite.exists_min (fun X : {X : Finset V // Odd (X ∩ U).card} => f X)
  obtain ⟨d, ha, hb, hodd⟩ := exists_crossing_odd_edgeSide hT.isTree hU hX
  exact ⟨d, hodd, fun Y hY => ((hT.isMinCutBetween_edgeSide d.adj).le ha hb).trans (hmin ⟨Y, hY⟩)⟩

end Cslib.Algorithms.Lean.GomoryHu
