/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Data.Fintype.Prod

/-!
# Edges of a finite bipartite graph

`Cslib.Algorithms.Lean.Matroid.bipartiteEdges` enumerates the true entries of a Boolean
bipartite graph as a finset. The declarations retain their original namespace from the
matroid-intersection formulation of bipartite matching.
-/

public section

namespace Cslib.Algorithms.Lean.Matroid

variable {L R : Type*}

/-- The edge set `{e | G e = true}` of a bipartite graph `G : L × R → Bool` on finite vertex
types. -/
@[expose] def bipartiteEdges [Fintype L] [Fintype R]
    (G : L × R → Bool) : Finset (L × R) :=
  Finset.univ.filter fun e => G e = true

/-- A pair belongs to the edge finset exactly when the graph marks it as present. -/
theorem mem_bipartiteEdges [Fintype L] [Fintype R] {G : L × R → Bool} {e : L × R} :
    e ∈ bipartiteEdges G ↔ G e = true := by
  simp [bipartiteEdges]

end Cslib.Algorithms.Lean.Matroid
