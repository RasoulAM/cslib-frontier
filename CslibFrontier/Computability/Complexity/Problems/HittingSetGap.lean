/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Problems.HittingSet
public import CslibFrontier.Computability.Complexity.Problems.VertexCoverGap

/-!
# The minimum Hitting Set gap

The yes side allows a hitting set within the input budget. On the no side, the ratio times the
budget must exceed the budget, and every hitting set must cost at least that much. A set system
with an unmeetable subset can belong to the no side.

## Main definitions

* `Cslib.Complexity.GapHittingSet`: the budgeted multiplicative gap promise.
* `Cslib.Complexity.VertexCover.toGapHittingSet`: the edge-set reduction with the original budget.

## Main results

* `Cslib.Complexity.VertexCover.mapsTo_toGapHittingSet`: the edge-set reduction preserves the gap.
-/

public section

namespace Cslib.Complexity

open Turing.MultiTapeTM

/-- The gap promise of minimum Hitting Set with ratio `r`. The lower bound on the no side
quantifies over feasible budgets, so systems without a hitting set need no artificial optimum. -/
@[expose] noncomputable def GapHittingSet (r : ℝ) : PromiseProblem HittingSetInstance where
  yes := HittingSet
  no := {x | (x.k : ℝ) < r * x.k ∧
    ∀ b : ℕ, (⟨x.system, b⟩ : HittingSetInstance) ∈ HittingSet → r * x.k ≤ b}
  disjoint := Set.disjoint_left.2 fun x hy hn => hn.1.not_ge (hn.2 x.k hy)

namespace VertexCover

/-- Keep the original budget, including when it exceeds the number of distinct vertices.
Hitting Set uses a budget inequality and allows redundant budget. -/
@[expose] def toGapHittingSet (x : VertexCoverInstance) : HittingSetInstance :=
  ⟨edgeSetSystem x.graph, x.k⟩

/-- The edge-set reduction to gap Hitting Set is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_toGapHittingSet :
    ComputableInPolyTime toGapHittingSet encVertexCoverInstance encHittingSet := by
  unfold toGapHittingSet
  fun_prop

/-- Hitting every edge costs the same as covering the graph. The reduction preserves the
yes and no sets at any ratio, including the strict threshold condition on the no side. -/
theorem mapsTo_toGapHittingSet (r : ℝ) :
    Set.MapsTo toGapHittingSet (GapVertexCover r).yes (GapHittingSet r).yes ∧
    Set.MapsTo toGapHittingSet (GapVertexCover r).no (GapHittingSet r).no := by
  constructor
  · rintro ⟨G, k⟩ hx
    exact (edgeSetSystem_mem_HittingSet_iff G k).2 (mem_yes_GapVertexCover_iff.1 hx)
  · rintro ⟨G, k⟩ hx
    obtain ⟨hsound, hlt⟩ := PromiseProblem.mem_no_gapMin.1 hx
    refine ⟨hlt, fun b hb => hsound.trans ?_⟩
    have hcover := Graph.vertexCoverNum_le_of_mem_VertexCover
      ((edgeSetSystem_mem_HittingSet_iff G b).1 hb)
    exact Nat.cast_le.mpr (hcover.trans (min_le_left _ _))

end VertexCover

end Cslib.Complexity
