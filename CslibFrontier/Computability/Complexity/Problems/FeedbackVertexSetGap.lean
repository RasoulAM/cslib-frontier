/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Problems.FeedbackVertexSet
public import CslibFrontier.Computability.Complexity.Problems.VertexCoverGap

/-!
# The directed Feedback Vertex Set gap

The feedback vertex set number is the least feasible deletion budget. Bidirecting the edges of
an undirected graph makes every edge a directed two-cycle. Hitting these cycles is equivalent to
covering all edges, which also eliminates every longer directed cycle.

## Main definitions

* `Cslib.Complexity.Graph.feedbackVertexSetNum`: the minimum number of vertices to delete.
* `Cslib.Complexity.GapFeedbackVertexSet`: the budgeted multiplicative gap.
* `Cslib.Complexity.VertexCover.toGapFeedbackVertexSet`: the bidirected graph with the input
  budget.

## Main results

* `Cslib.Complexity.mem_FeedbackVertexSet_iff_num_le`: the least-budget characterization.
* `Cslib.Complexity.Graph.feedbackVertexSetNum_bidirect`: bidirection preserves the optimum.
* `Cslib.Complexity.VertexCover.mapsTo_toGapFeedbackVertexSet`: the reduction preserves both
  promise sides.
-/

public section

namespace Cslib.Complexity

open Turing.MultiTapeTM

/-- The least budget for deleting declared vertices so that no directed cycle remains. -/
@[expose] noncomputable def Graph.feedbackVertexSetNum (G : Graph) : ℕ :=
  sInf {b : ℕ | (⟨G, b⟩ : FeedbackVertexSetInstance) ∈ FeedbackVertexSet}

/-- The feedback vertex set number is at most the budget exactly when the budget is feasible. -/
theorem mem_FeedbackVertexSet_iff_num_le {G : Graph} {k : ℕ} :
    (⟨G, k⟩ : FeedbackVertexSetInstance) ∈ FeedbackVertexSet ↔ G.feedbackVertexSetNum ≤ k := by
  refine ⟨fun h => Nat.sInf_le h, fun hk => ?_⟩
  have hall : (⟨G, G.vertices.toFinset.card⟩ : FeedbackVertexSetInstance) ∈ FeedbackVertexSet := by
    refine mem_FeedbackVertexSet_iff.2
      ⟨G.vertices.toFinset, fun _ hv => List.mem_toFinset.1 hv, le_rfl, ?_⟩
    refine Graph.isDirAcyclic_of_rank (f := fun _ => 0) fun u v huv => ?_
    obtain ⟨⟨hu, _, _⟩, hnot, _⟩ := Graph.dirAdj_deleteVerts.1 huv
    exact (hnot (List.mem_toFinset.2 hu)).elim
  have hmin : (⟨G, G.feedbackVertexSetNum⟩ : FeedbackVertexSetInstance) ∈ FeedbackVertexSet :=
    Nat.sInf_mem (s := {b | (⟨G, b⟩ : FeedbackVertexSetInstance) ∈ FeedbackVertexSet})
      ⟨G.vertices.toFinset.card, hall⟩
  obtain ⟨R, hRV, hR, hacyclic⟩ := mem_FeedbackVertexSet_iff.1 hmin
  exact mem_FeedbackVertexSet_iff.2 ⟨R, hRV, hR.trans hk, hacyclic⟩

/-- The bidirected graph has the same feedback vertex set number as the original graph's
vertex cover number. -/
theorem Graph.feedbackVertexSetNum_bidirect (G : Graph) :
    (VertexCover.bidirect G).feedbackVertexSetNum = G.vertexCoverNum := by
  have hC := G.vertexCoverNum_mem_VertexCover
  have hbound := (mem_VertexCover_iff_exists_card_le_mk.1 hC).1
  refine le_antisymm (mem_FeedbackVertexSet_iff_num_le.1 ?_) ?_
  · exact VertexCover.bidirect_mem_FeedbackVertexSet_iff.2 (by rwa [min_eq_left hbound])
  · have hF := mem_FeedbackVertexSet_iff_num_le.2
      (le_rfl : (VertexCover.bidirect G).feedbackVertexSetNum ≤ _)
    exact (Graph.vertexCoverNum_le_of_mem_VertexCover
      (VertexCover.bidirect_mem_FeedbackVertexSet_iff.1 hF)).trans (min_le_left _ _)

/-- Yes-instances have an acyclic deletion set within budget. On the no side the ratio times
the budget is strictly above the budget and at most the minimum deletion size. -/
@[expose] noncomputable def GapFeedbackVertexSet (r : ℝ) :
    PromiseProblem FeedbackVertexSetInstance :=
  PromiseProblem.gapMin (fun x => x.graph.feedbackVertexSetNum)
    (fun x => x.bound) (fun x => r * x.bound)

namespace VertexCover

/-- Bidirect the graph and keep the budget. The gap uses at-most-budget feasibility. -/
@[expose] def toGapFeedbackVertexSet (x : VertexCoverInstance) : FeedbackVertexSetInstance :=
  ⟨bidirect x.graph, x.k⟩

/-- The budgeted bidirected graph reduction is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_toGapFeedbackVertexSet :
    ComputableInPolyTime toGapFeedbackVertexSet encVertexCoverInstance encFeedbackVertexSet := by
  unfold toGapFeedbackVertexSet
  fun_prop

/-- The bidirected graph preserves the decision gap at every ratio. -/
theorem mapsTo_toGapFeedbackVertexSet (r : ℝ) :
    Set.MapsTo toGapFeedbackVertexSet (GapVertexCover r).yes (GapFeedbackVertexSet r).yes ∧
    Set.MapsTo toGapFeedbackVertexSet (GapVertexCover r).no (GapFeedbackVertexSet r).no := by
  constructor
  · intro x hx
    simpa only [GapFeedbackVertexSet, GapVertexCover, toGapFeedbackVertexSet,
      PromiseProblem.mem_yes_gapMin, Graph.feedbackVertexSetNum_bidirect] using hx
  · intro x hx
    simpa only [GapFeedbackVertexSet, GapVertexCover, toGapFeedbackVertexSet,
      PromiseProblem.mem_no_gapMin, Graph.feedbackVertexSetNum_bidirect] using hx

end VertexCover

end Cslib.Complexity
