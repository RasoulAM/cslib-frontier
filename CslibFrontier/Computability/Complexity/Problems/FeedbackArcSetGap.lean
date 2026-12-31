/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Problems.FeedbackArcSet
public import CslibFrontier.Computability.Complexity.Problems.FeedbackVertexSetGap

/-!
# The directed Feedback Arc Set gap

Vertex splitting preserves feasibility at every deletion budget. It therefore preserves the
minimum deletion size and maps both sides of the Feedback Vertex Set promise to the corresponding
Feedback Arc Set promise at the same ratio.

## Main definitions

* `Cslib.Complexity.Graph.feedbackArcSetNum`: the minimum number of arcs to delete.
* `Cslib.Complexity.GapFeedbackArcSet`: the budgeted multiplicative gap.

## Main results

* `Cslib.Complexity.mem_FeedbackArcSet_iff_num_le`: the least-budget characterization.
* `Cslib.Complexity.Graph.feedbackArcSetNum_splitVertices`: vertex splitting preserves the optimum.
* `Cslib.Complexity.FeedbackVertexSet.mapsTo_toFeedbackArcSet_gap`: the reduction preserves both
  promise sides.
-/

public section

namespace Cslib.Complexity

/-- The least budget for deleting arcs so that no directed cycle remains. -/
@[expose] noncomputable def Graph.feedbackArcSetNum (G : Graph) : ℕ :=
  sInf {b : ℕ | (⟨G, b⟩ : FeedbackArcSetInstance) ∈ FeedbackArcSet}

/-- The feedback arc set number is at most the budget exactly when the budget is feasible. -/
theorem mem_FeedbackArcSet_iff_num_le {G : Graph} {k : ℕ} :
    (⟨G, k⟩ : FeedbackArcSetInstance) ∈ FeedbackArcSet ↔ G.feedbackArcSetNum ≤ k := by
  refine ⟨fun h => Nat.sInf_le h, fun hk => ?_⟩
  have hall : (⟨G, G.edges.toFinset.card⟩ : FeedbackArcSetInstance) ∈ FeedbackArcSet := by
    refine mem_FeedbackArcSet_iff.2
      ⟨G.edges.toFinset, fun _ he => List.mem_toFinset.1 he, le_rfl, ?_⟩
    refine Graph.isDirAcyclic_of_rank (f := fun _ => 0) fun u v huv => ?_
    obtain ⟨⟨_, _, he⟩, hnot⟩ := Graph.dirAdj_deleteArcs.1 huv
    exact (hnot (List.mem_toFinset.2 he)).elim
  have hmin : (⟨G, G.feedbackArcSetNum⟩ : FeedbackArcSetInstance) ∈ FeedbackArcSet :=
    Nat.sInf_mem (s := {b | (⟨G, b⟩ : FeedbackArcSetInstance) ∈ FeedbackArcSet})
      ⟨G.edges.toFinset.card, hall⟩
  obtain ⟨S, hSE, hS, hacyclic⟩ := mem_FeedbackArcSet_iff.1 hmin
  exact mem_FeedbackArcSet_iff.2 ⟨S, hSE, hS.trans hk, hacyclic⟩

/-- The split graph's minimum arc-deletion budget is the source's minimum vertex-deletion
budget. -/
theorem Graph.feedbackArcSetNum_splitVertices (G : Graph) :
    (FeedbackVertexSet.splitVertices G).feedbackArcSetNum = G.feedbackVertexSetNum := by
  refine eq_of_forall_ge_iff fun k => ?_
  rw [← mem_FeedbackArcSet_iff_num_le, ← mem_FeedbackVertexSet_iff_num_le]
  exact FeedbackVertexSet.toFeedbackArcSet_mem_iff ⟨G, k⟩

/-- The budgeted gap. A yes-instance admits an acyclic deletion within its budget. On the no
side the ratio times the budget is strictly above the budget and at most the optimum. -/
@[expose] noncomputable def GapFeedbackArcSet (r : ℝ) : PromiseProblem FeedbackArcSetInstance :=
  PromiseProblem.gapMin (fun x => x.graph.feedbackArcSetNum)
    (fun x => x.bound) (fun x => r * x.bound)

/-- Vertex splitting preserves the Feedback Vertex Set gap at every ratio. -/
theorem FeedbackVertexSet.mapsTo_toFeedbackArcSet_gap (r : ℝ) :
    Set.MapsTo toFeedbackArcSet (GapFeedbackVertexSet r).yes (GapFeedbackArcSet r).yes ∧
    Set.MapsTo toFeedbackArcSet (GapFeedbackVertexSet r).no (GapFeedbackArcSet r).no := by
  constructor
  · intro x hx
    simpa only [GapFeedbackArcSet, GapFeedbackVertexSet, toFeedbackArcSet,
      PromiseProblem.mem_yes_gapMin, Graph.feedbackArcSetNum_splitVertices] using hx
  · intro x hx
    simpa only [GapFeedbackArcSet, GapFeedbackVertexSet, toFeedbackArcSet,
      PromiseProblem.mem_no_gapMin, Graph.feedbackArcSetNum_splitVertices] using hx

end Cslib.Complexity
