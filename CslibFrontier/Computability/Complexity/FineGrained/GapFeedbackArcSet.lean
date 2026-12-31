/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.FineGrained.RandomizedSearchPowerTime
public import CslibFrontier.Computability.Complexity.FineGrained.RandomizedSatisfiabilityHypothesis
public import CslibFrontier.Computability.Complexity.Problems.FeedbackArcSetGap
import CslibFrontier.Computability.Complexity.FineGrained.GapFeedbackVertexSet

/-!
# Vertex-count lower bounds for directed gap Feedback Arc Set

Vertex splitting preserves the deletion optimum and doubles the number of declared vertex
entries. The native and sharper ratios for directed Feedback Vertex Set therefore transfer to
directed Feedback Arc Set with the same exponent ranges. Arcs contribute to the polynomial
encoding overhead.

An arc list for the split graph gives a vertex deletion list for the original graph by reading
the source vertex of each arc. The conversion preserves the length of the list, including
repeated entries.

## Main definitions

* `Cslib.Complexity.ApproximatesFeedbackArcSetInPowerExpTime`: a time bound for returning an
  approximate feedback arc set.

## Main results

* `Cslib.Complexity.gapFeedbackArcSet_power_lower_bounds`: the native gap at every positive
  power below one in the declared vertex count.
* `Cslib.Complexity.exists_gapFeedbackArcSet_power_lower_bounds`: ratios approaching
  `17/16` with a gap-dependent range of powers.
* `Cslib.Complexity.feedbackArcSet_approximation_power_lower_bounds` and
  `Cslib.Complexity.exists_feedbackArcSet_approximation_power_lower_bounds`: the corresponding
  search bounds for returning an arc deletion list from the graph alone.
-/

public section

namespace Cslib.Complexity

open Turing.MultiTapeTM

private theorem gapFeedbackArcSet_bounds_of_gap {r p : ℝ} (hp : 0 ≤ p)
    (hsource :
      (SH → ¬SolvesWithErrorInPowerExpTime (GapFeedbackVertexSet r) encFeedbackVertexSet
        ErrorModel.deterministic (fun x => x.graph.vertices.length) p) ∧
      (rSH → ¬SolvesWithErrorInPowerExpTime (GapFeedbackVertexSet r) encFeedbackVertexSet
        ErrorModel.bounded (fun x => x.graph.vertices.length) p)) :
    (SH → ¬SolvesWithErrorInPowerExpTime (GapFeedbackArcSet r) encFeedbackArcSet
      ErrorModel.deterministic (fun x => x.graph.vertices.length) p) ∧
    (rSH → ¬SolvesWithErrorInPowerExpTime (GapFeedbackArcSet r) encFeedbackArcSet
      ErrorModel.bounded (fun x => x.graph.vertices.length) p) := by
  obtain ⟨hy, hn⟩ := FeedbackVertexSet.mapsTo_toFeedbackArcSet_gap r
  have pullback {E : ErrorModel} (h : SolvesWithErrorInPowerExpTime (GapFeedbackArcSet r)
      encFeedbackArcSet E (fun x => x.graph.vertices.length) p) :
      SolvesWithErrorInPowerExpTime (GapFeedbackVertexSet r) encFeedbackVertexSet E
        (fun x => x.graph.vertices.length) p :=
    h.of_polyTime_linear_promiseReduction FeedbackVertexSet.computableInPolyTime_toFeedbackArcSet
      hy hn (K := 2) (fun x => by
        change (FeedbackVertexSet.splitVertices x.graph).vertices.length ≤
          2 * x.graph.vertices.length + 2
        exact (FeedbackVertexSet.length_vertices_splitVertices x.graph).le.trans
          (Nat.le_add_right _ 2)) hp
  exact ⟨fun hSH h => hsource.1 hSH (pullback h), fun hrSH h => hsource.2 hrSH (pullback h)⟩

/-- At ratio `1 + 1 / (3 * 2 ^ 78)`, SH and randomized SH exclude deterministic and bounded-error
solvers, respectively, for directed gap Feedback Arc Set at every positive power below one of
the declared vertex count, with polynomial encoding overhead. -/
theorem gapFeedbackArcSet_power_lower_bounds {p : ℝ} (hp : 0 < p) (hp' : p < 1) :
    let Q := GapFeedbackArcSet (1 + 1 / (3 * 2 ^ 78))
    (SH → ¬SolvesWithErrorInPowerExpTime Q encFeedbackArcSet ErrorModel.deterministic
      (fun x => x.graph.vertices.length) p) ∧
    (rSH → ¬SolvesWithErrorInPowerExpTime Q encFeedbackArcSet ErrorModel.bounded
      (fun x => x.graph.vertices.length) p) :=
  gapFeedbackArcSet_bounds_of_gap hp.le (gapFeedbackVertexSet_power_lower_bounds hp hp')

/-- For each `ε ∈ (0, 1/8)`, the directed Feedback Arc Set gap at ratio `17/16 - ε/2` has
deterministic and bounded-error lower bounds under SH and randomized SH, respectively. One
positive integer `d` works for every power `0 < p < 1/d` of the declared vertex count. -/
theorem exists_gapFeedbackArcSet_power_lower_bounds {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1 / 8) :
    ∃ d : ℕ, 0 < d ∧ ∀ p : ℝ, 0 < p → (d : ℝ) * p < 1 →
      let Q := GapFeedbackArcSet (17 / 16 - ε / 2)
      (SH → ¬SolvesWithErrorInPowerExpTime Q encFeedbackArcSet ErrorModel.deterministic
        (fun x => x.graph.vertices.length) p) ∧
      (rSH → ¬SolvesWithErrorInPowerExpTime Q encFeedbackArcSet ErrorModel.bounded
        (fun x => x.graph.vertices.length) p) := by
  obtain ⟨d, hd, hlower⟩ := exists_gapFeedbackVertexSet_power_lower_bounds hε hε1
  exact ⟨d, hd, fun p hp hdp => gapFeedbackArcSet_bounds_of_gap hp.le (hlower p hp hdp)⟩

/-- Given a directed graph, return a list of arcs between declared vertices whose deletion
leaves an acyclic graph, with length at most `ρ` times the least deletion budget. The clock
counts declared vertex entries, includes seed preparation, and bounds every seed. -/
@[expose] def ApproximatesFeedbackArcSetInPowerExpTime (ρ ε p : ℝ) : Prop :=
  SearchesWithErrorInPowerExpTime Set.univ
    (fun (G : Graph) (S : List (ℕ × ℕ)) =>
      (G.deleteArcs S.toFinset).IsDirAcyclic ∧ (∀ e ∈ S, G.DirAdj e.1 e.2) ∧
        (S.length : ℝ) ≤ ρ * G.feedbackArcSetNum)
    encGraph encEdgeList ε (fun G => G.vertices.length) p

private theorem ApproximatesFeedbackArcSetInPowerExpTime.approximatesFeedbackVertexSet {ρ ε p : ℝ}
    (h : ApproximatesFeedbackArcSetInPowerExpTime ρ ε p) :
    ApproximatesFeedbackVertexSetInPowerExpTime ρ ε p := by
  have hsearch := SearchesWithErrorInPowerExpTime.of_polyTime_linear_preprocessing
    (μ := fun G : Graph => G.vertices.length) FeedbackVertexSet.computableInPolyTime_splitVertices
    (K := 2) (fun G => (FeedbackVertexSet.length_vertices_splitVertices G).le.trans
      (Nat.le_add_right _ 2)) h
  rw [Set.preimage_univ] at hsearch
  refine hsearch.postprocess (post := fun x => FeedbackVertexSet.verticesOfSplitArcs x.2)
    (FeedbackVertexSet.computableInPolyTime_verticesOfSplitArcs.comp
      (ComputableInPolyTime.snd encGraph encEdgeList)) ?_
  intro G _ S hS
  obtain ⟨hacyclic, hvertices⟩ := FeedbackVertexSet.verticesOfSplitArcs_spec hS.2.1 hS.1
  refine ⟨hacyclic, hvertices, ?_⟩
  simpa only [FeedbackVertexSet.verticesOfSplitArcs, List.length_map,
    Graph.feedbackArcSetNum_splitVertices] using hS.2.2

private theorem feedbackArcSet_approximation_bounds_of_feedbackVertexSet {ρ p : ℝ}
    (hsource : (SH → ¬ApproximatesFeedbackVertexSetInPowerExpTime ρ 0 p) ∧
      (rSH → ¬ApproximatesFeedbackVertexSetInPowerExpTime ρ (1 / 3) p)) :
    (SH → ¬ApproximatesFeedbackArcSetInPowerExpTime ρ 0 p) ∧
    (rSH → ¬ApproximatesFeedbackArcSetInPowerExpTime ρ (1 / 3) p) :=
  ⟨fun hSH h => hsource.1 hSH h.approximatesFeedbackVertexSet,
    fun hrSH h => hsource.2 hrSH h.approximatesFeedbackVertexSet⟩

/-- Under SH and randomized SH, deterministic and bounded-error algorithms, respectively, cannot
return a `ρ`-approximate arc deletion list at any positive power below one in the declared vertex
count when `ρ < 1 + 1 / (3 * 2 ^ 78)`. -/
theorem feedbackArcSet_approximation_power_lower_bounds {ρ p : ℝ}
    (hρ : ρ < 1 + 1 / (3 * 2 ^ 78)) (hp : 0 < p) (hp' : p < 1) :
    (SH → ¬ApproximatesFeedbackArcSetInPowerExpTime ρ 0 p) ∧
    (rSH → ¬ApproximatesFeedbackArcSetInPowerExpTime ρ (1 / 3) p) :=
  feedbackArcSet_approximation_bounds_of_feedbackVertexSet
    (feedbackVertexSet_approximation_power_lower_bounds hρ hp hp')

/-- For each factor `ρ < 17/16`, there is a positive integer `d` such that SH and randomized SH
exclude deterministic and bounded-error algorithms, respectively, for returning a
`ρ`-approximate arc deletion list at every power `0 < p < 1/d` of the declared vertex count. -/
theorem exists_feedbackArcSet_approximation_power_lower_bounds {ρ : ℝ} (hρ : ρ < 17 / 16) :
    ∃ d : ℕ, 0 < d ∧ ∀ p : ℝ, 0 < p → (d : ℝ) * p < 1 →
      (SH → ¬ApproximatesFeedbackArcSetInPowerExpTime ρ 0 p) ∧
      (rSH → ¬ApproximatesFeedbackArcSetInPowerExpTime ρ (1 / 3) p) := by
  obtain ⟨d, hd, hlower⟩ := exists_feedbackVertexSet_approximation_power_lower_bounds hρ
  exact ⟨d, hd, fun p hp hdp =>
    feedbackArcSet_approximation_bounds_of_feedbackVertexSet (hlower p hp hdp)⟩

end Cslib.Complexity
