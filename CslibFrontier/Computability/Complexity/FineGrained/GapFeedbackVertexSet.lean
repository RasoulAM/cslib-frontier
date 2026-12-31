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
public import CslibFrontier.Computability.Complexity.Problems.FeedbackVertexSetGap
import CslibFrontier.Computability.Complexity.FineGrained.GapVertexCover

/-!
# Vertex-count lower bounds for directed gap Feedback Vertex Set

Bidirection preserves the optimum and the declared vertex list, so the Vertex Cover bounds for
the native and sharper ratios transfer to directed Feedback Vertex Set. The arc list is included
in the polynomial overhead in the encoding length.

A deletion list for the bidirected graph covers the original edges. The search transfer keeps
the same list of declared vertices and the same approximation factor.

## Main definitions

* `Cslib.Complexity.ApproximatesFeedbackVertexSetInPowerExpTime`: a time bound for returning an
  approximate feedback vertex set.

## Main results

* `Cslib.Complexity.gapFeedbackVertexSet_power_lower_bounds`: the native gap at every positive
  power below one in the declared vertex count.
* `Cslib.Complexity.exists_gapFeedbackVertexSet_power_lower_bounds`: ratios approaching
  `17/16` with a gap-dependent range of powers.
* `Cslib.Complexity.feedbackVertexSet_approximation_power_lower_bounds` and
  `Cslib.Complexity.exists_feedbackVertexSet_approximation_power_lower_bounds`: the corresponding
  search bounds for returning a deletion list from the graph alone.

## References

* [R. M. Karp, *Reducibility among combinatorial problems*][Karp1972], pp. 98 and 100, for the
  reduction from Node Cover to Feedback Node Set and its credit to Cornell's Algorithms Seminar.
* [J. Håstad, *Some optimal inapproximability results*][Hastad2001], Theorem 6.5, for the
  perfect-completeness Max-E3SAT gap.
* [MIT Hardness Group, *ETH is Dead, Long Live SH*][MITHardnessGroup2026SH], v2, Corollary 5.1
  and Theorem 7.1(b), for the Max-3SAT gap and its randomized transfer framework.
-/

public section

namespace Cslib.Complexity

open Turing.MultiTapeTM

private theorem gapFeedbackVertexSet_bounds_of_gap {r p : ℝ} (hp : 0 ≤ p)
    (hsource :
      (SH → ¬SolvesWithErrorInPowerExpTime (GapVertexCover r) encVertexCoverInstance
        ErrorModel.deterministic (fun x => x.graph.vertices.length) p) ∧
      (rSH → ¬SolvesWithErrorInPowerExpTime (GapVertexCover r) encVertexCoverInstance
        ErrorModel.bounded (fun x => x.graph.vertices.length) p)) :
    (SH → ¬SolvesWithErrorInPowerExpTime (GapFeedbackVertexSet r) encFeedbackVertexSet
      ErrorModel.deterministic (fun x => x.graph.vertices.length) p) ∧
    (rSH → ¬SolvesWithErrorInPowerExpTime (GapFeedbackVertexSet r) encFeedbackVertexSet
      ErrorModel.bounded (fun x => x.graph.vertices.length) p) := by
  obtain ⟨hy, hn⟩ := VertexCover.mapsTo_toGapFeedbackVertexSet r
  have pullback {E : ErrorModel} (h : SolvesWithErrorInPowerExpTime (GapFeedbackVertexSet r)
      encFeedbackVertexSet E (fun x => x.graph.vertices.length) p) :
      SolvesWithErrorInPowerExpTime (GapVertexCover r) encVertexCoverInstance E
        (fun x => x.graph.vertices.length) p :=
    h.of_polyTime_linear_promiseReduction VertexCover.computableInPolyTime_toGapFeedbackVertexSet
      hy hn (K := 1) (fun x => by
        change x.graph.vertices.length ≤ 1 * x.graph.vertices.length + 1
        rw [one_mul]
        exact Nat.le_add_right _ 1) hp
  exact ⟨fun hSH h => hsource.1 hSH (pullback h), fun hrSH h => hsource.2 hrSH (pullback h)⟩

/-- At ratio `1 + 1 / (3 * 2 ^ 78)`, SH and randomized SH exclude deterministic and bounded-error
solvers, respectively, for directed gap Feedback Vertex Set at every positive power below one of
the declared vertex count, with polynomial encoding overhead. -/
theorem gapFeedbackVertexSet_power_lower_bounds {p : ℝ} (hp : 0 < p) (hp' : p < 1) :
    let Q := GapFeedbackVertexSet (1 + 1 / (3 * 2 ^ 78))
    (SH → ¬SolvesWithErrorInPowerExpTime Q encFeedbackVertexSet ErrorModel.deterministic
      (fun x => x.graph.vertices.length) p) ∧
    (rSH → ¬SolvesWithErrorInPowerExpTime Q encFeedbackVertexSet ErrorModel.bounded
      (fun x => x.graph.vertices.length) p) :=
  gapFeedbackVertexSet_bounds_of_gap hp.le (gapVertexCover_power_lower_bounds hp hp')

/-- For each `ε ∈ (0, 1/8)`, the directed Feedback Vertex Set gap at ratio `17/16 - ε/2` has
deterministic and bounded-error lower bounds under SH and randomized SH, respectively. One
positive integer `d` works for every power `0 < p < 1/d` of the declared vertex count. -/
theorem exists_gapFeedbackVertexSet_power_lower_bounds {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1 / 8) :
    ∃ d : ℕ, 0 < d ∧ ∀ p : ℝ, 0 < p → (d : ℝ) * p < 1 →
      let Q := GapFeedbackVertexSet (17 / 16 - ε / 2)
      (SH → ¬SolvesWithErrorInPowerExpTime Q encFeedbackVertexSet ErrorModel.deterministic
        (fun x => x.graph.vertices.length) p) ∧
      (rSH → ¬SolvesWithErrorInPowerExpTime Q encFeedbackVertexSet ErrorModel.bounded
        (fun x => x.graph.vertices.length) p) := by
  obtain ⟨d, hd, hlower⟩ := exists_gapVertexCover_power_lower_bounds hε hε1
  exact ⟨d, hd, fun p hp hdp => gapFeedbackVertexSet_bounds_of_gap hp.le (hlower p hp hdp)⟩

/-- Given a directed graph, return a list of declared vertices whose deletion leaves an acyclic
graph, with length at most `ρ` times the least deletion budget. The clock measures declared
vertex entries, includes seed preparation, and bounds every seed. -/
@[expose] def ApproximatesFeedbackVertexSetInPowerExpTime (ρ ε p : ℝ) : Prop :=
  SearchesWithErrorInPowerExpTime Set.univ
    (fun (G : Graph) (R : List ℕ) =>
      (G.deleteVerts R.toFinset).IsDirAcyclic ∧ R ⊆ G.vertices ∧
        (R.length : ℝ) ≤ ρ * G.feedbackVertexSetNum)
    encGraph (encList encNat) ε (fun G => G.vertices.length) p

private theorem ApproximatesFeedbackVertexSetInPowerExpTime.approximatesVertexCover {ρ ε p : ℝ}
    (h : ApproximatesFeedbackVertexSetInPowerExpTime ρ ε p) :
    ApproximatesVertexCoverInPowerExpTime ρ ε p := by
  have hsearch := SearchesWithErrorInPowerExpTime.of_polyTime_linear_preprocessing
    (μ := fun G : Graph => G.vertices.length) VertexCover.computableInPolyTime_bidirect
    (K := 1) (fun G => by
      change G.vertices.length ≤ 1 * G.vertices.length + 1
      rw [one_mul]
      exact Nat.le_add_right _ 1) h
  have hvertices (G : Graph) : (VertexCover.bidirect G).vertices = G.vertices := rfl
  simpa only [Set.preimage_univ, ApproximatesFeedbackVertexSetInPowerExpTime,
    ApproximatesVertexCoverInPowerExpTime, VertexCover.isDirAcyclic_deleteVerts_bidirect_iff,
    List.mem_toFinset, hvertices, VertexCover.isCover_eq_true_iff,
    Graph.feedbackVertexSetNum_bidirect] using hsearch

private theorem feedbackVertexSet_approximation_bounds_of_vertexCover {ρ p : ℝ}
    (hsource : (SH → ¬ApproximatesVertexCoverInPowerExpTime ρ 0 p) ∧
      (rSH → ¬ApproximatesVertexCoverInPowerExpTime ρ (1 / 3) p)) :
    (SH → ¬ApproximatesFeedbackVertexSetInPowerExpTime ρ 0 p) ∧
    (rSH → ¬ApproximatesFeedbackVertexSetInPowerExpTime ρ (1 / 3) p) :=
  ⟨fun hSH h => hsource.1 hSH h.approximatesVertexCover,
    fun hrSH h => hsource.2 hrSH h.approximatesVertexCover⟩

/-- Under SH and randomized SH, deterministic and bounded-error algorithms, respectively, cannot
return a `ρ`-approximate deletion list at any positive power below one in the declared vertex
count when `ρ < 1 + 1 / (3 * 2 ^ 78)`. -/
theorem feedbackVertexSet_approximation_power_lower_bounds {ρ p : ℝ}
    (hρ : ρ < 1 + 1 / (3 * 2 ^ 78)) (hp : 0 < p) (hp' : p < 1) :
    (SH → ¬ApproximatesFeedbackVertexSetInPowerExpTime ρ 0 p) ∧
    (rSH → ¬ApproximatesFeedbackVertexSetInPowerExpTime ρ (1 / 3) p) :=
  feedbackVertexSet_approximation_bounds_of_vertexCover
    (vertexCover_approximation_power_lower_bounds hρ hp hp')

/-- For each factor `ρ < 17/16`, there is a positive integer `d` such that SH and randomized SH
exclude deterministic and bounded-error algorithms, respectively, for returning a
`ρ`-approximate deletion list at every power `0 < p < 1/d` of the declared vertex count. -/
theorem exists_feedbackVertexSet_approximation_power_lower_bounds {ρ : ℝ} (hρ : ρ < 17 / 16) :
    ∃ d : ℕ, 0 < d ∧ ∀ p : ℝ, 0 < p → (d : ℝ) * p < 1 →
      (SH → ¬ApproximatesFeedbackVertexSetInPowerExpTime ρ 0 p) ∧
      (rSH → ¬ApproximatesFeedbackVertexSetInPowerExpTime ρ (1 / 3) p) := by
  obtain ⟨d, hd, hlower⟩ := exists_vertexCover_approximation_power_lower_bounds hρ
  exact ⟨d, hd, fun p hp hdp =>
    feedbackVertexSet_approximation_bounds_of_vertexCover (hlower p hp hdp)⟩

end Cslib.Complexity
