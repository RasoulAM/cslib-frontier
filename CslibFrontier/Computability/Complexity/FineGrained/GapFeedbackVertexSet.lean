/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.FineGrained.RandomizedSatisfiabilityHypothesis
public import CslibFrontier.Computability.Complexity.Problems.FeedbackVertexSetGap
import CslibFrontier.Computability.Complexity.FineGrained.GapVertexCover

/-!
# Vertex-count lower bounds for directed gap Feedback Vertex Set

Bidirection preserves the optimum and the declared vertex list, so the Vertex Cover bounds for
the native and sharper ratios transfer to directed Feedback Vertex Set. The arc list is included
in the polynomial overhead in the encoding length.

## Main results

* `Cslib.Complexity.gapFeedbackVertexSet_power_lower_bounds`: the native gap at every positive
  power below one in the declared vertex count.
* `Cslib.Complexity.exists_gapFeedbackVertexSet_power_lower_bounds`: ratios approaching
  `17/16` with a gap-dependent range of powers.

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

end Cslib.Complexity
