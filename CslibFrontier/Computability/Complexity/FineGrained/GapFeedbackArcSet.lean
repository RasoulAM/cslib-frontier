/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.FineGrained.RandomizedSatisfiabilityHypothesis
public import CslibFrontier.Computability.Complexity.Problems.FeedbackArcSetGap
import CslibFrontier.Computability.Complexity.FineGrained.GapFeedbackVertexSet

/-!
# Vertex-count lower bounds for directed gap Feedback Arc Set

Vertex splitting preserves the deletion optimum and doubles the number of declared vertex
entries. The native and sharper ratios for directed Feedback Vertex Set therefore transfer to
directed Feedback Arc Set with the same exponent ranges. Arcs contribute to the polynomial
encoding overhead.

## Main results

* `Cslib.Complexity.gapFeedbackArcSet_power_lower_bounds`: the native gap at every positive
  power below one in the declared vertex count.
* `Cslib.Complexity.exists_gapFeedbackArcSet_power_lower_bounds`: ratios approaching
  `17/16` with a gap-dependent range of powers.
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

end Cslib.Complexity
