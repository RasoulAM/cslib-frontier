/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.FineGrained.RandomizedSatisfiabilityHypothesis
public import CslibFrontier.Computability.Complexity.Problems.SetCover.Gap
import CslibFrontier.Computability.Complexity.FineGrained.GapVertexCover
import CslibFrontier.Computability.Complexity.Problems.SetCover.IncidenceDual

/-!
# Candidate-count lower bounds for gap Set Cover

The incidence dual of a graph's edge system has one candidate per declared vertex entry and
one ground element per proper edge entry. Meeting every edge is equivalent to covering that
ground set. The output is always coverable, so both sides of the budgeted gap transfer with
linear growth in the number of candidates.

## Main results

* `Cslib.Complexity.gapSetCover_power_lower_bounds`: deterministic and bounded-error lower
  bounds under SH and randomized SH in the number of candidate sets.

## References

* [R. M. Karp, *Reducibility among combinatorial problems*][Karp1972], p. 98, for the Node Cover
  to Set Covering incidence reduction.
* [MIT Hardness Group, *ETH is Dead, Long Live SH*][MITHardnessGroup2026SH], v2, Corollary 5.1
  and Theorem 7.1(b), for the Max-3SAT gap and its randomized transfer framework.
-/

public section

namespace Cslib.Complexity

/-- At ratio `1 + 1 / (3 * 2 ^ 78)`, SH excludes deterministic gap Set Cover solvers and
randomized SH excludes bounded-error solvers at every positive exponent power below one in
the number of candidate sets. The clock allows polynomial overhead in the full encoding. -/
theorem gapSetCover_power_lower_bounds {p : ℝ} (hp : 0 < p) (hp' : p < 1) :
    (SH → ¬SolvesWithErrorInPowerExpTime (GapSetCover (1 + 1 / (3 * 2 ^ 78)))
      encSetCover ErrorModel.deterministic (fun x => x.system.sets.length) p) ∧
    (rSH → ¬SolvesWithErrorInPowerExpTime (GapSetCover (1 + 1 / (3 * 2 ^ 78)))
      encSetCover ErrorModel.bounded (fun x => x.system.sets.length) p) := by
  let r : ℝ := 1 + 1 / (3 * 2 ^ 78)
  obtain ⟨hy, hn⟩ := VertexCover.mapsTo_toSetCover_gap r
  have pullback {E : ErrorModel} (h : SolvesWithErrorInPowerExpTime (GapSetCover r)
      encSetCover E (fun x => x.system.sets.length) p) :
      SolvesWithErrorInPowerExpTime (GapVertexCover r)
        encVertexCoverInstance E (fun x => x.graph.vertices.length) p :=
    h.of_polyTime_linear_promiseReduction (HittingSet.computableInPolyTime_toSetCover.comp
      VertexCover.computableInPolyTime_toGapHittingSet) hy hn (K := 1) (fun x => by
        simp [HittingSet.toSetCover, VertexCover.toGapHittingSet, SetSystem.incidenceDual,
          VertexCover.edgeSetSystem]) hp.le
  obtain ⟨hdet, hrand⟩ := gapVertexCover_power_lower_bounds hp hp'
  exact ⟨fun h hsolver => hdet h (pullback hsolver), fun h hsolver => hrand h (pullback hsolver)⟩

end Cslib.Complexity
