/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.FineGrained.RandomizedSatisfiabilityHypothesis
public import CslibFrontier.Computability.Complexity.Problems.HittingSetGap
import CslibFrontier.Computability.Complexity.FineGrained.GapVertexCover

/-!
# Ground-size lower bounds for gap Hitting Set

Replacing each proper graph edge by the two-element subset of its endpoints preserves the cover
budget and uses the vertex list as the ground list. The lower bound transfers at the same
exponent in the ground-list size, with the encoded subset list included in the polynomial factor.

## Main results

* `Cslib.Complexity.gapHittingSet_power_lower_bounds`: the deterministic and bounded-error
  lower bounds under SH and randomized SH, respectively.

## References

* [R. M. Karp, *Reducibility among combinatorial problems*][Karp1972], p. 98, for the dual
  Node Cover to Set Covering incidence construction.
* [MIT Hardness Group, *ETH is Dead, Long Live SH*][MITHardnessGroup2026SH], v2, Corollary 5.1
  and Theorem 7.1(b), for the Max-3SAT gap and its randomized transfer framework.
-/

public section

namespace Cslib.Complexity

/-- At ratio `1 + 1 / (3 * 2 ^ 78)`, SH excludes deterministic gap Hitting Set solvers and
randomized SH excludes bounded-error solvers at every positive power below one in the number
of ground entries, with polynomial overhead in the full encoding length. -/
theorem gapHittingSet_power_lower_bounds {p : ℝ} (hp : 0 < p) (hp' : p < 1) :
    (SH → ¬SolvesWithErrorInPowerExpTime (GapHittingSet (1 + 1 / (3 * 2 ^ 78)))
      encHittingSet ErrorModel.deterministic (fun x => x.system.ground.length) p) ∧
    (rSH → ¬SolvesWithErrorInPowerExpTime (GapHittingSet (1 + 1 / (3 * 2 ^ 78)))
      encHittingSet ErrorModel.bounded (fun x => x.system.ground.length) p) := by
  let r : ℝ := 1 + 1 / (3 * 2 ^ 78)
  obtain ⟨hy, hn⟩ := VertexCover.mapsTo_toGapHittingSet r
  have pullback {E : ErrorModel} (h : SolvesWithErrorInPowerExpTime (GapHittingSet r)
      encHittingSet E (fun x => x.system.ground.length) p) :
      SolvesWithErrorInPowerExpTime (GapVertexCover r)
        encVertexCoverInstance E (fun x => x.graph.vertices.length) p :=
    h.of_polyTime_linear_promiseReduction VertexCover.computableInPolyTime_toGapHittingSet
      hy hn (K := 1) (fun x => by change x.graph.vertices.length ≤ _; omega) hp.le
  obtain ⟨hdet, hrand⟩ := gapVertexCover_power_lower_bounds hp hp'
  exact ⟨fun h hsolver => hdet h (pullback hsolver), fun h hsolver => hrand h (pullback hsolver)⟩

end Cslib.Complexity
