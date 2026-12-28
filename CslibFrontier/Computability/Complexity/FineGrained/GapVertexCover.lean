/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.FineGrained.RandomizedSatisfiabilityHypothesis
public import CslibFrontier.Computability.Complexity.Problems.VertexCoverGap
import CslibFrontier.Computability.Complexity.FineGrained.GapSatisfiabilityHypothesis
import CslibFrontier.Computability.PCP.Approximation.IndependentSet

/-!
# Vertex-count lower bounds for gap Vertex Cover

Padding to exact-width three lets the formula graph turn a satisfiable formula with `m` clauses
into a cover instance with budget `2m`. Soundness `s` forces every cover to have at least
`(3 - s)m` vertices. The padding adds at most two clauses and the guarded graph compiler emits at
most three vertex entries per padded clause, giving linear size growth.

## Main results

* `Cslib.Complexity.gapVertexCover_power_lower_bounds`: deterministic and bounded-error lower
  bounds in the number of declared vertex entries under SH and randomized SH, respectively.

## References

* [R. M. Karp, *Reducibility among combinatorial problems*][Karp1972], pp. 97–98, for the formula
  graph and the cover construction.
* [MIT Hardness Group, *ETH is Dead, Long Live SH*][MITHardnessGroup2026SH], v2, Corollary 5.1
  and Theorem 7.1(b), for the Max-3SAT gap and its randomized transfer framework.
-/

public section

namespace Cslib.Complexity

open Cslib.Logic.PL Turing.MultiTapeTM

/-- At ratio `1 + 1 / (3 * 2 ^ 78)`, SH excludes deterministic gap Vertex Cover solvers and
randomized SH excludes bounded-error solvers for every positive power below one in the number
of declared vertex entries. The time bound allows polynomial overhead in the encoding length. -/
theorem gapVertexCover_power_lower_bounds {p : ℝ} (hp : 0 < p) (hp' : p < 1) :
    (SH → ¬SolvesWithErrorInPowerExpTime (GapVertexCover (1 + 1 / (3 * 2 ^ 78)))
      encVertexCoverInstance ErrorModel.deterministic (fun x => x.graph.vertices.length) p) ∧
    (rSH → ¬SolvesWithErrorInPowerExpTime (GapVertexCover (1 + 1 / (3 * 2 ^ 78)))
      encVertexCoverInstance ErrorModel.bounded (fun x => x.graph.vertices.length) p) := by
  let s : ℝ := 1 - 1 / (3 * 2 ^ 77)
  have hs : s < 1 := by norm_num [s]
  obtain ⟨f, hf, hfy, hfn, hflen⟩ :=
    exists_linear_clause_reduction_GapThreeSAT_GapExactThreeSAT (by norm_num [s]) hs
  obtain ⟨g, hg, hw, hglen⟩ := SAT.exists_widthThree_toIndependentSet
  obtain ⟨hy, hn⟩ := SAT.mapsTo_toVertexCover_gap hs
  rw [show 1 + (1 - s) / 2 = 1 + 1 / (3 * 2 ^ 78) by norm_num [s]] at hy hn
  refine gapThreeSAT_power_lower_bounds_of_polyTime_linear_reduction (K := 6)
    ((IndependentSet.computableInPolyTime_toVertexCover.comp hg).comp hf) ?_ ?_ ?_ hp hp'
  · intro φ hφ
    have hyes := hfy hφ
    change IndependentSet.toVertexCover (g (f φ)) ∈ (GapVertexCover _).yes
    rw [hw _ (fun c hc => ((yes_GapExactThreeSAT ▸ hyes).1 c hc).le)]
    exact hy hyes
  · intro φ hφ
    have hno := hfn hφ
    change IndependentSet.toVertexCover (g (f φ)) ∈ (GapVertexCover _).no
    rw [hw _ (fun c hc => (((mem_no_GapExactThreeSAT hs).mp hno).1 c hc).le)]
    exact hn hno
  · intro φ
    change (g (f φ)).graph.vertices.length ≤ 6 * (φ.length + 1)
    have := hglen (f φ)
    have := hflen φ
    omega

end Cslib.Complexity
