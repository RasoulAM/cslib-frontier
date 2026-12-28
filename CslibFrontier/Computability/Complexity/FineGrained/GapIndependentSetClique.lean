/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.FineGrained.RandomizedSatisfiabilityHypothesis
public import CslibFrontier.Computability.Complexity.Problems.IndependentSetCliqueGap
import CslibFrontier.Computability.Complexity.FineGrained.GapSatisfiabilityHypothesis
import CslibFrontier.Computability.PCP.Approximation.IndependentSet

/-!
# Vertex-count lower bounds for gap Independent Set and Clique

Karp's formula graph has one vertex per literal occurrence. For width-three formulas this
gives at most three vertices per clause. Complementing the graph preserves the vertex list and
turns an independent set into a clique. Both reductions preserve the gap. A width check sends
nonpromised wide formulas to the empty graph so the compiler's size bound holds on all inputs.

## Main results

* `Cslib.Complexity.gapIndependentSet_power_lower_bounds` and
  `Cslib.Complexity.gapClique_power_lower_bounds`: deterministic and bounded-error lower bounds
  in the number of declared vertex entries under SH and randomized SH, respectively.

## References

* [R. M. Karp, *Reducibility among combinatorial problems*][Karp1972], p. 97, for the formula graph.
* [MIT Hardness Group, *ETH is Dead, Long Live SH*][MITHardnessGroup2026SH], v2, Corollary 5.1
  and Theorem 7.1(b), for the Max-3SAT gap and its randomized transfer framework.
-/

public section

namespace Cslib.Complexity

open Cslib.Logic.PL Turing.MultiTapeTM

private theorem exists_linear_vertex_reduction_to_gapIndependentSet {s : ℝ} (hs : s < 1) :
    ∃ f : CNF ℕ → IndependentSetInstance,
      ComputableInPolyTime f encCNF encIndependentSetInstance ∧
      Set.MapsTo f (GapThreeSAT s).yes (GapIndependentSet s).yes ∧
      Set.MapsTo f (GapThreeSAT s).no (GapIndependentSet s).no ∧
      ∀ φ, (f φ).graph.vertices.length ≤ 3 * φ.length := by
  obtain ⟨f, hf, hwidth, hlen⟩ := SAT.exists_widthThree_toIndependentSet
  obtain ⟨hy, hn⟩ := SAT.mapsTo_toIndependentSet_gap hs
  refine ⟨f, hf, ?_, ?_, hlen⟩
  · intro φ hφ
    rw [hwidth φ (yes_GapThreeSAT (s := s) ▸ hφ).1]
    exact hy hφ
  · intro φ hφ
    rw [hwidth φ ((mem_no_GapThreeSAT hs).mp hφ).1]
    exact hn hφ

/-- Under SH or randomized SH, gap Independent Set at the wrapped de Bruijn soundness has no
deterministic or bounded-error solver, respectively, at any positive power below one in the
vertex count. The time bound allows polynomial overhead in the full encoding length. -/
theorem gapIndependentSet_power_lower_bounds {p : ℝ} (hp : 0 < p) (hp' : p < 1) :
    (SH → ¬SolvesWithErrorInPowerExpTime (GapIndependentSet (1 - 1 / (3 * 2 ^ 77)))
      encIndependentSetInstance ErrorModel.deterministic (fun x => x.graph.vertices.length) p) ∧
    (rSH → ¬SolvesWithErrorInPowerExpTime (GapIndependentSet (1 - 1 / (3 * 2 ^ 77)))
      encIndependentSetInstance ErrorModel.bounded (fun x => x.graph.vertices.length) p) := by
  obtain ⟨f, hf, hy, hn, hlen⟩ := exists_linear_vertex_reduction_to_gapIndependentSet
    (show (1 - 1 / (3 * 2 ^ 77) : ℝ) < 1 by norm_num)
  exact gapThreeSAT_power_lower_bounds_of_polyTime_linear_reduction (K := 3) hf hy hn
    (fun φ => (hlen φ).trans (Nat.mul_le_mul_left 3 (Nat.le_succ _))) hp hp'

/-- The same vertex-count bounds hold for gap Clique, using the complement of the formula graph. -/
theorem gapClique_power_lower_bounds {p : ℝ} (hp : 0 < p) (hp' : p < 1) :
    (SH → ¬SolvesWithErrorInPowerExpTime (GapClique (1 - 1 / (3 * 2 ^ 77)))
      encCliqueInstance ErrorModel.deterministic (fun x => x.graph.vertices.length) p) ∧
    (rSH → ¬SolvesWithErrorInPowerExpTime (GapClique (1 - 1 / (3 * 2 ^ 77)))
      encCliqueInstance ErrorModel.bounded (fun x => x.graph.vertices.length) p) := by
  obtain ⟨f, hf, hy, hn, hlen⟩ := exists_linear_vertex_reduction_to_gapIndependentSet
    (show (1 - 1 / (3 * 2 ^ 77) : ℝ) < 1 by norm_num)
  obtain ⟨hcy, hcn⟩ := mapsTo_independentSetToClique_gap (s := 1 - 1 / (3 * 2 ^ 77))
  exact gapThreeSAT_power_lower_bounds_of_polyTime_linear_reduction (K := 3)
    (computableInPolyTime_independentSetToClique.comp hf) (hcy.comp hy) (hcn.comp hn)
    (fun φ => (hlen φ).trans (Nat.mul_le_mul_left 3 (Nat.le_succ _))) hp hp'

end Cslib.Complexity
