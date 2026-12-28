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
public import CslibFrontier.Computability.Complexity.Problems.HittingSetGap
import CslibFrontier.Computability.Complexity.FineGrained.GapVertexCover

/-!
# Ground-size lower bounds for gap Hitting Set

Replacing each proper graph edge by the two-element subset of its endpoints preserves the cover
budget and uses the vertex list as the ground list. The lower bound transfers at the same
exponent in the ground-list size, with the encoded subset list included in the polynomial factor.

An approximate hitting list for the edge system is also an approximate vertex cover. The two
search problems use the same output labels, optimum, and size parameter on this reduction.

## Main definitions

* `Cslib.Complexity.ApproximatesHittingSetInPowerExpTime`: a bound for returning an approximate
  hitting list from the set system alone.

## Main results

* `Cslib.Complexity.gapHittingSet_power_lower_bounds`: the deterministic and bounded-error
  lower bounds under SH and randomized SH, respectively.
* `Cslib.Complexity.hittingSet_approximation_power_lower_bounds`: the corresponding search bounds.

## References

* [R. M. Karp, *Reducibility among combinatorial problems*][Karp1972], p. 98, for the dual
  Node Cover to Set Covering incidence construction.
* [MIT Hardness Group, *ETH is Dead, Long Live SH*][MITHardnessGroup2026SH], v2, Corollary 5.1
  and Theorem 7.1(b), for the Max-3SAT gap and its randomized transfer framework.
-/

public section

namespace Cslib.Complexity

open Turing.MultiTapeTM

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

/-- On a system admitting a hitting set, return a list of declared ground elements meeting every
subset, with length at most `ρ` times the least feasible size. The clock measures ground-list
length, allows polynomial overhead in the encoding length, and bounds every seed. -/
@[expose] def ApproximatesHittingSetInPowerExpTime (ρ ε p : ℝ) : Prop :=
  SearchesWithErrorInPowerExpTime {S : SetSystem | ∃ k, (⟨S, k⟩ : HittingSetInstance) ∈ HittingSet}
    (fun S I => HittingSet.isHitting S.sets I = true ∧ I ⊆ S.ground ∧
      ∃ k, IsLeast {j | (⟨S, j⟩ : HittingSetInstance) ∈ HittingSet} k ∧ (I.length : ℝ) ≤ ρ * k)
    encSetSystem (encList encNat) ε (fun S => S.ground.length) p

private theorem isLeast_edgeSetSystem_budget (G : Graph) :
    IsLeast {k | (⟨VertexCover.edgeSetSystem G, k⟩ : HittingSetInstance) ∈ HittingSet}
      G.vertexCoverNum := by
  refine ⟨?_, ?_⟩
  · apply (VertexCover.edgeSetSystem_mem_HittingSet_iff G _).2
    have h := G.vertexCoverNum_mem_VertexCover
    rw [min_eq_left (mem_VertexCover_iff_exists_card_le_mk.1 h).1]
    exact h
  · intro k hk
    exact (Graph.vertexCoverNum_le_of_mem_VertexCover
      ((VertexCover.edgeSetSystem_mem_HittingSet_iff G k).1 hk)).trans (min_le_left _ _)

private theorem isHitting_edgeSetSystem_iff {G : Graph} {I : List ℕ} :
    HittingSet.isHitting (VertexCover.edgeSetSystem G).sets I = true ↔
      VertexCover.isCover G I = true := by
  rw [HittingSet.isHitting_eq_true_iff, VertexCover.isCover_eq_true_iff,
    ← VertexCover.covers_properEdges_iff]
  simp only [VertexCover.edgeSetSystem, List.forall_mem_map, List.mem_cons, List.not_mem_nil,
    or_false, and_or_left, exists_or, exists_eq_right]

private theorem ApproximatesHittingSetInPowerExpTime.approximatesVertexCover {ρ ε p : ℝ}
    (h : ApproximatesHittingSetInPowerExpTime ρ ε p) :
    ApproximatesVertexCoverInPowerExpTime ρ ε p := by
  have hsearch := SearchesWithErrorInPowerExpTime.of_polyTime_linear_preprocessing
    (μ := fun G : Graph => G.vertices.length) VertexCover.computableInPolyTime_edgeSetSystem
    (K := 1) (fun G => by change G.vertices.length ≤ _; omega) h
  have hdomain : VertexCover.edgeSetSystem ⁻¹'
      {S : SetSystem | ∃ k, (⟨S, k⟩ : HittingSetInstance) ∈ HittingSet} = Set.univ := by
    ext G
    exact iff_true_intro ⟨G.vertexCoverNum, (isLeast_edgeSetSystem_budget G).1⟩
  have hrelation (G : Graph) (I : List ℕ) :
      (HittingSet.isHitting (VertexCover.edgeSetSystem G).sets I = true ∧
        I ⊆ (VertexCover.edgeSetSystem G).ground ∧
        ∃ k, IsLeast {j | (⟨VertexCover.edgeSetSystem G, j⟩ : HittingSetInstance) ∈ HittingSet} k ∧
          (I.length : ℝ) ≤ ρ * k) ↔
        VertexCover.isCover G I = true ∧ I ⊆ G.vertices ∧
          (I.length : ℝ) ≤ ρ * G.vertexCoverNum := by
    rw [isHitting_edgeSetSystem_iff]
    refine and_congr_right fun _ => and_congr_right fun _ => ?_
    exact ⟨fun ⟨_, hk, hlen⟩ => hk.unique (isLeast_edgeSetSystem_budget G) ▸ hlen,
      fun hlen => ⟨G.vertexCoverNum, isLeast_edgeSetSystem_budget G, hlen⟩⟩
  simpa only [ApproximatesVertexCoverInPowerExpTime, hdomain, hrelation] using hsearch

/-- Under SH or randomized SH, no deterministic or bounded-error algorithm, respectively, can
return a hitting list within ratio `ρ < 1 + 1 / (3 * 2 ^ 78)` at a fixed positive exponent power
below one in the ground-list length. -/
theorem hittingSet_approximation_power_lower_bounds {ρ p : ℝ}
    (hρ : ρ < 1 + 1 / (3 * 2 ^ 78)) (hp : 0 < p) (hp' : p < 1) :
    (SH → ¬ApproximatesHittingSetInPowerExpTime ρ 0 p) ∧
    (rSH → ¬ApproximatesHittingSetInPowerExpTime ρ (1 / 3) p) := by
  obtain ⟨hdet, hrand⟩ := vertexCover_approximation_power_lower_bounds hρ hp hp'
  exact ⟨fun hSH h => hdet hSH h.approximatesVertexCover,
    fun hSH h => hrand hSH h.approximatesVertexCover⟩

end Cslib.Complexity
