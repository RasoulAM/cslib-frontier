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
  let f (φ : CNF ℕ) := if φ.all (fun c => decide (c.length ≤ 3))
    then SAT.toIndependentSet φ else SAT.toIndependentSet []
  have hwidth (φ : CNF ℕ) (hw : ∀ c ∈ φ, c.length ≤ 3) : f φ = SAT.toIndependentSet φ :=
    ite_eq_left (by simpa using hw)
  obtain ⟨hy, hn⟩ := SAT.mapsTo_toIndependentSet_gap hs
  refine ⟨f, ComputableInPolyTime.ite' (computableInPolyTime_all_length_le 3)
    SAT.computableInPolyTime_toIndependentSet (ComputableInPolyTime.const _), ?_, ?_, ?_⟩
  · intro φ hφ
    rw [hwidth φ (yes_GapThreeSAT (s := s) ▸ hφ).1]
    exact hy hφ
  · intro φ hφ
    rw [hwidth φ ((mem_no_GapThreeSAT hs).mp hφ).1]
    exact hn hφ
  · intro φ
    dsimp only [f]
    split_ifs with hw
    · simpa only [SAT.toIndependentSet, List.length_map, length_occurrences] using
        CNF.length_vars_le_mul_length (by simpa using hw : ∀ c ∈ φ, c.length ≤ 3)
    · exact Nat.zero_le _

private theorem power_lower_bounds_of_linear_clause_reduction
    {β : Type} {enc : β ↪ List Bool} {Q : PromiseProblem β} {μ : β → ℕ} {f : CNF ℕ → β}
    (hf : ComputableInPolyTime f encCNF enc)
    (hy : Set.MapsTo f (GapThreeSAT (1 - 1 / (3 * 2 ^ 77))).yes Q.yes)
    (hn : Set.MapsTo f (GapThreeSAT (1 - 1 / (3 * 2 ^ 77))).no Q.no)
    (hlen : ∀ φ, μ (f φ) ≤ 3 * φ.length) {p : ℝ} (hp : 0 < p) (hp' : p < 1) :
    (SH → ¬SolvesWithErrorInPowerExpTime Q enc ErrorModel.deterministic μ p) ∧
    (rSH → ¬SolvesWithErrorInPowerExpTime Q enc ErrorModel.bounded μ p) := by
  have hsize (φ : CNF ℕ) :
      (μ (f φ) + 1 : ℝ) ≤ (↑(3 : ℕ) + 1 : ℝ) * (φ.length + 1 : ℝ) ^ (1 : ℝ) := by
    rw [Real.rpow_one]
    have hlenφ := hlen φ
    exact_mod_cast (show μ (f φ) + 1 ≤ (3 + 1) * (φ.length + 1) by omega)
  have pullback {E : ErrorModel} (h : SolvesWithErrorInPowerExpTime Q enc E μ p) :
      SolvesWithErrorInPowerExpTime (GapThreeSAT (1 - 1 / (3 * 2 ^ 77)))
        encCNF E List.length p := by
    simpa only [one_mul] using h.of_polyTime_promiseReduction hf hy hn hsize zero_le_one hp.le
  obtain ⟨hdet, hrand⟩ := gapThreeSAT_power_lower_bounds hp hp'
  exact ⟨fun h hsolver => hdet h (pullback hsolver), fun h hsolver => hrand h (pullback hsolver)⟩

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
  exact power_lower_bounds_of_linear_clause_reduction hf hy hn hlen hp hp'

/-- The same vertex-count bounds hold for gap Clique, using the complement of the formula graph. -/
theorem gapClique_power_lower_bounds {p : ℝ} (hp : 0 < p) (hp' : p < 1) :
    (SH → ¬SolvesWithErrorInPowerExpTime (GapClique (1 - 1 / (3 * 2 ^ 77)))
      encCliqueInstance ErrorModel.deterministic (fun x => x.graph.vertices.length) p) ∧
    (rSH → ¬SolvesWithErrorInPowerExpTime (GapClique (1 - 1 / (3 * 2 ^ 77)))
      encCliqueInstance ErrorModel.bounded (fun x => x.graph.vertices.length) p) := by
  obtain ⟨f, hf, hy, hn, hlen⟩ := exists_linear_vertex_reduction_to_gapIndependentSet
    (show (1 - 1 / (3 * 2 ^ 77) : ℝ) < 1 by norm_num)
  obtain ⟨hcy, hcn⟩ := mapsTo_independentSetToClique_gap (s := 1 - 1 / (3 * 2 ^ 77))
  exact power_lower_bounds_of_linear_clause_reduction
    (computableInPolyTime_independentSetToClique.comp hf) (hcy.comp hy) (hcn.comp hn) hlen hp hp'

end Cslib.Complexity
