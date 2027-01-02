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
public import CslibFrontier.Computability.Complexity.Problems.CliqueCover
import CslibFrontier.Computability.Complexity.FineGrained.ChromaticNumberApproximation

/-!
# Vertex-count lower bounds for clique cover approximation

A list of labels describes a clique cover when the vertices carrying each label form a clique.
The same list describes a proper coloring of the complement. Complementing the graph retains
the declared vertex list and exchanges the two optimum values, so it preserves both the
approximation factor and the power of the clock.

## Main definitions

* `Cslib.Complexity.ApproximatesCliqueCoverInPowerExpTime`: a time bound for returning an
  approximate clique cover as a list of labels.

## Main results

* `Cslib.Complexity.cliqueCover_approximation_power_lower_bounds`: the deterministic and
  bounded-error lower bounds at factors below `4/3`.
-/

public section

namespace Cslib.Complexity

open Turing.MultiTapeTM

/-- An approximate clique cover labels the declared vertices so that each label class forms a
clique and the number of distinct labels is at most `ρ` times the minimum clique-cover size.
The label of a vertex is read at its first occurrence, defaulting to zero for a missing entry.
The clock counts declared vertex entries and bounds seed preparation and every run. -/
@[expose] def ApproximatesCliqueCoverInPowerExpTime (ρ ε p : ℝ) : Prop :=
  SearchesWithErrorInPowerExpTime Set.univ
    (fun (G : Graph) (cs : List ℕ) =>
      (∀ u ∈ G.vertices, ∀ v ∈ G.vertices, u ≠ v → colorOf G cs u = colorOf G cs v →
        G.toSimpleGraph.Adj u v) ∧
      ((G.vertices.map (colorOf G cs)).toFinset.card : ℝ) ≤ ρ * G.cliqueCoverNum)
    encGraph (encList encNat) ε (fun G => G.vertices.length) p

private theorem cliqueLabels_compl_iff (G : Graph) (cs : List ℕ) :
    (∀ u ∈ G.vertices, ∀ v ∈ G.vertices, u ≠ v → colorOf G cs u = colorOf G cs v →
      G.compl.toSimpleGraph.Adj u v) ↔
    (∀ u ∈ G.vertices, ∀ v ∈ G.vertices, G.toSimpleGraph.Adj u v →
      colorOf G cs u ≠ colorOf G cs v) := by
  constructor
  · intro h u hu v hv hadj heq
    exact ((Graph.compl_adj_iff hu hv).1 (h u hu v hv hadj.ne heq)).2 hadj
  · intro h u hu v hv hne heq
    exact (Graph.compl_adj_iff hu hv).2 ⟨hne, fun hadj => h u hu v hv hadj heq⟩

private theorem ApproximatesCliqueCoverInPowerExpTime.approximatesChromaticNumber {ρ ε p : ℝ}
    (h : ApproximatesCliqueCoverInPowerExpTime ρ ε p) :
    ApproximatesChromaticNumberInPowerExpTime ρ ε p := by
  have hsearch := SearchesWithErrorInPowerExpTime.of_polyTime_linear_preprocessing
    (μ := fun G : Graph => G.vertices.length) Graph.computableInPolyTime_compl
    (K := 1) (fun G => by
      change G.vertices.length ≤ 1 * G.vertices.length + 1
      rw [one_mul]
      exact Nat.le_add_right _ 1) h
  have hl (G : Graph) : G.compl.vertices = G.vertices := rfl
  have hc (G : Graph) (cs : List ℕ) : colorOf G.compl cs = colorOf G cs := rfl
  simpa only [Set.preimage_univ, ApproximatesChromaticNumberInPowerExpTime,
    hl, hc, cliqueLabels_compl_iff, Graph.cliqueCoverNum_compl] using hsearch

/-- Under SH and randomized SH, deterministic and bounded-error algorithms, respectively, cannot
return a clique cover with approximation factor `ρ < 4/3` at any positive power below one in the
declared vertex count, with polynomial overhead in the graph encoding length. -/
theorem cliqueCover_approximation_power_lower_bounds {ρ p : ℝ}
    (hρ : ρ < 4 / 3) (hp : 0 < p) (hp' : p < 1) :
    (SH → ¬ApproximatesCliqueCoverInPowerExpTime ρ 0 p) ∧
    (rSH → ¬ApproximatesCliqueCoverInPowerExpTime ρ (1 / 3) p) :=
  let H := chromaticNumber_approximation_power_lower_bounds hρ hp hp'
  ⟨fun hSH hApprox => H.1 hSH hApprox.approximatesChromaticNumber,
    fun hrSH hApprox => H.2 hrSH hApprox.approximatesChromaticNumber⟩

end Cslib.Complexity
