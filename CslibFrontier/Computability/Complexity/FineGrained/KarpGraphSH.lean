/-
Copyright (c) 2026 Erik Demaine, Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine, Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.FineGrained.RandomizedSatisfiabilityHypothesis
public import CslibFrontier.Computability.Complexity.Problems.ChromaticNumber
public import CslibFrontier.Computability.Complexity.Problems.CliqueCover
public import CslibFrontier.Computability.Complexity.Problems.Coloring
public import CslibFrontier.Computability.Complexity.Problems.DominatingSet
public import CslibFrontier.Computability.Complexity.Problems.FeedbackArcSet
public import CslibFrontier.Computability.Complexity.Problems.FeedbackVertexSet
public import CslibFrontier.Computability.Complexity.Problems.HittingSet
public import CslibFrontier.Computability.Complexity.Problems.TSP
import CslibFrontier.Computability.Complexity.FineGrained.GraphProblems
import CslibFrontier.Computability.Complexity.FineGrained.LinearSatisfiabilityTransfer

/-!
# Deterministic and randomized SH lower bounds for classical Karp graph, set, and TSP problems

Under the Satisfiability Hypothesis (`Cslib.Complexity.SH`) and its bounded-error randomized
counterpart (`Cslib.Complexity.rSH`) [MITHardnessGroup2026SH, v2, §2.1, Lemma 2.1; §3,
Theorem 3.1; §7, Theorem 7.1], linear-size polynomial-time reductions rule out algorithms with a
fixed power saving `0 < p < 1` in the exponent (times a polynomial in the binary encoded input
length) for eight classical NP-complete problems beyond those in
`CslibFrontier.Computability.Complexity.FineGrained.GraphProblems`:

* `Cslib.Complexity.DominatingSet`, via `Cslib.Complexity.VertexCover.toDominatingSet`
  [GareyJohnson1979], measured in declared vertices plus edges;
* `Cslib.Complexity.HittingSet`, via `Cslib.Complexity.VertexCover.toHittingSet`
  [Karp1972; GareyJohnson1979], measured in total incidence size (ground elements, subsets, and
  element occurrences);
* `Cslib.Complexity.FeedbackVertexSet`, via `Cslib.Complexity.VertexCover.toFeedbackVertexSet`
  [Karp1972], measured in declared vertices plus arcs;
* `Cslib.Complexity.FeedbackArcSet`, via `Cslib.Complexity.FeedbackVertexSet.toFeedbackArcSet`
  [Karp1972], measured in declared vertices plus arcs;
* `Cslib.Complexity.KColoring` for every fixed `k ≥ 3`, via `Cslib.Complexity.SAT.toKColoring`
  [GareyJohnson1979], measured in declared vertices plus edges;
* `Cslib.Complexity.ChromaticNumber`, via attaching `3` colors to `Cslib.Complexity.ThreeColoring`
  [Karp1972], measured in declared vertices plus edges;
* `Cslib.Complexity.CliqueCover`, via graph complement from `Cslib.Complexity.ChromaticNumber`
  [Karp1972], measured in declared vertices;
* `Cslib.Complexity.TSP`, via `Cslib.Complexity.HamCycle.toTSP` [Papadimitriou94], measured in
  the number of cities.

Each reduction transfers both lower bounds together, so its correctness and size bound are
shared even when the proof goes through an intermediate problem.

Coarser-measure corollaries (such as vertex count alone) follow in one line via
`Cslib.Complexity.DecidableInPowerExpTime.mono_measure` and
`Cslib.Complexity.SolvesWithErrorInPowerExpTime.mono_measure`. ETH-based analyses of classical
linear-size reductions appear in [CyganEtAl2015] and [LokshtanovMarxSaurabh2011].

## Main results

* `Cslib.Complexity.SH.not_decidableInPowerExpTime_DominatingSet`:
  deterministic SH lower bound for `DominatingSet`.
* `Cslib.Complexity.SH.not_decidableInPowerExpTime_HittingSet_size`:
  deterministic SH lower bound for `HittingSet` in total incidence size.
* `Cslib.Complexity.SH.not_decidableInPowerExpTime_FeedbackVertexSet`:
  deterministic SH lower bound for `FeedbackVertexSet`.
* `Cslib.Complexity.SH.not_decidableInPowerExpTime_FeedbackArcSet`:
  deterministic SH lower bound for `FeedbackArcSet`.
* `Cslib.Complexity.SH.not_decidableInPowerExpTime_KColoring`:
  deterministic SH lower bound for `KColoring k` (`k ≥ 3`).
* `Cslib.Complexity.SH.not_decidableInPowerExpTime_ChromaticNumber`:
  deterministic SH lower bound for `ChromaticNumber`.
* `Cslib.Complexity.SH.not_decidableInPowerExpTime_CliqueCover`:
  deterministic SH lower bound for `CliqueCover`.
* `Cslib.Complexity.SH.not_decidableInPowerExpTime_TSP`:
  deterministic SH lower bound for `TSP`.
* `Cslib.Complexity.rSH.not_solvesWithErrorInPowerExpTime_DominatingSet`:
  randomized SH lower bound for `DominatingSet`.
* `Cslib.Complexity.rSH.not_solvesWithErrorInPowerExpTime_HittingSet_size`:
  randomized SH lower bound for `HittingSet` in total incidence size.
* `Cslib.Complexity.rSH.not_solvesWithErrorInPowerExpTime_FeedbackVertexSet`:
  randomized SH lower bound for `FeedbackVertexSet`.
* `Cslib.Complexity.rSH.not_solvesWithErrorInPowerExpTime_FeedbackArcSet`:
  randomized SH lower bound for `FeedbackArcSet`.
* `Cslib.Complexity.rSH.not_solvesWithErrorInPowerExpTime_KColoring`:
  randomized SH lower bound for `KColoring k` (`k ≥ 3`).
* `Cslib.Complexity.rSH.not_solvesWithErrorInPowerExpTime_ChromaticNumber`:
  randomized SH lower bound for `ChromaticNumber`.
* `Cslib.Complexity.rSH.not_solvesWithErrorInPowerExpTime_CliqueCover`:
  randomized SH lower bound for `CliqueCover`.
* `Cslib.Complexity.rSH.not_solvesWithErrorInPowerExpTime_TSP`:
  randomized SH lower bound for `TSP`.

## References

* [MIT Hardness Group, *ETH is Dead, Long Live SH*][MITHardnessGroup2026SH]
* [R. M. Karp, *Reducibility among Combinatorial Problems*][Karp1972]
* [M. R. Garey, D. S. Johnson, *Computers and Intractability*][GareyJohnson1979]
* [C. H. Papadimitriou, *Computational Complexity*][Papadimitriou94]
* [M. Cygan, F. V. Fomin, Ł. Kowalik, D. Lokshtanov, D. Marx, M. Pilipczuk, M. Pilipczuk,
  S. Saurabh, *Parameterized Algorithms*][CyganEtAl2015]
* [D. Lokshtanov, D. Marx, S. Saurabh, *Lower bounds based on the Exponential Time
  Hypothesis*][LokshtanovMarxSaurabh2011]
-/

public section

namespace Cslib.Complexity

open Cslib.Logic.PL PromiseProblem Turing.MultiTapeTM

/-! ### Private linear reduction size bounds -/

private theorem length_toDominatingSet_le (x : VertexCoverInstance) :
    (VertexCover.toDominatingSet x).graph.vertices.length +
      (VertexCover.toDominatingSet x).graph.edges.length ≤
      3 * (x.graph.vertices.length + x.graph.edges.length) + 3 := by
  have hE := VertexCover.length_properEdges_le x.graph
  have hflat : ((VertexCover.properEdges x.graph).flatMap fun e =>
      [(VertexCover.edgeVertex e, 2 * e.1), (VertexCover.edgeVertex e, 2 * e.2)]).length =
      2 * (VertexCover.properEdges x.graph).length := by
    simp only [List.length_flatMap, List.length_cons, List.length_nil, Nat.zero_add,
      Nat.reduceAdd, List.map_const', List.sum_replicate, smul_eq_mul]
    ring
  simp only [VertexCover.toDominatingSet, VertexCover.dominationGraph, List.length_append,
    List.length_cons, List.length_map, hflat]
  omega

private theorem length_toHittingSet_linear_le (x : VertexCoverInstance) :
    (VertexCover.toHittingSet x).system.ground.length +
      (VertexCover.toHittingSet x).system.sets.length +
      ((VertexCover.toHittingSet x).system.sets.map List.length).sum ≤
      3 * (x.graph.vertices.length + x.graph.edges.length) + 3 := by
  have := VertexCover.length_toHittingSet_le x
  omega

private theorem length_toFeedbackVertexSet_le (x : VertexCoverInstance) :
    (VertexCover.toFeedbackVertexSet x).graph.vertices.length +
      (VertexCover.toFeedbackVertexSet x).graph.edges.length ≤
      2 * (x.graph.vertices.length + x.graph.edges.length) + 2 := by
  simp only [VertexCover.toFeedbackVertexSet]
  split_ifs
  · have hf := List.length_filter_le (fun e : ℕ × ℕ => decide (e.1 ≠ e.2)) x.graph.edges
    simp only [VertexCover.bidirect, List.length_append, List.length_map]
    omega
  · simp

private theorem length_toFeedbackArcSet_le (x : FeedbackVertexSetInstance) :
    (FeedbackVertexSet.toFeedbackArcSet x).graph.vertices.length +
      (FeedbackVertexSet.toFeedbackArcSet x).graph.edges.length ≤
      3 * (x.graph.vertices.length + x.graph.edges.length) + 3 := by
  change (FeedbackVertexSet.splitVertices x.graph).vertices.length +
    (FeedbackVertexSet.splitVertices x.graph).edges.length ≤ _
  rw [FeedbackVertexSet.length_vertices_splitVertices]
  simp only [FeedbackVertexSet.splitVertices, List.length_append, List.length_map]
  omega

private theorem length_toKColoring_threeSAT_le (m : ℕ) {φ : CNF ℕ}
    (hφ : ∀ c ∈ φ, c.length ≤ 3) :
    (SAT.toKColoring m φ).vertices.length + (SAT.toKColoring m φ).edges.length ≤
      ((2 * m + 1) * 93 + 3 * m * m) * φ.length + ((2 * m + 1) * 93 + 3 * m * m) := by
  have h := SAT.length_toKColoring_le m hφ
  have h0 : 0 ≤ m * m * φ.length := Nat.zero_le _
  nlinarith

private theorem length_toTSP_le (G : Graph) :
    (HamCycle.toTSP G).dist.length ≤ 1 * (G.vertices.length + G.edges.length) + 1 := by
  simp only [HamCycle.toTSP]
  split_ifs
  · simp
  · have hcard : G.distinctVertices.length ≤ G.vertices.length := by
      rw [Graph.length_distinctVertices]
      exact List.toFinset_card_le G.vertices
    simp only [List.length_map]
    omega

/-! ### Paired lower bounds -/

private abbrev PowerLowerBounds {α : Type} (A : Set α) (enc : α ↪ List Bool) (μ : α → ℕ)
    (p : ℝ) : Prop :=
  (SH → ¬DecidableInPowerExpTime A enc μ p) ∧
    (rSH → ¬SolvesWithErrorInPowerExpTime (ofSet A) enc ErrorModel.bounded μ p)

private theorem transfer_power_lower_bounds {α β : Type} {A : Set α} {B : Set β}
    {encA : α ↪ List Bool} {encB : β ↪ List Bool} {μA : α → ℕ} {μB : β → ℕ}
    {f : α → β} {p : ℝ} (hp : 0 ≤ p) (hA : PowerLowerBounds A encA μA p)
    (hf : ComputableInPolyTime f encA encB) (hmem : ∀ a, a ∈ A ↔ f a ∈ B) {K : ℕ}
    (hsize : ∀ a, μB (f a) ≤ K * μA a + K) :
    PowerLowerBounds B encB μB p :=
  ⟨fun h hFast => hA.1 h (hFast.of_polyTime_linear_reduction hf hmem hsize hp),
    fun h hFast => hA.2 h (hFast.of_polyTime_linear_reduction hf hmem hsize hp)⟩

private theorem dominatingSet_power_lower_bounds {p : ℝ} (hp : 0 < p) (hp1 : p < 1) :
    PowerLowerBounds DominatingSet encDominatingSet
      (fun x => x.graph.vertices.length + x.graph.edges.length) p :=
  transfer_power_lower_bounds hp.le
    ⟨fun h => h.not_decidableInPowerExpTime_VertexCover hp hp1,
      fun h => h.not_solvesWithErrorInPowerExpTime_VertexCover hp hp1⟩
    VertexCover.computableInPolyTime_toDominatingSet
    (fun x => (VertexCover.toDominatingSet_mem_iff x).symm) length_toDominatingSet_le

private theorem hittingSet_power_lower_bounds {p : ℝ} (hp : 0 < p) (hp1 : p < 1) :
    PowerLowerBounds HittingSet encHittingSet
      (fun x => x.system.ground.length + x.system.sets.length +
        (x.system.sets.map List.length).sum) p :=
  transfer_power_lower_bounds hp.le
    ⟨fun h => h.not_decidableInPowerExpTime_VertexCover hp hp1,
      fun h => h.not_solvesWithErrorInPowerExpTime_VertexCover hp hp1⟩
    VertexCover.computableInPolyTime_toHittingSet
    (fun x => (VertexCover.toHittingSet_mem_iff x).symm) length_toHittingSet_linear_le

private theorem feedbackVertexSet_power_lower_bounds {p : ℝ} (hp : 0 < p) (hp1 : p < 1) :
    PowerLowerBounds FeedbackVertexSet encFeedbackVertexSet
      (fun x => x.graph.vertices.length + x.graph.edges.length) p :=
  transfer_power_lower_bounds hp.le
    ⟨fun h => h.not_decidableInPowerExpTime_VertexCover hp hp1,
      fun h => h.not_solvesWithErrorInPowerExpTime_VertexCover hp hp1⟩
    VertexCover.computableInPolyTime_toFeedbackVertexSet
    (fun x => (VertexCover.toFeedbackVertexSet_mem_iff x).symm) length_toFeedbackVertexSet_le

private theorem feedbackArcSet_power_lower_bounds {p : ℝ} (hp : 0 < p) (hp1 : p < 1) :
    PowerLowerBounds FeedbackArcSet encFeedbackArcSet
      (fun x => x.graph.vertices.length + x.graph.edges.length) p :=
  transfer_power_lower_bounds hp.le (feedbackVertexSet_power_lower_bounds hp hp1)
    FeedbackVertexSet.computableInPolyTime_toFeedbackArcSet
    (fun x => (FeedbackVertexSet.toFeedbackArcSet_mem_iff x).symm) length_toFeedbackArcSet_le

private theorem kColoring_power_lower_bounds {k : ℕ} (hk : 3 ≤ k) {p : ℝ}
    (hp : 0 < p) (hp1 : p < 1) :
    PowerLowerBounds (KColoring k) encGraph (fun G => G.vertices.length + G.edges.length) p := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 3 := ⟨k - 3, by omega⟩
  exact power_lower_bounds_of_linear_reduction hp hp1
    (SAT.computableInPolyTime_toKColoring m) (fun φ _ => (SAT.toKColoring_mem_iff m φ).symm)
    (fun _ hφ => length_toKColoring_threeSAT_le m hφ)

private theorem chromaticNumber_power_lower_bounds {p : ℝ} (hp : 0 < p) (hp1 : p < 1) :
    PowerLowerBounds ChromaticNumber encChromaticNumber
      (fun x => x.graph.vertices.length + x.graph.edges.length) p :=
  transfer_power_lower_bounds hp.le
    ⟨fun h => h.not_decidableInPowerExpTime_ThreeColoring hp hp1,
      fun h => h.not_solvesWithErrorInPowerExpTime_ThreeColoring hp hp1⟩
    (f := fun G => ⟨G, 3⟩) (by fun_prop) (fun _ => Iff.rfl)
    (K := 1) (fun _ => by simp only [one_mul, Nat.le_add_right])

private theorem cliqueCover_power_lower_bounds {p : ℝ} (hp : 0 < p) (hp1 : p < 1) :
    PowerLowerBounds CliqueCover encCliqueCover (fun x => x.graph.vertices.length) p :=
  transfer_power_lower_bounds hp.le (chromaticNumber_power_lower_bounds hp hp1)
    (f := fun x => ⟨x.graph.compl, x.colors⟩) (by fun_prop)
    (fun _ => Graph.compl_mem_CliqueCover_iff.symm) (K := 1) (fun _ => by
      simp only [Graph.compl, one_mul]
      omega)

private theorem tsp_power_lower_bounds {p : ℝ} (hp : 0 < p) (hp1 : p < 1) :
    PowerLowerBounds TSP encTSP (fun x => x.dist.length) p :=
  transfer_power_lower_bounds hp.le
    ⟨fun h => h.not_decidableInPowerExpTime_HamCycle hp hp1,
      fun h => h.not_solvesWithErrorInPowerExpTime_HamCycle hp hp1⟩
    HamCycle.computableInPolyTime_toTSP (fun G => (HamCycle.toTSP_mem_iff G).symm) length_toTSP_le

/-! ### Deterministic SH lower bounds -/

/-- Under SH, Dominating Set has no fixed power saving below one in the exponent, measured in the
number of declared vertices plus edges. -/
theorem SH.not_decidableInPowerExpTime_DominatingSet (h : SH) {p : ℝ}
    (hp : 0 < p) (hp1 : p < 1) :
    ¬DecidableInPowerExpTime DominatingSet encDominatingSet
      (fun x => x.graph.vertices.length + x.graph.edges.length) p :=
  (dominatingSet_power_lower_bounds hp hp1).1 h

/-- Under SH, Hitting Set has no fixed power saving below one in the exponent, measured in the
total incidence size (ground elements, subsets, and element occurrences). -/
theorem SH.not_decidableInPowerExpTime_HittingSet_size (h : SH) {p : ℝ}
    (hp : 0 < p) (hp1 : p < 1) :
    ¬DecidableInPowerExpTime HittingSet encHittingSet
      (fun x => x.system.ground.length + x.system.sets.length +
        (x.system.sets.map List.length).sum) p :=
  (hittingSet_power_lower_bounds hp hp1).1 h

/-- Under SH, Feedback Vertex Set has no fixed power saving below one in the exponent, measured in
the number of declared vertices plus arcs. -/
theorem SH.not_decidableInPowerExpTime_FeedbackVertexSet (h : SH) {p : ℝ}
    (hp : 0 < p) (hp1 : p < 1) :
    ¬DecidableInPowerExpTime FeedbackVertexSet encFeedbackVertexSet
      (fun x => x.graph.vertices.length + x.graph.edges.length) p :=
  (feedbackVertexSet_power_lower_bounds hp hp1).1 h

/-- Under SH, Feedback Arc Set has no fixed power saving below one in the exponent, measured in the
number of declared vertices plus arcs. -/
theorem SH.not_decidableInPowerExpTime_FeedbackArcSet (h : SH) {p : ℝ}
    (hp : 0 < p) (hp1 : p < 1) :
    ¬DecidableInPowerExpTime FeedbackArcSet encFeedbackArcSet
      (fun x => x.graph.vertices.length + x.graph.edges.length) p :=
  (feedbackArcSet_power_lower_bounds hp hp1).1 h

/-- Under SH, `k`-coloring for every fixed `k ≥ 3` has no fixed power saving below one in the
exponent, measured in the number of declared vertices plus edges. -/
theorem SH.not_decidableInPowerExpTime_KColoring (h : SH) {k : ℕ} (hk : 3 ≤ k) {p : ℝ}
    (hp : 0 < p) (hp1 : p < 1) :
    ¬DecidableInPowerExpTime (KColoring k) encGraph
      (fun G => G.vertices.length + G.edges.length) p :=
  (kColoring_power_lower_bounds hk hp hp1).1 h

/-- Under SH, Chromatic Number has no fixed power saving below one in the exponent, measured in the
number of declared vertices plus edges. -/
theorem SH.not_decidableInPowerExpTime_ChromaticNumber (h : SH) {p : ℝ}
    (hp : 0 < p) (hp1 : p < 1) :
    ¬DecidableInPowerExpTime ChromaticNumber encChromaticNumber
      (fun x => x.graph.vertices.length + x.graph.edges.length) p :=
  (chromaticNumber_power_lower_bounds hp hp1).1 h

/-- Under SH, Clique Cover has no fixed power saving below one in the exponent, measured in the
number of declared vertices. -/
theorem SH.not_decidableInPowerExpTime_CliqueCover (h : SH) {p : ℝ}
    (hp : 0 < p) (hp1 : p < 1) :
    ¬DecidableInPowerExpTime CliqueCover encCliqueCover (fun x => x.graph.vertices.length) p :=
  (cliqueCover_power_lower_bounds hp hp1).1 h

/-- Under SH, the Traveling Salesman Problem has no fixed power saving below one in the exponent,
measured in the number of cities. -/
theorem SH.not_decidableInPowerExpTime_TSP (h : SH) {p : ℝ}
    (hp : 0 < p) (hp1 : p < 1) :
    ¬DecidableInPowerExpTime TSP encTSP (fun x => x.dist.length) p :=
  (tsp_power_lower_bounds hp hp1).1 h

/-! ### Randomized SH lower bounds -/

/-- Under randomized SH, Dominating Set has no bounded-error solver with a fixed power saving below
one in the exponent, measured in the number of declared vertices plus edges. -/
theorem rSH.not_solvesWithErrorInPowerExpTime_DominatingSet (h : rSH) {p : ℝ}
    (hp : 0 < p) (hp1 : p < 1) :
    ¬SolvesWithErrorInPowerExpTime (ofSet DominatingSet) encDominatingSet ErrorModel.bounded
      (fun x => x.graph.vertices.length + x.graph.edges.length) p :=
  (dominatingSet_power_lower_bounds hp hp1).2 h

/-- Under randomized SH, Hitting Set has no bounded-error solver with a fixed power saving below
one in the exponent, measured in the total incidence size. -/
theorem rSH.not_solvesWithErrorInPowerExpTime_HittingSet_size (h : rSH) {p : ℝ}
    (hp : 0 < p) (hp1 : p < 1) :
    ¬SolvesWithErrorInPowerExpTime (ofSet HittingSet) encHittingSet ErrorModel.bounded
      (fun x => x.system.ground.length + x.system.sets.length +
        (x.system.sets.map List.length).sum) p :=
  (hittingSet_power_lower_bounds hp hp1).2 h

/-- Under randomized SH, Feedback Vertex Set has no bounded-error solver with a fixed power saving
below one in the exponent, measured in the number of declared vertices plus arcs. -/
theorem rSH.not_solvesWithErrorInPowerExpTime_FeedbackVertexSet (h : rSH) {p : ℝ}
    (hp : 0 < p) (hp1 : p < 1) :
    ¬SolvesWithErrorInPowerExpTime (ofSet FeedbackVertexSet) encFeedbackVertexSet ErrorModel.bounded
      (fun x => x.graph.vertices.length + x.graph.edges.length) p :=
  (feedbackVertexSet_power_lower_bounds hp hp1).2 h

/-- Under randomized SH, Feedback Arc Set has no bounded-error solver with a fixed power saving
below one in the exponent, measured in the number of declared vertices plus arcs. -/
theorem rSH.not_solvesWithErrorInPowerExpTime_FeedbackArcSet (h : rSH) {p : ℝ}
    (hp : 0 < p) (hp1 : p < 1) :
    ¬SolvesWithErrorInPowerExpTime (ofSet FeedbackArcSet) encFeedbackArcSet ErrorModel.bounded
      (fun x => x.graph.vertices.length + x.graph.edges.length) p :=
  (feedbackArcSet_power_lower_bounds hp hp1).2 h

/-- Under randomized SH, `k`-coloring for every fixed `k ≥ 3` has no bounded-error solver with a
fixed power saving below one in the exponent, measured in the number of declared vertices plus
edges. -/
theorem rSH.not_solvesWithErrorInPowerExpTime_KColoring (h : rSH) {k : ℕ} (hk : 3 ≤ k) {p : ℝ}
    (hp : 0 < p) (hp1 : p < 1) :
    ¬SolvesWithErrorInPowerExpTime (ofSet (KColoring k)) encGraph ErrorModel.bounded
      (fun G => G.vertices.length + G.edges.length) p :=
  (kColoring_power_lower_bounds hk hp hp1).2 h

/-- Under randomized SH, Chromatic Number has no bounded-error solver with a fixed power saving
below one in the exponent, measured in the number of declared vertices plus edges. -/
theorem rSH.not_solvesWithErrorInPowerExpTime_ChromaticNumber (h : rSH) {p : ℝ}
    (hp : 0 < p) (hp1 : p < 1) :
    ¬SolvesWithErrorInPowerExpTime (ofSet ChromaticNumber) encChromaticNumber ErrorModel.bounded
      (fun x => x.graph.vertices.length + x.graph.edges.length) p :=
  (chromaticNumber_power_lower_bounds hp hp1).2 h

/-- Under randomized SH, Clique Cover has no bounded-error solver with a fixed power saving below
one in the exponent, measured in the number of declared vertices. -/
theorem rSH.not_solvesWithErrorInPowerExpTime_CliqueCover (h : rSH) {p : ℝ}
    (hp : 0 < p) (hp1 : p < 1) :
    ¬SolvesWithErrorInPowerExpTime (ofSet CliqueCover) encCliqueCover ErrorModel.bounded
      (fun x => x.graph.vertices.length) p :=
  (cliqueCover_power_lower_bounds hp hp1).2 h

/-- Under randomized SH, the Traveling Salesman Problem has no bounded-error solver with a fixed
power saving below one in the exponent, measured in the number of cities. -/
theorem rSH.not_solvesWithErrorInPowerExpTime_TSP (h : rSH) {p : ℝ}
    (hp : 0 < p) (hp1 : p < 1) :
    ¬SolvesWithErrorInPowerExpTime (ofSet TSP) encTSP ErrorModel.bounded
      (fun x => x.dist.length) p :=
  (tsp_power_lower_bounds hp hp1).2 h

end Cslib.Complexity
