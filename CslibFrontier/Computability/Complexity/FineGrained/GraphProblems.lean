/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.FineGrained.RandomizedSatisfiabilityHypothesis
public import CslibFrontier.Computability.Complexity.Problems.Clique
public import CslibFrontier.Computability.Complexity.Problems.Coloring
public import CslibFrontier.Computability.Complexity.Problems.Hamiltonian.Sparse
public import CslibFrontier.Computability.Complexity.Problems.IndependentSet.Sparse
public import CslibFrontier.Computability.Complexity.Problems.VertexCover

/-!
# Fine-grained lower bounds for graph problems

Under the Satisfiability Hypothesis (`Cslib.Complexity.SH`), the linear-size reductions
from 3SAT rule out running time `2 ^ (C * (μ + 1) ^ p)` times a polynomial in the encoded
input length, for every fixed `0 < p < 1` and constant `C`. The parameter `μ` counts the
declared vertices plus edges or arcs. For 3-coloring, independent set and clique there are
also bounds in the number of declared vertices. The reductions used are

* for 3-coloring, the gadget reduction `Cslib.Complexity.SAT.toThreeColoring`, whose graph has at
  most `(24 k + 12) m + 9` vertices and edges on clauses of at most `k` literals
  (`Cslib.Complexity.SAT.length_toThreeColoring_le`);
* for independent set, the reduction with variable edges
  `Cslib.Complexity.SAT.toSparseIndependentSet`, with at most `(k ^ 2 + 5 k) m`
  (`Cslib.Complexity.SAT.length_toSparseIndependentSet_le`). Karp's reduction
  `Cslib.Complexity.SAT.toIndependentSet` has at most `3 m` vertices on formulas with clauses of
  at most three literals, but can have quadratically many edges;
* for vertex cover, the same graph with the complementary target
  (`Cslib.Complexity.IndependentSet.toVertexCover`);
* for clique, the complement of the same graph on its vertices (`Cslib.Complexity.Graph.compl`),
  which has as many vertices but can have quadratically many edges;
* for Hamiltonian paths and cycles, the diamond construction with one slot for each occurrence of
  a variable (`Cslib.Complexity.SAT.toSparseDirHamPath`), with at most `(23 k + 1) m + 1`
  vertices and arcs (`Cslib.Complexity.SAT.length_sparseDiamondGraph_le`), closed into a cycle
  and split into an undirected graph (`Cslib.Complexity.SAT.toSparseHamCycle`); for undirected
  paths, the vertex splitting of the path instance (`Cslib.Complexity.DirHamPath.toHamPath`).
  Sipser's construction `Cslib.Complexity.SAT.toDirHamPath` gives every row a pair of nodes for
  each clause, so it has up to `Θ(m ^ 2)` vertices and arcs.

The graph measures are the lengths of the vertex and edge lists. The same reductions give
bounded-error lower bounds under randomized SH. Each target solver is called once on the
output of deterministic polynomial-time preprocessing.
The ETH-based analyses of these reductions are described in [CyganEtAl2015, Chapter 14]
and [LokshtanovMarxSaurabh2011].

## References

* [R. Impagliazzo, R. Paturi, F. Zane, *Which problems have strongly exponential
  complexity?*][ImpagliazzoPaturiZane2001]
* [M. Cygan, F. V. Fomin, Ł. Kowalik, D. Lokshtanov, D. Marx, M. Pilipczuk, M. Pilipczuk,
  S. Saurabh, *Parameterized Algorithms*][CyganEtAl2015]
* [D. Lokshtanov, D. Marx, S. Saurabh, *Lower bounds based on the Exponential Time
  Hypothesis*][LokshtanovMarxSaurabh2011]
* [M. Sipser, *Introduction to the Theory of Computation*][Sipser2013]
-/

public section

namespace Cslib.Complexity

open Cslib.Logic.PL PromiseProblem Turing.MultiTapeTM

private theorem power_lower_bounds_of_linear_graph_reduction
    {β : Type} {enc : β ↪ List Bool} {B : Set β} {μ : β → ℕ} {f : CNF ℕ → β} {p : ℝ}
    (hp : 0 < p) (hp₁ : p < 1) (hf : ComputableInPolyTime f encCNF enc)
    (hmem : ∀ φ, (∀ c ∈ φ, c.length ≤ 3) → (φ ∈ SAT ↔ f φ ∈ B)) {K : ℕ}
    (hsize : ∀ φ, (∀ c ∈ φ, c.length ≤ 3) → μ (f φ) ≤ K * φ.length + K) :
    (SH → ¬DecidableInPowerExpTime B enc μ p) ∧
      (rSH → ¬SolvesWithErrorInPowerExpTime (ofSet B) enc ErrorModel.bounded μ p) :=
  ⟨fun h => h.not_decidableInPowerExpTime_of_linear_reduction hp hp₁ hf hmem hsize,
    fun h => h.not_solvesWithErrorInPowerExpTime_of_linear_reduction hp hp₁ hf hmem hsize⟩

private theorem threeColoring_power_lower_bounds {p : ℝ}
    (hp : 0 < p) (hp₁ : p < 1) :
    (SH → ¬DecidableInPowerExpTime ThreeColoring encGraph
      (fun G => G.vertices.length + G.edges.length) p) ∧
    (rSH → ¬SolvesWithErrorInPowerExpTime (ofSet ThreeColoring) encGraph ErrorModel.bounded
      (fun G => G.vertices.length + G.edges.length) p) :=
  power_lower_bounds_of_linear_graph_reduction hp hp₁ SAT.computableInPolyTime_toThreeColoring
    (fun φ _ => (SAT.toThreeColoring_mem_iff φ).symm) (K := 93) fun φ hφ => by
      have := SAT.length_toThreeColoring_le hφ
      nlinarith

private theorem independentSet_power_lower_bounds {p : ℝ}
    (hp : 0 < p) (hp₁ : p < 1) :
    (SH → ¬DecidableInPowerExpTime IndependentSet encIndependentSetInstance
      (fun x => x.graph.vertices.length + x.graph.edges.length) p) ∧
    (rSH → ¬SolvesWithErrorInPowerExpTime (ofSet IndependentSet) encIndependentSetInstance
      ErrorModel.bounded (fun x => x.graph.vertices.length + x.graph.edges.length) p) :=
  power_lower_bounds_of_linear_graph_reduction hp hp₁
    SAT.computableInPolyTime_toSparseIndependentSet
    (fun φ _ => (SAT.toSparseIndependentSet_mem_iff φ).symm) (K := 24) fun φ hφ => by
      have := SAT.length_toSparseIndependentSet_le hφ
      omega

private theorem vertexCover_power_lower_bounds {p : ℝ}
    (hp : 0 < p) (hp₁ : p < 1) :
    (SH → ¬DecidableInPowerExpTime VertexCover encVertexCoverInstance
      (fun x => x.graph.vertices.length + x.graph.edges.length) p) ∧
    (rSH → ¬SolvesWithErrorInPowerExpTime (ofSet VertexCover) encVertexCoverInstance
      ErrorModel.bounded (fun x => x.graph.vertices.length + x.graph.edges.length) p) :=
  power_lower_bounds_of_linear_graph_reduction hp hp₁
    (IndependentSet.computableInPolyTime_toVertexCover.comp
      SAT.computableInPolyTime_toSparseIndependentSet)
    (fun φ _ => ((IndependentSet.toVertexCover_mem_iff _).trans
      (SAT.toSparseIndependentSet_mem_iff φ)).symm) (K := 24) fun φ hφ => by
      have := SAT.length_toSparseIndependentSet_le hφ
      simp only [Function.comp_apply, IndependentSet.toVertexCover] at this ⊢
      omega

private theorem clique_power_lower_bounds {p : ℝ}
    (hp : 0 < p) (hp₁ : p < 1) :
    (SH → ¬DecidableInPowerExpTime Clique encCliqueInstance
      (fun x => x.graph.vertices.length) p) ∧
    (rSH → ¬SolvesWithErrorInPowerExpTime (ofSet Clique) encCliqueInstance ErrorModel.bounded
      (fun x => x.graph.vertices.length) p) :=
  power_lower_bounds_of_linear_graph_reduction hp hp₁
    (computableInPolyTime_independentSetToClique.comp
      SAT.computableInPolyTime_toSparseIndependentSet)
    (fun φ _ => ((independentSetToClique_mem_iff _).trans
      (SAT.toSparseIndependentSet_mem_iff φ)).symm)
    (K := 24) fun φ hφ => by
      have := SAT.length_toSparseIndependentSet_le hφ
      simp only [Function.comp_apply, independentSetToClique, Graph.compl] at this ⊢
      omega

private theorem hamCycle_power_lower_bounds {p : ℝ}
    (hp : 0 < p) (hp₁ : p < 1) :
    (SH → ¬DecidableInPowerExpTime HamCycle encGraph
      (fun G => G.vertices.length + G.edges.length) p) ∧
    (rSH → ¬SolvesWithErrorInPowerExpTime (ofSet HamCycle) encGraph ErrorModel.bounded
      (fun G => G.vertices.length + G.edges.length) p) :=
  power_lower_bounds_of_linear_graph_reduction hp hp₁ SAT.computableInPolyTime_toSparseHamCycle
    (fun φ _ => (SAT.toSparseHamCycle_mem_iff φ).symm) (K := 350) fun φ hφ => by
      have := SAT.length_toSparseHamCycle_le hφ
      omega

private theorem dirHamCycle_power_lower_bounds {p : ℝ}
    (hp : 0 < p) (hp₁ : p < 1) :
    (SH → ¬DecidableInPowerExpTime DirHamCycle encGraph
      (fun G => G.vertices.length + G.edges.length) p) ∧
    (rSH → ¬SolvesWithErrorInPowerExpTime (ofSet DirHamCycle) encGraph ErrorModel.bounded
      (fun G => G.vertices.length + G.edges.length) p) :=
  power_lower_bounds_of_linear_graph_reduction hp hp₁ SAT.computableInPolyTime_toSparseDirHamCycle
    (fun φ _ => (SAT.toSparseDirHamCycle_mem_iff φ).symm) (K := 70) fun φ hφ => by
      have := SAT.length_toSparseDirHamCycle_le hφ
      omega

private theorem dirHamPath_power_lower_bounds {p : ℝ}
    (hp : 0 < p) (hp₁ : p < 1) :
    (SH → ¬DecidableInPowerExpTime DirHamPath encPathInstance
      (fun x => x.graph.vertices.length + x.graph.edges.length) p) ∧
    (rSH → ¬SolvesWithErrorInPowerExpTime (ofSet DirHamPath) encPathInstance ErrorModel.bounded
      (fun x => x.graph.vertices.length + x.graph.edges.length) p) :=
  power_lower_bounds_of_linear_graph_reduction hp hp₁ SAT.computableInPolyTime_toSparseDirHamPath
    (fun φ _ => (SAT.toSparseDirHamPath_mem_iff φ).symm) (K := 70) fun φ hφ => by
      have := SAT.length_sparseDiamondGraph_le hφ
      simp only [SAT.toSparseDirHamPath]
      omega

private theorem hamPath_power_lower_bounds {p : ℝ}
    (hp : 0 < p) (hp₁ : p < 1) :
    (SH → ¬DecidableInPowerExpTime HamPath encPathInstance
      (fun x => x.graph.vertices.length + x.graph.edges.length) p) ∧
    (rSH → ¬SolvesWithErrorInPowerExpTime (ofSet HamPath) encPathInstance ErrorModel.bounded
      (fun x => x.graph.vertices.length + x.graph.edges.length) p) :=
  power_lower_bounds_of_linear_graph_reduction hp hp₁
    (DirHamPath.computableInPolyTime_toHamPath.comp
      SAT.computableInPolyTime_toSparseDirHamPath)
    (fun φ _ => ((DirHamPath.toHamPath_mem_iff _).trans (SAT.toSparseDirHamPath_mem_iff φ)).symm)
    (K := 350) fun φ hφ => by
      have := SAT.length_sparseDiamondGraph_le hφ
      simp only [Function.comp_apply, DirHamPath.toHamPath, SAT.toSparseDirHamPath,
        Graph.length_split_fst, Graph.length_split_snd]
      omega

/-! ### Satisfiability Hypothesis lower bounds -/

/-- Under SH, 3-coloring has no fixed power saving below one in the exponent, measured in
the number of declared vertices and edges. -/
theorem SH.not_decidableInPowerExpTime_ThreeColoring (h : SH) {p : ℝ}
    (hp : 0 < p) (hp1 : p < 1) :
    ¬DecidableInPowerExpTime ThreeColoring encGraph
      (fun G => G.vertices.length + G.edges.length) p :=
  (threeColoring_power_lower_bounds hp hp1).1 h

/-- Under SH, 3-coloring has no fixed power saving below one in the exponent measured in
the number of declared vertices. -/
theorem SH.not_decidableInPowerExpTime_ThreeColoring_vertices (h : SH) {p : ℝ}
    (hp : 0 < p) (hp1 : p < 1) :
    ¬DecidableInPowerExpTime ThreeColoring encGraph (fun x => x.vertices.length) p :=
  fun hFast => h.not_decidableInPowerExpTime_ThreeColoring hp hp1
    (hFast.mono_measure (fun _ => Nat.le_add_right _ _) hp.le)

/-- Under SH, Independent Set has no fixed power saving below one in the exponent
measured in the number of declared vertices plus edges. -/
theorem SH.not_decidableInPowerExpTime_IndependentSet (h : SH) {p : ℝ}
    (hp : 0 < p) (hp1 : p < 1) :
    ¬DecidableInPowerExpTime IndependentSet encIndependentSetInstance
      (fun x => x.graph.vertices.length + x.graph.edges.length) p :=
  (independentSet_power_lower_bounds hp hp1).1 h

/-- Under SH, Independent Set has no fixed power saving below one in the exponent measured in
the number of declared vertices. -/
theorem SH.not_decidableInPowerExpTime_IndependentSet_vertices (h : SH) {p : ℝ}
    (hp : 0 < p) (hp1 : p < 1) :
    ¬DecidableInPowerExpTime IndependentSet encIndependentSetInstance
      (fun x => x.graph.vertices.length) p :=
  fun hFast => h.not_decidableInPowerExpTime_IndependentSet hp hp1
    (hFast.mono_measure (fun _ => Nat.le_add_right _ _) hp.le)

/-- Under SH, Vertex Cover has no fixed power saving below one in the exponent
measured in the number of declared vertices plus edges. -/
theorem SH.not_decidableInPowerExpTime_VertexCover (h : SH) {p : ℝ}
    (hp : 0 < p) (hp1 : p < 1) :
    ¬DecidableInPowerExpTime VertexCover encVertexCoverInstance
      (fun x => x.graph.vertices.length + x.graph.edges.length) p :=
  (vertexCover_power_lower_bounds hp hp1).1 h

/-- Under SH, Clique has no fixed power saving below one in the exponent
measured in the number of declared vertices. -/
theorem SH.not_decidableInPowerExpTime_Clique (h : SH) {p : ℝ}
    (hp : 0 < p) (hp1 : p < 1) :
    ¬DecidableInPowerExpTime Clique encCliqueInstance (fun x => x.graph.vertices.length) p :=
  (clique_power_lower_bounds hp hp1).1 h

/-- Under SH, Hamiltonian Cycle has no fixed power saving below one in the exponent
measured in the number of declared vertices plus edges. -/
theorem SH.not_decidableInPowerExpTime_HamCycle (h : SH) {p : ℝ}
    (hp : 0 < p) (hp1 : p < 1) :
    ¬DecidableInPowerExpTime HamCycle encGraph (fun G => G.vertices.length + G.edges.length) p :=
  (hamCycle_power_lower_bounds hp hp1).1 h

/-- Under SH, Directed Hamiltonian Cycle has no fixed power saving below one in the exponent
measured in the number of declared vertices plus arcs. -/
theorem SH.not_decidableInPowerExpTime_DirHamCycle (h : SH) {p : ℝ}
    (hp : 0 < p) (hp1 : p < 1) :
    ¬DecidableInPowerExpTime DirHamCycle encGraph (fun G => G.vertices.length + G.edges.length) p :=
  (dirHamCycle_power_lower_bounds hp hp1).1 h

/-- Under SH, Directed Hamiltonian Path has no fixed power saving below one in the exponent
measured in the number of declared vertices plus arcs. -/
theorem SH.not_decidableInPowerExpTime_DirHamPath (h : SH) {p : ℝ}
    (hp : 0 < p) (hp1 : p < 1) :
    ¬DecidableInPowerExpTime DirHamPath encPathInstance
      (fun x => x.graph.vertices.length + x.graph.edges.length) p :=
  (dirHamPath_power_lower_bounds hp hp1).1 h

/-- Under SH, Hamiltonian Path has no fixed power saving below one in the exponent
measured in the number of declared vertices plus edges. -/
theorem SH.not_decidableInPowerExpTime_HamPath (h : SH) {p : ℝ}
    (hp : 0 < p) (hp1 : p < 1) :
    ¬DecidableInPowerExpTime HamPath encPathInstance
      (fun x => x.graph.vertices.length + x.graph.edges.length) p :=
  (hamPath_power_lower_bounds hp hp1).1 h

/-! ### Randomized Satisfiability Hypothesis lower bounds -/

/-- Under randomized SH, 3-coloring has no bounded-error solver at a positive exponent
power below one measured in declared vertices plus edges. -/
theorem rSH.not_solvesWithErrorInPowerExpTime_ThreeColoring (h : rSH) {p : ℝ}
    (hp : 0 < p) (hp₁ : p < 1) :
    ¬SolvesWithErrorInPowerExpTime (ofSet ThreeColoring) encGraph ErrorModel.bounded
      (fun G => G.vertices.length + G.edges.length) p :=
  (threeColoring_power_lower_bounds hp hp₁).2 h

/-- Under randomized SH, Independent Set has no bounded-error solver at a positive exponent
power below one measured in declared vertices plus edges. -/
theorem rSH.not_solvesWithErrorInPowerExpTime_IndependentSet (h : rSH) {p : ℝ}
    (hp : 0 < p) (hp₁ : p < 1) :
    ¬SolvesWithErrorInPowerExpTime (ofSet IndependentSet) encIndependentSetInstance
      ErrorModel.bounded (fun x => x.graph.vertices.length + x.graph.edges.length) p :=
  (independentSet_power_lower_bounds hp hp₁).2 h

/-- Under randomized SH, Vertex Cover has no bounded-error solver at a positive exponent
power below one measured in declared vertices plus edges. -/
theorem rSH.not_solvesWithErrorInPowerExpTime_VertexCover (h : rSH) {p : ℝ}
    (hp : 0 < p) (hp1 : p < 1) :
    ¬SolvesWithErrorInPowerExpTime (ofSet VertexCover) encVertexCoverInstance ErrorModel.bounded
      (fun x => x.graph.vertices.length + x.graph.edges.length) p :=
  (vertexCover_power_lower_bounds hp hp1).2 h

/-- Under randomized SH, Clique has no bounded-error solver at a positive exponent
power below one measured in declared vertices. -/
theorem rSH.not_solvesWithErrorInPowerExpTime_Clique (h : rSH) {p : ℝ}
    (hp : 0 < p) (hp₁ : p < 1) :
    ¬SolvesWithErrorInPowerExpTime (ofSet Clique) encCliqueInstance ErrorModel.bounded
      (fun x => x.graph.vertices.length) p :=
  (clique_power_lower_bounds hp hp₁).2 h

/-- Under randomized SH, Hamiltonian Cycle has no bounded-error solver at a positive exponent
power below one measured in declared vertices plus edges. -/
theorem rSH.not_solvesWithErrorInPowerExpTime_HamCycle (h : rSH) {p : ℝ}
    (hp : 0 < p) (hp1 : p < 1) :
    ¬SolvesWithErrorInPowerExpTime (ofSet HamCycle) encGraph ErrorModel.bounded
      (fun G => G.vertices.length + G.edges.length) p :=
  (hamCycle_power_lower_bounds hp hp1).2 h

/-- Under randomized SH, Directed Hamiltonian Cycle has no bounded-error solver at a positive
exponent power below one measured in declared vertices plus arcs. -/
theorem rSH.not_solvesWithErrorInPowerExpTime_DirHamCycle (h : rSH) {p : ℝ}
    (hp : 0 < p) (hp₁ : p < 1) :
    ¬SolvesWithErrorInPowerExpTime (ofSet DirHamCycle) encGraph ErrorModel.bounded
      (fun G => G.vertices.length + G.edges.length) p :=
  (dirHamCycle_power_lower_bounds hp hp₁).2 h

/-- Under randomized SH, Directed Hamiltonian Path has no bounded-error solver at a positive
exponent power below one measured in declared vertices plus arcs. -/
theorem rSH.not_solvesWithErrorInPowerExpTime_DirHamPath (h : rSH) {p : ℝ}
    (hp : 0 < p) (hp₁ : p < 1) :
    ¬SolvesWithErrorInPowerExpTime (ofSet DirHamPath) encPathInstance ErrorModel.bounded
      (fun x => x.graph.vertices.length + x.graph.edges.length) p :=
  (dirHamPath_power_lower_bounds hp hp₁).2 h

/-- Under randomized SH, Hamiltonian Path has no bounded-error solver at a positive exponent
power below one measured in declared vertices plus edges. -/
theorem rSH.not_solvesWithErrorInPowerExpTime_HamPath (h : rSH) {p : ℝ}
    (hp : 0 < p) (hp₁ : p < 1) :
    ¬SolvesWithErrorInPowerExpTime (ofSet HamPath) encPathInstance ErrorModel.bounded
      (fun x => x.graph.vertices.length + x.graph.edges.length) p :=
  (hamPath_power_lower_bounds hp hp₁).2 h

/-- Under randomized SH, 3-coloring has no bounded-error solver at a positive exponent power below
one measured in declared vertices. -/
theorem rSH.not_solvesWithErrorInPowerExpTime_ThreeColoring_vertices (h : rSH) {p : ℝ}
    (hp : 0 < p) (hp₁ : p < 1) :
    ¬SolvesWithErrorInPowerExpTime (ofSet ThreeColoring) encGraph ErrorModel.bounded
      (fun G => G.vertices.length) p :=
  fun hFast => h.not_solvesWithErrorInPowerExpTime_ThreeColoring hp hp₁
    (hFast.mono_measure (fun _ => Nat.le_add_right _ _) hp.le)

/-- Under randomized SH, Independent Set has no bounded-error solver at a positive exponent
power below one measured in declared vertices. -/
theorem rSH.not_solvesWithErrorInPowerExpTime_IndependentSet_vertices (h : rSH) {p : ℝ}
    (hp : 0 < p) (hp₁ : p < 1) :
    ¬SolvesWithErrorInPowerExpTime (ofSet IndependentSet) encIndependentSetInstance
      ErrorModel.bounded (fun x => x.graph.vertices.length) p :=
  fun hFast => h.not_solvesWithErrorInPowerExpTime_IndependentSet hp hp₁
    (hFast.mono_measure (fun _ => Nat.le_add_right _ _) hp.le)

end Cslib.Complexity
