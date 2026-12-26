/-
Copyright (c) 2026 SiliconRaven. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SiliconRaven
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.Bipartite
public import CslibFrontier.Computability.Complexity.Problems.UGraph
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.OddCycleTransversal
public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges

/-!
# Odd Cycle Transversal and Edge Bipartization

Given a numbered simple graph and a natural budget, can we make the graph bipartite by
deleting at most that many vertices or, in the second problem, edges? The two problems share
an input encoding. With zero budget both reduce to testing the original graph for bipartiteness.

On a negative instance the only valid output is the single bit `false`. A positive output starts
with `true` and supplies a deletion mask. For vertex deletion it also supplies a two-colouring
of the surviving graph. For edge deletion the mask uses the entire symmetric matrix, while the
budget counts each deleted edge once. These relations specify the output on typed inputs and
make no claim about the cost of finding it.

## Main definitions

* `Cslib.Complexity.BipartizationInstance` and `Cslib.Complexity.encBipartizationInstance`
  give the common input and its encoding.
* `Cslib.Complexity.OddCycleTransversal` and `Cslib.Complexity.EdgeBipartization`
  are the two decision problems.
* `Cslib.Complexity.OddCycleTransversal.ValidOutput` and
  `Cslib.Complexity.EdgeBipartization.ValidOutput` describe the possible answers.

## Main results

* `Cslib.Complexity.OddCycleTransversal.exists_validOutput` and
  `Cslib.Complexity.EdgeBipartization.exists_validOutput` give an answer for every input.
* `Cslib.Complexity.OddCycleTransversal.ValidOutput.head?_length` and
  `Cslib.Complexity.EdgeBipartization.ValidOutput.head?_length` determine the decision bit and
  the exact number of bits that a machine must write.
-/

public section

namespace Cslib.Complexity

open Cslib.Encoding Cslib.ForMathlib.SimpleGraph Turing.MultiTapeTM

/-- A graph and a deletion budget for either bipartization problem. -/
structure BipartizationInstance where
  /-- The numbered simple graph. -/
  G : UGraphInstance
  /-- The maximum number of vertices or edges that may be deleted. -/
  k : ℕ

/-- Delimited unary order and adjacency matrix together, followed by a binary budget.
The graph uses row-major order and the budget uses the least significant bit first. -/
enc_structure encBipartizationInstance : BipartizationInstance where
  G : encUGraph,
  k : encNat

private example (z : BipartizationInstance) :
    encBipartizationInstance z = encProd encUGraph encNat (z.G, z.k) := rfl

/-- A set of at most the budgeted number of vertices leaves a bipartite induced subgraph
on its complement. -/
@[expose]
def OddCycleTransversal : Set BipartizationInstance :=
  {z | ∃ D : Finset (Fin z.G.n), D.card ≤ z.k ∧ IsOddCycleTransversal z.G.graph D}

/-- Deleting at most the budgeted number of distinct unordered edges leaves a bipartite graph.
Every deleted edge belongs to the input graph. -/
@[expose]
def EdgeBipartization : Set BipartizationInstance :=
  {z | ∃ D : Finset z.G.graph.edgeSet, D.card ≤ z.k ∧
    (z.G.graph.deleteEdges (Subtype.val '' (D : Set z.G.graph.edgeSet))).IsBipartite}

namespace OddCycleTransversal

/-- A positive answer includes the delimited deletion mask and one colour bit per vertex.
Only edges with both endpoints outside the deletion set constrain these colours. -/
@[expose]
def ValidOutput (z : BipartizationInstance) (w : List Bool) : Prop :=
  (w = [false] ∧ z ∉ OddCycleTransversal) ∨
    ∃ (D : Finset (Fin z.G.n)) (c : Fin z.G.n → Bool),
      (D.card ≤ z.k ∧ ∀ u v, z.G.graph.Adj u v → u ∉ D → v ∉ D → c u ≠ c v) ∧
      w = true :: (delimit (List.ofFn fun i => decide (i ∈ D)) ++ List.ofFn c)

/-- At zero budget the original graph must be bipartite. -/
@[simp]
theorem mem_zero_iff {G : UGraphInstance} :
    ⟨G, 0⟩ ∈ OddCycleTransversal ↔ G ∈ Bipartite := by
  simp [OddCycleTransversal, isOddCycleTransversal_empty_iff, mem_Bipartite]

/-- A colouring of the induced graph extends to a full answer by colouring deleted vertices
arbitrarily. -/
theorem exists_validOutput (z : BipartizationInstance) : ∃ w, ValidOutput z w := by
  by_cases hz : z ∈ OddCycleTransversal
  · obtain ⟨D, hk, hD⟩ := hz
    obtain ⟨c, hc⟩ := isOddCycleTransversal_iff_exists_bool.mp hD
    exact ⟨_, .inr ⟨D, c, ⟨hk, fun _ _ h hu hv => hc h hu hv⟩, rfl⟩⟩
  · exact ⟨_, .inl ⟨rfl, hz⟩⟩

/-- The first bit decides the problem. A positive word uses three bits per vertex in addition
to the decision bit and the delimiter. -/
theorem ValidOutput.head?_length {z : BipartizationInstance} {w : List Bool}
    (h : ValidOutput z w) :
    w.head? = some (indicator OddCycleTransversal z) ∧
      w.length = if indicator OddCycleTransversal z then 3 * z.G.n + 2 else 1 := by
  rcases h with ⟨rfl, hn⟩ | ⟨D, c, ⟨hk, hc⟩, rfl⟩
  · simp [indicator, hn]
  · have hp : z ∈ OddCycleTransversal :=
      ⟨D, hk, isOddCycleTransversal_iff_exists_bool.mpr ⟨c, hc⟩⟩
    simp [indicator, hp]
    omega

end OddCycleTransversal

namespace EdgeBipartization

/-- A positive answer records the deleted edges in row-major order, with both entries of
each deleted edge set and the diagonal clear. -/
@[expose]
def ValidOutput (z : BipartizationInstance) (w : List Bool) : Prop :=
  (w = [false] ∧ z ∉ EdgeBipartization) ∨
    ∃ D : Finset z.G.graph.edgeSet, D.card ≤ z.k ∧
      (z.G.graph.deleteEdges (Subtype.val '' (D : Set z.G.graph.edgeSet))).IsBipartite ∧
      w = true :: adjacencyMatrix (n := z.G.n) (fun u v => decide (s(u, v) ∈ D.image Subtype.val))

/-- At zero budget the original graph must be bipartite. -/
@[simp]
theorem mem_zero_iff {G : UGraphInstance} :
    ⟨G, 0⟩ ∈ EdgeBipartization ↔ G ∈ Bipartite := by
  simp [EdgeBipartization, mem_Bipartite]

/-- An edge deletion set gives a positive answer without a separate colouring. -/
theorem exists_validOutput (z : BipartizationInstance) : ∃ w, ValidOutput z w := by
  by_cases hz : z ∈ EdgeBipartization
  · obtain ⟨D, hk, hD⟩ := hz
    exact ⟨_, .inr ⟨D, hk, hD, rfl⟩⟩
  · exact ⟨_, .inl ⟨rfl, hz⟩⟩

/-- The first bit decides the problem. A positive word uses one further bit per ordered pair
of vertices. -/
theorem ValidOutput.head?_length {z : BipartizationInstance} {w : List Bool}
    (h : ValidOutput z w) :
    w.head? = some (indicator EdgeBipartization z) ∧
      w.length = if indicator EdgeBipartization z then z.G.n * z.G.n + 1 else 1 := by
  rcases h with ⟨rfl, hn⟩ | ⟨D, hk, hD, rfl⟩
  · simp [indicator, hn]
  · have hp : z ∈ EdgeBipartization := ⟨D, hk, hD⟩
    simp [indicator, hp]

end EdgeBipartization

end Cslib.Complexity
