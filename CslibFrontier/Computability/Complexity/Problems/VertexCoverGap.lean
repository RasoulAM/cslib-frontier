/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.Promise.Reduction
public import CslibFrontier.Computability.Complexity.Problems.VertexCover

/-!
# Vertex Cover gap problems

The two minimum vertex cover promises use either an input budget or thresholds proportional to
the number of distinct declared vertices.

## Main definitions

* `Cslib.Complexity.GapVertexCover`: approximate an input budget by a multiplicative ratio.
* `Cslib.Complexity.GapVertexCoverFraction`: distinguish two fractions of the vertex count.
-/

@[expose] public section

namespace Cslib.Complexity

/-- The gap problem of **minimum vertex cover** with ratio `r`: on an instance `x`, the
yes-instances have a vertex cover of at most `x.k` declared vertices, and the no-instances have no
vertex cover of fewer than `r * x.k` declared vertices and require `x.k < r * x.k`. In
particular a positive optimum at budget zero is outside the promise. -/
noncomputable def GapVertexCover (r : ℝ) : PromiseProblem VertexCoverInstance :=
  PromiseProblem.gapMin (fun x => x.graph.vertexCoverNum) (fun x => x.k) (fun x => r * x.k)

/-- The gap problem `gapVC_{s,L}` of **minimum vertex cover with thresholds proportional to the
number of vertices** [Goldreich2007DraftR5], Definition 10.4 and Section 10.1.1.2: the yes-instances
are the graphs with a vertex cover of at most `s * n` declared vertices, and the no-instances are
the graphs with no vertex cover of at most `L * n` declared vertices, for the number `n` of distinct
declared vertices. The draft requires `s ≤ L`; otherwise the no-instances are empty here. Unlike
`GapVertexCover`, the instance carries no target. -/
noncomputable def GapVertexCoverFraction (s L : ℝ) : PromiseProblem Graph where
  yes := {G | (G.vertexCoverNum : ℝ) ≤ s * G.vertices.toFinset.card}
  no := {G | s ≤ L ∧ L * G.vertices.toFinset.card < G.vertexCoverNum}
  disjoint := Set.disjoint_left.2 fun _ hyes hno =>
    lt_irrefl _ ((hyes.trans (mul_le_mul_of_nonneg_right hno.1 (Nat.cast_nonneg _))).trans_lt hno.2)

/-- The gap yes-case allows an oversized budget. Capping it at the number of declared
vertices recovers the exact-cardinality decision problem. -/
theorem mem_yes_GapVertexCover_iff {r : ℝ} {G : Graph} {k : ℕ} :
    (⟨G, k⟩ : VertexCoverInstance) ∈ (GapVertexCover r).yes ↔
      (⟨G, min k G.vertices.toFinset.card⟩ : VertexCoverInstance) ∈ VertexCover := by
  simp only [GapVertexCover, PromiseProblem.mem_yes_gapMin, Nat.cast_le]
  refine ⟨fun hk => ?_,
    fun h => (Graph.vertexCoverNum_le_of_mem_VertexCover h).trans (min_le_left _ _)⟩
  obtain ⟨hsize, S, hS, hcover, hcard⟩ :=
    mem_VertexCover_iff_exists_card_le_mk.mp G.vertexCoverNum_mem_VertexCover
  exact mem_VertexCover_iff_exists_card_le_mk.mpr
    ⟨min_le_right _ _, S, hS, hcover, hcard.trans (le_min hk hsize)⟩

end Cslib.Complexity
