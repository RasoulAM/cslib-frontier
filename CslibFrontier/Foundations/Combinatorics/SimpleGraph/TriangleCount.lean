/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Counting triangles by their rooted descriptions

[GuruswamiRudraSudan2025, Exercise 4.10(i)] counts a triangle by two neighbors
of one vertex. Other graph families can use smaller sets of descriptions.
-/

public section

open Finset SimpleGraph

namespace Cslib.ForMathlib.SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Count triangles by covering them with at most m descriptions per vertex. -/
theorem card_triangles_le_of_cover {β : Type*} (S : V → Finset β)
    (decode : V → β → Finset V) (m : ℕ) (hs : ∀ x, #(S x) ≤ m)
    (h : ∀ x y z, G.Adj x y → G.Adj x z → G.Adj y z →
      ∃ b ∈ S x, decode x b = {x, y, z}) :
    #(G.cliqueFinset 3) ≤ Fintype.card V * m := by
  have hsub : G.cliqueFinset 3 ⊆ univ.biUnion (fun x => (S x).image (decode x)) := by
    intro t ht
    obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := is3Clique_iff.mp (mem_cliqueFinset_iff.mp ht)
    exact mem_biUnion.mpr ⟨x, mem_univ _, mem_image.mpr (h x y z hxy hxz hyz)⟩
  refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
  simpa using sum_le_sum (s := univ) fun x _ =>
    (card_image_le (f := decode x)).trans (hs x)

/-- Exercise 4.10(i). Two neighbors of the root suffice to specify a triangle. -/
theorem card_triangles_le_card_mul_maxDegree_sq :
    #(G.cliqueFinset 3) ≤ Fintype.card V * G.maxDegree ^ 2 := by
  refine card_triangles_le_of_cover G (fun x => G.neighborFinset x ×ˢ G.neighborFinset x)
    (fun x yz => {x, yz.1, yz.2}) _ (fun x => ?_) ?_
  · rw [card_product, card_neighborFinset_eq_degree, sq]
    exact Nat.mul_le_mul (G.degree_le_maxDegree _) (G.degree_le_maxDegree _)
  · intro x y z hxy hxz _
    exact ⟨(y, z), mem_product.mpr ⟨(G.mem_neighborFinset _ _).mpr hxy,
      (G.mem_neighborFinset _ _).mpr hxz⟩, rfl⟩

end Cslib.ForMathlib.SimpleGraph
