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

/-!
# Counting a maximal independent set by its closed neighborhoods

The degree estimate in [GuruswamiRudraSudan2025, Exercise 4.9] follows by bounding
each summand by one plus the maximum degree.
-/

public section

namespace Cslib.ForMathlib.SimpleGraph

open Finset

/-- Every vertex lies in a closed neighborhood of a maximal independent set. -/
theorem card_le_sum_degree_add_one {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {s : Finset V} (hs : Maximal G.IsIndepSet (s : Set V)) :
    Fintype.card V ≤ ∑ x ∈ s, (G.degree x + 1) := by
  classical
  let B := fun x => insert x (G.neighborFinset x)
  have hcover : univ ⊆ s.biUnion B := by
    intro y _
    by_contra h
    have hy (x : V) (hx : x ∈ s) : y ≠ x ∧ ¬G.Adj x y := by
      have hh : y ∉ B x := fun he => h (mem_biUnion.mpr ⟨x, hx, he⟩)
      simpa [B] using hh
    have hind : G.IsIndepSet (insert y (s : Set V)) := by
      rw [SimpleGraph.isIndepSet_iff]
      rintro x (rfl | hx) z (rfl | hz) hne
      · exact (hne rfl).elim
      · exact fun he => (hy z hz).2 he.symm
      · exact (hy x hx).2
      · exact G.isIndepSet_iff.mp hs.1 hx hz hne
    have hys := hs.2 hind (Set.subset_insert y _) (Set.mem_insert_self y _)
    exact (hy y hys).1 rfl
  rw [← card_univ]
  refine (card_le_card hcover).trans ((card_biUnion_le).trans ?_)
  simp [B, SimpleGraph.card_neighborFinset_eq_degree]

end Cslib.ForMathlib.SimpleGraph
