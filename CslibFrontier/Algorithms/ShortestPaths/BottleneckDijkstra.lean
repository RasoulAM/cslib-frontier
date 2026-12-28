/-
Copyright (c) 2026 Maya Kaczorowski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Maya Kaczorowski
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.ShortestPaths.GeneralizedDijkstra
public import CslibFrontier.Algorithms.ShortestPaths.Bottleneck
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Matrix.Mul

/-!
# Bottleneck paths by the generalized Dijkstra algorithm

Gondran and Minoux ([GondranMinoux2008], Chapter 4, §6.3) look for a path from `i` to `j` whose
largest arc weight (its *sup-section*) is as small as possible, and solve it in the dioid
`(ℝ, min, max)`. Here this is `Bottleneck α` from
`CslibFrontier.Algorithms.ShortestPaths.Bottleneck`. Its canonical order (`a ≤ b`
iff `b = a + c` for some `c`) is the reverse of the order of `α`, so `1 = ⊥` is its largest
element, and `min` always returns one of its arguments. These are exactly the hypotheses of
`Cslib.Algorithms.ShortestPaths.generalizedDijkstra_eq` ([GondranMinoux2008], Chapter 4,
Theorem 6 and Algorithm 3). With the order of `α`, the algorithm settles an unsettled vertex
with the smallest label, as Dijkstra's algorithm does.

Started from the `i`-th unit row, the algorithm returns at `j` the least sup-section over the
walks from `i` to `j` with at most `card V - 1` arcs, and this is below the sup-section of every
walk from `i` to `j`, of any length. An absent arc is an entry `⊤`, the semiring's zero. When
`⊥ ≠ ⊤`, the value is `⊤` exactly when every walk from `i` to `j` uses an absent arc; in the
one-element order the empty walk from a vertex to itself already has sup-section `⊥ = ⊤`.

## Main definitions

* `Cslib.Algorithms.ShortestPaths.walkMax`: the sup-section of a walk, its largest arc weight
  (`⊥` for the empty walk).

## Main results

* `Cslib.Algorithms.ShortestPaths.down_partialStar_toBottleneck_apply`: the entries of
  `A⁽ᵏ⁾` are the least sup-sections of the walks with at most `k` arcs.
* `Cslib.Algorithms.ShortestPaths.down_generalizedDijkstra_toBottleneck` and
  `Cslib.Algorithms.ShortestPaths.down_generalizedDijkstra_toBottleneck_le`: the generalized
  Dijkstra algorithm computes the bottleneck (minimax) path values from a source
  ([GondranMinoux2008], Chapter 4, §6.3).

## References

* [M. Gondran, M. Minoux, *Graphs, Dioids and Semirings*][GondranMinoux2008]
-/

public section

open Finset Matrix

namespace Cslib.Algorithms.ShortestPaths

open Bottleneck

section WalkMax

variable {V α : Type*} [Max α] [Bot α]

/-- The *sup-section* of the walk `i → v₁ → ⋯ → vₘ` given by `l = [v₁, …, vₘ]`: its largest
arc weight, `⊥` for the empty walk ([GondranMinoux2008], Chapter 4, §6.3). -/
@[expose] def walkMax (D : Matrix V V α) : V → List V → α
  | _, [] => ⊥
  | i, v :: l => max (D i v) (walkMax D v l)

@[simp] theorem walkMax_nil (D : Matrix V V α) (i : V) : walkMax D i [] = ⊥ := rfl

@[simp] theorem walkMax_cons (D : Matrix V V α) (i v : V) (l : List V) :
    walkMax D i (v :: l) = max (D i v) (walkMax D v l) := rfl

end WalkMax

variable {V α : Type*} [LinearOrder α] [BoundedOrder α]

/-- The weight of a walk in the bottleneck semiring is its sup-section. -/
theorem down_walkWeight_toBottleneck (D : Matrix V V α) :
    ∀ (i : V) (l : List V), down (walkWeight (toBottleneck D) i l) = walkMax D i l
  | _, [] => rfl
  | i, v :: l => by
    rw [walkWeight_cons, down_mul, down_walkWeight_toBottleneck D v l]
    rfl

variable [Fintype V] [DecidableEq V]

/-- **Walk minimax** ([GondranMinoux2008], Chapter 4, §6.3): in the bottleneck semiring,
`A⁽ᵏ⁾ i j` is the least sup-section of a walk from `i` to `j` with at most `k` arcs. -/
theorem down_partialStar_toBottleneck_apply (D : Matrix V V α) (k : ℕ) (i j : V) :
    down (partialStar (toBottleneck D) k i j) = (walksLe k i j).inf (walkMax D i) := by
  rw [partialStar_apply_eq_sum_walksLe, down_sum]
  exact Finset.inf_congr rfl fun l _ => down_walkWeight_toBottleneck D i l

/-- **Dijkstra computes bottleneck path values** ([GondranMinoux2008], Chapter 4, §6.3 with
Theorem 6): started from the `i`-th unit row, the generalized Dijkstra algorithm returns at `j`
the least sup-section of a walk from `i` to `j` with at most `card V - 1` arcs. -/
theorem down_generalizedDijkstra_toBottleneck (D : Matrix V V α) (i j : V) :
    down (generalizedDijkstra (toBottleneck D) (Pi.single i 1) j) =
      (walksLe (Fintype.card V - 1) i j).inf (walkMax D i) := by
  rw [generalizedDijkstra_eq Bottleneck.add_eq_or_eq Bottleneck.le_one, single_one_vecMul]
  exact down_partialStar_toBottleneck_apply D _ i j

/-- The Dijkstra value lies below the sup-section of every walk from `i` to `j`, of any length,
so it is the least sup-section over all walks ([GondranMinoux2008], Chapter 4, §6.3 and
Theorem 1). -/
theorem down_generalizedDijkstra_toBottleneck_le (D : Matrix V V α) {i j : V} {l : List V}
    (hl : l.getLastD i = j) :
    down (generalizedDijkstra (toBottleneck D) (Pi.single i 1) j) ≤ walkMax D i l := by
  have hK := partialStar_eq_of_absorbs_circuits
    (fun u c _ hcu => cycleAbsorbed_of_le_one Bottleneck.le_one (toBottleneck D) u c hcu)
    (le_max_right l.length (Fintype.card V - 1))
  rw [generalizedDijkstra_eq Bottleneck.add_eq_or_eq Bottleneck.le_one, single_one_vecMul]
  change down (partialStar (toBottleneck D) (Fintype.card V - 1) i j) ≤ _
  rw [← hK, down_partialStar_toBottleneck_apply]
  exact Finset.inf_le (mem_walksLe.2 ⟨le_max_left _ _, hl⟩)

/-! ### A witness

The direct arc `0 → 2` has weight `3`, but the detour `0 → 1 → 2` has sup-section `1`, so the
bottleneck value is not the direct arc weight. -/

private example :
    down (generalizedDijkstra
        (toBottleneck (![![0, 1, 3], ![1, 0, 1], ![3, 1, 0]] : Matrix (Fin 3) (Fin 3) (Fin 5)))
        (Pi.single 0 1) 2) ≤ 1 := by
  refine (down_generalizedDijkstra_toBottleneck_le _ (i := 0) (j := 2)
    (l := [(1 : Fin 3), 2]) rfl).trans ?_
  decide

end Cslib.Algorithms.ShortestPaths
