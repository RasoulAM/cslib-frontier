/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.Graph
import CslibFrontier.Tactic.PolyTime

/-!
# Finite-index simple graph and flat adjacency bits for `Cslib.Complexity.Graph`

Reindexes an encoded graph `G : Cslib.Complexity.Graph` onto `Fin G.distinctVertices.length` via
`G.vertexEquiv` (`Cslib.Complexity.Graph.finGraph`), together with its graph isomorphism to
`G.induced` (`Cslib.Complexity.Graph.finGraphIso`), executable decidable adjacency, and its
polynomial-time flat row-major `n * n` Boolean adjacency list (`Cslib.Complexity.Graph.adjBits`).

## Main definitions

* `Cslib.Complexity.Graph.finGraph`: the simple graph on `Fin G.distinctVertices.length` induced
  by `G` via `G.vertexEquiv`.
* `Cslib.Complexity.Graph.instDecidableRelFinGraphAdj`: executable decidable adjacency on
  `G.finGraph` via `G.adjBool`.
* `Cslib.Complexity.Graph.finGraphIso`: graph isomorphism `G.finGraph ≃g G.induced`.
* `Cslib.Complexity.Graph.adjBits`: flat row-major Boolean adjacency list of `G`.

## Main results

* `Cslib.Complexity.Graph.finGraph_adj`: adjacency characterization of `G.finGraph`.
* `Cslib.Complexity.Graph.length_adjBits`: `G.adjBits.length = n * n`.
* `Cslib.Complexity.Graph.computableInPolyTime_adjBits`: `Graph.adjBits` is computable in
  polynomial time from `encGraph`.

## References

* Direct in-repo imports with collaborator authorship:
  Christian Reitwiessner, Erik Demaine, Shriya Thakur, and TachyonicBytes
  (`CslibFrontier.Computability.Complexity.Problems.Graph`), and Christian Reitwiessner and
  Karn Seth (`CslibFrontier.Tactic.PolyTime`), alongside Samuel Schlesinger across both direct
  imports.
-/

public section

namespace Cslib.Complexity

open Turing.MultiTapeTM ComputableInPolyTime

namespace Graph

/-- The simple graph induced by `G` reindexed onto `Fin G.distinctVertices.length` via
`G.vertexEquiv`. -/
@[expose] def finGraph (G : Graph) : SimpleGraph (Fin G.distinctVertices.length) :=
  G.induced.comap G.vertexEquiv

/-- Adjacency in `G.finGraph` is adjacency in `G.induced` transported along `G.vertexEquiv`. -/
@[simp, scoped grind =]
theorem finGraph_adj (G : Graph) (i j : Fin G.distinctVertices.length) :
    G.finGraph.Adj i j ↔ G.induced.Adj (G.vertexEquiv i) (G.vertexEquiv j) :=
  Iff.rfl

/-- Decidable adjacency on `G.finGraph` via executable `G.adjBool`. -/
instance instDecidableRelFinGraphAdj (G : Graph) : DecidableRel G.finGraph.Adj := fun i j =>
  decidable_of_iff (G.adjBool (G.distinctVertices.getD i 0) (G.distinctVertices.getD j 0) = true)
    (by rw [adjBool_eq_true_iff, finGraph_adj, induced_adj, vertexEquiv_apply, vertexEquiv_apply])

/-- Graph isomorphism between `G.finGraph` and `G.induced`. -/
@[expose] def finGraphIso (G : Graph) : G.finGraph ≃g G.induced where
  toEquiv := G.vertexEquiv
  map_rel_iff' := Iff.rfl

/-- Flat row-major `n * n` Boolean adjacency list of `G` indexed by positions in
`G.distinctVertices`. -/
@[expose] def adjBits (G : Graph) : List Bool :=
  G.distinctVertices.flatMap fun u => G.distinctVertices.map fun v => G.adjBool u v

/-- `G.adjBits` has length `G.distinctVertices.length * G.distinctVertices.length`. -/
@[simp, scoped grind =]
theorem length_adjBits (G : Graph) :
    G.adjBits.length = G.distinctVertices.length * G.distinctVertices.length := by
  simp [adjBits, List.length_flatMap, List.sum_replicate]

/-- Computing the flat adjacency bitvector `G.adjBits` from `encGraph G` is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_adjBits :
    ComputableInPolyTime Graph.adjBits encGraph encBits := by
  unfold Graph.adjBits
  exact flatMapToBitsWithInput computableInPolyTime_distinctVertices
    (mapToBitsWithInput (by polytime)
      (Graph.computableInPolyTime_adjBool_comp (by polytime) (by polytime) (by polytime)))

end Graph

end Cslib.Complexity
