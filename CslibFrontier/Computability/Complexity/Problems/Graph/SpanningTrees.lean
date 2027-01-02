/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Rational.Runtime.Determinant
public import CslibFrontier.Computability.Complexity.Problems.Graph
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
import CslibFrontier.Computability.Complexity.Problems.Graph.ReducedLaplacian
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length
import CslibFrontier.Foundations.Combinatorics.SimpleGraph.MatrixTree

/-!
# Counting spanning trees in polynomial time

The number of spanning trees of the graph `G.induced` of a vertex and edge list `G : Graph` is
computable in polynomial time (`Cslib.Complexity.Graph.computableInPolyTime_spanningTreeCount`).
The program `Cslib.Complexity.Graph.spanningTreeCount` tabulates the reduced Laplacian of
`G.induced` on the distinct declared vertices other than the first one, and returns its
determinant by Bird's division-free algorithm `Cslib.Circuits.Rational.detRows`. By Kirchhoff's
matrix-tree theorem `Cslib.ForMathlib.SimpleGraph.det_lapMatrix_submatrix_eq_natCard_isTree`, this
is the number of spanning trees (`Cslib.Complexity.Graph.spanningTreeCount_eq_natCard`). A graph
without declared vertices has no spanning tree, since a tree is nonempty.

## Main definitions

* `Cslib.Complexity.Graph.laplacianEntry`: an entry of the Laplacian of `G.induced`, from the edge
  list.
* `Cslib.Complexity.Graph.reducedLaplacianRows`: the reduced Laplacian as a list of integer rows.
* `Cslib.Complexity.Graph.spanningTreeCount`: its determinant, or `0` without vertices.

## Main results

* `Cslib.Complexity.Graph.spanningTreeCount_eq_natCard`: `spanningTreeCount G` is the number of
  spanning trees `T ≤ G.induced`.
* `Cslib.Complexity.Graph.computableInPolyTime_spanningTreeCount`: it is computable in polynomial
  time from `Cslib.Complexity.encGraph` to binary integers.
* `Cslib.Complexity.Graph.computableInPolyTime_natCard_isTree`: the number of spanning trees of
  `G.induced` is computable in polynomial time from `encGraph` to binary natural numbers.

## References

* [G. Kirchhoff, *Ueber die Auflösung der Gleichungen, auf welche man bei der Untersuchung der
  linearen Vertheilung galvanischer Ströme geführt wird*][Kirchhoff1847]
-/

public section

namespace Cslib.Complexity.Graph

open Turing.MultiTapeTM ComputableInPolyTime Cslib.Circuits.Rational
open Cslib.ForMathlib.SimpleGraph (det_lapMatrix_submatrix_eq_natCard_isTree)

/-- The entry at `(u, v)` of the Laplacian of `G.induced` on the distinct declared vertices: the
number of neighbours of `u` on the diagonal, and `-1` or `0` off the diagonal according to
adjacency. -/
@[expose] def laplacianEntry (G : Graph) (u v : ℕ) : ℤ :=
  if u = v then ((G.distinctVertices.filter fun w => G.adjBool u w).length : ℤ)
  else if G.adjBool u v then -1 else 0

/-- The reduced Laplacian of `G.induced` on the distinct declared vertices other than the first,
as a list of integer rows. -/
@[expose] def reducedLaplacianRows (G : Graph) : List (List ℤ) :=
  G.distinctVertices.tail.map fun u => G.distinctVertices.tail.map fun v => G.laplacianEntry u v

/-- The number of spanning trees of `G.induced`, computed by the matrix-tree theorem as the
determinant of the reduced Laplacian; `0` when `G` declares no vertex. -/
@[expose] def spanningTreeCount (G : Graph) : ℤ :=
  if G.distinctVertices = [] then 0 else detRows G.reducedLaplacianRows

/-! ### Correctness -/

/-- The degree of a declared vertex in `G.induced` is its number of neighbours among the distinct
declared vertices. -/
private theorem degree_induced (G : Graph) (u : {v // v ∈ G.vertices}) :
    G.induced.degree u = (G.distinctVertices.filter fun w => G.adjBool u w).length := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree,
    ← List.toFinset_card_of_nodup (G.nodup_distinctVertices.filter _)]
  refine Finset.card_bij (fun v _ => (v : ℕ))
    (fun v hv => by
      simp only [List.mem_toFinset, List.mem_filter, mem_distinctVertices, adjBool_eq_true_iff]
      exact ⟨v.property, (G.induced.mem_neighborFinset u v).1 hv⟩)
    (fun _ _ _ _ h => Subtype.ext h) fun w hw => ?_
  simp only [List.mem_toFinset, List.mem_filter, mem_distinctVertices, adjBool_eq_true_iff] at hw
  exact ⟨⟨w, hw.1⟩, (G.induced.mem_neighborFinset u ⟨w, hw.1⟩).2 hw.2, rfl⟩

/-- **Correctness of `spanningTreeCount`**: it is the number of spanning trees of `G.induced`, by
Kirchhoff's matrix-tree theorem. -/
theorem spanningTreeCount_eq_natCard (G : Graph) :
    G.spanningTreeCount =
      Nat.card {T : SimpleGraph {v // v ∈ G.vertices} // T ≤ G.induced ∧ T.IsTree} := by
  unfold spanningTreeCount
  split_ifs with h
  · have : IsEmpty {v // v ∈ G.vertices} :=
      ⟨fun v => by simpa [h] using mem_distinctVertices.2 v.property⟩
    rw [Nat.card_eq_zero.2 (Or.inl ⟨fun T => this.elim T.property.2.connected.nonempty.some⟩)]
    rfl
  · obtain ⟨a, rest, hvs⟩ := List.exists_cons_of_ne_nil h
    have hr : a ∈ G.distinctVertices := hvs ▸ List.mem_cons_self
    have htail : (G.distinctVertices.filter fun v => decide (v ≠ a)) =
        G.distinctVertices.tail := by
      have ha := (List.nodup_cons.1 (hvs ▸ G.nodup_distinctVertices)).1
      rw [hvs, List.tail_cons, List.filter_cons_of_neg (by simp)]
      exact List.filter_eq_self.2 fun v hv => decide_eq_true (fun h => ha (h ▸ hv))
    let e : {v // v ∈ G.distinctVertices} ≃ {v // v ∈ G.vertices} :=
      Equiv.subtypeEquivRight fun _ => mem_distinctVertices
    have hdet := detRows_filter_ne_equiv_eq G.nodup_distinctVertices e hr
      (G.induced.lapMatrix ℤ) G.laplacianEntry fun u v _ _ => by
      change G.laplacianEntry (e u) (e v) = _
      by_cases huv : e u = e v
      · simp [huv, laplacianEntry, SimpleGraph.lapMatrix, SimpleGraph.degMatrix,
          SimpleGraph.adjMatrix_apply, degree_induced]
      · have hne : (e u : ℕ) ≠ (e v : ℕ) := fun h => huv (Subtype.ext h)
        by_cases hadj : G.toSimpleGraph.Adj (e u) (e v) <;>
          simp [laplacianEntry, SimpleGraph.lapMatrix, SimpleGraph.degMatrix,
            SimpleGraph.adjMatrix_apply, huv, hne, hadj]
    rw [reducedLaplacianRows, ← htail, hdet, det_lapMatrix_submatrix_eq_natCard_isTree]

/-! ### Polynomial time -/

/-- Dropping the first distinct vertex is polynomial-time. -/
private theorem computableInPolyTime_tail_distinctVertices :
    ComputableInPolyTime (fun G : Graph => G.distinctVertices.tail) encGraph (encList encNat) := by
  simpa only [Function.comp_def, List.drop_one] using
    (dropUnary (encA := encNat)).comp (computableInPolyTime_distinctVertices.prod (const 1))

/-- Tabulating a Laplacian entry is polynomial-time. -/
private theorem computableInPolyTime_laplacianEntry :
    ComputableInPolyTime (fun p : (Graph × ℕ) × ℕ => p.1.1.laplacianEntry p.1.2 p.2)
      (encProd (encProd encGraph encNat) encNat) encIntBin := by
  fun_prop [laplacianEntry]

/-- **Counting spanning trees is polynomial-time**: `spanningTreeCount` is computable in
polynomial time from encoded graphs to binary integers. -/
theorem computableInPolyTime_spanningTreeCount :
    ComputableInPolyTime spanningTreeCount encGraph encIntBin :=
  ite_decide (decide_eq' computableInPolyTime_distinctVertices (const []))
    (const 0) (computableInPolyTime_detRows_map computableInPolyTime_tail_distinctVertices
      computableInPolyTime_laplacianEntry)

/-- **Counting spanning trees is polynomial-time**: the number of spanning trees of the graph
`G.induced` induced on the declared vertices is computable in polynomial time from encoded graphs to
binary natural numbers. -/
theorem computableInPolyTime_natCard_isTree :
    ComputableInPolyTime
      (fun G : Graph =>
        Nat.card {T : SimpleGraph {v // v ∈ G.vertices} // T ≤ G.induced ∧ T.IsTree})
      encGraph encNat := by
  have hfun : (fun G : Graph =>
      Nat.card {T : SimpleGraph {v // v ∈ G.vertices} // T ≤ G.induced ∧ T.IsTree}) =
      fun G => G.spanningTreeCount.toNat :=
    funext fun G => by rw [spanningTreeCount_eq_natCard, Int.toNat_natCast]
  rw [hfun]
  exact intBin_toNat.comp computableInPolyTime_spanningTreeCount

end Cslib.Complexity.Graph
