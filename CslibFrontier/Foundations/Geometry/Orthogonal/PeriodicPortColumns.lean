/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Combinatorics.PeriodicGraph.Incidence
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.Order.BigOperators.Group.List

/-! # Incidence columns in a period cell

Allocate each vertex a block with one column per incident edge end and three padding
columns. Parallel edges and the two ends of a loop occupy separate columns. The degree
sum bounds the total width linearly in the size of the periodic presentation.

This is the port-indexing step of the construction for [Tromino2025, Theorem 2.1]. -/

public section

namespace Cslib.Orthogonal.PeriodicPortColumns

variable {V : Type*} {d : ℕ} [DecidableEq V] {G : PeriodicGraph V d}

private def blockStart (G : PeriodicGraph V d) (j : ℕ) : ℕ :=
  2 + ((G.vertices.take j).map G.degree).sum + 3 * j

private theorem block_separated (G : PeriodicGraph V d) {i j : ℕ}
    (hi : i < G.vertices.length) (hij : i < j) :
    blockStart G i + G.degree G.vertices[i] + 3 ≤ blockStart G j := by
  have hs := List.monotone_sum_take (G.vertices.map G.degree) (by omega : i + 1 ≤ j)
  have hi' : i < (G.vertices.map G.degree).length := by simpa using hi
  dsimp only at hs
  rw [List.sum_take_succ _ _ hi', List.getElem_map] at hs
  simp only [← List.map_take] at hs
  unfold blockStart
  omega

/-- The center column of a vertex block. -/
def vertexColumn (G : PeriodicGraph V d) (v : V) : ℕ :=
  blockStart G (G.vertices.idxOf v) + 1

/-- The index of an edge end among all incidences at its protovertex. -/
noncomputable def incidenceRank (G : PeriodicGraph V d) (i : PeriodicGraph.Incidence
    (Fin G.edges.length)) : ℕ :=
  (Fintype.equivFin (G.ProtoEnds (G.protoVertex i)) ⟨i, rfl⟩).val

/-- Each incidence rank is strictly less than the degree of its protovertex. -/
theorem incidenceRank_lt (G : PeriodicGraph V d)
    (i : PeriodicGraph.Incidence (Fin G.edges.length)) :
    incidenceRank G i < G.degree (G.protoVertex i) :=
  (Fintype.equivFin (G.ProtoEnds (G.protoVertex i)) ⟨i, rfl⟩).isLt

/-- The port column for an end of a protoedge, measured in the endpoint cell. -/
noncomputable def portColumn (G : PeriodicGraph V d)
    (i : PeriodicGraph.Incidence (Fin G.edges.length)) : ℕ :=
  blockStart G (G.vertices.idxOf (G.protoVertex i)) + incidenceRank G i

/-- The port of rank one aligns with the center, with the other ranks occupying
consecutive columns relative to it. -/
theorem portColumn_add_one (G : PeriodicGraph V d)
    (i : PeriodicGraph.Incidence (Fin G.edges.length)) :
    portColumn G i + 1 = vertexColumn G (G.protoVertex i) + incidenceRank G i := by
  simp only [portColumn, vertexColumn, add_right_comm]

private theorem block_column_bound {j : ℕ} (hG : G.IsWellFormed) (hj : j < G.vertices.length) :
    blockStart G j + G.degree G.vertices[j] + 3 ≤
      2 + 3 * G.vertices.length + 2 * G.edges.length := by
  have h := block_separated G hj (show j < G.vertices.length from hj)
  simpa only [blockStart, List.take_length, hG.sum_degrees, add_right_comm] using h

/-- Port columns lie in a strip of width linear in the number of vertices and edges. -/
theorem portColumn_bounds (hG : G.IsWellFormed)
    (i : PeriodicGraph.Incidence (Fin G.edges.length)) :
    0 < portColumn G i ∧ portColumn G i < 2 + 3 * G.vertices.length + 2 * G.edges.length := by
  have hv := hG.protoVertex_mem i
  have hj := List.idxOf_lt_length_iff.mpr hv
  have h := block_column_bound hG hj
  rw [List.getElem_idxOf hj] at h
  have hr := incidenceRank_lt G i
  constructor
  · simp [portColumn, blockStart]
  · unfold portColumn
    omega

/-- The vertex centers lie strictly within the same linear-width strip. -/
theorem vertexColumn_bounds (hG : G.IsWellFormed) {v : V} (hv : v ∈ G.vertices) :
    0 < vertexColumn G v ∧ vertexColumn G v < 2 + 3 * G.vertices.length + 2 * G.edges.length := by
  have hj := List.idxOf_lt_length_iff.mpr hv
  have h := block_column_bound hG hj
  constructor
  · simp [vertexColumn, blockStart]
  · unfold vertexColumn
    omega

/-- The center columns of different listed vertices are distinct. -/
theorem vertexColumn_injOn (G : PeriodicGraph V d) :
    Set.InjOn (vertexColumn G) {v | v ∈ G.vertices} := by
  intro u hu v hv h
  change u ∈ G.vertices at hu
  change v ∈ G.vertices at hv
  have hi := List.idxOf_lt_length_iff.mpr hu
  have hj := List.idxOf_lt_length_iff.mpr hv
  unfold vertexColumn at h
  rcases lt_trichotomy (G.vertices.idxOf u) (G.vertices.idxOf v) with lt | eq | gt
  · have hs := block_separated G hi lt
    omega
  · exact (List.idxOf_inj hu).mp eq
  · have hs := block_separated G hj gt
    omega

/-- Port columns of different vertex blocks have at least three intervening columns. -/
theorem portColumn_separated
    {i j : PeriodicGraph.Incidence (Fin G.edges.length)}
    (h : G.vertices.idxOf (G.protoVertex i) < G.vertices.idxOf (G.protoVertex j)) :
    portColumn G i + 3 < portColumn G j := by
  have hi := h.trans_le List.idxOf_le_length
  have hs := block_separated G hi h
  rw [List.getElem_idxOf hi] at hs
  have hr := incidenceRank_lt G i
  unfold portColumn
  omega

/-- The strip spanned by a vertex center and an incidence port ends before the next block. -/
theorem fanColumn_separated
    {i : PeriodicGraph.Incidence (Fin G.edges.length)} {v : V}
    (h : G.vertices.idxOf (G.protoVertex i) < G.vertices.idxOf v) :
    max (vertexColumn G (G.protoVertex i)) (portColumn G i) + 1 < vertexColumn G v := by
  have hi := h.trans_le List.idxOf_le_length
  have hs := block_separated G hi h
  rw [List.getElem_idxOf hi] at hs
  have hr := incidenceRank_lt G i
  unfold vertexColumn portColumn
  omega

/-- Centers of different vertex blocks have at least one intervening column. -/
theorem vertexColumn_separated (G : PeriodicGraph V d) {u v : V}
    (h : G.vertices.idxOf u < G.vertices.idxOf v) :
    vertexColumn G u + 1 < vertexColumn G v := by
  have hs := block_separated G (h.trans_le List.idxOf_le_length) h
  unfold vertexColumn
  omega

/-- At a single protovertex, an incidence rank identifies the incident edge end. -/
theorem incidenceRank_injective_of_protoVertex_eq (G : PeriodicGraph V d)
    {i j : PeriodicGraph.Incidence (Fin G.edges.length)}
    (hv : G.protoVertex i = G.protoVertex j) (h : incidenceRank G i = incidenceRank G j) :
    i = j := by
  let v := G.protoVertex j
  let a : G.ProtoEnds v := ⟨i, hv⟩
  let b : G.ProtoEnds v := ⟨j, rfl⟩
  have rank {w : V} (k : G.ProtoEnds w) : incidenceRank G k.val =
      (Fintype.equivFin (G.ProtoEnds w) k).val := by
    obtain ⟨k, hk⟩ := k
    subst w
    rfl
  change incidenceRank G a.val = incidenceRank G b.val at h
  rw [rank a, rank b] at h
  exact congrArg Subtype.val ((Fintype.equivFin _).injective (Fin.ext h))

/-- At a single protovertex, a port column identifies the incident edge end. -/
theorem portColumn_injective_of_protoVertex_eq (G : PeriodicGraph V d)
    {i j : PeriodicGraph.Incidence (Fin G.edges.length)}
    (hv : G.protoVertex i = G.protoVertex j) (h : portColumn G i = portColumn G j) : i = j := by
  have hi := portColumn_add_one G i
  have hj := portColumn_add_one G j
  rw [hv] at hi
  exact incidenceRank_injective_of_protoVertex_eq G hv (by omega)

/-- Distinct protoedge ends have distinct port columns, even when they belong to the same loop. -/
theorem portColumn_injective (hG : G.IsWellFormed) : Function.Injective (portColumn G) := by
  intro i j he
  rcases lt_trichotomy (G.vertices.idxOf (G.protoVertex i))
      (G.vertices.idxOf (G.protoVertex j)) with h | h | h
  · have hs := portColumn_separated h
    omega
  · have hv := (List.idxOf_inj (hG.protoVertex_mem i)).mp h
    exact portColumn_injective_of_protoVertex_eq G hv he
  · have hs := portColumn_separated h
    omega

end Cslib.Orthogonal.PeriodicPortColumns
