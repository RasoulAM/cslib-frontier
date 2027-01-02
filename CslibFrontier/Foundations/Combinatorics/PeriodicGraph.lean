/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine, Stefan Langerman
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Group.Pi.Basic
public import Mathlib.Data.Fintype.Basic

/-!
# Finite presentations of periodic multigraphs

A finite presentation lists protovertices and undirected protoedges. The source and target
of each protoedge choose an orientation for recording its offset, and each integer translate
gives one edge of the lift. Edges are indexed by their positions in the list, so parallel
edges and loops retain their incidences. An offset has one integer entry per period dimension.

The presentation follows [Tromino2025, Section 2], with edge positions
distinguishing parallel instances as in an undirected multigraph.
-/

public section

namespace Cslib

/-- One undirected edge orbit, oriented from the source cell to the cell at `offset`. -/
structure PeriodicProtoedge (V : Type*) (d : ℕ) where
  /-- Protovertex at the source cell. -/
  source : V
  /-- Protovertex at the target cell. -/
  target : V
  /-- Target cell minus source cell, in the period basis. -/
  offset : Fin d → ℤ

/-- A finite list presentation of a graph periodic in `d` directions. -/
structure PeriodicGraph (V : Type*) (d : ℕ) where
  /-- The protovertices of the graph. -/
  vertices : List V
  /-- The protoedges, whose positions distinguish even identical records. -/
  edges : List (PeriodicProtoedge V d)

namespace PeriodicGraph

variable {V : Type*} {d : ℕ}

/-- The vertex list is duplicate-free and every edge names listed endpoints. -/
@[expose] def IsWellFormed (G : PeriodicGraph V d) : Prop :=
  G.vertices.Nodup ∧ ∀ e ∈ G.edges, e.source ∈ G.vertices ∧ e.target ∈ G.vertices

/-- Local edges stay in one period cell or cross to a cell sharing a facet. -/
@[expose] def IsLocal (G : PeriodicGraph V d) : Prop :=
  ∀ e ∈ G.edges, (∑ i : Fin d, (e.offset i).natAbs) ≤ 1

/-- A protovertex in a specified period cell. -/
structure VertexCopy (V : Type*) (d : ℕ) where
  /-- The vertex in the finite presentation. -/
  vertex : V
  /-- The integer lattice address of its cell. -/
  cell : Fin d → ℤ

/-- One lift edge. Its cell is the copy of the source cell of the protoedge. -/
structure EdgeCopy (G : PeriodicGraph V d) where
  /-- Position of the protoedge in the presentation. -/
  index : Fin G.edges.length
  /-- The lattice address of the source cell. -/
  cell : Fin d → ℤ

variable {G : PeriodicGraph V d}

instance : DecidableEq G.EdgeCopy :=
  fun e f => decidable_of_iff (e.index = f.index ∧ e.cell = f.cell) (by
    cases e
    cases f
    simp)

/-- The source vertex of a lifted edge. -/
@[expose] def EdgeCopy.source (e : G.EdgeCopy) : VertexCopy V d := ⟨G.edges[e.index].source, e.cell⟩

/-- The target vertex of a lifted edge. -/
@[expose] def EdgeCopy.target (e : G.EdgeCopy) : VertexCopy V d :=
  ⟨G.edges[e.index].target, e.cell + G.edges[e.index].offset⟩

/-- Whether two vertex copies are the endpoints of some lifted edge, in either order.
A zero-offset loop makes a vertex adjacent to itself. -/
@[expose] def Adjacent (G : PeriodicGraph V d) (u v : VertexCopy V d) : Prop :=
  ∃ e : G.EdgeCopy, (e.source = u ∧ e.target = v) ∨ (e.source = v ∧ e.target = u)

/-- Lift adjacency is undirected. -/
theorem Adjacent.symm {u v : VertexCopy V d} (h : G.Adjacent u v) : G.Adjacent v u :=
  h.imp fun _ he => he.symm

/-- Shift a vertex copy by an integer period vector. -/
@[expose] def VertexCopy.translate (z : Fin d → ℤ) (v : VertexCopy V d) : VertexCopy V d :=
  ⟨v.vertex, v.cell + z⟩

/-- The opposite shift returns a vertex copy to its original cell. -/
@[simp] theorem VertexCopy.translate_neg_translate (z : Fin d → ℤ) (v : VertexCopy V d) :
    (v.translate z).translate (-z) = v := by
  cases v
  simp [translate, add_assoc]

/-- Shift an edge copy without changing its protoedge identity. -/
@[expose] def EdgeCopy.translate (z : Fin d → ℤ) (e : G.EdgeCopy) : G.EdgeCopy :=
  ⟨e.index, e.cell + z⟩

/-- The opposite shift returns an edge copy to its original cell. -/
@[simp] theorem EdgeCopy.translate_neg_translate (z : Fin d → ℤ) (e : G.EdgeCopy) :
    (e.translate z).translate (-z) = e := by
  cases e
  simp [translate, add_assoc]

/-- Shifting an edge shifts its source by the same vector. -/
@[simp] theorem EdgeCopy.source_translate (z : Fin d → ℤ) (e : G.EdgeCopy) :
    (e.translate z).source = e.source.translate z := rfl

/-- Shifting an edge shifts its target by the same vector. -/
@[simp] theorem EdgeCopy.target_translate (z : Fin d → ℤ) (e : G.EdgeCopy) :
    (e.translate z).target = e.target.translate z := by
  simp only [translate, target, VertexCopy.translate, add_right_comm e.cell]

private theorem Adjacent.translate {u v : VertexCopy V d} (h : G.Adjacent u v)
    (z : Fin d → ℤ) : G.Adjacent (u.translate z) (v.translate z) := by
  obtain ⟨e, h⟩ := h
  refine ⟨e.translate z, ?_⟩
  simp only [EdgeCopy.source_translate, EdgeCopy.target_translate]
  exact h.imp (And.imp (congrArg _) (congrArg _)) (And.imp (congrArg _) (congrArg _))

/-- Simultaneous integer translation of both vertices preserves adjacency in the infinite lift. -/
theorem adjacent_translate_iff (z : Fin d → ℤ) (u v : VertexCopy V d) :
    G.Adjacent (u.translate z) (v.translate z) ↔ G.Adjacent u v := by
  refine ⟨fun h => ?_, fun h => h.translate z⟩
  simpa only [VertexCopy.translate_neg_translate] using h.translate (-z)

/-- Every lifted edge in a well-formed presentation is incident to listed protovertices. -/
theorem EdgeCopy.endpoints_mem (e : G.EdgeCopy) (hG : G.IsWellFormed) :
    e.source.vertex ∈ G.vertices ∧ e.target.vertex ∈ G.vertices :=
  hG.2 _ (List.getElem_mem e.index.isLt)

private def seamAndLoop : PeriodicGraph Unit 1 :=
  ⟨[()], [⟨(), (), fun _ => 1⟩, ⟨(), (), 0⟩]⟩

private example : seamAndLoop.Adjacent ⟨(), 0⟩ ⟨(), fun _ => 1⟩ := by
  refine ⟨⟨⟨0, by decide⟩, 0⟩, Or.inl ⟨rfl, ?_⟩⟩
  simp [EdgeCopy.target, seamAndLoop]

end PeriodicGraph

end Cslib
