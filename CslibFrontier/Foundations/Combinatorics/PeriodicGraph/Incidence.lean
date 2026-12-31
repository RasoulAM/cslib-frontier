/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Combinatorics.PeriodicGraph
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.Fintype.Prod

/-!
# Edge incidences and degrees in a periodic lift

An incidence distinguishes the two ends of an edge, including when both ends name the
same vertex. At any vertex copy, the incident lifted edge ends are in bijection with the
protoedge ends incident to its protovertex. The finite degree of a protovertex is therefore
the degree of every copy of that vertex.
-/

public section

namespace Cslib.PeriodicGraph

variable {V : Type*} {d : ℕ} {G : PeriodicGraph V d}

/-- One end of an indexed edge. The endpoint choice distinguishes both ends of a loop. -/
structure Incidence (E : Type*) where
  /-- The edge carrying this incidence. -/
  edge : E
  /-- Whether this incidence uses the oriented target instead of the source. -/
  atTarget : Bool
  deriving DecidableEq

instance {E : Type*} [Fintype E] : Fintype (Incidence E) :=
  Fintype.ofEquiv (E × Bool)
    { toFun := fun p => ⟨p.1, p.2⟩
      invFun := fun i => (i.edge, i.atTarget)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- The protovertex at the indicated end of the protoedge. -/
@[expose] def protoVertex (G : PeriodicGraph V d) (i : Incidence (Fin G.edges.length)) : V :=
  if i.atTarget then G.edges[i.edge].target else G.edges[i.edge].source

/-- The ends of the protoedges incident to the given protovertex. -/
abbrev ProtoEnds (G : PeriodicGraph V d) (v : V) :=
  {i : Incidence (Fin G.edges.length) // G.protoVertex i = v}

/-- The vertex copy at the indicated end of the lifted edge. -/
@[expose] def Incidence.vertexCopy (i : Incidence G.EdgeCopy) : VertexCopy V d :=
  if i.atTarget then i.edge.target else i.edge.source

/-- Lift an incidence into a given endpoint cell. When lifting a target incidence the source
cell is shifted back by the protoedge offset. -/
@[expose] def liftIncidence (G : PeriodicGraph V d)
    (i : Incidence (Fin G.edges.length)) (z : Fin d → ℤ) : Incidence G.EdgeCopy :=
  ⟨⟨i.edge, if i.atTarget then z - G.edges[i.edge].offset else z⟩, i.atTarget⟩

/-- Shift the edge copy and retain its endpoint choice. -/
@[expose] def Incidence.translate (i : Incidence G.EdgeCopy) (z : Fin d → ℤ) :
    Incidence G.EdgeCopy := ⟨i.edge.translate z, i.atTarget⟩

/-- Shifting an edge end shifts its vertex copy by the same lattice vector. -/
theorem Incidence.vertexCopy_translate (i : Incidence G.EdgeCopy) (z : Fin d → ℤ) :
    (i.translate z).vertexCopy = i.vertexCopy.translate z := by
  cases h : i.atTarget <;>
    simp [Incidence.translate, vertexCopy, h, EdgeCopy.source_translate, EdgeCopy.target_translate]

/-- Every lifted incidence is a translate of the same protoincidence at cell zero. -/
theorem liftIncidence_eq_translate (G : PeriodicGraph V d)
    (i : Incidence (Fin G.edges.length)) (z : Fin d → ℤ) :
    G.liftIncidence i z = (G.liftIncidence i 0).translate z := by
  obtain ⟨i, b⟩ := i
  cases b <;>
    simp [liftIncidence, Incidence.translate, EdgeCopy.translate, sub_eq_add_neg, add_comm]

/-- Lifting a protoincidence places the chosen end in the specified endpoint cell. -/
theorem liftIncidence_vertexCopy (G : PeriodicGraph V d)
    (i : Incidence (Fin G.edges.length)) (z : Fin d → ℤ) :
    (G.liftIncidence i z).vertexCopy = ⟨G.protoVertex i, z⟩ := by
  obtain ⟨i, b⟩ := i
  cases b <;>
    simp [liftIncidence, Incidence.vertexCopy, protoVertex, EdgeCopy.source, EdgeCopy.target]

/-- Forgetting the cell address bijects the edge ends at a lifted vertex with the
protoedge ends at its protovertex. Parallel edges and both ends of loops remain distinct. -/
@[expose] def incidenceEquiv (G : PeriodicGraph V d) (v : VertexCopy V d) :
    G.ProtoEnds v.vertex ≃ {i : Incidence G.EdgeCopy // i.vertexCopy = v} where
  toFun i := ⟨G.liftIncidence i.val v.cell, by
    rw [liftIncidence_vertexCopy, i.property]⟩
  invFun i := ⟨⟨i.val.edge.index, i.val.atTarget⟩, by
    have h := congrArg VertexCopy.vertex i.property
    cases hb : i.val.atTarget <;>
      simpa [hb, Incidence.vertexCopy, protoVertex, EdgeCopy.source, EdgeCopy.target] using h⟩
  left_inv := by
    rintro ⟨⟨i, b⟩, hi⟩
    apply Subtype.ext
    rfl
  right_inv i := by
    apply Subtype.ext
    rcases i with ⟨⟨⟨e, z⟩, b⟩, hi⟩
    have hcell := congrArg VertexCopy.cell hi
    cases b
    · simpa [Incidence.vertexCopy, liftIncidence, EdgeCopy.source] using hcell.symm
    · have hz : v.cell - G.edges[e.val].offset = z := sub_eq_of_eq_add hcell.symm
      simp [liftIncidence, hz]

/-- Degree counts protoedge ends, so a loop contributes two. -/
@[expose] def degree [DecidableEq V] (G : PeriodicGraph V d) (v : V) : ℕ :=
  Fintype.card (G.ProtoEnds v)

/-- The finite degree bound over listed protovertices. -/
@[expose] def DegreeAtMost [DecidableEq V] (G : PeriodicGraph V d) (n : ℕ) : Prop :=
  ∀ v ∈ G.vertices, G.degree v ≤ n

/-- The finite degree counts all lifted edge ends at every copy of the vertex, including
the two ends of every zero-offset loop at that copy. -/
theorem degree_eq_natCard_liftIncidences [DecidableEq V] (G : PeriodicGraph V d)
    (v : VertexCopy V d) :
    G.degree v.vertex = Nat.card {i : Incidence G.EdgeCopy // i.vertexCopy = v} := by
  rw [degree, ← Nat.card_eq_fintype_card]
  exact Nat.card_congr (G.incidenceEquiv v)

/-- A bound on the finite degrees bounds the incident edge ends at every listed vertex copy. -/
theorem DegreeAtMost.card_liftIncidences_le [DecidableEq V] {n : ℕ}
    (hG : G.DegreeAtMost n) (v : VertexCopy V d) (hv : v.vertex ∈ G.vertices) :
    Nat.card {i : Incidence G.EdgeCopy // i.vertexCopy = v} ≤ n := by
  rw [← G.degree_eq_natCard_liftIncidences v]
  exact hG v.vertex hv

private def oneLoop : PeriodicGraph Unit 1 := ⟨[()], [⟨(), (), 0⟩]⟩

private example : oneLoop.degree () = 2 := by decide +kernel

end Cslib.PeriodicGraph
