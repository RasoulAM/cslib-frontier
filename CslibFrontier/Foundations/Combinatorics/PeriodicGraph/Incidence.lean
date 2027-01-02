/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Combinatorics.PeriodicGraph
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.OfFn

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

/-- An edge end is indexed by its edge and a Boolean endpoint tag. -/
def Incidence.equivProd (E : Type*) : E × Bool ≃ Incidence E where
  toFun p := ⟨p.1, p.2⟩
  invFun i := (i.edge, i.atTarget)
  left_inv _ := rfl
  right_inv _ := rfl

instance {E : Type*} [Fintype E] : Fintype (Incidence E) :=
  Fintype.ofEquiv (E × Bool) (Incidence.equivProd E)

/-- The protovertex at the indicated end of the protoedge. -/
@[expose] def protoVertex (G : PeriodicGraph V d) (i : Incidence (Fin G.edges.length)) : V :=
  if i.atTarget then G.edges[i.edge].target else G.edges[i.edge].source

/-- The ends of the protoedges incident to the given protovertex. -/
abbrev ProtoEnds (G : PeriodicGraph V d) (v : V) :=
  {i : Incidence (Fin G.edges.length) // G.protoVertex i = v}

/-- Every protoedge end in a well-formed presentation names a listed vertex. -/
theorem IsWellFormed.protoVertex_mem (hG : G.IsWellFormed) (i : Incidence (Fin G.edges.length)) :
    G.protoVertex i ∈ G.vertices := by
  have he := hG.2 _ (List.getElem_mem i.edge.isLt)
  cases hb : i.atTarget
  · simpa [protoVertex, hb] using he.1
  · simpa [protoVertex, hb] using he.2

/-- The vertex copy at the indicated end of the lifted edge. -/
@[expose] def Incidence.vertexCopy (i : Incidence G.EdgeCopy) : VertexCopy V d :=
  if i.atTarget then i.edge.target else i.edge.source

/-- The vertex of an incidence is an endpoint of its lifted edge. -/
theorem Incidence.vertexCopy_eq_endpoint (i : Incidence G.EdgeCopy) :
    i.vertexCopy = i.edge.source ∨ i.vertexCopy = i.edge.target := by
  by_cases h : i.atTarget
  · exact .inr (ite_eq_left h)
  · exact .inl (ite_eq_right h)

/-- The protovertex of a lifted incidence belongs to a well-formed presentation. -/
theorem Incidence.vertex_mem (i : Incidence G.EdgeCopy) (hG : G.IsWellFormed) :
    i.vertexCopy.vertex ∈ G.vertices := by
  obtain ⟨hs, ht⟩ := i.edge.endpoints_mem hG
  rcases i.vertexCopy_eq_endpoint with h | h
  · exact h.symm ▸ hs
  · exact h.symm ▸ ht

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

/-- The sum of the finite degrees is twice the number of protoedges, counting loops twice. -/
theorem IsWellFormed.sum_degrees [DecidableEq V] (hG : G.IsWellFormed) :
    (G.vertices.map G.degree).sum = 2 * G.edges.length := by
  let E := Incidence (Fin G.edges.length)
  let index (i : E) : Fin G.vertices.length :=
    ⟨G.vertices.idxOf (G.protoVertex i), List.idxOf_lt_length_iff.mpr (hG.protoVertex_mem i)⟩
  have hpos (i : E) : G.vertices[(index i).val] = G.protoVertex i :=
    List.getElem_idxOf (index i).isLt
  have fiber (v : Fin G.vertices.length) : {i : E // index i = v} ≃ G.ProtoEnds G.vertices[v.val] :=
    Equiv.subtypeEquivRight fun i => ⟨fun hi => by rw [← hi, hpos], fun hi => by
      apply Fin.ext
      exact hG.1.getElem_inj_iff.mp ((hpos i).trans hi)⟩
  have hcard : Fintype.card E = 2 * G.edges.length := by
    rw [← Fintype.card_congr (Incidence.equivProd (Fin G.edges.length)), Fintype.card_prod,
      Fintype.card_fin, Fintype.card_bool, Nat.mul_comm]
  rw [← List.ofFn_getElem_eq_map, List.sum_ofFn, ← hcard,
    ← Fintype.card_congr (Equiv.sigmaFiberEquiv index), Fintype.card_sigma]
  exact Finset.sum_congr rfl fun v _ => (Fintype.card_congr (fiber v)).symm

/-- The incident protoedge ends in edge-index order, with the source before the target. -/
@[expose] def protoEndsList [DecidableEq V] (G : PeriodicGraph V d) (v : V) :
    List (Incidence (Fin G.edges.length)) :=
  (((List.finRange G.edges.length).product [false, true]).map
    (fun p => (⟨p.1, p.2⟩ : Incidence _))).filter (fun i => decide (G.protoVertex i = v))

/-- The incidence list contains exactly the ends with the specified protovertex. -/
@[simp] theorem mem_protoEndsList [DecidableEq V] {v : V}
    {i : Incidence (Fin G.edges.length)} : i ∈ G.protoEndsList v ↔ G.protoVertex i = v := by
  obtain ⟨e, b⟩ := i
  cases b <;> simp [protoEndsList]

/-- Each incidence occurs only once, even when both ends of its edge name the same vertex. -/
theorem protoEndsList_nodup [DecidableEq V] (G : PeriodicGraph V d) (v : V) :
    (G.protoEndsList v).Nodup := by
  apply List.Nodup.filter
  refine ((List.nodup_finRange _).product (by decide : [false, true].Nodup)).map ?_
  intro a b h
  exact Prod.ext (congrArg Incidence.edge h) (congrArg Incidence.atTarget h)

/-- The incidence list has one entry for each unit of degree. -/
theorem protoEndsList_length [DecidableEq V] (G : PeriodicGraph V d) (v : V) :
    (G.protoEndsList v).length = G.degree v := by
  rw [degree, Fintype.card_subtype, ← List.toFinset_card_of_nodup (G.protoEndsList_nodup v)]
  congr 1
  ext i
  simp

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
