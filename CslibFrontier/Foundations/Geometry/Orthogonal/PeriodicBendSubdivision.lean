/-
Copyright (c) 2026 lean-trominoes contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean-trominoes contributors, Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Combinatorics.PeriodicGraph.Incidence
public import CslibFrontier.Foundations.Geometry.Orthogonal.PeriodicCellIndex
import CslibFrontier.Foundations.Data.List.ConsecutivePairs
import CslibFrontier.Foundations.Data.List.OfFn
import CslibFrontier.Foundations.Geometry.Polygonal.Segment
import Mathlib.Data.List.FinRange

/-!
# Subdivision at the bends of a periodic drawing

Use a separate protovertex for each internal point occurrence of a protoedge route.
Successive points give straight lifted edges, with offsets obtained by subtracting the
canonical cells of their ends. The original vertex positions and period are retained.
The lifted straight edges preserve all original segments, including those on period seams.

Adapted from the lean-trominoes raw bend subdivision, revision
96661a4d0aec857da619478f5f6ac0e3b4011f9c, module
LeanTrominoes.Graphs.Drawings.Refinement.Polygonal.PeriodicGridDrawingRawBendSubdivision.
-/

public section

namespace Cslib.Orthogonal.PeriodicDrawing

variable {V : Type*} {d : ℕ} {G : PeriodicGraph V d}

/-- An internal point occurrence, distinguished by its protoedge and its position on the route. -/
structure Bend (D : PeriodicDrawing G) where
  /-- The protoedge containing this bend. -/
  edge : Fin G.edges.length
  /-- The index among the internal points, starting at the point after the source. -/
  index : Fin ((D.protoRoute edge).length - 2)

/-- Bend occurrences are identified by their edge and their internal point index. -/
theorem Bend.eq_iff_indices_eq {D : PeriodicDrawing G} {a b : Bend D} :
    a = b ↔ a.edge = b.edge ∧ a.index.val = b.index.val := by
  constructor
  · intro h
    exact ⟨congrArg Bend.edge h, congrArg (fun b => b.index.val) h⟩
  · rintro ⟨he, hi⟩
    rcases a with ⟨e, i⟩
    rcases b with ⟨f, j⟩
    cases he
    cases Fin.ext hi
    rfl

instance {D : PeriodicDrawing G} : DecidableEq (Bend D) := fun a b =>
  decidable_of_iff (a.edge = b.edge ∧ a.index.val = b.index.val)
    (Bend.eq_iff_indices_eq (a := a) (b := b)).symm

/-- The position of the bend in the lift of its protoedge starting in the base cell. -/
@[expose] def Bend.point {D : PeriodicDrawing G} (b : Bend D) : Point :=
  (D.protoRoute b.edge)[b.index.val + 1]'(by have := b.index.isLt; omega)

private def bendPosition (D : PeriodicDrawing G) : V ⊕ Bend D → Point :=
  Sum.elim D.vertexPosition fun b => D.cellRepresentative b.point

private def bendOccurrence (D : PeriodicDrawing G) (e : Fin G.edges.length)
    (i : Fin (D.protoRoute e).length) : PeriodicGraph.VertexCopy (V ⊕ Bend D) d :=
  if h : i.val = 0 then ⟨Sum.inl G.edges[e].source, 0⟩ else
    if h' : i.val + 1 = (D.protoRoute e).length then
      ⟨Sum.inl G.edges[e].target, G.edges[e].offset⟩
    else
      ⟨Sum.inr ⟨e, ⟨i.val - 1, by have := i.isLt; omega⟩⟩,
        D.cellIndex (D.protoRoute e)[i.val]⟩

private theorem bendOccurrence_position {D : PeriodicDrawing G} (hD : D.HasEndpoints)
    (e : Fin G.edges.length) (i : Fin (D.protoRoute e).length) :
    bendPosition D (D.bendOccurrence e i).vertex + D.cellOffset (D.bendOccurrence e i).cell =
      (D.protoRoute e)[i.val] := by
  unfold bendOccurrence
  split
  · next h =>
    have he := (hD e).1
    rw [List.head?_eq_getElem?] at he
    have hp := (List.getElem_eq_iff (by have := i.isLt; omega : 0 < (D.protoRoute e).length)).mpr he
    simpa only [bendPosition, Sum.elim_inl, cellOffset_zero, add_zero, h] using hp.symm
  · next h =>
    split
    · next h' =>
      have hi : i.val = (D.protoRoute e).length - 1 := by omega
      have he := (hD e).2
      rw [List.getLast?_eq_getElem?] at he
      have hp := (List.getElem_eq_iff
        (by have := i.isLt; omega : (D.protoRoute e).length - 1 < (D.protoRoute e).length)).mpr he
      simpa only [bendPosition, Sum.elim_inl, hi] using hp.symm
    · have hi : i.val - 1 + 1 = i.val := by omega
      simp only [bendPosition, Sum.elim_inr, Bend.point, hi]
      exact D.cellRepresentative_add_offset _

/-- One original straight segment, indexed within a protoedge route. -/
structure BendSegment (D : PeriodicDrawing G) where
  /-- The protoedge carrying this segment. -/
  edge : Fin G.edges.length
  /-- The index of the source point of the segment. -/
  index : Fin ((D.protoRoute edge).length - 1)

private theorem BendSegment.eq_of_indices {D : PeriodicDrawing G} {s t : BendSegment D}
    (he : s.edge = t.edge) (hi : s.index.val = t.index.val) : s = t := by
  rcases s with ⟨e, i⟩
  rcases t with ⟨f, j⟩
  cases he
  cases Fin.ext hi
  rfl

private def BendSegment.source {D : PeriodicDrawing G} (s : BendSegment D) :
    PeriodicGraph.VertexCopy (V ⊕ Bend D) d :=
  D.bendOccurrence s.edge ⟨s.index.val, by have := s.index.isLt; omega⟩

private def BendSegment.target {D : PeriodicDrawing G} (s : BendSegment D) :
    PeriodicGraph.VertexCopy (V ⊕ Bend D) d :=
  D.bendOccurrence s.edge ⟨s.index.val + 1, by have := s.index.isLt; omega⟩

private def BendSegment.record {D : PeriodicDrawing G} (s : BendSegment D) :
    PeriodicProtoedge (V ⊕ Bend D) d :=
  ⟨s.source.vertex, s.target.vertex, s.target.cell - s.source.cell⟩

private def bendSegments (D : PeriodicDrawing G) : List (BendSegment D) :=
  (List.finRange G.edges.length).flatMap fun e =>
    List.ofFn fun i : Fin ((D.protoRoute e).length - 1) => (⟨e, i⟩ : BendSegment D)

private theorem bendSegments_nodup (D : PeriodicDrawing G) : D.bendSegments.Nodup := by
  refine List.nodup_flatMap.mpr ⟨?_, (List.nodup_finRange _).imp ?_⟩
  · intro e _
    refine List.nodup_ofFn_ofInjective fun i j hij => Fin.ext ?_
    exact congrArg (fun s : BendSegment D => s.index.val) hij
  · intro e f hne s he hf
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp he
    obtain ⟨j, h⟩ := List.mem_ofFn.mp hf
    exact hne (congrArg BendSegment.edge h).symm

private def bendsOf (D : PeriodicDrawing G) (e : Fin G.edges.length) : List (V ⊕ Bend D) :=
  List.ofFn fun i : Fin ((D.protoRoute e).length - 2) => Sum.inr (⟨e, i⟩ : Bend D)

/-- The periodic graph obtained by inserting a protovertex at each internal point occurrence. -/
def bendSubdivisionGraph (D : PeriodicDrawing G) : PeriodicGraph (V ⊕ Bend D) d where
  vertices := G.vertices.map Sum.inl ++ (List.finRange G.edges.length).flatMap D.bendsOf
  edges := D.bendSegments.map BendSegment.record

/-- The subdivision contains an original vertex exactly when the source presentation does. -/
theorem original_mem_bendSubdivisionGraph (D : PeriodicDrawing G) (v : V) :
    Sum.inl v ∈ D.bendSubdivisionGraph.vertices ↔ v ∈ G.vertices := by
  simp [bendSubdivisionGraph, bendsOf, List.mem_flatMap, List.mem_ofFn]

/-- Each indexed bend contributes a vertex to the subdivision. -/
theorem Bend.mem_vertices {D : PeriodicDrawing G} (b : Bend D) :
    Sum.inr b ∈ D.bendSubdivisionGraph.vertices :=
  List.mem_append_right _ (List.mem_flatMap.mpr
    ⟨b.edge, List.mem_finRange _, List.mem_ofFn.mpr ⟨b.index, rfl⟩⟩)

private theorem bendOccurrence_vertex_mem {D : PeriodicDrawing G} (hG : G.IsWellFormed)
    (e : Fin G.edges.length) (i : Fin (D.protoRoute e).length) :
    (D.bendOccurrence e i).vertex ∈ D.bendSubdivisionGraph.vertices := by
  have ⟨hs, ht⟩ := hG.2 _ (List.getElem_mem e.isLt)
  unfold bendOccurrence
  split
  · exact (D.original_mem_bendSubdivisionGraph _).mpr hs
  · split
    · exact (D.original_mem_bendSubdivisionGraph _).mpr ht
    · exact Bend.mem_vertices _

/-- Subdividing a well-formed periodic graph at indexed bends gives a well-formed presentation. -/
theorem bendSubdivisionGraph_wellFormed (D : PeriodicDrawing G) (hG : G.IsWellFormed) :
    D.bendSubdivisionGraph.IsWellFormed := by
  constructor
  · have hb : ((List.finRange G.edges.length).flatMap D.bendsOf).Nodup := by
      refine List.nodup_flatMap.mpr ⟨?_, (List.nodup_finRange _).imp ?_⟩
      · intro e _
        refine List.nodup_ofFn_ofInjective fun i j hij => Fin.ext ?_
        exact congrArg (fun b : Bend D => b.index.val) (Sum.inr.inj hij)
      · intro e f hne v he hf
        obtain ⟨i, rfl⟩ := List.mem_ofFn.mp he
        obtain ⟨j, hij⟩ := List.mem_ofFn.mp hf
        exact hne (congrArg Bend.edge (Sum.inr.inj hij)).symm
    refine (hG.1.map Sum.inl_injective).append hb ?_
    intro v hv₁ hv₂
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hv₁
    obtain ⟨e, _, he⟩ := List.mem_flatMap.mp hv₂
    simp [bendsOf, List.mem_ofFn] at he
  · intro e he
    obtain ⟨s, _, rfl⟩ := List.mem_map.mp he
    exact ⟨bendOccurrence_vertex_mem hG _ _, bendOccurrence_vertex_mem hG _ _⟩

/-- The straight-segment drawing after subdividing at all internal points. -/
def bendSubdivisionDrawing (D : PeriodicDrawing G) : PeriodicDrawing D.bendSubdivisionGraph where
  gridSize := D.gridSize
  vertexPosition := D.bendPosition
  protoRoute i :=
    let e := D.bendSubdivisionGraph.edges[i]
    [D.bendPosition e.source, D.bendPosition e.target + D.cellOffset e.offset]

/-- Subdivision retains the original grid period. -/
@[simp] theorem bendSubdivisionDrawing_gridSize (D : PeriodicDrawing G) :
    D.bendSubdivisionDrawing.gridSize = D.gridSize := by
  unfold bendSubdivisionDrawing
  rfl

/-- An original vertex keeps its position in the subdivision. -/
@[simp] theorem bendSubdivisionDrawing_vertexPosition_inl (D : PeriodicDrawing G) (v : V) :
    D.bendSubdivisionDrawing.vertexPosition (Sum.inl v) = D.vertexPosition v := by
  unfold bendSubdivisionDrawing bendPosition
  rfl

/-- A bend is placed at the canonical period representative of its original route point. -/
@[simp] theorem bendSubdivisionDrawing_vertexPosition_inr (D : PeriodicDrawing G) (b : Bend D) :
    D.bendSubdivisionDrawing.vertexPosition (Sum.inr b) = D.cellRepresentative b.point := by
  unfold bendSubdivisionDrawing bendPosition
  rfl

/-- Every route of the subdivision reaches the designated vertices in the designated cells. -/
theorem bendSubdivisionDrawing_endpoints (D : PeriodicDrawing G) :
    D.bendSubdivisionDrawing.HasEndpoints := by
  intro i
  change (some (D.bendPosition _) = some (D.bendPosition _)) ∧
    some (D.bendPosition _ + D.cellOffset _) =
      some (D.bendPosition _ + D.bendSubdivisionDrawing.cellOffset _)
  rw [cellOffset_eq_of_gridSize_eq (D.bendSubdivisionDrawing_gridSize)]
  exact ⟨rfl, rfl⟩

/-- An original segment occurrence in the lift, addressed by the cell of its parent edge. -/
structure BendSegmentCopy (D : PeriodicDrawing G) where
  /-- The segment occurrence before lifting. -/
  segment : BendSegment D
  /-- The cell of the original edge's source. -/
  cell : Fin d → ℤ

/-- The original lifted edge containing this segment copy. -/
@[expose] def BendSegmentCopy.parent {D : PeriodicDrawing G} (s : BendSegmentCopy D) : G.EdgeCopy :=
  ⟨s.segment.edge, s.cell⟩

/-- The two original grid points of a lifted segment. -/
@[expose] def BendSegmentCopy.route {D : PeriodicDrawing G} (s : BendSegmentCopy D) : Route :=
  let j := s.segment.index
  let route := D.protoRoute s.segment.edge
  have hj : j.val < route.length - 1 := s.segment.index.isLt
  translate (D.cellOffset s.cell)
    [route[j.val]'(by omega), route[j.val + 1]'(by omega)]

/-- A lifted segment lies within the continuous support of its parent edge. -/
theorem BendSegmentCopy.support_subset_parent {D : PeriodicDrawing G} (s : BendSegmentCopy D) :
    support s.route ⊆ support (D.liftRoute s.parent) := by
  rw [BendSegmentCopy.route, liftRoute, support_translate, support_translate]
  rintro _ ⟨q, hq, rfl⟩
  have hj := s.segment.index.isLt
  exact ⟨q, .inr ⟨_, List.getElem_mem_consecutivePairs _ _
    (by
      simp only [BendSegmentCopy.parent]
      omega),
    mem_support_pair.mp hq⟩, rfl⟩

private def bendSegmentAt (D : PeriodicDrawing G) (i : Fin D.bendSubdivisionGraph.edges.length) :
    BendSegment D :=
  D.bendSegments[i.val]'(by simpa only [bendSubdivisionGraph, List.length_map] using i.isLt)

private theorem bendSegmentAt_injective (D : PeriodicDrawing G) :
    Function.Injective D.bendSegmentAt :=
  fun _ _ h => Fin.ext (D.bendSegments_nodup.getElem_inj_iff.mp h)

private theorem bendSegmentAt_record (D : PeriodicDrawing G)
    (i : Fin D.bendSubdivisionGraph.edges.length) :
    D.bendSubdivisionGraph.edges.get i = (D.bendSegmentAt i).record := by
  have hi : i.val < (D.bendSegments.map BendSegment.record).length := by
    simpa only [List.length_map, bendSubdivisionGraph] using i.isLt
  exact List.getElem_map BendSegment.record (h := hi)

private theorem bendSegmentAt_surjective (D : PeriodicDrawing G) :
    Function.Surjective D.bendSegmentAt := by
  intro s
  have hs : s ∈ D.bendSegments :=
    List.mem_flatMap.mpr ⟨s.edge, List.mem_finRange _, List.mem_ofFn.mpr ⟨s.index, rfl⟩⟩
  obtain ⟨i, hi⟩ := List.mem_iff_get.mp hs
  exact ⟨⟨i.val, by simpa only [bendSubdivisionGraph, List.length_map] using i.isLt⟩, hi⟩

private def BendSegment.endIndex {D : PeriodicDrawing G} (s : BendSegment D) (target : Bool) :
    Fin (D.protoRoute s.edge).length :=
  ⟨s.index.val + target.toNat, by have := s.index.isLt; cases target <;> simp_all <;> omega⟩

private theorem bendSubdivision_protoVertex (D : PeriodicDrawing G)
    (i : PeriodicGraph.Incidence (Fin D.bendSubdivisionGraph.edges.length)) :
    let s := D.bendSegmentAt i.edge
    D.bendSubdivisionGraph.protoVertex i =
      (D.bendOccurrence s.edge (s.endIndex i.atTarget)).vertex := by
  change (if i.atTarget then (D.bendSubdivisionGraph.edges.get i.edge).target
    else (D.bendSubdivisionGraph.edges.get i.edge).source) = _
  rw [D.bendSegmentAt_record]
  cases i.atTarget <;>
    simp [BendSegment.endIndex, BendSegment.record, BendSegment.source, BendSegment.target]

private def originalIncidence (D : PeriodicDrawing G)
    (i : PeriodicGraph.Incidence (Fin D.bendSubdivisionGraph.edges.length)) :
    PeriodicGraph.Incidence (Fin G.edges.length) :=
  ⟨(D.bendSegmentAt i.edge).edge, i.atTarget⟩

private theorem originalIncidence_spec (D : PeriodicDrawing G) {v : V}
    {i : PeriodicGraph.Incidence (Fin D.bendSubdivisionGraph.edges.length)}
    (h : D.bendSubdivisionGraph.protoVertex i = Sum.inl v) :
    G.protoVertex (D.originalIncidence i) = v ∧
      (D.bendSegmentAt i.edge).index.val =
        if i.atTarget then (D.protoRoute (D.originalIncidence i).edge).length - 2 else 0 := by
  rw [D.bendSubdivision_protoVertex] at h
  let s := D.bendSegmentAt i.edge
  have hs := s.index.isLt
  cases hi : i.atTarget
  · simp only [originalIncidence, PeriodicGraph.protoVertex, hi,
      BendSegment.endIndex, Bool.toNat_false, add_zero, bendOccurrence] at h ⊢
    split at h
    · exact ⟨Sum.inl.inj h, by assumption⟩
    · split at h
      · omega
      · cases h
  · simp only [originalIncidence, PeriodicGraph.protoVertex, hi, ↓reduceIte,
      BendSegment.endIndex, Bool.toNat_true, bendOccurrence] at h ⊢
    split at h
    · omega
    · split at h
      · exact ⟨Sum.inl.inj h, by omega⟩
      · cases h

private theorem bendIncidence_spec (D : PeriodicDrawing G) {b : Bend D}
    {i : PeriodicGraph.Incidence (Fin D.bendSubdivisionGraph.edges.length)}
    (h : D.bendSubdivisionGraph.protoVertex i = Sum.inr b) :
    (D.bendSegmentAt i.edge).edge = b.edge ∧
      (D.bendSegmentAt i.edge).index.val + i.atTarget.toNat = b.index.val + 1 := by
  rw [D.bendSubdivision_protoVertex] at h
  let s := D.bendSegmentAt i.edge
  let j := s.endIndex i.atTarget
  change (D.bendOccurrence s.edge j).vertex = Sum.inr b at h
  by_cases hzero : j.val = 0
  · simp only [bendOccurrence, dite_eq_left hzero, Sum.inl_ne_inr] at h
  by_cases hlast : j.val + 1 = (D.protoRoute s.edge).length
  · simp only [bendOccurrence, dite_eq_right hzero, dite_eq_left hlast, Sum.inl_ne_inr] at h
  simp only [bendOccurrence, dite_eq_right hzero, dite_eq_right hlast] at h
  obtain ⟨he, hi⟩ := Bend.eq_iff_indices_eq.mp (Sum.inr.inj h)
  change j.val - 1 = b.index.val at hi
  change s.edge = b.edge ∧ j.val = b.index.val + 1
  exact ⟨he, by omega⟩

/-- Subdivision adds no incident ends to an original vertex, including the ends of loops.
An incident route with fewer than two points contributes no segment. -/
theorem bendSubdivision_degree_original_le [DecidableEq V] (D : PeriodicDrawing G) (v : V) :
    D.bendSubdivisionGraph.degree (Sum.inl v) ≤ G.degree v := by
  let f (i : D.bendSubdivisionGraph.ProtoEnds (Sum.inl v)) : G.ProtoEnds v :=
    ⟨D.originalIncidence i.val, (D.originalIncidence_spec i.property).1⟩
  apply Fintype.card_le_of_injective f
  intro i j h
  have hedge :
      (D.bendSegmentAt i.val.edge).edge = (D.bendSegmentAt j.val.edge).edge :=
    congrArg (fun s : G.ProtoEnds v => s.val.edge) h
  have hb : i.val.atTarget = j.val.atTarget :=
    congrArg (fun s : G.ProtoEnds v => s.val.atTarget) h
  have hi := (D.originalIncidence_spec i.property).2
  have hj := (D.originalIncidence_spec j.property).2
  have hindex : (D.bendSegmentAt i.val.edge).index.val =
      (D.bendSegmentAt j.val.edge).index.val := by
    simp only [originalIncidence] at hi hj
    exact hi.trans ((by rw [hedge, hb] : _ = _).trans hj.symm)
  exact Subtype.ext (congrArg₂ PeriodicGraph.Incidence.mk
    (D.bendSegmentAt_injective (BendSegment.eq_of_indices hedge hindex)) hb)

/-- A new vertex has at most two incidences, one for each side of the original bend. -/
private theorem Bend.subdivision_degree_le_two {D : PeriodicDrawing G} [DecidableEq V]
    (b : Bend D) :
    D.bendSubdivisionGraph.degree (Sum.inr b) ≤ 2 := by
  let f (i : D.bendSubdivisionGraph.ProtoEnds (Sum.inr b)) : Bool := i.val.atTarget
  change Fintype.card (D.bendSubdivisionGraph.ProtoEnds (Sum.inr b)) ≤ Fintype.card Bool
  apply Fintype.card_le_of_injective f
  intro i j h
  have hi := D.bendIncidence_spec i.property
  have hj := D.bendIncidence_spec j.property
  have hb : i.val.atTarget = j.val.atTarget := h
  have hindex : (D.bendSegmentAt i.val.edge).index.val =
      (D.bendSegmentAt j.val.edge).index.val := by
    rw [hb] at hi
    omega
  exact Subtype.ext (congrArg₂ PeriodicGraph.Incidence.mk
    (D.bendSegmentAt_injective (BendSegment.eq_of_indices (hi.1.trans hj.1.symm) hindex)) hb)

private theorem Bend.exists_protoEnd {D : PeriodicDrawing G} (b : Bend D) (target : Bool) :
    ∃ i : D.bendSubdivisionGraph.ProtoEnds (Sum.inr b), i.val.atTarget = target := by
  have hb := b.index.isLt
  have ht : target.toNat ≤ 1 := by cases target <;> decide
  let s : BendSegment D := ⟨b.edge, ⟨b.index.val + 1 - target.toNat, by omega⟩⟩
  obtain ⟨e, he⟩ := D.bendSegmentAt_surjective s
  let i : PeriodicGraph.Incidence (Fin D.bendSubdivisionGraph.edges.length) := ⟨e, target⟩
  refine ⟨⟨i, ?_⟩, rfl⟩
  rw [bendSubdivision_protoVertex]
  change (D.bendOccurrence (D.bendSegmentAt e).edge
    ((D.bendSegmentAt e).endIndex target)).vertex = Sum.inr b
  rw [he]
  have hk : (s.endIndex target).val = b.index.val + 1 := by
    change b.index.val + 1 - target.toNat + target.toNat = _
    omega
  have hzero : (s.endIndex target).val ≠ 0 := by omega
  have hlast : (s.endIndex target).val + 1 ≠ (D.protoRoute s.edge).length := by
    change (s.endIndex target).val + 1 ≠ (D.protoRoute b.edge).length
    omega
  simp only [bendOccurrence, dite_eq_right hzero, dite_eq_right hlast, Sum.inr.injEq]
  refine Bend.eq_iff_indices_eq.mpr ⟨rfl, ?_⟩
  change (s.endIndex target).val - 1 = _
  omega

/-- Every inserted bend has exactly two incident ends, one for each adjacent segment. -/
theorem Bend.subdivision_degree_eq_two {D : PeriodicDrawing G} [DecidableEq V] (b : Bend D) :
    D.bendSubdivisionGraph.degree (Sum.inr b) = 2 := by
  apply le_antisymm b.subdivision_degree_le_two
  exact Fintype.card_le_of_surjective
    (fun i : D.bendSubdivisionGraph.ProtoEnds (Sum.inr b) => i.val.atTarget) b.exists_protoEnd

/-- Subdivision at bends preserves every degree bound of at least two. -/
theorem bendSubdivision_degreeAtMost [DecidableEq V] (D : PeriodicDrawing G) {n : ℕ}
    (hn : 2 ≤ n) (hG : G.DegreeAtMost n) : D.bendSubdivisionGraph.DegreeAtMost n := by
  intro v hv
  cases v with
  | inl v =>
    exact (D.bendSubdivision_degree_original_le v).trans
      (hG v ((D.original_mem_bendSubdivisionGraph v).mp hv))
  | inr b => exact b.subdivision_degree_eq_two.le.trans hn

/-- The original segment occurrence represented by a lifted subdivision edge. -/
def bendSegmentCopy (D : PeriodicDrawing G) (e : D.bendSubdivisionGraph.EdgeCopy) :
    BendSegmentCopy D :=
  let s := D.bendSegmentAt e.index
  ⟨s, e.cell - s.source.cell⟩

private theorem liftRoute_bendSubdivision_of_record {D : PeriodicDrawing G} (hD : D.HasEndpoints)
    {s : BendSegment D} {i : Fin D.bendSubdivisionGraph.edges.length}
    (hi : D.bendSubdivisionGraph.edges.get i = s.record) (z : Fin d → ℤ) :
    D.bendSubdivisionDrawing.liftRoute ⟨i, s.source.cell + z⟩ =
      (⟨s, z⟩ : BendSegmentCopy D).route := by
  have hoffset (w : Fin d → ℤ) : D.bendSubdivisionDrawing.cellOffset w = D.cellOffset w :=
    cellOffset_eq_of_gridSize_eq D.bendSubdivisionDrawing_gridSize w
  let e : D.bendSubdivisionGraph.EdgeCopy := ⟨i, s.source.cell⟩
  change D.bendSubdivisionDrawing.liftRoute (e.translate z) = _
  rw [liftRoute_translate, BendSegmentCopy.route, hoffset]
  congr 1
  have hcell : D.cellOffset (s.target.cell - s.source.cell) + D.cellOffset s.source.cell =
      D.cellOffset s.target.cell := by rw [← D.cellOffset_add, sub_add_cancel]
  change translate (D.bendSubdivisionDrawing.cellOffset s.source.cell)
    [D.bendPosition (D.bendSubdivisionGraph.edges.get i).source,
      D.bendPosition (D.bendSubdivisionGraph.edges.get i).target +
        D.cellOffset (D.bendSubdivisionGraph.edges.get i).offset] = _
  rw [hi, hoffset]
  simp only [BendSegment.record, translate, List.map_cons, List.map_nil, add_assoc, hcell]
  exact congrArg₂ (fun x y => [x, y]) (bendOccurrence_position hD _ _)
    (bendOccurrence_position hD _ _)

/-- Each lifted edge of the subdivision draws exactly the original segment it represents. -/
theorem liftRoute_bendSubdivision_eq {D : PeriodicDrawing G} (hD : D.HasEndpoints)
    (e : D.bendSubdivisionGraph.EdgeCopy) :
    D.bendSubdivisionDrawing.liftRoute e = (D.bendSegmentCopy e).route := by
  obtain ⟨i, w⟩ := e
  let s := D.bendSegmentAt i
  have hi : D.bendSubdivisionGraph.edges.get i = s.record := D.bendSegmentAt_record i
  have he : s.source.cell + (w - s.source.cell) = w := by rw [add_comm, sub_add_cancel]
  simpa only [bendSegmentCopy, he] using
    liftRoute_bendSubdivision_of_record hD hi (w - s.source.cell)

/-- Distinct lifted subdivision edges represent distinct original segment occurrences. -/
theorem bendSegmentCopy_injective (D : PeriodicDrawing G) :
    Function.Injective D.bendSegmentCopy := by
  rintro ⟨i, z⟩ ⟨j, w⟩ h
  have hs : D.bendSegmentAt i = D.bendSegmentAt j := congrArg BendSegmentCopy.segment h
  have hij : i = j := D.bendSegmentAt_injective hs
  subst j
  have hcell : z - (D.bendSegmentAt i).source.cell = w - (D.bendSegmentAt i).source.cell :=
    congrArg BendSegmentCopy.cell h
  rw [sub_left_inj] at hcell
  rw [hcell]

/-- Every original segment occurrence is represented by a lifted subdivision edge. -/
theorem bendSegmentCopy_surjective (D : PeriodicDrawing G) :
    Function.Surjective D.bendSegmentCopy := by
  rintro ⟨s, z⟩
  obtain ⟨i, hi⟩ := D.bendSegmentAt_surjective s
  refine ⟨⟨i, z + s.source.cell⟩, ?_⟩
  simp only [bendSegmentCopy, hi, add_sub_cancel_right]

/-- In any period cell, a segment of an original edge is the route of a straight edge
of the bend subdivision, with both grid endpoints retained. -/
theorem exists_liftRoute_bendSubdivision {D : PeriodicDrawing G} (hD : D.HasEndpoints)
    (s : BendSegment D) (z : Fin d → ℤ) :
    ∃ e : D.bendSubdivisionGraph.EdgeCopy,
      D.bendSubdivisionDrawing.liftRoute e = (⟨s, z⟩ : BendSegmentCopy D).route := by
  obtain ⟨e, he⟩ := D.bendSegmentCopy_surjective ⟨s, z⟩
  exact ⟨e, (liftRoute_bendSubdivision_eq hD e).trans (congrArg BendSegmentCopy.route he)⟩

end Cslib.Orthogonal.PeriodicDrawing
