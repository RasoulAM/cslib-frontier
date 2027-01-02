/-
Copyright (c) 2026 lean-trominoes contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean-trominoes contributors, Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Combinatorics.PeriodicGraph.Incidence
public import CslibFrontier.Foundations.Geometry.Orthogonal.BendFan
public import CslibFrontier.Foundations.Geometry.Orthogonal.PeriodicCellIndex
public import CslibFrontier.Foundations.Geometry.Orthogonal.RectangleFan
import CslibFrontier.Foundations.Data.List.ConsecutivePairs
import CslibFrontier.Foundations.Geometry.Orthogonal.PeriodicIncidenceRoutes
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

/-- The parent edge index and segment index determine the segment occurrence. -/
theorem BendSegment.eq_iff_indices_eq {D : PeriodicDrawing G} {s t : BendSegment D} :
    s = t ↔ s.edge = t.edge ∧ s.index.val = t.index.val := by
  constructor
  · rintro rfl
    exact ⟨rfl, rfl⟩
  · rintro ⟨he, hi⟩
    rcases s with ⟨e, i⟩
    rcases t with ⟨f, j⟩
    cases he
    cases Fin.ext hi
    rfl

instance {D : PeriodicDrawing G} : DecidableEq (BendSegment D) := fun s t =>
  decidable_of_iff (s.edge = t.edge ∧ s.index.val = t.index.val)
    (BendSegment.eq_iff_indices_eq (s := s) (t := t)).symm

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

/-- Each lifted subdivision edge is the two-point route between its placed endpoints. -/
theorem liftRoute_bendSubdivision_eq_endpoints (D : PeriodicDrawing G)
    (e : D.bendSubdivisionGraph.EdgeCopy) :
    D.bendSubdivisionDrawing.liftRoute e =
      [D.bendSubdivisionDrawing.liftPoint e.source,
        D.bendSubdivisionDrawing.liftPoint e.target] := by
  have h := D.bendSubdivisionDrawing.liftRoute_endpoints D.bendSubdivisionDrawing_endpoints e
  simp only [liftRoute, bendSubdivisionDrawing, translate, List.map_cons, List.map_nil] at h ⊢
  exact congrArg₂ (fun a b => [a, b]) (Option.some.inj h.1) (Option.some.inj h.2)

private def Bend.parentEdge {D : PeriodicDrawing G} (b : Bend D) (z : Fin d → ℤ) : G.EdgeCopy :=
  ⟨b.edge, z - D.cellIndex b.point⟩

/-- The lift of an original vertex has the same placement in the bend subdivision. -/
theorem liftPoint_bendSubdivision_original (D : PeriodicDrawing G)
    (v : PeriodicGraph.VertexCopy V d) :
    D.bendSubdivisionDrawing.liftPoint ⟨Sum.inl v.vertex, v.cell⟩ = D.liftPoint v := by
  change D.vertexPosition v.vertex + D.bendSubdivisionDrawing.cellOffset v.cell =
    D.vertexPosition v.vertex + D.cellOffset v.cell
  rw [cellOffset_eq_of_gridSize_eq (D := D.bendSubdivisionDrawing) (D' := D) rfl]

private theorem Bend.liftPoint_eq_translate {D : PeriodicDrawing G} (b : Bend D) (z : Fin d → ℤ) :
    D.bendSubdivisionDrawing.liftPoint ⟨Sum.inr b, z⟩ =
      b.point + D.cellOffset (b.parentEdge z).cell := by
  change D.cellRepresentative b.point + D.bendSubdivisionDrawing.cellOffset z =
    b.point + D.cellOffset (z - D.cellIndex b.point)
  rw [cellOffset_eq_of_gridSize_eq (D := D.bendSubdivisionDrawing) (D' := D) rfl]
  calc
    _ = (D.cellRepresentative b.point + D.cellOffset (D.cellIndex b.point)) +
        D.cellOffset (z - D.cellIndex b.point) := by
      rw [add_assoc, ← D.cellOffset_add, add_comm (D.cellIndex b.point), sub_add_cancel]
    _ = _ := by rw [D.cellRepresentative_add_offset]

private theorem Bend.parent_internal_index {D : PeriodicDrawing G} (b : Bend D) (z : Fin d → ℤ) :
    b.index.val + 1 + 1 < (D.liftRoute (b.parentEdge z)).length := by
  simp only [liftRoute, translate, List.length_map, Bend.parentEdge]
  have := b.index.isLt
  omega

private theorem Bend.liftPoint_eq_parent_point {D : PeriodicDrawing G} (b : Bend D)
    (z : Fin d → ℤ) :
    D.bendSubdivisionDrawing.liftPoint ⟨Sum.inr b, z⟩ =
      (D.liftRoute (b.parentEdge z))[b.index.val + 1]'(by
        have := b.parent_internal_index z
        omega) := by
  simp only [b.liftPoint_eq_translate, liftRoute, translate, List.getElem_map,
    Bend.parentEdge, Bend.point]

private theorem Bend.liftPoint_mem_parent_support {D : PeriodicDrawing G} (b : Bend D)
    (z : Fin d → ℤ) :
    realPoint (D.bendSubdivisionDrawing.liftPoint ⟨Sum.inr b, z⟩) ∈
      support (D.liftRoute (b.parentEdge z)) := by
  rw [b.liftPoint_eq_parent_point]
  exact .inl ⟨_, List.getElem_mem _, rfl⟩

private theorem Bend.liftPoint_ne_parent_endpoint {D : PeriodicDrawing G} (hD : D.IsDrawing)
    (b : Bend D) (z : Fin d → ℤ) {v : PeriodicGraph.VertexCopy V d}
    (hv : v = (b.parentEdge z).source ∨ v = (b.parentEdge z).target) :
    D.bendSubdivisionDrawing.liftPoint ⟨Sum.inr b, z⟩ ≠ D.liftPoint v := by
  intro he
  let r := D.liftRoute (b.parentEdge z)
  obtain ⟨hlen, hS⟩ := hD.liftRoute_simple (b.parentEdge z)
  have hr : 2 ≤ r.length := hlen
  have hi : b.index.val + 1 + 1 < r.length := b.parent_internal_index z
  rw [b.liftPoint_eq_parent_point] at he
  obtain ⟨hhead, hlast⟩ := D.liftRoute_endpoints hD.endpoints (b.parentEdge z)
  rcases hv with rfl | rfl
  · rw [List.head?_eq_getElem?] at hhead
    have hhead' := (List.getElem_eq_iff (by omega : 0 < r.length)).mpr hhead
    have h := index_eq_of_internal_gridPoint_eq hS (by omega) hi
      (by omega : 0 < r.length) (he.trans hhead'.symm)
    omega
  · rw [List.getLast?_eq_getElem?] at hlast
    have hlast' := (List.getElem_eq_iff (by omega : r.length - 1 < r.length)).mpr hlast
    have h := index_eq_of_internal_gridPoint_eq hS (by omega) hi
      (by omega : r.length - 1 < r.length) (he.trans hlast'.symm)
    omega

/-- In a planar source drawing, the original vertices and the inserted bends occupy distinct
positions throughout the periodic lift. -/
theorem liftPoint_bendSubdivision_injOn {D : PeriodicDrawing G} (hD : D.IsPlanar) :
    Set.InjOn D.bendSubdivisionDrawing.liftPoint
      {v | v.vertex ∈ D.bendSubdivisionGraph.vertices} := by
  have mixed (b : Bend D) (z : Fin d → ℤ) (v : PeriodicGraph.VertexCopy V d)
      (hv : v.vertex ∈ G.vertices) :
      D.bendSubdivisionDrawing.liftPoint ⟨Sum.inr b, z⟩ ≠ D.liftPoint v := by
    intro he
    have hp := b.liftPoint_mem_parent_support z
    rw [he] at hp
    exact b.liftPoint_ne_parent_endpoint hD.1 z
      (hD.1.avoidsVertices _ v hv hp) he
  rintro ⟨u, z⟩ hu ⟨v, w⟩ hv he
  cases u with
  | inl u =>
    rw [liftPoint_bendSubdivision_original D (⟨u, z⟩ : PeriodicGraph.VertexCopy V d)] at he
    have hu' := (D.original_mem_bendSubdivisionGraph u).mp hu
    cases v with
    | inl v =>
      rw [liftPoint_bendSubdivision_original D (⟨v, w⟩ : PeriodicGraph.VertexCopy V d)] at he
      have hv' := (D.original_mem_bendSubdivisionGraph v).mp hv
      exact congrArg (fun x : PeriodicGraph.VertexCopy V d => (⟨Sum.inl x.vertex, x.cell⟩ :
        PeriodicGraph.VertexCopy (V ⊕ Bend D) d)) (hD.1.liftPoint_injOn hu' hv' he)
    | inr c => exact (mixed c w ⟨u, z⟩ hu' he.symm).elim
  | inr b =>
    cases v with
    | inl v =>
      rw [liftPoint_bendSubdivision_original D (⟨v, w⟩ : PeriodicGraph.VertexCopy V d)] at he
      exact (mixed b z ⟨v, w⟩ ((D.original_mem_bendSubdivisionGraph v).mp hv) he).elim
    | inr c =>
      by_cases hp : b.parentEdge z = c.parentEdge w
      · have he₁ : b.edge = c.edge := congrArg PeriodicGraph.EdgeCopy.index hp
        have hc : (b.parentEdge z).cell = (c.parentEdge w).cell :=
          congrArg PeriodicGraph.EdgeCopy.cell hp
        rw [b.liftPoint_eq_translate, c.liftPoint_eq_translate, hc] at he
        have hpt : b.point = c.point := add_right_cancel he
        obtain ⟨e, i⟩ := b
        obtain ⟨f, j⟩ := c
        change e = f at he₁
        subst f
        obtain ⟨_, hS⟩ := hD.1.simple e
        have hi := i.isLt
        have hj := j.isLt
        have h : i.val + 1 = j.val + 1 := index_eq_of_internal_gridPoint_eq hS (by omega)
          (by omega) (by omega) hpt
        have hij : i = j := Fin.ext (by omega)
        subst j
        change z - D.cellIndex (Bend.point ⟨e, i⟩) = w - D.cellIndex (Bend.point ⟨e, i⟩) at hc
        rw [sub_left_inj] at hc
        exact congrArg (fun x => (⟨Sum.inr (⟨e, i⟩ : Bend D), x⟩ :
          PeriodicGraph.VertexCopy (V ⊕ Bend D) d)) hc
      · have hc := c.liftPoint_mem_parent_support w
        rw [← he] at hc
        obtain ⟨v, hv, _, hvp⟩ := hD.2 _ _ hp _ (b.liftPoint_mem_parent_support z) hc
        exact (b.liftPoint_ne_parent_endpoint hD.1 z hv (realPoint_injective hvp)).elim

/-- An original segment occurrence in the lift, addressed by the cell of its parent edge. -/
structure BendSegmentCopy (D : PeriodicDrawing G) where
  /-- The segment occurrence before lifting. -/
  segment : BendSegment D
  /-- The cell of the original edge's source. -/
  cell : Fin d → ℤ

/-- The original lifted edge containing this segment copy. -/
@[expose] def BendSegmentCopy.parent {D : PeriodicDrawing G} (s : BendSegmentCopy D) : G.EdgeCopy :=
  ⟨s.segment.edge, s.cell⟩

/-- The initial point of the lifted segment in the original drawing. -/
@[expose] def BendSegmentCopy.start {D : PeriodicDrawing G} (s : BendSegmentCopy D) : Point :=
  (D.protoRoute s.segment.edge)[s.segment.index.val]'(by have := s.segment.index.isLt; omega) +
    D.cellOffset s.cell

/-- The final point of the lifted segment in the original drawing. -/
@[expose] def BendSegmentCopy.finish {D : PeriodicDrawing G} (s : BendSegmentCopy D) : Point :=
  (D.protoRoute s.segment.edge)[s.segment.index.val + 1]'(by have := s.segment.index.isLt; omega) +
    D.cellOffset s.cell

/-- The two original grid points of a lifted segment. -/
@[expose] def BendSegmentCopy.route {D : PeriodicDrawing G} (s : BendSegmentCopy D) : Route :=
  [s.start, s.finish]

private theorem BendSegmentCopy.route_eq_translate {D : PeriodicDrawing G} (s : BendSegmentCopy D) :
    s.route = translate (D.cellOffset s.cell)
      [(D.protoRoute s.segment.edge)[s.segment.index.val]'(by have := s.segment.index.isLt; omega),
        (D.protoRoute s.segment.edge)[s.segment.index.val + 1]'(by
          have := s.segment.index.isLt
          omega)] := rfl

/-- A lifted segment lies within the continuous support of its parent edge. -/
theorem BendSegmentCopy.support_subset_parent {D : PeriodicDrawing G} (s : BendSegmentCopy D) :
    support s.route ⊆ support (D.liftRoute s.parent) := by
  rw [s.route_eq_translate, liftRoute, support_translate, support_translate]
  rintro _ ⟨q, hq, rfl⟩
  have hj := s.segment.index.isLt
  exact ⟨q, .inr ⟨_, List.getElem_mem_consecutivePairs _ _
    (by
      simp only [BendSegmentCopy.parent]
      omega),
    mem_support_pair.mp hq⟩, rfl⟩

/-- Every subdivision segment of a local parent has coordinate spans at most twice the period.
The bound also applies to pieces on seams, even when their endpoint cells are not adjacent. -/
theorem BendSegmentCopy.coordinate_span_le {D : PeriodicDrawing G} (hD : D.IsLocal)
    (s : BendSegmentCopy D) :
    |s.finish.1 - s.start.1| ≤ 2 * (D.gridSize : ℤ) ∧
      |s.finish.2 - s.start.2| ≤ 2 * (D.gridSize : ℤ) := by
  have h := hD.coordinate_span_le
    (s.support_subset_parent (mem_support_pair.mpr (right_mem_segment ℝ _ _)))
    (s.support_subset_parent (mem_support_pair.mpr (left_mem_segment ℝ _ _)))
  simp only [realPoint] at h
  exact_mod_cast h

private theorem BendSegmentCopy.start_ne_finish {D : PeriodicDrawing G} (hD : D.IsDrawing)
    (s : BendSegmentCopy D) : s.start ≠ s.finish := by
  obtain ⟨hlen, hS⟩ := hD.simple s.segment.edge
  let P := toPolygonalRoute (D.protoRoute s.segment.edge) hlen
  let j : Fin P.segments := ⟨s.segment.index.val, by
    change s.segment.index.val < (D.protoRoute s.segment.edge).length - 2 + 1
    have := s.segment.index.isLt
    omega⟩
  exact fun h => hS.segment_ne j (congrArg complexPoint (add_right_cancel h))

/-- Two distinct segments of one lifted edge meet only at endpoints of both segments. -/
theorem BendSegmentCopy.endpointContacts_same_parent {D : PeriodicDrawing G} (hD : D.IsDrawing)
    {s t : BendSegmentCopy D} (hp : s.parent = t.parent) (hne : s ≠ t) :
    EndpointContacts s.start s.finish t.start t.finish := by
  obtain ⟨⟨e, i⟩, z⟩ := s
  obtain ⟨⟨f, j⟩, w⟩ := t
  have hef : e = f := congrArg PeriodicGraph.EdgeCopy.index hp
  have hzw : z = w := congrArg PeriodicGraph.EdgeCopy.cell hp
  subst f
  subst w
  have hij : i ≠ j := fun h => hne (by rw [h])
  obtain ⟨hlen, hsimple⟩ := hD.simple e
  let q := toPolygonalRoute (D.protoRoute e) hlen
  let i' : Fin q.segments := ⟨i.val, by change i.val < (D.protoRoute e).length - 2 + 1
                                        have := i.isLt
                                        omega⟩
  let j' : Fin q.segments := ⟨j.val, by change j.val < (D.protoRoute e).length - 2 + 1
                                        have := j.isLt
                                        omega⟩
  intro p hs ht
  simp only [BendSegmentCopy.start, BendSegmentCopy.finish] at hs ht
  rw [← sub_add_cancel p (realPoint (D.cellOffset z)), mem_segment_translate_iff] at hs ht
  have hne' : i' ≠ j' := fun h => hij (Fin.ext (congrArg (fun k : Fin q.segments => k.val) h))
  obtain ⟨hi, hj⟩ := endpointContacts_of_distinct_grid_segments hsimple hne' _ hs ht
  have translate_eq {a : Point} (h : p - realPoint (D.cellOffset z) = realPoint a) :
      p = realPoint (a + D.cellOffset z) := by rw [realPoint_add, ← h, sub_add_cancel]
  exact ⟨hi.imp translate_eq translate_eq, hj.imp translate_eq translate_eq⟩

private theorem BendSegmentCopy.parentEndpoint_contact {D : PeriodicDrawing G} (hD : D.IsDrawing)
    (s : BendSegmentCopy D) (b : Bool) {p : ℝ × ℝ}
    (hv : p = realPoint (D.liftPoint
      (⟨s.parent, b⟩ : PeriodicGraph.Incidence G.EdgeCopy).vertexCopy))
    (hp : p ∈ Orthogonal.segment s.start s.finish) :
    p = realPoint s.start ∨ p = realPoint s.finish := by
  let r := D.liftRoute s.parent
  obtain ⟨hlen, hS⟩ := hD.liftRoute_simple s.parent
  have hrlen : 2 ≤ r.length := hlen
  have hr : r.length = (D.protoRoute s.segment.edge).length := List.length_map _
  let j : Fin (toPolygonalRoute r hlen).segments :=
    ⟨s.segment.index.val, by
      change s.segment.index.val < r.length - 2 + 1
      have := s.segment.index.isLt
      omega⟩
  have hs : r[j.val]'(by have := toPolygonalRoute_segment_succ_lt r hlen j; omega) = s.start := by
    simp only [r, liftRoute, translate, List.getElem_map, BendSegmentCopy.parent,
      BendSegmentCopy.start, j]
  have ht : r[j.val + 1]'(toPolygonalRoute_segment_succ_lt r hlen j) = s.finish := by
    simp only [r, liftRoute, translate, List.getElem_map, BendSegmentCopy.parent,
      BendSegmentCopy.finish, j]
  have hend : p = realPoint (if b then r[r.length - 1] else r[0]) := by
    obtain ⟨hhead, hlast⟩ := D.liftRoute_endpoints hD.endpoints s.parent
    rw [List.head?_eq_getElem?] at hhead
    rw [List.getLast?_eq_getElem?] at hlast
    have hhead' := (List.getElem_eq_iff (by omega : 0 < r.length)).mpr hhead
    have hlast' := (List.getElem_eq_iff (by omega : r.length - 1 < r.length)).mpr hlast
    cases b
    · exact hv.trans (congrArg realPoint hhead'.symm)
    · exact hv.trans (congrArg realPoint hlast'.symm)
  let k : Fin (toPolygonalRoute r hlen).segments :=
    if b then Fin.last (toPolygonalRoute r hlen).bends else 0
  have hk := toPolygonalRoute_segment_succ_lt r hlen k
  have hpoint : (if b then r[r.length - 1] else r[0]) =
      (if b then r[k.val + 1]'hk else r[k.val]'(by omega)) := by
    cases b
    · rfl
    · have hindex : r.length - 1 = k.val + 1 := by
        change r.length - 1 = r.length - 2 + 1
        omega
      exact getElem_congr rfl hindex (by omega)
  rw [hpoint] at hend
  rcases eq_or_ne j k with hjk | hjk
  · have hindex : k.val = j.val := congrArg Fin.val hjk.symm
    cases b
    · exact .inl (hend.trans (congrArg realPoint
        ((getElem_congr rfl hindex (by omega)).trans hs)))
    · exact .inr (hend.trans (congrArg realPoint
        ((getElem_congr rfl (congrArg (· + 1) hindex) hk).trans ht)))
  · have hkEnd : p ∈ Orthogonal.segment (r[k.val]'(by omega)) (r[k.val + 1]'hk) := by
      rw [hend]
      cases b
      · exact left_mem_segment ℝ _ _
      · exact right_mem_segment ℝ _ _
    have hcontact := (endpointContacts_of_distinct_grid_segments hS hjk p
      (by rwa [hs, ht]) hkEnd).1
    exact hcontact.imp (fun h => h.trans (congrArg realPoint hs))
      (fun h => h.trans (congrArg realPoint ht))

private theorem BendSegmentCopy.parentVertex_contact {D : PeriodicDrawing G} (hD : D.IsDrawing)
    (s : BendSegmentCopy D) {v : PeriodicGraph.VertexCopy V d}
    (hv : v = s.parent.source ∨ v = s.parent.target) {p : ℝ × ℝ}
    (he : p = realPoint (D.liftPoint v)) (hp : p ∈ Orthogonal.segment s.start s.finish) :
    p = realPoint s.start ∨ p = realPoint s.finish :=
  hv.elim (fun h => s.parentEndpoint_contact hD false
    (he.trans (congrArg (fun w => realPoint (D.liftPoint w)) h)) hp)
    (fun h => s.parentEndpoint_contact hD true
      (he.trans (congrArg (fun w => realPoint (D.liftPoint w)) h)) hp)

/-- Distinct lifted subdivision segments can meet only at endpoints of both segments
when the parent drawing is planar. -/
theorem BendSegmentCopy.endpointContacts_of_planar {D : PeriodicDrawing G} (hD : D.IsPlanar)
    {s t : BendSegmentCopy D} (hne : s ≠ t) :
    EndpointContacts s.start s.finish t.start t.finish := by
  by_cases hp : s.parent = t.parent
  · exact s.endpointContacts_same_parent hD.1 hp hne
  intro p hs ht
  obtain ⟨v, hv₁, hv₂, hv⟩ := hD.2 _ _ hp p
    (s.support_subset_parent (mem_support_pair.mpr hs))
    (t.support_subset_parent (mem_support_pair.mpr ht))
  exact ⟨s.parentVertex_contact hD.1 hv₁ hv hs, t.parentVertex_contact hD.1 hv₂ hv ht⟩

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

private theorem mem_bendSegments (D : PeriodicDrawing G) (s : BendSegment D) : s ∈ D.bendSegments :=
  List.mem_flatMap.mpr ⟨s.edge, List.mem_finRange _, List.mem_ofFn.mpr ⟨s.index, rfl⟩⟩

private def bendSegmentIndex (D : PeriodicDrawing G) (s : BendSegment D) :
    Fin D.bendSubdivisionGraph.edges.length :=
  ⟨D.bendSegments.idxOf s, by
    simpa only [bendSubdivisionGraph, List.length_map] using
      List.idxOf_lt_length_iff.mpr (D.mem_bendSegments s)⟩

private theorem bendSegmentAt_bendSegmentIndex (D : PeriodicDrawing G) (s : BendSegment D) :
    D.bendSegmentAt (D.bendSegmentIndex s) = s :=
  List.getElem_idxOf (List.idxOf_lt_length_iff.mpr (D.mem_bendSegments s))

private theorem bendSegmentAt_surjective (D : PeriodicDrawing G) :
    Function.Surjective D.bendSegmentAt := fun s =>
  ⟨D.bendSegmentIndex s, D.bendSegmentAt_bendSegmentIndex s⟩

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
    (D.bendSegmentAt_injective (BendSegment.eq_iff_indices_eq.mpr ⟨hedge, hindex⟩)) hb)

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
    (D.bendSegmentAt_injective
      (BendSegment.eq_iff_indices_eq.mpr ⟨hi.1.trans hj.1.symm, hindex⟩)) hb)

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
  rw [liftRoute_translate, BendSegmentCopy.route_eq_translate, hoffset]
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

/-- The lifted subdivision edge for a specified segment of an original edge copy. -/
def BendSegmentCopy.subdivisionEdge {D : PeriodicDrawing G} (s : BendSegmentCopy D) :
    D.bendSubdivisionGraph.EdgeCopy :=
  ⟨D.bendSegmentIndex s.segment, s.cell + s.segment.source.cell⟩

private theorem BendSegmentCopy.subdivisionEdge_source_eq {D : PeriodicDrawing G}
    (s : BendSegmentCopy D) :
    s.subdivisionEdge.source = s.segment.source.translate s.cell := by
  rw [subdivisionEdge, PeriodicGraph.EdgeCopy.source]
  change (⟨(D.bendSubdivisionGraph.edges.get (D.bendSegmentIndex s.segment)).source,
    s.cell + s.segment.source.cell⟩ : PeriodicGraph.VertexCopy _ _) = _
  rw [D.bendSegmentAt_record, D.bendSegmentAt_bendSegmentIndex]
  simp only [BendSegment.record, PeriodicGraph.VertexCopy.translate, add_comm]

private theorem BendSegmentCopy.subdivisionEdge_target_eq {D : PeriodicDrawing G}
    (s : BendSegmentCopy D) :
    s.subdivisionEdge.target = s.segment.target.translate s.cell := by
  rw [subdivisionEdge, PeriodicGraph.EdgeCopy.target]
  change (⟨(D.bendSubdivisionGraph.edges.get (D.bendSegmentIndex s.segment)).target,
    s.cell + s.segment.source.cell +
      (D.bendSubdivisionGraph.edges.get (D.bendSegmentIndex s.segment)).offset⟩ :
      PeriodicGraph.VertexCopy _ _) = _
  rw [D.bendSegmentAt_record, D.bendSegmentAt_bendSegmentIndex]
  simp only [BendSegment.record, PeriodicGraph.VertexCopy.translate]
  congr 1
  abel

/-- Consecutive segments of the same original lifted edge share their subdivision vertex. -/
theorem BendSegmentCopy.subdivisionEdge_target_eq_source {D : PeriodicDrawing G}
    (e : G.EdgeCopy) (i j : Fin ((D.protoRoute e.index).length - 1)) (h : i.val + 1 = j.val) :
    (⟨⟨e.index, i⟩, e.cell⟩ : BendSegmentCopy D).subdivisionEdge.target =
      (⟨⟨e.index, j⟩, e.cell⟩ : BendSegmentCopy D).subdivisionEdge.source := by
  rw [subdivisionEdge_target_eq, subdivisionEdge_source_eq]
  apply congrArg (PeriodicGraph.VertexCopy.translate e.cell)
  apply congrArg (D.bendOccurrence e.index)
  exact Fin.ext h

/-- The first segment starts at the original lifted source vertex. -/
theorem BendSegmentCopy.subdivisionEdge_source_first {D : PeriodicDrawing G}
    (e : G.EdgeCopy) (i : Fin ((D.protoRoute e.index).length - 1)) (hi : i.val = 0) :
    (⟨⟨e.index, i⟩, e.cell⟩ : BendSegmentCopy D).subdivisionEdge.source =
      ⟨Sum.inl e.source.vertex, e.source.cell⟩ := by
  rw [subdivisionEdge_source_eq]
  simp only [BendSegment.source, bendOccurrence, hi, dite_true,
    PeriodicGraph.VertexCopy.translate, PeriodicGraph.EdgeCopy.source, zero_add]

/-- The last segment ends at the original lifted target vertex. -/
theorem BendSegmentCopy.subdivisionEdge_target_last {D : PeriodicDrawing G}
    (e : G.EdgeCopy) (i : Fin ((D.protoRoute e.index).length - 1))
    (hi : i.val + 2 = (D.protoRoute e.index).length) :
    (⟨⟨e.index, i⟩, e.cell⟩ : BendSegmentCopy D).subdivisionEdge.target =
      ⟨Sum.inl e.target.vertex, e.target.cell⟩ := by
  rw [subdivisionEdge_target_eq]
  simp only [BendSegment.target, bendOccurrence, Nat.add_one_ne_zero, dite_false, hi, dite_true,
    PeriodicGraph.VertexCopy.translate, PeriodicGraph.EdgeCopy.target, add_comm e.cell]

/-- The constructed subdivision edge represents the requested original segment copy. -/
@[simp] theorem bendSegmentCopy_subdivisionEdge {D : PeriodicDrawing G} (s : BendSegmentCopy D) :
    D.bendSegmentCopy s.subdivisionEdge = s := by
  obtain ⟨u, z⟩ := s
  simp only [BendSegmentCopy.subdivisionEdge, bendSegmentCopy, bendSegmentAt_bendSegmentIndex,
    add_sub_cancel_right]

/-- Every original segment occurrence is represented by a lifted subdivision edge. -/
theorem bendSegmentCopy_surjective (D : PeriodicDrawing G) :
    Function.Surjective D.bendSegmentCopy := fun s =>
  ⟨s.subdivisionEdge, bendSegmentCopy_subdivisionEdge s⟩

/-- The inverse indexing of lifted subdivision edges commutes with period translation. -/
theorem BendSegmentCopy.subdivisionEdge_translate {D : PeriodicDrawing G} (s : BendSegmentCopy D)
    (z : Fin d → ℤ) :
    (⟨s.segment, s.cell + z⟩ : BendSegmentCopy D).subdivisionEdge =
      s.subdivisionEdge.translate z := by
  simp only [subdivisionEdge, PeriodicGraph.EdgeCopy.translate]
  congr 1
  abel

/-- In any period cell, a segment of an original edge is the route of a straight edge
of the bend subdivision, with both grid endpoints retained. -/
theorem exists_liftRoute_bendSubdivision {D : PeriodicDrawing G} (hD : D.HasEndpoints)
    (s : BendSegment D) (z : Fin d → ℤ) :
    ∃ e : D.bendSubdivisionGraph.EdgeCopy,
      D.bendSubdivisionDrawing.liftRoute e = (⟨s, z⟩ : BendSegmentCopy D).route := by
  obtain ⟨e, he⟩ := D.bendSegmentCopy_surjective ⟨s, z⟩
  exact ⟨e, (liftRoute_bendSubdivision_eq hD e).trans (congrArg BendSegmentCopy.route he)⟩

private theorem bendSubdivision_endpoint_of_contact {D : PeriodicDrawing G}
    (hD : D.HasEndpoints) (hG : D.bendSubdivisionGraph.IsWellFormed)
    (e : D.bendSubdivisionGraph.EdgeCopy) {p : ℝ × ℝ}
    (h : p = realPoint (D.bendSegmentCopy e).start ∨ p = realPoint (D.bendSegmentCopy e).finish) :
    ∃ v, (v = e.source ∨ v = e.target) ∧ v.vertex ∈ D.bendSubdivisionGraph.vertices ∧
      p = realPoint (D.bendSubdivisionDrawing.liftPoint v) := by
  have hends := D.bendSubdivisionDrawing.liftRoute_endpoints D.bendSubdivisionDrawing_endpoints e
  rw [liftRoute_bendSubdivision_eq hD] at hends
  rcases h with h | h
  · exact ⟨e.source, .inl rfl, (e.endpoints_mem hG).1,
      h.trans (congrArg realPoint (Option.some.inj hends.1))⟩
  · exact ⟨e.target, .inr rfl, (e.endpoints_mem hG).2,
      h.trans (congrArg realPoint (Option.some.inj hends.2))⟩

/-- Distinct straight edges of the bend subdivision of a planar drawing meet only at
shared lifted vertices. -/
theorem isSharedEndpoint_bendSubdivision {D : PeriodicDrawing G} (hD : D.IsPlanar)
    (hG : G.IsWellFormed) {e f : D.bendSubdivisionGraph.EdgeCopy} (hne : e ≠ f)
    {p : ℝ × ℝ} (he : p ∈ support (D.bendSubdivisionDrawing.liftRoute e))
    (hf : p ∈ support (D.bendSubdivisionDrawing.liftRoute f)) :
    D.bendSubdivisionDrawing.IsSharedEndpoint e f p := by
  let N := D.bendSubdivisionDrawing
  have hG' := D.bendSubdivisionGraph_wellFormed hG
  have hspec (a : D.bendSubdivisionGraph.EdgeCopy) (ha : p ∈ support (N.liftRoute a)) :
      p ∈ Orthogonal.segment (D.bendSegmentCopy a).start (D.bendSegmentCopy a).finish := by
    rw [liftRoute_bendSubdivision_eq hD.1.endpoints] at ha
    exact mem_support_pair.mp ha
  have hne' : D.bendSegmentCopy e ≠ D.bendSegmentCopy f :=
    fun h => hne (D.bendSegmentCopy_injective h)
  obtain ⟨hpe, hpf⟩ :=
    BendSegmentCopy.endpointContacts_of_planar hD hne' p (hspec e he) (hspec f hf)
  obtain ⟨u, hue, hu, hpu⟩ := bendSubdivision_endpoint_of_contact hD.1.endpoints hG' e hpe
  obtain ⟨v, hvf, hv, hpv⟩ := bendSubdivision_endpoint_of_contact hD.1.endpoints hG' f hpf
  have h := D.liftPoint_bendSubdivision_injOn hD hu hv (realPoint_injective (hpu.symm.trans hpv))
  exact ⟨u, hue, by rwa [h], hpu⟩

/-- Each straight edge of the bend subdivision avoids every lifted vertex except its endpoints. -/
theorem bendSubdivisionDrawing_avoidsVertices {D : PeriodicDrawing G} (hD : D.IsPlanar)
    (hG : G.IsWellFormed) (e : D.bendSubdivisionGraph.EdgeCopy)
    (v : PeriodicGraph.VertexCopy (V ⊕ Bend D) d) (hv : v.vertex ∈ D.bendSubdivisionGraph.vertices)
    (hp : realPoint (D.bendSubdivisionDrawing.liftPoint v) ∈
      support (D.bendSubdivisionDrawing.liftRoute e)) : v = e.source ∨ v = e.target := by
  let N := D.bendSubdivisionDrawing
  have hG' := D.bendSubdivisionGraph_wellFormed hG
  obtain ⟨v | b, z⟩ := v
  · let u : PeriodicGraph.VertexCopy V d := ⟨v, z⟩
    let s := D.bendSegmentCopy e
    let p := realPoint (N.liftPoint ⟨Sum.inl v, z⟩)
    have hpu : p = realPoint (D.liftPoint u) :=
      congrArg realPoint (D.liftPoint_bendSubdivision_original u)
    rw [liftRoute_bendSubdivision_eq hD.1.endpoints] at hp
    have hu : u.vertex ∈ G.vertices := (D.original_mem_bendSubdivisionGraph v).mp hv
    have hu' := hD.1.avoidsVertices s.parent u hu (hpu ▸ s.support_subset_parent hp)
    have hc := s.parentVertex_contact hD.1 hu' hpu (mem_support_pair.mp hp)
    obtain ⟨w, hw, hmem, heq⟩ := bendSubdivision_endpoint_of_contact hD.1.endpoints hG' e hc
    rwa [D.liftPoint_bendSubdivision_injOn hD hv hmem (realPoint_injective heq)]
  · let u : PeriodicGraph.VertexCopy (V ⊕ Bend D) d := ⟨Sum.inr b, z⟩
    let s : BendSegment D := ⟨b.edge, ⟨b.index.val + 1, by have := b.index.isLt; omega⟩⟩
    let t : BendSegmentCopy D := ⟨s, (b.parentEdge z).cell⟩
    obtain ⟨f, hf⟩ := exists_liftRoute_bendSubdivision hD.1.endpoints s t.cell
    have hstart : N.liftPoint u = t.start := b.liftPoint_eq_translate z
    have hf' := (N.liftRoute_endpoints D.bendSubdivisionDrawing_endpoints f).1
    rw [hf] at hf'
    have hus : u = f.source := D.liftPoint_bendSubdivision_injOn hD hv (f.endpoints_mem hG').1
      (hstart.trans (Option.some.inj hf'))
    by_cases hef : e = f
    · exact .inl (hus.trans (congrArg PeriodicGraph.EdgeCopy.source hef.symm))
    have hm : realPoint (N.liftPoint u) ∈ support (N.liftRoute f) := by
      rw [hf, hstart]
      exact .inl ⟨t.start, List.mem_cons_self, rfl⟩
    obtain ⟨w, hw, _, heq⟩ := isSharedEndpoint_bendSubdivision hD hG hef hp hm
    have hmem : w.vertex ∈ D.bendSubdivisionGraph.vertices :=
      hw.elim (fun h => h.symm ▸ (e.endpoints_mem hG').1)
        (fun h => h.symm ▸ (e.endpoints_mem hG').2)
    rwa [D.liftPoint_bendSubdivision_injOn hD hv hmem (realPoint_injective heq)]

/-- Each protoedge of the bend subdivision is a nondegenerate straight segment. -/
theorem bendSubdivisionDrawing_simple {D : PeriodicDrawing G} (hD : D.IsDrawing)
    (i : Fin D.bendSubdivisionGraph.edges.length) :
    ∃ h : 2 ≤ (D.bendSubdivisionDrawing.protoRoute i).length,
      (toPolygonalRoute (D.bendSubdivisionDrawing.protoRoute i) h).IsSimple := by
  let e : D.bendSubdivisionGraph.EdgeCopy := ⟨i, 0⟩
  let s := D.bendSegmentCopy e
  have he := liftRoute_bendSubdivision_eq hD.endpoints e
  simp only [e, liftRoute, cellOffset_zero, translate, add_zero] at he
  change List.map id (D.bendSubdivisionDrawing.protoRoute i) = s.route at he
  rw [List.map_id] at he
  rw [he]
  have hne := complexPoint_injective.ne (s.start_ne_finish hD)
  have hr : toPolygonalRoute [s.start, s.finish] (Nat.le_refl 2) =
      Polygonal.Route.line (complexPoint s.start) (complexPoint s.finish) := by
    unfold toPolygonalRoute Polygonal.Route.line
    congr 1
    funext k
    exact Fin.cases rfl (fun l => Subsingleton.elim (α := Fin 1) l 0 ▸ rfl) k
  exact ⟨Nat.le_refl 2, hr.symm ▸ Polygonal.Route.isSimple_line hne⟩

/-- The ray of a subdivision edge directed away from the chosen lifted incidence. -/
@[expose] def bendSubdivisionRay (D : PeriodicDrawing G)
    (i : PeriodicGraph.Incidence D.bendSubdivisionGraph.EdgeCopy) : StraightRay :=
  let N := D.bendSubdivisionDrawing
  StraightRay.ofDisplacement
    (N.liftPoint (⟨i.edge, !i.atTarget⟩ : PeriodicGraph.Incidence _).vertexCopy -
      N.liftPoint i.vertexCopy)

/-- Translating an incidence by a period preserves its outgoing ray. -/
theorem bendSubdivisionRay_translate (D : PeriodicDrawing G)
    (i : PeriodicGraph.Incidence D.bendSubdivisionGraph.EdgeCopy) (z : Fin d → ℤ) :
    D.bendSubdivisionRay (i.translate z) = D.bendSubdivisionRay i := by
  let N := D.bendSubdivisionDrawing
  let j : PeriodicGraph.Incidence D.bendSubdivisionGraph.EdgeCopy := ⟨i.edge, !i.atTarget⟩
  change StraightRay.ofDisplacement
      (N.liftPoint (j.translate z).vertexCopy - N.liftPoint (i.translate z).vertexCopy) = _
  rw [PeriodicGraph.Incidence.vertexCopy_translate, PeriodicGraph.Incidence.vertexCopy_translate,
    liftPoint_translate, liftPoint_translate, add_sub_add_right_eq_sub]
  rfl

/-- The subdivision's lifted endpoints are the grid endpoints of the represented segment. -/
theorem bendSubdivisionDrawing_segmentEnds {D : PeriodicDrawing G} (hD : D.HasEndpoints)
    (e : D.bendSubdivisionGraph.EdgeCopy) :
    (D.bendSegmentCopy e).start = D.bendSubdivisionDrawing.liftPoint e.source ∧
      (D.bendSegmentCopy e).finish = D.bendSubdivisionDrawing.liftPoint e.target := by
  have he := D.bendSubdivisionDrawing.liftRoute_endpoints D.bendSubdivisionDrawing_endpoints e
  rw [liftRoute_bendSubdivision_eq hD] at he
  exact ⟨Option.some.inj he.1, Option.some.inj he.2⟩

/-- The two lifted endpoints of a subdivision edge occupy distinct points. -/
theorem bendSubdivisionDrawing_liftPoint_ne {D : PeriodicDrawing G} (hD : D.IsDrawing)
    (e : D.bendSubdivisionGraph.EdgeCopy) :
    D.bendSubdivisionDrawing.liftPoint e.source ≠ D.bendSubdivisionDrawing.liftPoint e.target := by
  obtain ⟨hs, ht⟩ := bendSubdivisionDrawing_segmentEnds hD.endpoints e
  rw [← hs, ← ht]
  exact (D.bendSegmentCopy e).start_ne_finish hD

private theorem bendSubdivisionRay_injOn_of_contacts {D : PeriodicDrawing G} (hD : D.IsDrawing)
    (v : PeriodicGraph.VertexCopy (V ⊕ Bend D) d)
    (contacts : ∀ i j : PeriodicGraph.Incidence D.bendSubdivisionGraph.EdgeCopy,
      i.vertexCopy = v → j.vertexCopy = v → i.edge ≠ j.edge →
      let s := D.bendSegmentCopy i.edge
      let t := D.bendSegmentCopy j.edge
      EndpointContacts s.start s.finish t.start t.finish) :
    Set.InjOn D.bendSubdivisionRay {i | i.vertexCopy = v} := by
  let N := D.bendSubdivisionDrawing
  let a (i : PeriodicGraph.Incidence D.bendSubdivisionGraph.EdgeCopy) := N.liftPoint i.vertexCopy
  let b (i : PeriodicGraph.Incidence D.bendSubdivisionGraph.EdgeCopy) :=
    N.liftPoint (⟨i.edge, !i.atTarget⟩ : PeriodicGraph.Incidence _).vertexCopy
  have ray_ne (i : PeriodicGraph.Incidence D.bendSubdivisionGraph.EdgeCopy) : a i ≠ b i := by
    obtain ⟨e, _ | _⟩ := i
    · exact bendSubdivisionDrawing_liftPoint_ne hD e
    · exact (bendSubdivisionDrawing_liftPoint_ne hD e).symm
  intro i hi j hj hkey
  by_contra hij
  have hv : i.vertexCopy = j.vertexCopy := hi.trans hj.symm
  have he : i.edge ≠ j.edge := by
    intro h
    have hb : i.atTarget ≠ j.atTarget := fun hb => by
      cases i; cases j
      exact hij (congrArg₂ PeriodicGraph.Incidence.mk h hb)
    cases hi : i.atTarget <;> cases hj : j.atTarget
    · exact hb (hi.trans hj.symm)
    · exact bendSubdivisionDrawing_liftPoint_ne hD j.edge (congrArg N.liftPoint
        (by simpa [PeriodicGraph.Incidence.vertexCopy, hi, hj, h] using hv))
    · exact bendSubdivisionDrawing_liftPoint_ne hD j.edge (congrArg N.liftPoint
        (by simpa [PeriodicGraph.Incidence.vertexCopy, hi, hj, h] using hv.symm))
    · exact hb (hi.trans hj.symm)
  have hc : EndpointContacts (a i) (b i) (a j) (b j) := by
    have h := contacts i j hi hj he
    dsimp only at h
    obtain ⟨hi₀, hi₁⟩ := bendSubdivisionDrawing_segmentEnds hD.endpoints i.edge
    obtain ⟨hj₀, hj₁⟩ := bendSubdivisionDrawing_segmentEnds hD.endpoints j.edge
    rw [hi₀, hi₁, hj₀, hj₁] at h
    rcases i with ⟨e, _ | _⟩ <;> rcases j with ⟨f, _ | _⟩
    · exact h
    · exact h.reverse_right
    · exact h.reverse_left
    · exact h.reverse_left.reverse_right
  have ha : a i = a j := congrArg N.liftPoint hv
  have hnj := ray_ne j
  change StraightRay.ofDisplacement (b i - a i) = StraightRay.ofDisplacement (b j - a j) at hkey
  rw [← ha] at hc hnj hkey
  exact StraightRay.ne_of_endpointContacts (ray_ne i) hnj hc hkey

/-- Distinct ends at a common lifted vertex of a planar bend subdivision have different rays.
The statement applies to bends whose canonical representatives lie on period seams. -/
theorem bendSubdivisionRay_injOn {D : PeriodicDrawing G} (hD : D.IsPlanar)
    (v : PeriodicGraph.VertexCopy (V ⊕ Bend D) d) :
    Set.InjOn D.bendSubdivisionRay {i | i.vertexCopy = v} :=
  bendSubdivisionRay_injOn_of_contacts hD.1 v fun _ _ _ _ hne =>
    BendSegmentCopy.endpointContacts_of_planar hD (D.bendSegmentCopy_injective.ne hne)

/-- The outward ray of a subdivision protoedge end, evaluated at its base vertex copy. -/
@[expose] def bendSubdivisionProtoRay (D : PeriodicDrawing G)
    (i : PeriodicGraph.Incidence (Fin D.bendSubdivisionGraph.edges.length)) : StraightRay :=
  D.bendSubdivisionRay (D.bendSubdivisionGraph.liftIncidence i 0)

/-- The outgoing ray at every lifted incidence agrees with the protoedge end's ray. -/
theorem bendSubdivisionRay_liftIncidence (D : PeriodicDrawing G)
    (i : PeriodicGraph.Incidence (Fin D.bendSubdivisionGraph.edges.length)) (z : Fin d → ℤ) :
    D.bendSubdivisionRay (D.bendSubdivisionGraph.liftIncidence i z) =
      D.bendSubdivisionProtoRay i := by
  rw [PeriodicGraph.liftIncidence_eq_translate, bendSubdivisionRay_translate]
  rfl

/-- List the protoedge ends at a subdivision vertex by clockwise outgoing ray. -/
@[expose] def bendSubdivisionEndsClockwise [DecidableEq V] (D : PeriodicDrawing G)
    (v : V ⊕ Bend D) :
    List (PeriodicGraph.Incidence (Fin D.bendSubdivisionGraph.edges.length)) :=
  let code := fun i => (D.bendSubdivisionProtoRay i).clockwiseCode
  (D.bendSubdivisionGraph.protoEndsList v).mergeSort fun i j => decide (code i ≤ code j)

/-- The clockwise list contains exactly the incidences at the indicated protovertex. -/
@[simp] theorem mem_bendSubdivisionEndsClockwise [DecidableEq V] {D : PeriodicDrawing G}
    {v : V ⊕ Bend D} {i : PeriodicGraph.Incidence (Fin D.bendSubdivisionGraph.edges.length)} :
    i ∈ D.bendSubdivisionEndsClockwise v ↔ D.bendSubdivisionGraph.protoVertex i = v := by
  rw [bendSubdivisionEndsClockwise, List.mem_mergeSort, PeriodicGraph.mem_protoEndsList]

/-- Each incident end occupies one position in the clockwise list. -/
theorem bendSubdivisionEndsClockwise_length [DecidableEq V] (D : PeriodicDrawing G)
    (v : V ⊕ Bend D) :
    (D.bendSubdivisionEndsClockwise v).length = D.bendSubdivisionGraph.degree v := by
  rw [bendSubdivisionEndsClockwise, List.length_mergeSort, PeriodicGraph.protoEndsList_length]

private theorem bendSubdivisionEndsClockwise_nodup [DecidableEq V] (D : PeriodicDrawing G)
    (v : V ⊕ Bend D) : (D.bendSubdivisionEndsClockwise v).Nodup :=
  (List.mergeSort_perm _ _).nodup_iff.mpr (D.bendSubdivisionGraph.protoEndsList_nodup v)

/-- Planarity makes the clockwise order strict, including at inserted seam vertices. -/
theorem bendSubdivisionEndsClockwise_ordered [DecidableEq V] {D : PeriodicDrawing G}
    (hD : D.IsPlanar) (v : V ⊕ Bend D) :
    (D.bendSubdivisionEndsClockwise v).Pairwise fun i j =>
      (D.bendSubdivisionProtoRay i).clockwiseCode <
        (D.bendSubdivisionProtoRay j).clockwiseCode := by
  let H := D.bendSubdivisionGraph
  let code := fun i => (D.bendSubdivisionProtoRay i).clockwiseCode
  have hle : (D.bendSubdivisionEndsClockwise v).Pairwise (fun i j => code i ≤ code j) := by
    simpa only [bendSubdivisionEndsClockwise, decide_eq_true_eq, code] using
      List.pairwise_mergeSort (le := fun i j => decide (code i ≤ code j))
        (by
          simp only [decide_eq_true_eq]
          exact fun _ _ _ => le_trans)
        (by
          simp only [Bool.or_eq_true, decide_eq_true_eq]
          exact fun _ _ => le_total _ _)
        (H.protoEndsList v)
  have hn := D.bendSubdivisionEndsClockwise_nodup v
  change (D.bendSubdivisionEndsClockwise v).Pairwise (· ≠ ·) at hn
  rw [List.pairwise_iff_getElem] at hle hn ⊢
  intro i j hi hj hij
  apply lt_of_le_of_ne (hle i j hi hj hij)
  intro he
  let a := (D.bendSubdivisionEndsClockwise v)[i]
  let b := (D.bendSubdivisionEndsClockwise v)[j]
  have ha : H.protoVertex a = v := mem_bendSubdivisionEndsClockwise.mp (List.getElem_mem hi)
  have hb : H.protoVertex b = v := mem_bendSubdivisionEndsClockwise.mp (List.getElem_mem hj)
  have h' := H.liftIncidence_vertexCopy a 0
  have h'' := H.liftIncidence_vertexCopy b 0
  rw [ha] at h'
  rw [hb] at h''
  have hs := bendSubdivisionRay_injOn hD ⟨v, 0⟩ h' h''
    (StraightRay.clockwiseCode_injective he)
  exact hn i j hi hj hij
    (congrArg (fun k : PeriodicGraph.Incidence H.EdgeCopy =>
      (⟨k.edge.index, k.atTarget⟩ : PeriodicGraph.Incidence (Fin H.edges.length))) hs)

private theorem Bend.clockwise_length [DecidableEq V] {D : PeriodicDrawing G} (b : Bend D) :
    (D.bendSubdivisionEndsClockwise (Sum.inr b)).length = 2 := by
  rw [bendSubdivisionEndsClockwise_length, b.subdivision_degree_eq_two]

/-- One of the two actual outgoing rays at a bend, indexed in clockwise order. -/
@[expose] def Bend.clockwiseRay [DecidableEq V] {D : PeriodicDrawing G} (b : Bend D)
    (second : Bool) : StraightRay :=
  D.bendSubdivisionProtoRay ((D.bendSubdivisionEndsClockwise (Sum.inr b))[second.toNat]'(by
    rw [b.clockwise_length]
    cases second <;> decide))

/-- The position of an actual bend incidence in its two-element clockwise list. -/
@[expose] def Bend.clockwiseSlot [DecidableEq V] {D : PeriodicDrawing G} (b : Bend D)
    (i : D.bendSubdivisionGraph.ProtoEnds (Sum.inr b)) : Bool :=
  decide ((D.bendSubdivisionEndsClockwise (Sum.inr b)).idxOf i.val = 1)

private theorem Bend.clockwiseSlot_toNat [DecidableEq V] {D : PeriodicDrawing G} (b : Bend D)
    (i : D.bendSubdivisionGraph.ProtoEnds (Sum.inr b)) :
    (b.clockwiseSlot i).toNat = (D.bendSubdivisionEndsClockwise (Sum.inr b)).idxOf i.val := by
  have hm := mem_bendSubdivisionEndsClockwise.mpr i.property
  have hlt := List.idxOf_lt_length_iff.mpr hm
  rw [b.clockwise_length] at hlt
  by_cases he : (D.bendSubdivisionEndsClockwise (Sum.inr b)).idxOf i.val = 1
  · simp [clockwiseSlot, he]
  · have hz : (D.bendSubdivisionEndsClockwise (Sum.inr b)).idxOf i.val = 0 := by omega
    simp [clockwiseSlot, hz]

/-- The two slots distinguish the actual protoedge ends at a bend. -/
theorem Bend.clockwiseSlot_injective [DecidableEq V] {D : PeriodicDrawing G} (b : Bend D) :
    Function.Injective b.clockwiseSlot := by
  intro i j h
  have hi := mem_bendSubdivisionEndsClockwise.mpr i.property
  apply Subtype.ext
  apply (List.idxOf_inj hi).mp
  simpa only [b.clockwiseSlot_toNat] using congrArg Bool.toNat h

/-- The ray selected by an incidence's clockwise slot is the ray of that incidence. -/
theorem Bend.clockwiseRay_slot [DecidableEq V] {D : PeriodicDrawing G} (b : Bend D)
    (i : D.bendSubdivisionGraph.ProtoEnds (Sum.inr b)) :
    b.clockwiseRay (b.clockwiseSlot i) = D.bendSubdivisionProtoRay i.val := by
  unfold clockwiseRay
  have hi := mem_bendSubdivisionEndsClockwise.mpr i.property
  have h := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hi)
  exact congrArg D.bendSubdivisionProtoRay (by simpa only [b.clockwiseSlot_toNat] using h)

/-- The sign-preserving profile assigned to the two actual rays at an inserted bend. -/
@[expose] def Bend.fanProfile [DecidableEq V] {D : PeriodicDrawing G}
    (b : Bend D) : BendFan.Profile :=
  BendFan.Profile.ofRays (b.clockwiseRay false) (b.clockwiseRay true)

private theorem Bend.liftIncidence_parent {D : PeriodicDrawing G} (b : Bend D)
    {i : PeriodicGraph.Incidence (Fin D.bendSubdivisionGraph.edges.length)}
    (hi : D.bendSubdivisionGraph.protoVertex i = Sum.inr b) (z : Fin d → ℤ) :
    (D.bendSegmentCopy (D.bendSubdivisionGraph.liftIncidence i z).edge).parent =
      b.parentEdge z := by
  let s := D.bendSegmentAt i.edge
  obtain ⟨he, hj⟩ := D.bendIncidence_spec hi
  change s.edge = b.edge at he
  change (s.endIndex i.atTarget).val = b.index.val + 1 at hj
  have hlast : b.index.val + 1 + 1 ≠ (D.protoRoute b.edge).length := by
    have := b.index.isLt
    omega
  have hc : (D.bendOccurrence s.edge (s.endIndex i.atTarget)).cell = D.cellIndex b.point := by
    simp only [bendOccurrence, he, hj, Nat.add_one_ne_zero, hlast, dite_false, Bend.point]
  rcases i with ⟨i, _ | _⟩
  · change PeriodicGraph.EdgeCopy.mk s.edge (z - s.source.cell) = b.parentEdge z
    exact congrArg₂ PeriodicGraph.EdgeCopy.mk he (congrArg (z - ·) hc)
  · change PeriodicGraph.EdgeCopy.mk s.edge
      (z - (D.bendSubdivisionGraph.edges.get i).offset - s.source.cell) = b.parentEdge z
    rw [D.bendSegmentAt_record]
    change PeriodicGraph.EdgeCopy.mk s.edge
      (z - (s.target.cell - s.source.cell) - s.source.cell) = b.parentEdge z
    rw [sub_sub, sub_add_cancel]
    exact congrArg₂ PeriodicGraph.EdgeCopy.mk he (congrArg (z - ·) hc)

private theorem Bend.lifted_parent {D : PeriodicDrawing G} (b : Bend D) (z : Fin d → ℤ)
    (i : PeriodicGraph.Incidence D.bendSubdivisionGraph.EdgeCopy)
    (hi : i.vertexCopy = ⟨Sum.inr b, z⟩) : (D.bendSegmentCopy i.edge).parent = b.parentEdge z := by
  let H := D.bendSubdivisionGraph
  let j := (H.incidenceEquiv ⟨Sum.inr b, z⟩).symm ⟨i, hi⟩
  have he : H.liftIncidence j.val z = i :=
    congrArg Subtype.val ((H.incidenceEquiv ⟨Sum.inr b, z⟩).apply_symm_apply ⟨i, hi⟩)
  rw [← he]
  exact b.liftIncidence_parent j.property z

/-- Simplicity of the parent route makes both rays at an inserted bend distinct,
so they determine a valid fan profile. -/
theorem Bend.fanProfile_valid [DecidableEq V] {D : PeriodicDrawing G} (b : Bend D)
    (hD : D.IsDrawing) : b.fanProfile.Valid := by
  let H := D.bendSubdivisionGraph
  let ends := D.bendSubdivisionEndsClockwise (Sum.inr b)
  have hlen : ends.length = 2 := b.clockwise_length
  have hi : 0 < ends.length := by omega
  have hj : 1 < ends.length := by omega
  let i := ends[0]
  let j := ends[1]
  have hv (n : Fin ends.length) : H.protoVertex ends[n.val] = Sum.inr b :=
    mem_bendSubdivisionEndsClockwise.mp (List.getElem_mem n.isLt)
  have hvi : (H.liftIncidence i 0).vertexCopy = ⟨Sum.inr b, 0⟩ := by
    rw [H.liftIncidence_vertexCopy, hv ⟨0, hi⟩]
  have hvj : (H.liftIncidence j 0).vertexCopy = ⟨Sum.inr b, 0⟩ := by
    rw [H.liftIncidence_vertexCopy, hv ⟨1, hj⟩]
  have hInj := bendSubdivisionRay_injOn_of_contacts hD ⟨Sum.inr b, 0⟩
    (fun a c ha hc hne => BendSegmentCopy.endpointContacts_same_parent hD
      ((b.lifted_parent 0 a ha).trans (b.lifted_parent 0 c hc).symm)
      (D.bendSegmentCopy_injective.ne hne))
  apply BendFan.Profile.ofRays_valid
  intro he
  have hij := hInj hvi hvj he
  have hn := D.bendSubdivisionEndsClockwise_nodup (Sum.inr b)
  exact (by decide : (0 : ℕ) ≠ 1)
    (hn.getElem_inj_iff.mp (congrArg (fun l : PeriodicGraph.Incidence H.EdgeCopy =>
      (⟨l.edge.index, l.atTarget⟩ : PeriodicGraph.Incidence (Fin H.edges.length))) hij))

/-- The local orthogonal connector for one of the clockwise ends at an inserted bend. -/
@[expose] def Bend.fanRoute [DecidableEq V] {D : PeriodicDrawing G} (b : Bend D)
    (second : Bool) : Route :=
  b.fanProfile.route (BendFan.Profile.slot (b.clockwiseRay false) (b.clockwiseRay true) second)

/-- The two connectors of an inserted bend meet only at that bend's local center. -/
theorem Bend.fanRoutes_contact [DecidableEq V] {D : PeriodicDrawing G} (b : Bend D)
    (hD : D.IsDrawing) {p : ℝ × ℝ}
    (h₀ : p ∈ support (b.fanRoute false)) (h₁ : p ∈ support (b.fanRoute true)) :
    p = realPoint 0 := by
  let a := b.clockwiseRay false
  let c := b.clockwiseRay true
  change p ∈ support (b.fanProfile.route (BendFan.Profile.slot a c false)) at h₀
  change p ∈ support (b.fanProfile.route (BendFan.Profile.slot a c true)) at h₁
  rw [BendFan.Profile.slot_true] at h₁
  cases h : BendFan.Profile.slot a c false
  · exact BendFan.Profile.routes_contact (b.fanProfile_valid hD)
      (by simpa only [h] using h₀) (by simpa only [h, Bool.not_false] using h₁)
  · exact BendFan.Profile.routes_contact (b.fanProfile_valid hD)
      (by simpa only [h, Bool.not_true] using h₁) (by simpa only [h] using h₀)

/-- The rectangle anchor profile determined by the outgoing rays at a subdivision vertex. -/
@[expose] def bendSubdivisionAnchors [DecidableEq V] (D : PeriodicDrawing G) (v : V ⊕ Bend D) :
    RectangleAnchors :=
  RectangleAnchors.ofRays ((D.bendSubdivisionEndsClockwise v).map D.bendSubdivisionProtoRay)

/-- The anchors are on the sides of the corresponding rays in the clockwise incidence order. -/
theorem bendSubdivisionAnchors_sides [DecidableEq V] {D : PeriodicDrawing G} (hD : D.IsPlanar)
    {v : V ⊕ Bend D} (hdegree : D.bendSubdivisionGraph.degree v ≤ 4) :
    (D.bendSubdivisionAnchors v).points.map RectangleAnchors.sideOfPoint =
      (D.bendSubdivisionEndsClockwise v).map
        (fun i => (D.bendSubdivisionProtoRay i).boundarySide) := by
  rw [RectangleAnchors.points_sides, bendSubdivisionAnchors, RectangleAnchors.ofRays_sides,
    List.map_map, Function.comp_def]
  · rw [List.length_map, bendSubdivisionEndsClockwise_length]
    exact hdegree
  · exact List.pairwise_map.mpr (bendSubdivisionEndsClockwise_ordered hD v)

/-- A subdivision vertex of degree at most four has one rectangle anchor per incidence. -/
theorem bendSubdivisionAnchors_length [DecidableEq V] {D : PeriodicDrawing G} (hD : D.IsPlanar)
    {v : V ⊕ Bend D} (hdegree : D.bendSubdivisionGraph.degree v ≤ 4) :
    (D.bendSubdivisionAnchors v).points.length = D.bendSubdivisionGraph.degree v := by
  simpa only [List.length_map, bendSubdivisionEndsClockwise_length] using
    congrArg List.length (bendSubdivisionAnchors_sides hD hdegree)

/-- The clockwise slot of a specific incident protoedge end at a vertex of degree at most four. -/
@[expose] def bendSubdivisionAnchorIndex [DecidableEq V] (D : PeriodicDrawing G)
    {v : V ⊕ Bend D} (hdegree : D.bendSubdivisionGraph.degree v ≤ 4)
    (i : D.bendSubdivisionGraph.ProtoEnds v) : Fin 4 :=
  ⟨(D.bendSubdivisionEndsClockwise v).idxOf i.val,
    (List.idxOf_lt_length_iff.mpr (mem_bendSubdivisionEndsClockwise.mpr i.property)).trans_le
      (by rwa [bendSubdivisionEndsClockwise_length])⟩

/-- The rectangle connector for an incident end of a subdivision vertex. -/
@[expose] def bendSubdivisionRectangleRoute [DecidableEq V] (D : PeriodicDrawing G) {v : V ⊕ Bend D}
    (hdegree : D.bendSubdivisionGraph.degree v ≤ 4)
    (i : D.bendSubdivisionGraph.ProtoEnds v) : Route :=
  (D.bendSubdivisionAnchors v).route (D.bendSubdivisionAnchorIndex hdegree i)

/-- The slot of an incident end is occupied in the vertex's rectangle anchor profile. -/
theorem bendSubdivisionAnchorIndex_lt [DecidableEq V] {D : PeriodicDrawing G}
    (hD : D.IsPlanar) {v : V ⊕ Bend D}
    (hdegree : D.bendSubdivisionGraph.degree v ≤ 4) (i : D.bendSubdivisionGraph.ProtoEnds v) :
    (D.bendSubdivisionAnchorIndex hdegree i).val < (D.bendSubdivisionAnchors v).points.length := by
  rw [bendSubdivisionAnchors_length hD hdegree, ← bendSubdivisionEndsClockwise_length]
  exact List.idxOf_lt_length_iff.mpr (mem_bendSubdivisionEndsClockwise.mpr i.property)

/-- Each rectangle connector starts at the center and reaches the anchor of its own incidence. -/
theorem bendSubdivisionRectangleRoute_endpoints [DecidableEq V] {D : PeriodicDrawing G}
    (hD : D.IsPlanar) {v : V ⊕ Bend D}
    (hdegree : D.bendSubdivisionGraph.degree v ≤ 4) (i : D.bendSubdivisionGraph.ProtoEnds v) :
    (D.bendSubdivisionRectangleRoute hdegree i).head? = some 0 ∧
      (D.bendSubdivisionRectangleRoute hdegree i).getLast? =
        (D.bendSubdivisionAnchors v).points[(D.bendSubdivisionAnchorIndex hdegree i).val]? := by
  have hi := bendSubdivisionAnchorIndex_lt hD hdegree i
  have hA : (D.bendSubdivisionAnchors v).points.length ≤ 4 := by
    rwa [bendSubdivisionAnchors_length hD hdegree]
  exact ⟨RectangleAnchors.route_head _ _, (RectangleAnchors.route_last hA _ hi).trans
    (List.getElem?_eq_getElem hi).symm⟩

/-- Rectangle connectors for distinct incidence slots meet only at their common vertex. -/
theorem bendSubdivisionRectangleRoute_contact [DecidableEq V] {D : PeriodicDrawing G}
    (hD : D.IsPlanar) {v : V ⊕ Bend D}
    (hdegree : D.bendSubdivisionGraph.degree v ≤ 4) {i j : D.bendSubdivisionGraph.ProtoEnds v}
    (hij : i ≠ j) {p : ℝ × ℝ} (hi : p ∈ support (D.bendSubdivisionRectangleRoute hdegree i))
    (hj : p ∈ support (D.bendSubdivisionRectangleRoute hdegree j)) : p = realPoint 0 := by
  have hA : (D.bendSubdivisionAnchors v).points.length ≤ 4 := by
    rwa [bendSubdivisionAnchors_length hD hdegree]
  have hne : D.bendSubdivisionAnchorIndex hdegree i ≠ D.bendSubdivisionAnchorIndex hdegree j := by
    intro he
    have hm : i.val ∈ D.bendSubdivisionEndsClockwise v :=
      mem_bendSubdivisionEndsClockwise.mpr i.property
    exact hij (Subtype.ext ((List.idxOf_inj hm).mp (congrArg Fin.val he)))
  exact RectangleAnchors.route_pair_contact hA (bendSubdivisionAnchorIndex_lt hD hdegree i)
    (bendSubdivisionAnchorIndex_lt hD hdegree j) hne hi hj

end Cslib.Orthogonal.PeriodicDrawing
