/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Geometry.Orthogonal.PeriodicDrawing
import CslibFrontier.Foundations.Data.List.ConsecutivePairs
import CslibFrontier.Foundations.Geometry.Orthogonal.CrossingPoint

/-!
# Enumerating ordered periodic crossing orbits

Fix the order of the two crossing edges. Each translation orbit has a unique representative
whose first edge starts in cell zero. In a local drawing the second edge's source cell is
in the finite contact box. For each such pair, integer segment intersection tests enumerate
its transverse crossings. Reversing the order of the two edges gives the opposite ordering
of the crossing.
-/

public section

namespace Cslib.Orthogonal.PeriodicDrawing

variable {V : Type*} {d : ℕ} {G : PeriodicGraph V d}

/-- A proper crossing between two segment interiors of lifted routes. -/
@[expose] def CrossesAt (D : PeriodicDrawing G) (e f : G.EdgeCopy) (p : ℝ × ℝ) : Prop :=
  ∃ a ∈ (D.liftRoute e).consecutivePairs, ∃ b ∈ (D.liftRoute f).consecutivePairs,
    Transverse a.1 a.2 b.1 b.2 p

/-- A valid periodic drawing with only shared endpoints or proper orthogonal crossings
as contacts. Three distinct lifted edges can meet only at a shared endpoint. -/
structure IsOrthocrossing (D : PeriodicDrawing G) : Prop where
  /-- The placements and individual routes form a valid drawing. -/
  drawing : D.IsDrawing
  /-- Every contact between different edges is a shared endpoint or a proper crossing. -/
  contact : ∀ e f : G.EdgeCopy, e ≠ f → ∀ p ∈ support (D.liftRoute e), p ∈ support (D.liftRoute f) →
    D.IsSharedEndpoint e f p ∨ D.CrossesAt e f p
  /-- When three different edges meet, the point is a shared endpoint of the first two. -/
  triple_contact : ∀ e f g : G.EdgeCopy, e ≠ f → e ≠ g → f ≠ g →
    ∀ p ∈ support (D.liftRoute e), p ∈ support (D.liftRoute f) → p ∈ support (D.liftRoute g) →
      D.IsSharedEndpoint e f p

private theorem CrossesAt.translate {D : PeriodicDrawing G} {e f : G.EdgeCopy} {p : ℝ × ℝ}
    (h : D.CrossesAt e f p) (z : Fin d → ℤ) :
    D.CrossesAt (e.translate z) (f.translate z) (p + realPoint (D.cellOffset z)) := by
  obtain ⟨a, ha, b, hb, ht⟩ := h
  let v := D.cellOffset z
  refine ⟨(a.1 + v, a.2 + v), ?_, (b.1 + v, b.2 + v), ?_, ht.translate v⟩
  · rw [D.liftRoute_translate, Orthogonal.translate, List.consecutivePairs_map]
    exact List.mem_map_of_mem ha
  · rw [D.liftRoute_translate, Orthogonal.translate, List.consecutivePairs_map]
    exact List.mem_map_of_mem hb

/-- The first edge is anchored in cell zero. The second edge and crossing point use that
same origin, so all four fields are invariant under a common translation of the drawing. -/
structure OrderedCrossing (G : PeriodicGraph V d) where
  /-- Protoedge index of the first route. -/
  first : Fin G.edges.length
  /-- Protoedge index of the second route. -/
  second : Fin G.edges.length
  /-- Source cell of the second route relative to the first. -/
  offset : Fin d → ℤ
  /-- Crossing point measured from the source cell of the first route. -/
  point : Point

instance : DecidableEq (OrderedCrossing G) :=
  fun c e => decidable_of_iff
    (c.first = e.first ∧ c.second = e.second ∧ c.offset = e.offset ∧ c.point = e.point) (by
      cases c
      cases e
      simp)

private def crossingPoints (r s : Route) : Finset Point :=
  (r.consecutivePairs.flatMap fun a =>
    s.consecutivePairs.filterMap fun b => crossingPoint a.1 a.2 b.1 b.2).toFinset

private theorem mem_crossingPoints_iff {r s : Route} {p : Point} :
    p ∈ crossingPoints r s ↔ ∃ a ∈ r.consecutivePairs, ∃ b ∈ s.consecutivePairs,
      Transverse a.1 a.2 b.1 b.2 (realPoint p) := by
  simp only [crossingPoints, List.mem_toFinset, List.mem_flatMap, List.mem_filterMap,
    crossingPoint_eq_some_iff]

/-- Enumerate the transverse crossings of distinct ordered edge copies with relative
offset in the finite contact box. This covers every ordered translation orbit of crossings
in a local drawing with at most two period dimensions. -/
def orderedCrossings (D : PeriodicDrawing G) : Finset (OrderedCrossing G) :=
  Finset.univ.biUnion fun i => Finset.univ.biUnion fun j =>
    (contactOffsets d).biUnion fun z =>
      if (⟨i, 0⟩ : G.EdgeCopy) = ⟨j, z⟩ then ∅ else
        (crossingPoints (D.liftRoute ⟨i, 0⟩) (D.liftRoute ⟨j, z⟩)).image
          (OrderedCrossing.mk i j z)

/-- The enumeration includes exactly the crossings of distinct edge copies in the finite
contact box. -/
theorem mem_orderedCrossings_iff {D : PeriodicDrawing G} {c : OrderedCrossing G} :
    c ∈ D.orderedCrossings ↔
      c.offset ∈ contactOffsets d ∧ (⟨c.first, 0⟩ : G.EdgeCopy) ≠ ⟨c.second, c.offset⟩ ∧
        D.CrossesAt ⟨c.first, 0⟩ ⟨c.second, c.offset⟩ (realPoint c.point) := by
  simp only [orderedCrossings, Finset.mem_biUnion, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, j, z, hz, hc⟩
    split_ifs at hc with he
    · exact (Finset.notMem_empty _ hc).elim
    · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hc
      exact ⟨hz, he, mem_crossingPoints_iff.mp hp⟩
  · rintro ⟨hz, he, hc⟩
    refine ⟨c.first, c.second, c.offset, hz, ?_⟩
    rw [ite_eq_right he]
    exact Finset.mem_image.mpr ⟨c.point, mem_crossingPoints_iff.mpr hc, by cases c; rfl⟩

/-- Every ordered pair of distinct intersecting edge copies that crosses transversely
appears in the enumeration of its local drawing. The representative is obtained by
shifting the source cell of the first edge to cell zero. -/
theorem exists_orderedCrossing_of_crossesAt {D : PeriodicDrawing G}
    (hd : d ≤ 2) (hlocal : D.IsLocal) {e f : G.EdgeCopy} {p : ℝ × ℝ}
    (hef : e ≠ f) (hcross : D.CrossesAt e f p) :
    ∃ c ∈ D.orderedCrossings, c.first = e.index ∧ c.second = f.index ∧
      c.offset = f.cell - e.cell ∧
      p + realPoint (D.cellOffset (-e.cell)) = realPoint c.point := by
  have hshift := hcross.translate (-e.cell)
  obtain ⟨a, ha, b, hb, ht⟩ := hcross
  have hm := ht.mem_segments
  have hne : a.1 ≠ a.2 := by
    intro h
    rcases ht with ⟨_, _, _, hlo, hhi, _, _⟩ | ⟨_, _, _, _, _, hlo, hhi⟩ <;>
      simp only [h, min_self, max_self] at hlo hhi <;> omega
  have hsize := hlocal.gridSize_pos_of_mem_support_ne (e := e)
    (Or.inl ⟨a.1, List.fst_mem_of_mem_consecutivePairs ha, rfl⟩)
    (Or.inl ⟨a.2, List.snd_mem_of_mem_consecutivePairs ha, rfl⟩)
    (fun h => hne (realPoint_injective h))
  have hz := D.offset_mem_contactOffsets_of_intersect hlocal hd hsize
    (Or.inr ⟨a, ha, hm.1⟩) (Or.inr ⟨b, hb, hm.2⟩)
  have he₀ : e.translate (-e.cell) = ⟨e.index, 0⟩ := by
    cases e
    simp [PeriodicGraph.EdgeCopy.translate]
  have hf₀ : f.translate (-e.cell) = ⟨f.index, f.cell - e.cell⟩ := by
    simp only [PeriodicGraph.EdgeCopy.translate, sub_eq_add_neg]
  have hne : e.translate (-e.cell) ≠ f.translate (-e.cell) := by
    intro h
    apply hef
    have h' := congrArg (PeriodicGraph.EdgeCopy.translate (-(-e.cell))) h
    simpa only [PeriodicGraph.EdgeCopy.translate_neg_translate] using h'
  rw [he₀, hf₀] at hshift hne
  obtain ⟨a', ha', b', hb', ht'⟩ := hshift
  obtain ⟨q, _, hq⟩ := transverse_iff_crossingPoint.mp ht'
  refine ⟨⟨e.index, f.index, f.cell - e.cell, q⟩, mem_orderedCrossings_iff.mpr ?_,
    rfl, rfl, rfl, hq⟩
  exact ⟨hz, hne, a', ha', b', hb', hq ▸ ht'⟩

private def crossingGraph : PeriodicGraph Nat 1 :=
  ⟨[0, 1, 2, 3], [⟨0, 1, fun _ => 1⟩, ⟨2, 3, 0⟩]⟩

private def seamCrossingDrawing : PeriodicDrawing crossingGraph where
  gridSize := 4
  vertexPosition v := if v = 0 then (3, 2) else if v = 1 then (2, 2)
    else if v = 2 then (1, 1) else (1, 3)
  protoRoute i := if i.val = 0 then [(3, 2), (6, 2)] else [(1, 1), (1, 3)]

private example :
    (⟨⟨0, by decide⟩, ⟨1, by decide⟩, fun _ => 1, (5, 2)⟩ : OrderedCrossing crossingGraph) ∈
      seamCrossingDrawing.orderedCrossings := by
  have hz : (fun _ : Fin 1 => (1 : ℤ)) ∈ contactOffsets 1 := by
    apply mem_contactOffsets_iff.mpr
    intro _
    exact (by decide : (1 : ℤ).natAbs ≤ 3)
  refine mem_orderedCrossings_iff.mpr ⟨hz, ?_, ?_⟩
  · intro h
    have hi := congrArg (fun e : crossingGraph.EdgeCopy => e.index.val) h
    cases hi
  · refine ⟨((3, 2), (6, 2)), ?_, ((5, 1), (5, 3)), ?_, ?_⟩
    · change ((3, 2), (6, 2)) ∈
        (Orthogonal.translate (seamCrossingDrawing.cellOffset 0) [(3, 2), (6, 2)]).consecutivePairs
      rw [cellOffset_zero]
      exact List.mem_cons_self
    · change ((5, 1), (5, 3)) ∈
        (Orthogonal.translate (seamCrossingDrawing.cellOffset (fun _ => 1))
          [(1, 1), (1, 3)]).consecutivePairs
      rw [cellOffset_one]
      exact List.mem_cons_self
    · exact Or.inl ⟨rfl, rfl, rfl, by decide, by decide, by decide, by decide⟩

end Cslib.Orthogonal.PeriodicDrawing
