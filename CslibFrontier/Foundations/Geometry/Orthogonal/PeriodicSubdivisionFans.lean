/-
Copyright (c) 2026 lean-trominoes contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean-trominoes contributors, Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Geometry.Orthogonal.PeriodicBendSubdivision
public import CslibFrontier.Foundations.Geometry.Orthogonal.SegmentRasterization
public import CslibFrontier.Foundations.Geometry.Orthogonal.Trim
import CslibFrontier.Foundations.Geometry.Orthogonal.Clearance
import CslibFrontier.Foundations.Geometry.Orthogonal.SegmentClearance
import Mathlib.Tactic.Linarith

/-!
# Fans and anchors for the periodic bend subdivision

Original vertices use rectangle connectors and inserted bends use sign-preserving connectors.
Both are chosen by the actual protoedge end and have a common bound on their extent. Lifting
places the connector at the scaled vertex copy, giving the anchors for the incident edge cores.

## Main definitions

* `bendSubdivisionFanRoute` chooses a connector for a protoedge end.
* `bendSubdivisionLiftedFan` places the connector at a lifted incidence.
* `bendSubdivisionRasterCore` rasterizes the edge between its lifted anchors.

## Main results

* `bendSubdivisionFanRoute_contact` separates the connectors outside their common center.
* `bendSubdivisionLiftedAnchor_offset` bounds the displacement of a fan port from its vertex.
* `bendSubdivisionRasterCore_translate` proves that rasterization respects period shifts.
* `bendSubdivisionRasterCore_disjoint`, `bendSubdivisionLiftedFan_disjoint`, and
  `bendSubdivisionRasterCore_disjointFan` separate pieces at unrelated edges and vertices.
* `bendSubdivisionRasterCore_disjoint_of_ne` separates distinct raster cores, including
  at a shared vertex.
* `bendSubdivisionRasterCore_fanContact` identifies every core–fan contact as the anchor
  at one of the core's own incidences.

## References

The fan construction follows `PeriodicGridDrawingRawBendFanAssignment` and
`PeriodicGridDrawingRawBendFanGeometry`. The core–fan contact proof follows the horizontal
and vertical cases in `PeriodicGridDrawingRawBendIncidentFanContacts` and
`PeriodicGridDrawingRawBendIncidentVerticalFanContacts`. These modules are in the
lean-trominoes companion at revision `96661a4d0aec857da619478f5f6ac0e3b4011f9c`.
-/

public section

namespace Cslib.Orthogonal.PeriodicDrawing

variable {V : Type*} {d : ℕ} {G : PeriodicGraph V d} [DecidableEq V]

/-- The local connector associated with an actual incidence of the bend subdivision. -/
@[expose] def bendSubdivisionFanRoute (D : PeriodicDrawing G) {v : V ⊕ Bend D} :
    D.bendSubdivisionGraph.degree v ≤ 4 → D.bendSubdivisionGraph.ProtoEnds v → Route :=
  match v with
  | Sum.inl _ => fun h i => D.bendSubdivisionRectangleRoute h i
  | Sum.inr b => fun _ i => b.fanRoute (b.clockwiseSlot i)

/-- The outer endpoint of a local fan connector. -/
@[expose] def bendSubdivisionFanAnchor (D : PeriodicDrawing G) {v : V ⊕ Bend D}
    (h : D.bendSubdivisionGraph.degree v ≤ 4) (i : D.bendSubdivisionGraph.ProtoEnds v) : Point :=
  (D.bendSubdivisionFanRoute h i).getLast?.getD 0

/-- A local connector joins the origin to its incidence's fan anchor. -/
theorem bendSubdivisionFanRoute_endpoints (D : PeriodicDrawing G) {v : V ⊕ Bend D}
    (h : D.bendSubdivisionGraph.degree v ≤ 4) (i : D.bendSubdivisionGraph.ProtoEnds v) :
    (D.bendSubdivisionFanRoute h i).head? = some 0 ∧
      (D.bendSubdivisionFanRoute h i).getLast? = some (D.bendSubdivisionFanAnchor h i) := by
  have hh : (D.bendSubdivisionFanRoute h i).head? = some 0 := by
    cases v with
    | inl v => exact RectangleAnchors.route_head _ _
    | inr b => exact (BendFan.Profile.endpoints _ _).1
  have hn : D.bendSubdivisionFanRoute h i ≠ [] := fun he => by
    simp only [he, List.head?_nil, reduceCtorEq] at hh
  exact ⟨hh, by
    simp only [bendSubdivisionFanAnchor, List.getLast?_eq_getLast_of_ne_nil hn, Option.getD_some]⟩

private theorem bendSubdivisionFanAnchor_rectangle_point {D : PeriodicDrawing G}
    (hD : D.IsPlanar) {v : V} (h : D.bendSubdivisionGraph.degree (Sum.inl v) ≤ 4)
    (i : D.bendSubdivisionGraph.ProtoEnds (Sum.inl v)) :
    (D.bendSubdivisionAnchors (Sum.inl v)).points[
      (D.bendSubdivisionEndsClockwise (Sum.inl v)).idxOf i.val]? =
      some (D.bendSubdivisionFanAnchor h i) :=
  (bendSubdivisionRectangleRoute_endpoints hD h i).2.symm.trans
    (D.bendSubdivisionFanRoute_endpoints h i).2

private theorem bendSubdivisionFanAnchor_bend_port {D : PeriodicDrawing G} {b : Bend D}
    (h : D.bendSubdivisionGraph.degree (Sum.inr b) ≤ 4)
    (i : D.bendSubdivisionGraph.ProtoEnds (Sum.inr b)) :
    D.bendSubdivisionFanAnchor h i = b.fanProfile.port
      (BendFan.Profile.slot (b.clockwiseRay false) (b.clockwiseRay true) (b.clockwiseSlot i)) :=
  Option.some.inj ((D.bendSubdivisionFanRoute_endpoints h i).2.symm.trans
    (BendFan.Profile.endpoints _ _).2)

/-- The ray of a subdivision incidence selects the side of its fan anchor.
A vertical ray selects the midpoint of the corresponding horizontal side. -/
theorem bendSubdivisionFanAnchor_side {D : PeriodicDrawing G} (hD : D.IsPlanar)
    {v : V ⊕ Bend D} (h : D.bendSubdivisionGraph.degree v ≤ 4)
    (i : D.bendSubdivisionGraph.ProtoEnds v) :
    let p := D.bendSubdivisionFanAnchor h i
    match D.bendSubdivisionProtoRay i.val with
    | .right _ => p.1 = 5
    | .left _ => p.1 = -5
    | .up => p = (0, 10)
    | .down => p = (0, -10) := by
  let p := D.bendSubdivisionFanAnchor h i
  cases v with
  | inl v =>
    let ends := D.bendSubdivisionEndsClockwise (Sum.inl v)
    let n := ends.idxOf i.val
    let A := D.bendSubdivisionAnchors (Sum.inl v)
    have hp : A.points[n]? = some p := bendSubdivisionFanAnchor_rectangle_point hD h i
    have hn : n < ends.length :=
      List.idxOf_lt_length_iff.mpr (mem_bendSubdivisionEndsClockwise.mpr i.property)
    have hget : ends[n]? = some i.val :=
      (List.getElem?_eq_getElem hn).trans (congrArg some (List.getElem_idxOf hn))
    have hs := congrArg (fun sides : List (Fin 4) => sides[n]?) (bendSubdivisionAnchors_sides hD h)
    change (A.points.map RectangleAnchors.sideOfPoint)[n]? =
      (ends.map (fun j => (D.bendSubdivisionProtoRay j).boundarySide))[n]? at hs
    simp only [List.getElem?_map, hp, hget, Option.map_some] at hs
    have hside := Option.some.inj hs
    have ⟨hx, hy₀, hy₁⟩ := A.points_side_coordinates p (List.mem_of_getElem? hp)
    rw [hside] at hx hy₀ hy₁
    cases hr : D.bendSubdivisionProtoRay i.val
    · simpa [hr, StraightRay.boundarySide, StraightRay.clockwiseCode] using hx
    · simpa [hr, StraightRay.boundarySide, StraightRay.clockwiseCode] using hx
    · refine Prod.ext ?_ (hy₁ ?_)
      · simpa [hr, StraightRay.boundarySide, StraightRay.clockwiseCode] using hx
      · simp [hr, StraightRay.boundarySide, StraightRay.clockwiseCode]
    · refine Prod.ext ?_ (hy₀ ?_)
      · simpa [hr, StraightRay.boundarySide, StraightRay.clockwiseCode] using hx
      · simp [hr, StraightRay.boundarySide, StraightRay.clockwiseCode]
  | inr b =>
    let slot := b.clockwiseSlot i
    let a := b.clockwiseRay false
    let c := b.clockwiseRay true
    let s := BendFan.Profile.slot a c slot
    have hp : p = b.fanProfile.port s := bendSubdivisionFanAnchor_bend_port h i
    have hr : (if slot then c else a) = D.bendSubdivisionProtoRay i.val := by
      rw [← b.clockwiseRay_slot i]
      change (if slot then b.clockwiseRay true else b.clockwiseRay false) = b.clockwiseRay slot
      cases slot <;> rfl
    have hslot : (if s then b.fanProfile.second else b.fanProfile.first) =
        BendFan.RayClass.ofRay (D.bendSubdivisionProtoRay i.val) :=
      (BendFan.Profile.ofRays_slot a c slot).trans (congrArg BendFan.RayClass.ofRay hr)
    have hport := BendFan.Profile.port_boundary b.fanProfile s
    dsimp only at hport
    rw [hslot, ← hp] at hport
    obtain ⟨hx, hy⟩ := hport
    cases hr : D.bendSubdivisionProtoRay i.val
    · simp only [hr, BendFan.RayClass.ofRay] at hx
      split_ifs at hx <;> simpa [BendFan.RayClass.horizontalSign] using hx
    · simp only [hr, BendFan.RayClass.ofRay] at hx
      split_ifs at hx <;> simpa [BendFan.RayClass.horizontalSign] using hx
    · apply Prod.ext
      · simpa [hr, BendFan.RayClass.ofRay, BendFan.RayClass.horizontalSign] using hx
      · have h' := hy (by simp [hr, BendFan.RayClass.ofRay, BendFan.RayClass.horizontalSign])
        simpa [hr, BendFan.RayClass.ofRay, BendFan.RayClass.verticalSign] using h'
    · apply Prod.ext
      · simpa [hr, BendFan.RayClass.ofRay, BendFan.RayClass.horizontalSign] using hx
      · have h' := hy (by simp [hr, BendFan.RayClass.ofRay, BendFan.RayClass.horizontalSign])
        simpa [hr, BendFan.RayClass.ofRay, BendFan.RayClass.verticalSign] using h'

private theorem bendSubdivisionFanAnchor_rectangle_height_order {D : PeriodicDrawing G}
    (hD : D.IsPlanar) {v : V} (h : D.bendSubdivisionGraph.degree (Sum.inl v) ≤ 4)
    {i j : D.bendSubdivisionGraph.ProtoEnds (Sum.inl v)} (right : Bool) {s t : ℚ}
    (hi : D.bendSubdivisionProtoRay i.val = if right then .right s else .left s)
    (hj : D.bendSubdivisionProtoRay j.val = if right then .right t else .left t)
    (hcode : (D.bendSubdivisionProtoRay j.val).clockwiseCode <
      (D.bendSubdivisionProtoRay i.val).clockwiseCode) (hne : i ≠ j) :
    let p := D.bendSubdivisionFanAnchor h i
    let q := D.bendSubdivisionFanAnchor h j
    if right then p.2 + 2 ≤ q.2 else q.2 + 2 ≤ p.2 := by
  let ends := D.bendSubdivisionEndsClockwise (Sum.inl v)
  let I := ends.idxOf i.val
  let J := ends.idxOf j.val
  have hI : I < ends.length := List.idxOf_lt_length_iff.mpr
    (mem_bendSubdivisionEndsClockwise.mpr i.property)
  have hJ : J < ends.length := List.idxOf_lt_length_iff.mpr
    (mem_bendSubdivisionEndsClockwise.mpr j.property)
  have hIi : ends[I] = i.val := List.getElem_idxOf hI
  have hJj : ends[J] = j.val := List.getElem_idxOf hJ
  have hJI : J < I := by
    by_contra! hIJ
    rcases hIJ.lt_or_eq with hlt | he
    · have hrev := List.pairwise_iff_getElem.mp
        (bendSubdivisionEndsClockwise_ordered hD (Sum.inl v)) I J hI hJ hlt
      change (D.bendSubdivisionProtoRay ends[I]).clockwiseCode <
        (D.bendSubdivisionProtoRay ends[J]).clockwiseCode at hrev
      rw [hIi, hJj] at hrev
      exact hcode.not_gt hrev
    · have he' := congrArg (fun k => ends[k]?) he
      rw [List.getElem?_eq_getElem hI, List.getElem?_eq_getElem hJ, hIi, hJj] at he'
      exact hne (Subtype.ext (Option.some.inj he'))
  obtain ⟨hI', hpi⟩ := List.getElem?_eq_some_iff.mp
    (bendSubdivisionFanAnchor_rectangle_point hD h i)
  obtain ⟨hJ', hpj⟩ := List.getElem?_eq_some_iff.mp
    (bendSubdivisionFanAnchor_rectangle_point hD h j)
  have hb := List.pairwise_iff_getElem.mp
    (D.bendSubdivisionAnchors (Sum.inl v)).points_height_order J I hJ' hI' hJI
  rw [hpi, hpj] at hb
  have hsi := bendSubdivisionFanAnchor_side hD h i
  have hsj := bendSubdivisionFanAnchor_side hD h j
  dsimp only at hsi hsj
  rw [hi] at hsi
  rw [hj] at hsj
  cases right
  · exact hb.2 ⟨hsj, hsi⟩
  · exact hb.1 ⟨hsj, hsi⟩
private theorem bendSubdivisionFanAnchor_bend_height_order {D : PeriodicDrawing G}
    {b : Bend D} (h : D.bendSubdivisionGraph.degree (Sum.inr b) ≤ 4)
    {i j : D.bendSubdivisionGraph.ProtoEnds (Sum.inr b)} (right : Bool) {s t : ℚ} (hst : s < t)
    (hi : D.bendSubdivisionProtoRay i.val = if right then .right s else .left s)
    (hj : D.bendSubdivisionProtoRay j.val = if right then .right t else .left t)
    (hne : i ≠ j) :
    let p := D.bendSubdivisionFanAnchor h i
    let q := D.bendSubdivisionFanAnchor h j
    if right then p.2 + 2 ≤ q.2 else q.2 + 2 ≤ p.2 := by
  let a := b.clockwiseRay false
  let c := b.clockwiseRay true
  have hslot {u v : D.bendSubdivisionGraph.ProtoEnds (Sum.inr b)} (hne : u ≠ v) :
      b.clockwiseSlot v = !b.clockwiseSlot u :=
    Bool.eq_not_of_ne (b.clockwiseSlot_injective.ne hne.symm)
  have hai := (b.clockwiseRay_slot i).trans hi
  have haj := (b.clockwiseRay_slot j).trans hj
  have hsign (u : ℚ) :
      (BendFan.RayClass.ofRay (if right then .right u else .left u)).horizontalSign =
        if right then 1 else -1 := by
    cases right <;> simp only [Bool.false_eq_true, ite_false, ite_true, BendFan.RayClass.ofRay] <;>
      split_ifs <;> rfl
  have hside : (BendFan.Profile.ofRays a c).sameSide := by
    rw [BendFan.Profile.ofRays_sameSide_iff]
    rw [hslot hne] at haj
    cases hs : b.clockwiseSlot i
    · have ha : a = if right then .right s else .left s := by simpa only [a, hs] using hai
      have hc : c = if right then .right t else .left t := by
        simpa only [c, hs, Bool.not_false] using haj
      rw [ha, hc, hsign, hsign]
      cases right <;> decide
    · have ha : a = if right then .right t else .left t := by
        simpa only [a, hs, Bool.not_true] using haj
      have hc : c = if right then .right s else .left s := by simpa only [c, hs] using hai
      rw [ha, hc, hsign, hsign]
      cases right <;> decide
  have portOrder {u v : D.bendSubdivisionGraph.ProtoEnds (Sum.inr b)} (hne : u ≠ v)
      (hlt : BendFan.Profile.outwardHeight (D.bendSubdivisionProtoRay u.val) <
        BendFan.Profile.outwardHeight (D.bendSubdivisionProtoRay v.val)) :
      (D.bendSubdivisionFanAnchor h u).2 + 2 ≤ (D.bendSubdivisionFanAnchor h v).2 := by
    rw [bendSubdivisionFanAnchor_bend_port h u, bendSubdivisionFanAnchor_bend_port h v,
      hslot hne]
    apply BendFan.Profile.port_height_order hside
    rw [← b.clockwiseRay_slot u, ← b.clockwiseRay_slot v, hslot hne] at hlt
    cases hs : b.clockwiseSlot u <;> simpa [a, c, hs] using hlt
  cases right
  · exact portOrder hne.symm (by simpa [hi, hj, BendFan.Profile.outwardHeight] using neg_lt_neg hst)
  · exact portOrder hne (by simpa [hi, hj, BendFan.Profile.outwardHeight] using hst)

/-- The vertical order of two anchors on a shared vertical side follows the two outgoing
rays. Increasing slope raises a right-side anchor and lowers a left-side anchor, with a
gap of at least two units. -/
theorem bendSubdivisionFanAnchor_height_order {D : PeriodicDrawing G} (hD : D.IsPlanar)
    {v : V ⊕ Bend D} (h : D.bendSubdivisionGraph.degree v ≤ 4)
    {i j : D.bendSubdivisionGraph.ProtoEnds v} (right : Bool) {s t : ℚ} (hst : s < t)
    (hi : D.bendSubdivisionProtoRay i.val = if right then .right s else .left s)
    (hj : D.bendSubdivisionProtoRay j.val = if right then .right t else .left t) :
    let p := D.bendSubdivisionFanAnchor h i
    let q := D.bendSubdivisionFanAnchor h j
    if right then p.2 + 2 ≤ q.2 else q.2 + 2 ≤ p.2 := by
  have hcode : (D.bendSubdivisionProtoRay j.val).clockwiseCode <
      (D.bendSubdivisionProtoRay i.val).clockwiseCode := by
    rw [hi, hj]
    cases right
    · change (toLex (2, -t) : Fin 4 ×ₗ ℚ) < toLex (2, -s)
      exact Prod.Lex.right _ (neg_lt_neg hst)
    · change (toLex (0, -t) : Fin 4 ×ₗ ℚ) < toLex (0, -s)
      exact Prod.Lex.right _ (neg_lt_neg hst)
  have hne : i ≠ j := fun he => hcode.ne (congrArg (fun k : D.bendSubdivisionGraph.ProtoEnds v =>
    (D.bendSubdivisionProtoRay k.val).clockwiseCode) he.symm)
  cases v with
  | inl v => exact bendSubdivisionFanAnchor_rectangle_height_order hD h right hi hj hcode hne
  | inr b => exact bendSubdivisionFanAnchor_bend_height_order h right hst hi hj hne

/-- Each local fan route consists of proper orthogonal segments. -/
theorem bendSubdivisionFanRoute_orthogonal {D : PeriodicDrawing G}
    {v : V ⊕ Bend D} (h : D.bendSubdivisionGraph.degree v ≤ 4)
    (i : D.bendSubdivisionGraph.ProtoEnds v) :
    Orthogonal.IsOrthogonal (D.bendSubdivisionFanRoute h i) := by
  cases v with
  | inl v => exact RectangleAnchors.route_orthogonal _ _
  | inr b => exact BendFan.Profile.route_orthogonal b.fanProfile _

/-- Both kinds of local fan connector are continuously simple. -/
theorem bendSubdivisionFanRoute_simple {D : PeriodicDrawing G}
    {v : V ⊕ Bend D} (h : D.bendSubdivisionGraph.degree v ≤ 4)
    (i : D.bendSubdivisionGraph.ProtoEnds v) : IsSimple (D.bendSubdivisionFanRoute h i) := by
  cases v with
  | inl v => exact RectangleAnchors.route_simple _ _
  | inr b => exact BendFan.Profile.route_simple b.fanProfile _

/-- Distinct incidents at one vertex have fan routes that meet only at the center. -/
theorem bendSubdivisionFanRoute_contact {D : PeriodicDrawing G} (hD : D.IsPlanar)
    {v : V ⊕ Bend D} (h : D.bendSubdivisionGraph.degree v ≤ 4)
    {i j : D.bendSubdivisionGraph.ProtoEnds v} (hne : i ≠ j) {p : ℝ × ℝ}
    (hi : p ∈ support (D.bendSubdivisionFanRoute h i))
    (hj : p ∈ support (D.bendSubdivisionFanRoute h j)) : p = realPoint 0 := by
  cases v with
  | inl v => exact bendSubdivisionRectangleRoute_contact hD h hne hi hj
  | inr b =>
    have hslot := b.clockwiseSlot_injective.ne hne
    change p ∈ support (b.fanRoute (b.clockwiseSlot i)) at hi
    change p ∈ support (b.fanRoute (b.clockwiseSlot j)) at hj
    cases hi' : b.clockwiseSlot i <;> cases hj' : b.clockwiseSlot j
    · exact (hslot (hi'.trans hj'.symm)).elim
    · exact b.fanRoutes_contact hD.1 (by rwa [hi'] at hi) (by rwa [hj'] at hj)
    · exact b.fanRoutes_contact hD.1 (by rwa [hj'] at hj) (by rwa [hi'] at hi)
    · exact (hslot (hi'.trans hj'.symm)).elim

/-- The full continuous local connector stays inside the fixed fan rectangle. -/
theorem bendSubdivisionFanRoute_bounds {D : PeriodicDrawing G} {v : V ⊕ Bend D}
    {h : D.bendSubdivisionGraph.degree v ≤ 4} {i : D.bendSubdivisionGraph.ProtoEnds v}
    {p : ℝ × ℝ} (hp : p ∈ support (D.bendSubdivisionFanRoute h i)) :
    -5 ≤ p.1 ∧ p.1 ≤ 5 ∧ -10 ≤ p.2 ∧ p.2 ≤ 10 := by
  cases v with
  | inl v => exact RectangleAnchors.route_support_bounds hp
  | inr b => exact BendFan.Profile.route_support_bounds hp

/-- The fan anchor differs from its center by at most five horizontally and ten vertically. -/
theorem bendSubdivisionFanAnchor_bounds (D : PeriodicDrawing G) {v : V ⊕ Bend D}
    (h : D.bendSubdivisionGraph.degree v ≤ 4) (i : D.bendSubdivisionGraph.ProtoEnds v) :
    |(D.bendSubdivisionFanAnchor h i).1| ≤ 5 ∧ |(D.bendSubdivisionFanAnchor h i).2| ≤ 10 := by
  have hend := D.bendSubdivisionFanRoute_endpoints h i
  have hn : D.bendSubdivisionFanRoute h i ≠ [] := fun he => by
    have hh := hend.1
    simp only [he, List.head?_nil, reduceCtorEq] at hh
  have he := hend.2
  rw [List.getLast?_eq_getLast_of_ne_nil hn] at he
  have hm := Option.some.inj he ▸ List.getLast_mem hn
  have hp := bendSubdivisionFanRoute_bounds (D := D) (h := h) (i := i) (p :=
    realPoint (D.bendSubdivisionFanAnchor h i)) (Or.inl ⟨_, hm, rfl⟩)
  have hb : -5 ≤ (D.bendSubdivisionFanAnchor h i).1 ∧ (D.bendSubdivisionFanAnchor h i).1 ≤ 5 ∧
      -10 ≤ (D.bendSubdivisionFanAnchor h i).2 ∧ (D.bendSubdivisionFanAnchor h i).2 ≤ 10 := by
    simp only [realPoint] at hp
    exact_mod_cast hp
  exact ⟨abs_le.mpr ⟨hb.1, hb.2.1⟩, abs_le.mpr hb.2.2⟩

/-- The fan anchor at a lifted incidence, after scaling the subdivision vertices. -/
@[expose] def bendSubdivisionLiftedAnchor (D : PeriodicDrawing G) (hG : G.IsWellFormed)
    (hd : D.bendSubdivisionGraph.DegreeAtMost 4) (k : ℕ)
    (i : PeriodicGraph.Incidence D.bendSubdivisionGraph.EdgeCopy) : Point :=
  let j := (D.bendSubdivisionGraph.incidenceEquiv i.vertexCopy).symm ⟨i, rfl⟩
  let h := hd _ (i.vertex_mem (D.bendSubdivisionGraph_wellFormed hG))
  D.bendSubdivisionFanAnchor h j + k • D.bendSubdivisionDrawing.liftPoint i.vertexCopy

omit [DecidableEq V] in
private theorem bendSubdivisionProtoRay_at_incidence (D : PeriodicDrawing G)
    (i : PeriodicGraph.Incidence D.bendSubdivisionGraph.EdgeCopy)
    (v : PeriodicGraph.VertexCopy (V ⊕ Bend D) d) (hv : i.vertexCopy = v) :
    D.bendSubdivisionProtoRay ((D.bendSubdivisionGraph.incidenceEquiv v).symm ⟨i, hv⟩).val =
      D.bendSubdivisionRay i := by
  let H := D.bendSubdivisionGraph
  let j := (H.incidenceEquiv v).symm ⟨i, hv⟩
  have hj : H.liftIncidence j.val v.cell = i :=
    congrArg Subtype.val ((H.incidenceEquiv v).apply_symm_apply ⟨i, hv⟩)
  exact (D.bendSubdivisionRay_liftIncidence j.val v.cell).symm.trans
    (congrArg D.bendSubdivisionRay hj)

/-- The outward ray at a lifted incidence determines the anchor's offset from its vertex. -/
theorem bendSubdivisionLiftedAnchor_side {D : PeriodicDrawing G} (hD : D.IsPlanar)
    (hG : G.IsWellFormed) (hd : D.bendSubdivisionGraph.DegreeAtMost 4) (k : ℕ)
    (i : PeriodicGraph.Incidence D.bendSubdivisionGraph.EdgeCopy) :
    let δ := D.bendSubdivisionLiftedAnchor hG hd k i -
      k • D.bendSubdivisionDrawing.liftPoint i.vertexCopy
    match D.bendSubdivisionRay i with
    | .right _ => δ.1 = 5
    | .left _ => δ.1 = -5
    | .up => δ = (0, 10)
    | .down => δ = (0, -10) := by
  let H := D.bendSubdivisionGraph
  let j := (H.incidenceEquiv i.vertexCopy).symm ⟨i, rfl⟩
  have hr : D.bendSubdivisionProtoRay j.val = D.bendSubdivisionRay i :=
    D.bendSubdivisionProtoRay_at_incidence i i.vertexCopy rfl
  have ha := bendSubdivisionFanAnchor_side hD
    (hd _ (i.vertex_mem (D.bendSubdivisionGraph_wellFormed hG))) j
  dsimp only at ha
  rw [hr] at ha
  simpa only [bendSubdivisionLiftedAnchor, add_sub_cancel_right] using ha

/-- The height gap between anchors on a shared vertical side is preserved at every lifted
vertex copy. -/
theorem bendSubdivisionLiftedAnchor_height_order {D : PeriodicDrawing G} (hD : D.IsPlanar)
    (hG : G.IsWellFormed) (hd : D.bendSubdivisionGraph.DegreeAtMost 4) (k : ℕ)
    {i j : PeriodicGraph.Incidence D.bendSubdivisionGraph.EdgeCopy}
    (hv : i.vertexCopy = j.vertexCopy) (right : Bool) {s t : ℚ} (hst : s < t)
    (hi : D.bendSubdivisionRay i = if right then .right s else .left s)
    (hj : D.bendSubdivisionRay j = if right then .right t else .left t) :
    let p := D.bendSubdivisionLiftedAnchor hG hd k i
    let q := D.bendSubdivisionLiftedAnchor hG hd k j
    if right then p.2 + 2 ≤ q.2 else q.2 + 2 ≤ p.2 := by
  let H := D.bendSubdivisionGraph
  let v := i.vertexCopy
  let h := hd _ (i.vertex_mem (D.bendSubdivisionGraph_wellFormed hG))
  let I := (H.incidenceEquiv v).symm ⟨i, rfl⟩
  let J := (H.incidenceEquiv v).symm ⟨j, hv.symm⟩
  have hi' : D.bendSubdivisionProtoRay I.val = if right then .right s else .left s :=
    (D.bendSubdivisionProtoRay_at_incidence i v rfl).trans hi
  have hj' : D.bendSubdivisionProtoRay J.val = if right then .right t else .left t :=
    (D.bendSubdivisionProtoRay_at_incidence j v hv.symm).trans hj
  have hg := bendSubdivisionFanAnchor_height_order hD h right hst hi' hj'
  have hplace (l : PeriodicGraph.Incidence H.EdgeCopy) (w : PeriodicGraph.VertexCopy _ d)
      (hl : l.vertexCopy = w) (h : H.degree w.vertex ≤ 4) :
      D.bendSubdivisionLiftedAnchor hG hd k l =
        D.bendSubdivisionFanAnchor h ((H.incidenceEquiv w).symm ⟨l, hl⟩) +
          k • D.bendSubdivisionDrawing.liftPoint w := by
    subst w
    rfl
  dsimp only at hg ⊢
  rw [hplace i v rfl h, hplace j v hv.symm h]
  let P := D.bendSubdivisionFanAnchor h I
  let Q := D.bendSubdivisionFanAnchor h J
  let z := k • D.bendSubdivisionDrawing.liftPoint v
  change (if right then P.2 + 2 ≤ Q.2 else Q.2 + 2 ≤ P.2) at hg
  change if right then (P + z).2 + 2 ≤ (Q + z).2 else (Q + z).2 + 2 ≤ (P + z).2
  cases right <;>
    simp only [Bool.false_eq_true, ite_false, ite_true, Prod.snd_add] at hg ⊢ <;> omega

private theorem bendSubdivisionLiftedAnchor_x {D : PeriodicDrawing G} (hD : D.IsPlanar)
    (hG : G.IsWellFormed) (hd : D.bendSubdivisionGraph.DegreeAtMost 4) (k : ℕ)
    (i : PeriodicGraph.Incidence D.bendSubdivisionGraph.EdgeCopy) :
    let a := D.bendSubdivisionDrawing.liftPoint i.vertexCopy
    let b := D.bendSubdivisionDrawing.liftPoint
      (⟨i.edge, !i.atTarget⟩ : PeriodicGraph.Incidence _).vertexCopy
    (D.bendSubdivisionLiftedAnchor hG hd k i).1 = (k • a).1 + 5 * (b.1 - a.1).sign := by
  let a := D.bendSubdivisionDrawing.liftPoint i.vertexCopy
  let b := D.bendSubdivisionDrawing.liftPoint
    (⟨i.edge, !i.atTarget⟩ : PeriodicGraph.Incidence _).vertexCopy
  let δ := D.bendSubdivisionLiftedAnchor hG hd k i - k • a
  have hs := bendSubdivisionLiftedAnchor_side hD hG hd k i
  change (match StraightRay.ofDisplacement (b - a) with
    | .right _ => δ.1 = 5
    | .left _ => δ.1 = -5
    | .up => δ = (0, 10)
    | .down => δ = (0, -10)) at hs
  have hx : δ.1 = 5 * (b.1 - a.1).sign := by
    simp only [StraightRay.ofDisplacement, Prod.fst_sub, Prod.snd_sub] at hs
    rcases lt_trichotomy (b.1 - a.1) 0 with h | h | h
    · simpa only [ite_eq_right (not_lt_of_ge h.le), ite_eq_left h, Int.sign_eq_neg_one_of_neg h,
        mul_neg, mul_one] using hs
    · have hz : ¬ (0 : ℤ) < 0 := lt_irrefl _
      simp only [h, ite_eq_right hz] at hs
      by_cases hy : 0 < b.2 - a.2
      · rw [ite_eq_left hy] at hs
        simpa only [h, Int.sign_zero, mul_zero] using congrArg Prod.fst hs
      · rw [ite_eq_right hy] at hs
        simpa only [h, Int.sign_zero, mul_zero] using congrArg Prod.fst hs
    · simpa only [ite_eq_left h, Int.sign_eq_one_of_pos h, mul_one] using hs
  change (D.bendSubdivisionLiftedAnchor hG hd k i).1 = (k • a).1 + 5 * (b.1 - a.1).sign
  simp only [δ, Prod.fst_sub] at hx
  omega

/-- Place the fan connector after the first dilation `k`, then dilate the entire route by `m`. -/
@[expose] def bendSubdivisionLiftedFan (D : PeriodicDrawing G) (hG : G.IsWellFormed)
    (hd : D.bendSubdivisionGraph.DegreeAtMost 4) (k m : ℕ)
    (i : PeriodicGraph.Incidence D.bendSubdivisionGraph.EdgeCopy) : Route :=
  let j := (D.bendSubdivisionGraph.incidenceEquiv i.vertexCopy).symm ⟨i, rfl⟩
  let h := hd _ (i.vertex_mem (D.bendSubdivisionGraph_wellFormed hG))
  let v := k • D.bendSubdivisionDrawing.liftPoint i.vertexCopy
  dilateRoute m (translate v (D.bendSubdivisionFanRoute h j))

/-- The lifted fan joins the scaled vertex to the anchor used by the incident core. -/
theorem bendSubdivisionLiftedFan_endpoints (D : PeriodicDrawing G) (hG : G.IsWellFormed)
    (hd : D.bendSubdivisionGraph.DegreeAtMost 4) (k m : ℕ)
    (i : PeriodicGraph.Incidence D.bendSubdivisionGraph.EdgeCopy) :
    (D.bendSubdivisionLiftedFan hG hd k m i).head? =
      some ((m * k) • D.bendSubdivisionDrawing.liftPoint i.vertexCopy) ∧
    (D.bendSubdivisionLiftedFan hG hd k m i).getLast? =
      some (m • D.bendSubdivisionLiftedAnchor hG hd k i) := by
  let j := (D.bendSubdivisionGraph.incidenceEquiv i.vertexCopy).symm ⟨i, rfl⟩
  let h := hd _ (i.vertex_mem (D.bendSubdivisionGraph_wellFormed hG))
  let v := k • D.bendSubdivisionDrawing.liftPoint i.vertexCopy
  obtain ⟨hh, hl⟩ := D.bendSubdivisionFanRoute_endpoints h j
  rw [mul_smul]
  change (dilateRoute m (translate v (D.bendSubdivisionFanRoute h j))).head? = some (m • v) ∧
    (dilateRoute m (translate v (D.bendSubdivisionFanRoute h j))).getLast? =
      some (m • (D.bendSubdivisionFanAnchor h j + v))
  simp only [dilateRoute, translate, List.head?_map, List.getLast?_map, hh, hl,
    Option.map_some, zero_add, and_true]

/-- Positive dilation preserves orthogonality of a placed fan. -/
theorem bendSubdivisionLiftedFan_orthogonal (D : PeriodicDrawing G) (hG : G.IsWellFormed)
    (hd : D.bendSubdivisionGraph.DegreeAtMost 4) (k : ℕ) {m : ℕ} (hm : m ≠ 0)
    (i : PeriodicGraph.Incidence D.bendSubdivisionGraph.EdgeCopy) :
    Orthogonal.IsOrthogonal (D.bendSubdivisionLiftedFan hG hd k m i) := by
  unfold bendSubdivisionLiftedFan
  dsimp only
  rw [isOrthogonal_dilateRoute_iff hm, isOrthogonal_translate_iff]
  exact bendSubdivisionFanRoute_orthogonal (D := D) _ _

/-- Positive dilation preserves simplicity of a placed fan. -/
theorem bendSubdivisionLiftedFan_simple (D : PeriodicDrawing G) (hG : G.IsWellFormed)
    (hd : D.bendSubdivisionGraph.DegreeAtMost 4) (k : ℕ) {m : ℕ} (hm : m ≠ 0)
    (i : PeriodicGraph.Incidence D.bendSubdivisionGraph.EdgeCopy) :
    IsSimple (D.bendSubdivisionLiftedFan hG hd k m i) := by
  unfold bendSubdivisionLiftedFan
  dsimp only
  rw [isSimple_dilateRoute_iff hm, isSimple_translate_iff]
  exact bendSubdivisionFanRoute_simple ..

/-- Translating an incidence translates its fan by the scaled period. -/
theorem bendSubdivisionLiftedFan_translate (D : PeriodicDrawing G) (hG : G.IsWellFormed)
    (hd : D.bendSubdivisionGraph.DegreeAtMost 4) (k m : ℕ)
    (i : PeriodicGraph.Incidence D.bendSubdivisionGraph.EdgeCopy) (z : Fin d → ℤ) :
    D.bendSubdivisionLiftedFan hG hd k m (i.translate z) =
      translate ((m * k) • D.bendSubdivisionDrawing.cellOffset z)
        (D.bendSubdivisionLiftedFan hG hd k m i) := by
  have h := congrArg (fun v => k • D.bendSubdivisionDrawing.liftPoint v) (i.vertexCopy_translate z)
  simp only [PeriodicDrawing.liftPoint_translate, nsmul_add] at h
  have hcomp (a b : Point) (r : Route) :
      dilateRoute m (translate (a + b) r) = translate (m • b) (dilateRoute m (translate a r)) := by
    simp only [dilateRoute, translate, List.map_map, Function.comp_def, ← add_assoc, nsmul_add]
  unfold bendSubdivisionLiftedFan
  dsimp only
  rw [h, hcomp, ← mul_smul]
  congr 2
  cases i with
  | mk e target => cases target <;> rfl

/-- The fans of distinct incidences at a common lifted vertex meet only at that vertex. -/
theorem bendSubdivisionLiftedFan_contact {D : PeriodicDrawing G} (hD : D.IsPlanar)
    (hG : G.IsWellFormed) (hd : D.bendSubdivisionGraph.DegreeAtMost 4) (k m : ℕ)
    {i j : PeriodicGraph.Incidence D.bendSubdivisionGraph.EdgeCopy}
    (hv : i.vertexCopy = j.vertexCopy) (hne : i ≠ j) {p : ℝ × ℝ}
    (hi : p ∈ support (D.bendSubdivisionLiftedFan hG hd k m i))
    (hj : p ∈ support (D.bendSubdivisionLiftedFan hG hd k m j)) :
    p = realPoint ((m * k) • D.bendSubdivisionDrawing.liftPoint i.vertexCopy) := by
  let H := D.bendSubdivisionGraph
  have hplace (l : PeriodicGraph.Incidence H.EdgeCopy) (v : PeriodicGraph.VertexCopy _ d)
      (hl : l.vertexCopy = v) (h : H.degree v.vertex ≤ 4) :
      D.bendSubdivisionLiftedFan hG hd k m l =
        dilateRoute m (translate (k • D.bendSubdivisionDrawing.liftPoint v)
          (D.bendSubdivisionFanRoute h ((H.incidenceEquiv v).symm ⟨l, hl⟩))) := by
    subst v
    rfl
  let v := i.vertexCopy
  let h := hd _ (i.vertex_mem (D.bendSubdivisionGraph_wellFormed hG))
  let c := k • D.bendSubdivisionDrawing.liftPoint v
  let I := (H.incidenceEquiv v).symm ⟨i, rfl⟩
  let J := (H.incidenceEquiv v).symm ⟨j, hv.symm⟩
  rw [hplace i v rfl h, support_dilateRoute] at hi
  rw [hplace j v hv.symm h, support_dilateRoute] at hj
  obtain ⟨q, hq, rfl⟩ := hi
  by_cases hm : m = 0
  · subst m
    simp [realPoint, Prod.zero_eq_mk]
  obtain ⟨q', hq', hqq'⟩ := hj
  obtain rfl : q' = q := smul_right_injective (ℝ × ℝ) (Nat.cast_ne_zero.mpr hm) hqq'
  rw [support_translate] at hq hq'
  obtain ⟨u, hu, rfl⟩ := hq
  obtain ⟨u', hu', huu'⟩ := hq'
  rw [show u' = u from add_right_cancel huu'] at hu'
  have hij : I ≠ J := fun he => hne (congrArg Subtype.val ((H.incidenceEquiv v).symm.injective he))
  have hu₀ := bendSubdivisionFanRoute_contact hD h hij hu hu'
  change (m : ℝ) • (u + realPoint c) = realPoint ((m * k) • D.bendSubdivisionDrawing.liftPoint v)
  rw [hu₀, show realPoint 0 = 0 by simp [realPoint], zero_add, mul_smul, realPoint_nsmul m]

/-- The twice-dilated fan is within `10 * m` of its scaled vertex in the maximum metric. -/
theorem bendSubdivisionLiftedFan_near (D : PeriodicDrawing G) (hG : G.IsWellFormed)
    (hd : D.bendSubdivisionGraph.DegreeAtMost 4) (k m : ℕ)
    {i : PeriodicGraph.Incidence D.bendSubdivisionGraph.EdgeCopy} {p : ℝ × ℝ}
    (hp : p ∈ support (D.bendSubdivisionLiftedFan hG hd k m i)) :
    dist p (realPoint ((m * k) • D.bendSubdivisionDrawing.liftPoint i.vertexCopy)) ≤
      10 * (m : ℝ) := by
  unfold bendSubdivisionLiftedFan at hp
  dsimp only at hp
  rw [support_dilateRoute] at hp
  obtain ⟨q, hq, rfl⟩ := hp
  rw [support_translate] at hq
  obtain ⟨p, hp, rfl⟩ := hq
  obtain ⟨hx, hx', hy, hy'⟩ := bendSubdivisionFanRoute_bounds hp
  have hb : dist p 0 ≤ 10 := by
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, max_le_iff]
    simp only [Prod.fst_zero, Prod.snd_zero, sub_zero]
    exact ⟨abs_le.mpr ⟨by linarith only [hx], by linarith only [hx']⟩, abs_le.mpr ⟨hy, hy'⟩⟩
  let v := D.bendSubdivisionDrawing.liftPoint i.vertexCopy
  let c := realPoint (k • v)
  change dist ((m : ℝ) • (p + c)) (realPoint ((m * k) • v)) ≤ _
  rw [mul_smul, realPoint_nsmul m, dist_smul₀, Real.norm_of_nonneg (Nat.cast_nonneg m)]
  have ht : dist (p + c) c = dist p 0 := by
    simpa only [zero_add] using dist_add_right p (0 : ℝ × ℝ) c
  rw [ht, mul_comm 10]
  exact mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg m)

/-- A lifted fan stays within five times the second dilation of its center column. -/
theorem bendSubdivisionLiftedFan_x_bounds (D : PeriodicDrawing G) (hG : G.IsWellFormed)
    (hd : D.bendSubdivisionGraph.DegreeAtMost 4) (k m : ℕ)
    {i : PeriodicGraph.Incidence D.bendSubdivisionGraph.EdgeCopy} {p : ℝ × ℝ}
    (hp : p ∈ support (D.bendSubdivisionLiftedFan hG hd k m i)) :
    |p.1 - (realPoint ((m * k) • D.bendSubdivisionDrawing.liftPoint i.vertexCopy)).1| ≤
      5 * (m : ℝ) := by
  unfold bendSubdivisionLiftedFan at hp
  dsimp only at hp
  rw [support_dilateRoute] at hp
  obtain ⟨q, hq, rfl⟩ := hp
  rw [support_translate] at hq
  obtain ⟨p, hp, rfl⟩ := hq
  obtain ⟨hx, hx', _, _⟩ := bendSubdivisionFanRoute_bounds hp
  rw [mul_smul, realPoint_nsmul m]
  let c := realPoint (k • D.bendSubdivisionDrawing.liftPoint i.vertexCopy)
  change |(m : ℝ) * (p.1 + c.1) - (m : ℝ) * c.1| ≤ _
  rw [mul_add, add_sub_cancel_right, abs_mul, abs_of_nonneg (Nat.cast_nonneg m), mul_comm 5]
  exact mul_le_mul_of_nonneg_left (abs_le.mpr ⟨hx, hx'⟩) (Nat.cast_nonneg m)

/-- A lifted anchor perturbs the scaled straight-edge endpoint by at most five horizontally
and ten vertically. -/
theorem bendSubdivisionLiftedAnchor_offset (D : PeriodicDrawing G) (hG : G.IsWellFormed)
    (hd : D.bendSubdivisionGraph.DegreeAtMost 4) (k : ℕ)
    (i : PeriodicGraph.Incidence D.bendSubdivisionGraph.EdgeCopy) :
    let δ := D.bendSubdivisionLiftedAnchor hG hd k i -
      k • D.bendSubdivisionDrawing.liftPoint i.vertexCopy
    |δ.1| ≤ 5 ∧ |δ.2| ≤ 10 := by
  simp only [bendSubdivisionLiftedAnchor, add_sub_cancel_right]
  exact D.bendSubdivisionFanAnchor_bounds _ _

private theorem bendSubdivisionLiftedAnchor_displacement_error (D : PeriodicDrawing G)
    (hG : G.IsWellFormed) (hd : D.bendSubdivisionGraph.DegreeAtMost 4) (k : ℕ)
    (i : PeriodicGraph.Incidence D.bendSubdivisionGraph.EdgeCopy) :
    let j : PeriodicGraph.Incidence D.bendSubdivisionGraph.EdgeCopy := ⟨i.edge, !i.atTarget⟩
    let a := D.bendSubdivisionDrawing.liftPoint i.vertexCopy
    let b := D.bendSubdivisionDrawing.liftPoint j.vertexCopy
    let A := D.bendSubdivisionLiftedAnchor hG hd k i
    let B := D.bendSubdivisionLiftedAnchor hG hd k j
    let δ := B - A - k • (b - a)
    |δ.1| ≤ 10 ∧ |δ.2| ≤ 20 := by
  let j : PeriodicGraph.Incidence D.bendSubdivisionGraph.EdgeCopy := ⟨i.edge, !i.atTarget⟩
  let a := D.bendSubdivisionDrawing.liftPoint i.vertexCopy
  let b := D.bendSubdivisionDrawing.liftPoint j.vertexCopy
  let A := D.bendSubdivisionLiftedAnchor hG hd k i
  let B := D.bendSubdivisionLiftedAnchor hG hd k j
  change |(B - A - k • (b - a)).1| ≤ 10 ∧ |(B - A - k • (b - a)).2| ≤ 20
  rw [show B - A - k • (b - a) = (B - k • b) - (A - k • a) by rw [smul_sub]; abel]
  obtain ⟨hax, hay⟩ := D.bendSubdivisionLiftedAnchor_offset hG hd k i
  obtain ⟨hbx, hby⟩ := D.bendSubdivisionLiftedAnchor_offset hG hd k j
  exact ⟨(abs_sub _ _).trans (add_le_add hbx hax), (abs_sub _ _).trans (add_le_add hby hay)⟩

/-- Rasterize between a lifted edge's anchors after a second dilation by `m`, reserving
horizontal endpoint steps when there are at least two columns between the anchors. -/
@[expose] def bendSubdivisionRasterCore (D : PeriodicDrawing G) (hG : G.IsWellFormed)
    (hd : D.bendSubdivisionGraph.DegreeAtMost 4) (k m : ℕ)
    (e : D.bendSubdivisionGraph.EdgeCopy) : Route :=
  rasterSegmentWithHorizontalEnds (m • D.bendSubdivisionLiftedAnchor hG hd k ⟨e, false⟩)
    (m • D.bendSubdivisionLiftedAnchor hG hd k ⟨e, true⟩)

/-- The raster core joins its two incident anchors in source-to-target order. -/
theorem bendSubdivisionRasterCore_endpoints (D : PeriodicDrawing G) (hG : G.IsWellFormed)
    (hd : D.bendSubdivisionGraph.DegreeAtMost 4) (k m : ℕ) (e : D.bendSubdivisionGraph.EdgeCopy) :
    (D.bendSubdivisionRasterCore hG hd k m e).head? =
      some (m • D.bendSubdivisionLiftedAnchor hG hd k ⟨e, false⟩) ∧
    (D.bendSubdivisionRasterCore hG hd k m e).getLast? =
      some (m • D.bendSubdivisionLiftedAnchor hG hd k ⟨e, true⟩) :=
  rasterSegmentWithHorizontalEnds_endpoints ..

/-- The raster core lies between the horizontal coordinates of the two incident anchors.
Each anchor shifts horizontally by five grid units towards the other vertex, or stays in
its vertex's column for a vertical edge, before the second dilation. -/
theorem bendSubdivisionRasterCore_x_bounds {D : PeriodicDrawing G} (hD : D.IsPlanar)
    (hG : G.IsWellFormed) (hd : D.bendSubdivisionGraph.DegreeAtMost 4) (k m : ℕ)
    {e : D.bendSubdivisionGraph.EdgeCopy} {p : ℝ × ℝ}
    (hp : p ∈ support (D.bendSubdivisionRasterCore hG hd k m e)) :
    let a := D.bendSubdivisionDrawing.liftPoint e.source
    let b := D.bendSubdivisionDrawing.liftPoint e.target
    p.1 ∈ Set.uIcc (↑(m • ((k • a).1 + 5 * (b.1 - a.1).sign)) : ℝ)
      (↑(m • ((k • b).1 + 5 * (a.1 - b.1).sign)) : ℝ) := by
  have hx := (rasterSegmentWithHorizontalEnds_box hp).1
  change p.1 ∈ Set.uIcc (↑(m • (D.bendSubdivisionLiftedAnchor hG hd k ⟨e, false⟩).1) : ℝ)
    (↑(m • (D.bendSubdivisionLiftedAnchor hG hd k ⟨e, true⟩).1) : ℝ) at hx
  rw [bendSubdivisionLiftedAnchor_x hD hG hd k, bendSubdivisionLiftedAnchor_x hD hG hd k] at hx
  exact hx

private theorem bendSubdivisionRasterAnchors_columnGap {D : PeriodicDrawing G}
    (hD : D.IsPlanar) (hG : G.IsWellFormed) (hd : D.bendSubdivisionGraph.DegreeAtMost 4)
    {k m : ℕ} (hk : 12 ≤ k) (hm : 0 < m) {e : D.bendSubdivisionGraph.EdgeCopy}
    (hx : (D.bendSubdivisionDrawing.liftPoint e.source).1 ≠
      (D.bendSubdivisionDrawing.liftPoint e.target).1) :
    let A := m • D.bendSubdivisionLiftedAnchor hG hd k ⟨e, false⟩
    let B := m • D.bendSubdivisionLiftedAnchor hG hd k ⟨e, true⟩
    2 ≤ |B.1 - A.1| := by
  let a := D.bendSubdivisionDrawing.liftPoint e.source
  let b := D.bendSubdivisionDrawing.liftPoint e.target
  let A := m • D.bendSubdivisionLiftedAnchor hG hd k ⟨e, false⟩
  let B := m • D.bendSubdivisionLiftedAnchor hG hd k ⟨e, true⟩
  change 2 ≤ |B.1 - A.1|
  have ha : A.1 = (m : ℤ) * ((k : ℤ) * a.1 + 5 * (b.1 - a.1).sign) := by
    change (m : ℤ) * (D.bendSubdivisionLiftedAnchor hG hd k ⟨e, false⟩).1 = _
    rw [bendSubdivisionLiftedAnchor_x hD hG hd k]
    rfl
  have hb : B.1 = (m : ℤ) * ((k : ℤ) * b.1 + 5 * (a.1 - b.1).sign) := by
    change (m : ℤ) * (D.bendSubdivisionLiftedAnchor hG hd k ⟨e, true⟩).1 = _
    rw [bendSubdivisionLiftedAnchor_x hD hG hd k]
    rfl
  have hwidth {x y : ℤ} (hxy : x < y) :
      2 ≤ (m : ℤ) * ((k : ℤ) * y - 5) - (m : ℤ) * ((k : ℤ) * x + 5) := by
    have hk' : (12 : ℤ) ≤ k := by exact_mod_cast hk
    have hm' : (1 : ℤ) ≤ m := by exact_mod_cast hm
    have hd : 12 ≤ (k : ℤ) * (y - x) := hk'.trans
      (le_mul_of_one_le_right (Int.natCast_nonneg k) (by omega))
    have hg : (k : ℤ) * (y - x) - 10 ≤ (m : ℤ) * ((k : ℤ) * (y - x) - 10) :=
      le_mul_of_one_le_left (by omega) hm'
    rw [show (m : ℤ) * ((k : ℤ) * y - 5) - (m : ℤ) * ((k : ℤ) * x + 5) =
      (m : ℤ) * ((k : ℤ) * (y - x) - 10) by ring]
    omega
  change a.1 ≠ b.1 at hx
  rcases lt_or_gt_of_ne hx with hab | hba
  · have h₁ := Int.sign_eq_one_of_pos (sub_pos.mpr hab)
    have h₂ := Int.sign_eq_neg_one_of_neg (sub_neg.mpr hab)
    have hgap : 2 ≤ B.1 - A.1 := by
      simpa only [ha, hb, h₁, h₂, mul_one, mul_neg, ← sub_eq_add_neg] using hwidth hab
    exact hgap.trans (le_abs_self _)
  · have h₁ := Int.sign_eq_one_of_pos (sub_pos.mpr hba)
    have h₂ := Int.sign_eq_neg_one_of_neg (sub_neg.mpr hba)
    have hgap : 2 ≤ A.1 - B.1 := by
      simpa only [ha, hb, h₁, h₂, mul_one, mul_neg, ← sub_eq_add_neg] using hwidth hba
    rw [abs_sub_comm]
    exact hgap.trans (le_abs_self _)

private theorem bendSubdivisionRasterCore_support_zero {D : PeriodicDrawing G}
    (hG : G.IsWellFormed) (hd : D.bendSubdivisionGraph.DegreeAtMost 4) (k : ℕ)
    {e : D.bendSubdivisionGraph.EdgeCopy} {p : ℝ × ℝ}
    (hp : p ∈ support (D.bendSubdivisionRasterCore hG hd k 0 e)) : p = realPoint 0 := by
  have hr : p ∈ support (rasterSegment 0 0) := by
    simpa [bendSubdivisionRasterCore, rasterSegmentWithHorizontalEnds] using hp
  obtain ⟨hx, hy⟩ := rasterSegment_box hr
  simp only [Set.uIcc_self, Set.mem_singleton_iff] at hx hy
  exact Prod.ext hx hy

/-- A nonvertical subdivision edge has a raster core strictly between its anchor columns,
apart from the endpoints, once there is room for both horizontal endpoint steps. -/
theorem bendSubdivisionRasterCore_horizontal_interior {D : PeriodicDrawing G}
    (hD : D.IsPlanar) (hG : G.IsWellFormed) (hd : D.bendSubdivisionGraph.DegreeAtMost 4)
    {k m : ℕ} (hk : 12 ≤ k) {e : D.bendSubdivisionGraph.EdgeCopy}
    (hx : (D.bendSubdivisionDrawing.liftPoint e.source).1 ≠
      (D.bendSubdivisionDrawing.liftPoint e.target).1) {p : ℝ × ℝ}
    (hp : p ∈ support (D.bendSubdivisionRasterCore hG hd k m e)) :
    let A := m • D.bendSubdivisionLiftedAnchor hG hd k ⟨e, false⟩
    let B := m • D.bendSubdivisionLiftedAnchor hG hd k ⟨e, true⟩
    p.1 ∈ Set.uIoo (A.1 : ℝ) (B.1 : ℝ) ∨ p = realPoint A ∨ p = realPoint B := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact Or.inr (Or.inl (by simpa only [zero_smul] using
      bendSubdivisionRasterCore_support_zero hG hd k hp))
  exact rasterSegmentWithHorizontalEnds_interior
    (bendSubdivisionRasterAnchors_columnGap hD hG hd hk hm hx) hp

private theorem signedAnchor_halfPlane {x y : ℤ} {r k m : ℕ} {t : ℝ}
    (hk : 2 * r ≤ k)
    (ht : t ∈ Set.uIcc ((m : ℝ) * ((k : ℝ) * x + r * (y - x).sign))
      ((m : ℝ) * ((k : ℝ) * y + r * (x - y).sign))) :
    let s := (y - x).sign
    let z := (m : ℝ) * (k : ℝ) * x
    (s = -1 ∧ t ≤ z - r * m) ∨ (s = 0 ∧ t = z) ∨ (s = 1 ∧ z + r * m ≤ t) := by
  dsimp only
  have horder {a b : ℤ} (hab : a < b) :
      (m : ℝ) * ((k : ℝ) * a + r) ≤ (m : ℝ) * ((k : ℝ) * b - r) := by
    have hg : (1 : ℝ) ≤ (b : ℝ) - a := by exact_mod_cast (show 1 ≤ b - a by omega)
    have hgap := mul_le_mul_of_nonneg_left hg (Nat.cast_nonneg k : (0 : ℝ) ≤ k)
    have hscale : 2 * (r : ℝ) ≤ k := by exact_mod_cast hk
    exact mul_le_mul_of_nonneg_left (by linarith only [hgap, hscale]) (Nat.cast_nonneg m)
  rcases lt_trichotomy x y with h | rfl | h
  · have hs := Int.sign_eq_one_of_pos (sub_pos.mpr h)
    simp only [hs, Int.sign_eq_neg_one_of_neg (sub_neg.mpr h), Int.cast_one, Int.cast_neg,
      mul_one, mul_neg, ← sub_eq_add_neg, Set.uIcc_of_le (horder h)] at ht
    exact Or.inr (Or.inr ⟨hs, by linarith only [ht.1]⟩)
  · simp only [sub_self, Int.sign_zero, Int.cast_zero, mul_zero, add_zero, Set.uIcc_self,
      Set.mem_singleton_iff, mul_assoc] at ht ⊢
    exact Or.inr (Or.inl ⟨trivial, ht⟩)
  · have hs := Int.sign_eq_neg_one_of_neg (sub_neg.mpr h)
    simp only [hs, Int.sign_eq_one_of_pos (sub_pos.mpr h), Int.cast_one, Int.cast_neg,
      mul_one, mul_neg, ← sub_eq_add_neg, Set.uIcc_of_ge (horder h)] at ht
    exact Or.inl ⟨hs, by linarith only [ht.2]⟩

private theorem bendSubdivisionRasterCore_incidence_x {D : PeriodicDrawing G}
    (hD : D.IsPlanar) (hG : G.IsWellFormed) (hd : D.bendSubdivisionGraph.DegreeAtMost 4)
    {k m : ℕ} (hk : 10 ≤ k)
    (i : PeriodicGraph.Incidence D.bendSubdivisionGraph.EdgeCopy)
    {p : ℝ × ℝ} (hp : p ∈ support (D.bendSubdivisionRasterCore hG hd k m i.edge)) :
    let a := D.bendSubdivisionDrawing.liftPoint i.vertexCopy
    let b := D.bendSubdivisionDrawing.liftPoint
      (⟨i.edge, !i.atTarget⟩ : PeriodicGraph.Incidence _).vertexCopy
    let s := (b.1 - a.1).sign
    let x := (m : ℝ) * (k : ℝ) * (a.1 : ℝ)
    (s = -1 ∧ p.1 ≤ x - 5 * (m : ℝ)) ∨ (s = 0 ∧ p.1 = x) ∨
      (s = 1 ∧ x + 5 * (m : ℝ) ≤ p.1) := by
  obtain ⟨e, target⟩ := i
  let a := D.bendSubdivisionDrawing.liftPoint e.source
  let b := D.bendSubdivisionDrawing.liftPoint e.target
  have h := bendSubdivisionRasterCore_x_bounds hD hG hd k m hp
  change p.1 ∈ Set.uIcc (↑((m : ℤ) * ((k : ℤ) * a.1 + 5 * (b.1 - a.1).sign)) : ℝ)
    (↑((m : ℤ) * ((k : ℤ) * b.1 + 5 * (a.1 - b.1).sign)) : ℝ) at h
  simp only [Int.cast_mul, Int.cast_add, Int.cast_natCast, Int.cast_ofNat] at h
  cases target
  · exact signedAnchor_halfPlane (r := 5) hk h
  · rw [Set.uIcc_comm] at h
    exact signedAnchor_halfPlane (r := 5) hk h

/-- Two incident raster cores are disjoint if their outgoing rays have different signs
of horizontal displacement. -/
private theorem bendSubdivisionRasterCore_disjoint_of_horizontalSign_ne {D : PeriodicDrawing G}
    (hD : D.IsPlanar) (hG : G.IsWellFormed) (hd : D.bendSubdivisionGraph.DegreeAtMost 4)
    {k m : ℕ} (hk : 10 ≤ k) (hm : 0 < m)
    {i j : PeriodicGraph.Incidence D.bendSubdivisionGraph.EdgeCopy}
    (hv : i.vertexCopy = j.vertexCopy)
    (hs : let x := fun l : PeriodicGraph.Incidence D.bendSubdivisionGraph.EdgeCopy =>
            (D.bendSubdivisionDrawing.liftPoint l.vertexCopy).1
          (x ⟨i.edge, !i.atTarget⟩ - x i).sign ≠ (x ⟨j.edge, !j.atTarget⟩ - x j).sign) :
    Disjoint (support (D.bendSubdivisionRasterCore hG hd k m i.edge))
      (support (D.bendSubdivisionRasterCore hG hd k m j.edge)) := by
  let x := fun l : PeriodicGraph.Incidence D.bendSubdivisionGraph.EdgeCopy =>
    (D.bendSubdivisionDrawing.liftPoint l.vertexCopy).1
  let s := fun l : PeriodicGraph.Incidence D.bendSubdivisionGraph.EdgeCopy =>
    (x ⟨l.edge, !l.atTarget⟩ - x l).sign
  let c := (m : ℝ) * (k : ℝ) * (x i : ℝ)
  have he : x j = x i := congrArg (fun v => (D.bendSubdivisionDrawing.liftPoint v).1) hv.symm
  change s i ≠ s j at hs
  refine Set.disjoint_left.mpr fun p hp hq => ?_
  have hi : (s i = -1 ∧ p.1 ≤ c - 5 * (m : ℝ)) ∨ (s i = 0 ∧ p.1 = c) ∨
      (s i = 1 ∧ c + 5 * (m : ℝ) ≤ p.1) := bendSubdivisionRasterCore_incidence_x hD hG hd hk i hp
  have hj := bendSubdivisionRasterCore_incidence_x hD hG hd hk j hq
  let z := (m : ℝ) * (k : ℝ) * (x j : ℝ)
  change (s j = -1 ∧ p.1 ≤ z - 5 * (m : ℝ)) ∨ (s j = 0 ∧ p.1 = z) ∨
    (s j = 1 ∧ z + 5 * (m : ℝ) ≤ p.1) at hj
  have hz : z = c := by simp only [z, c, he]
  rw [hz] at hj
  have hm' : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  rcases hi with ⟨hi, hxi⟩ | ⟨hi, hxi⟩ | ⟨hi, hxi⟩ <;>
    rcases hj with ⟨hj, hxj⟩ | ⟨hj, hxj⟩ | ⟨hj, hxj⟩ <;>
    first | exact hs (hi.trans hj.symm) | linarith only [hxi, hxj, hm']

private theorem bendSubdivisionRasterAnchor_vertical {D : PeriodicDrawing G}
    (hD : D.IsPlanar) (hG : G.IsWellFormed) (hd : D.bendSubdivisionGraph.DegreeAtMost 4)
    (k m : ℕ) (i : PeriodicGraph.Incidence D.bendSubdivisionGraph.EdgeCopy) :
    let a := D.bendSubdivisionDrawing.liftPoint i.vertexCopy
    let b := D.bendSubdivisionDrawing.liftPoint
      (⟨i.edge, !i.atTarget⟩ : PeriodicGraph.Incidence _).vertexCopy
    let A := m • D.bendSubdivisionLiftedAnchor hG hd k i
    a.1 = b.1 → a.2 ≠ b.2 → A.1 = (m : ℤ) * (k : ℤ) * a.1 ∧
      A.2 = (m : ℤ) * ((k : ℤ) * a.2 + 10 * (b.2 - a.2).sign) := by
  let a := D.bendSubdivisionDrawing.liftPoint i.vertexCopy
  let b := D.bendSubdivisionDrawing.liftPoint
    (⟨i.edge, !i.atTarget⟩ : PeriodicGraph.Incidence _).vertexCopy
  let anchor := D.bendSubdivisionLiftedAnchor hG hd k i
  change a.1 = b.1 → a.2 ≠ b.2 → (m • anchor).1 = (m : ℤ) * (k : ℤ) * a.1 ∧
    (m • anchor).2 = (m : ℤ) * ((k : ℤ) * a.2 + 10 * (b.2 - a.2).sign)
  intro hx hy
  have hs := bendSubdivisionLiftedAnchor_side hD hG hd k i
  change (match StraightRay.ofDisplacement (b - a) with
    | .right _ => (anchor - k • a).1 = 5
    | .left _ => (anchor - k • a).1 = -5
    | .up => anchor - k • a = (0, 10)
    | .down => anchor - k • a = (0, -10)) at hs
  have ha : anchor = (0, 10 * (b.2 - a.2).sign) + k • a := by
    apply sub_eq_iff_eq_add.mp
    simp only [StraightRay.ofDisplacement, Prod.fst_sub, Prod.snd_sub, hx, sub_self,
      ite_eq_right (show ¬ (0 : ℤ) < 0 from lt_irrefl _), sub_pos] at hs
    rcases lt_or_gt_of_ne hy with h | h
    · simpa only [ite_eq_left h, Int.sign_eq_one_of_pos (sub_pos.mpr h), mul_one] using hs
    · simpa only [ite_eq_right h.not_gt, Int.sign_eq_neg_one_of_neg (sub_neg.mpr h),
        mul_neg, mul_one] using hs
  rw [ha]
  constructor
  · change (m : ℤ) * (0 + (k : ℤ) * a.1) = (m : ℤ) * (k : ℤ) * a.1
    rw [zero_add, mul_assoc]
  · change (m : ℤ) * (10 * (b.2 - a.2).sign + (k : ℤ) * a.2) = _
    rw [add_comm]

private theorem bendSubdivisionRasterCore_vertical_halfPlane {D : PeriodicDrawing G}
    (hD : D.IsPlanar) (hG : G.IsWellFormed) (hd : D.bendSubdivisionGraph.DegreeAtMost 4)
    {k m : ℕ} (hk : 20 ≤ k) (i : PeriodicGraph.Incidence D.bendSubdivisionGraph.EdgeCopy)
    (up : Bool) (hdir : D.bendSubdivisionRay i = if up then .up else .down) {p : ℝ × ℝ}
    (hp : p ∈ support (D.bendSubdivisionRasterCore hG hd k m i.edge)) :
    let y := (m : ℝ) * (k : ℝ) * ((D.bendSubdivisionDrawing.liftPoint i.vertexCopy).2 : ℝ)
    if up then y + 10 * (m : ℝ) ≤ p.2 else p.2 ≤ y - 10 * (m : ℝ) := by
  let N := D.bendSubdivisionDrawing
  let j : PeriodicGraph.Incidence D.bendSubdivisionGraph.EdgeCopy := ⟨i.edge, !i.atTarget⟩
  let a := N.liftPoint i.vertexCopy
  let b := N.liftPoint j.vertexCopy
  let A := m • D.bendSubdivisionLiftedAnchor hG hd k i
  let B := m • D.bendSubdivisionLiftedAnchor hG hd k j
  let y := (m : ℝ) * (k : ℝ) * (a.2 : ℝ)
  change if up then y + 10 * (m : ℝ) ≤ p.2 else p.2 ≤ y - 10 * (m : ℝ)
  change StraightRay.ofDisplacement (b - a) = (if up then .up else .down) at hdir
  have hx : a.1 = b.1 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · rw [StraightRay.ofDisplacement, Prod.fst_sub, ite_eq_left (sub_pos.mpr h)] at hdir
      cases up <;> contradiction
    · rw [StraightRay.ofDisplacement, Prod.fst_sub, ite_eq_right (sub_nonpos.mpr h.le).not_gt,
        ite_eq_left (sub_neg.mpr h)] at hdir
      cases up <;> contradiction
  have hy : a.2 ≠ b.2 := by
    intro h
    have he : a = b := Prod.ext hx h
    obtain ⟨e, _ | _⟩ := i
    · exact bendSubdivisionDrawing_liftPoint_ne hD.1 e he
    · exact bendSubdivisionDrawing_liftPoint_ne hD.1 e he.symm
  simp only [StraightRay.ofDisplacement, Prod.fst_sub, hx, sub_self, Prod.snd_sub, sub_pos,
    ite_eq_right (show ¬ (0 : ℤ) < 0 from lt_irrefl _)] at hdir
  have hji : (⟨j.edge, !j.atTarget⟩ : PeriodicGraph.Incidence _).vertexCopy = i.vertexCopy := by
    obtain ⟨e, _ | _⟩ := i <;> rfl
  have hay := (bendSubdivisionRasterAnchor_vertical hD hG hd k m i hx hy).2
  have hby := (bendSubdivisionRasterAnchor_vertical hD hG hd k m j
    (by rw [hji]; exact hx.symm) (by rw [hji]; exact Ne.symm hy)).2
  rw [hji] at hby
  change B.2 = (m : ℤ) * ((k : ℤ) * b.2 + 10 * (a.2 - b.2).sign) at hby
  change A.2 = (m : ℤ) * ((k : ℤ) * a.2 + 10 * (b.2 - a.2).sign) at hay
  have hbox : p.2 ∈ Set.uIcc (A.2 : ℝ) (B.2 : ℝ) := by
    have h := (rasterSegmentWithHorizontalEnds_box hp).2
    obtain ⟨e, _ | _⟩ := i
    · exact h
    · rwa [Set.uIcc_comm]
  have hA : (A.2 : ℝ) = (m : ℝ) * ((k : ℝ) * a.2 + 10 * (b.2 - a.2).sign) := by
    exact_mod_cast hay
  have hB : (B.2 : ℝ) = (m : ℝ) * ((k : ℝ) * b.2 + 10 * (a.2 - b.2).sign) := by
    exact_mod_cast hby
  rw [hA, hB] at hbox
  have hb := signedAnchor_halfPlane (r := 10) hk hbox
  dsimp only at hb
  cases up
  · have h : b.2 < a.2 := by
      have hn : ¬ a.2 < b.2 := fun hlt => by rw [ite_eq_left hlt] at hdir; contradiction
      exact lt_of_le_of_ne (le_of_not_gt hn) (Ne.symm hy)
    norm_num [Int.sign_eq_neg_one_of_neg (sub_neg.mpr h), y] at hb ⊢
    exact hb
  · have h : a.2 < b.2 := by
      by_contra hn
      rw [ite_eq_right hn] at hdir
      contradiction
    norm_num [Int.sign_eq_one_of_pos (sub_pos.mpr h), y] at hb ⊢
    exact hb

/-- Oppositely directed vertical cores at the same vertex are separated by their anchors. -/
private theorem bendSubdivisionRasterCore_disjoint_of_vertical_opposites {D : PeriodicDrawing G}
    (hD : D.IsPlanar) (hG : G.IsWellFormed) (hd : D.bendSubdivisionGraph.DegreeAtMost 4)
    {k m : ℕ} (hk : 20 ≤ k) (hm : 0 < m)
    {i j : PeriodicGraph.Incidence D.bendSubdivisionGraph.EdgeCopy}
    (hv : i.vertexCopy = j.vertexCopy) (hi : D.bendSubdivisionRay i = .up)
    (hj : D.bendSubdivisionRay j = .down) :
    Disjoint (support (D.bendSubdivisionRasterCore hG hd k m i.edge))
      (support (D.bendSubdivisionRasterCore hG hd k m j.edge)) := by
  refine Set.disjoint_left.mpr fun p hp hq => ?_
  have hp' := bendSubdivisionRasterCore_vertical_halfPlane hD hG hd hk i true hi hp
  have hq' := bendSubdivisionRasterCore_vertical_halfPlane hD hG hd hk j false hj hq
  dsimp only at hp' hq'
  simp only [ite_true, Bool.false_eq_true, ite_false] at hp' hq'
  rw [hv] at hp'
  have hm' : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  linarith only [hp', hq', hm']

private theorem eq_signedAnchor_of_band {x y : ℤ} {r k m : ℕ} {t : ℝ}
    (hk : 2 * r ≤ k)
    (hband : |t - (m : ℝ) * (k : ℝ) * x| ≤ (r : ℝ) * m)
    (ht : t ∈ Set.uIcc ((m : ℝ) * ((k : ℝ) * x + r * (y - x).sign))
      ((m : ℝ) * ((k : ℝ) * y + r * (x - y).sign))) :
    t = (m : ℝ) * ((k : ℝ) * x + r * (y - x).sign) := by
  obtain ⟨hl, hu⟩ := abs_le.mp hband
  rcases signedAnchor_halfPlane hk ht with ⟨hs, h⟩ | ⟨hs, h⟩ | ⟨hs, h⟩
  · rw [hs, Int.cast_neg, Int.cast_one]
    linarith only [hl, h]
  · simpa only [hs, Int.cast_zero, mul_zero, add_zero, mul_assoc] using h
  · rw [hs, Int.cast_one]
    linarith only [hu, h]

/-- A raster core and a fan at one of its incident vertices can meet only at the anchor
of the core's own incidence. -/
theorem bendSubdivisionRasterCore_contactFan {D : PeriodicDrawing G}
    (hD : D.IsPlanar) (hG : G.IsWellFormed) (hd : D.bendSubdivisionGraph.DegreeAtMost 4)
    {k m : ℕ} (hk : 20 ≤ k) {e : D.bendSubdivisionGraph.EdgeCopy} (target : Bool)
    {i : PeriodicGraph.Incidence D.bendSubdivisionGraph.EdgeCopy}
    (hv : i.vertexCopy = (⟨e, target⟩ : PeriodicGraph.Incidence _).vertexCopy) {p : ℝ × ℝ}
    (hc : p ∈ support (D.bendSubdivisionRasterCore hG hd k m e))
    (hf : p ∈ support (D.bendSubdivisionLiftedFan hG hd k m i)) :
    p = realPoint (m • D.bendSubdivisionLiftedAnchor hG hd k ⟨e, target⟩) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simpa only [zero_smul] using bendSubdivisionRasterCore_support_zero hG hd k hc
  let N := D.bendSubdivisionDrawing
  let j : PeriodicGraph.Incidence D.bendSubdivisionGraph.EdgeCopy := ⟨e, target⟩
  let j' : PeriodicGraph.Incidence D.bendSubdivisionGraph.EdgeCopy := ⟨e, !target⟩
  let a := N.liftPoint j.vertexCopy
  let b := N.liftPoint j'.vertexCopy
  let anchor (t : Bool) := m • D.bendSubdivisionLiftedAnchor hG hd k ⟨e, t⟩
  let A := anchor target
  let B := anchor (!target)
  change p = realPoint A
  have hbox : p.1 ∈ Set.uIcc (A.1 : ℝ) (B.1 : ℝ) ∧ p.2 ∈ Set.uIcc (A.2 : ℝ) (B.2 : ℝ) := by
    obtain ⟨hx, hy⟩ := rasterSegmentWithHorizontalEnds_box hc
    cases target
    · exact ⟨hx, hy⟩
    · rw [Set.uIcc_comm (a := (A.1 : ℝ)), Set.uIcc_comm (a := (A.2 : ℝ))]
      exact ⟨hx, hy⟩
  obtain ⟨hcols, hrows⟩ := hbox
  by_cases hx : a.1 = b.1
  · have hy : a.2 ≠ b.2 := by
      intro hy
      have he := Prod.ext hx hy
      have hn := bendSubdivisionDrawing_liftPoint_ne hD.1 e
      cases target
      · exact hn he
      · exact hn he.symm
    obtain ⟨ha, hya⟩ := bendSubdivisionRasterAnchor_vertical hD hG hd k m j hx hy
    have hb : B.1 = (m : ℤ) * (k : ℤ) * b.1 ∧
        B.2 = (m : ℤ) * ((k : ℤ) * b.2 + 10 * (a.2 - b.2).sign) := by
      have h := bendSubdivisionRasterAnchor_vertical hD hG hd k m j'
      cases target <;> exact h hx.symm (Ne.symm hy)
    have hcol : A.1 = B.1 := ha.trans (hx ▸ hb.1.symm)
    have hay : (A.2 : ℝ) = (m : ℝ) * ((k : ℝ) * a.2 + 10 * (b.2 - a.2).sign) := by
      exact_mod_cast hya
    have hby : (B.2 : ℝ) = (m : ℝ) * ((k : ℝ) * b.2 + 10 * (a.2 - b.2).sign) := by
      exact_mod_cast hb.2
    rw [← hcol, Set.uIcc_self, Set.mem_singleton_iff] at hcols
    have h := D.bendSubdivisionLiftedFan_near hG hd k m hf
    rw [hv, realPoint_nsmul, Prod.dist_eq] at h
    have hband := (le_max_right _ _).trans h
    rw [Real.dist_eq] at hband
    change |p.2 - ((m * k : ℕ) : ℝ) * (a.2 : ℝ)| ≤ _ at hband
    rw [Nat.cast_mul] at hband
    rw [hay, hby] at hrows
    exact Prod.ext hcols ((eq_signedAnchor_of_band hk hband hrows).trans hay.symm)
  · have hx₀ : (N.liftPoint e.source).1 ≠ (N.liftPoint e.target).1 := by
      cases target
      · exact hx
      · exact Ne.symm hx
    have hband := D.bendSubdivisionLiftedFan_x_bounds hG hd k m hf
    rw [hv, realPoint_nsmul] at hband
    change |p.1 - ((m * k : ℕ) : ℝ) * (a.1 : ℝ)| ≤ _ at hband
    rw [Nat.cast_mul] at hband
    have hsign (t : Bool) :
        ((anchor t).1 : ℝ) = (m : ℝ) *
          ((k : ℝ) * (N.liftPoint (⟨e, t⟩ : PeriodicGraph.Incidence _).vertexCopy).1 +
            5 * ((N.liftPoint (⟨e, !t⟩ : PeriodicGraph.Incidence _).vertexCopy).1 -
              (N.liftPoint (⟨e, t⟩ : PeriodicGraph.Incidence _).vertexCopy).1).sign) := by
      have h := bendSubdivisionLiftedAnchor_x hD hG hd k ⟨e, t⟩
      dsimp only at h
      have he := congrArg (fun z : ℤ => (m : ℤ) * z) h
      exact_mod_cast he
    have ha : (A.1 : ℝ) = (m : ℝ) * ((k : ℝ) * a.1 + 5 * (b.1 - a.1).sign) := hsign target
    have hb : (B.1 : ℝ) = (m : ℝ) * ((k : ℝ) * b.1 + 5 * (a.1 - b.1).sign) := by
      cases target <;> exact hsign _
    rw [ha, hb] at hcols
    have he := (eq_signedAnchor_of_band (r := 5) (by omega) hband hcols).trans ha.symm
    have hk₀ : 12 ≤ k := by omega
    have hgap₀ : (anchor false).1 ≠ (anchor true).1 := by
      have h := bendSubdivisionRasterAnchors_columnGap hD hG hd hk₀ hm hx₀
      change 2 ≤ |(anchor true).1 - (anchor false).1| at h
      intro hEq
      rw [hEq, sub_self, abs_zero] at h
      omega
    have hgap : A.1 ≠ B.1 := by cases target <;> first | exact hgap₀ | exact Ne.symm hgap₀
    have hi : p.1 ∈ Set.uIoo (A.1 : ℝ) (B.1 : ℝ) ∨ p = realPoint A ∨ p = realPoint B := by
      have h : p.1 ∈ Set.uIoo ((anchor false).1 : ℝ) ((anchor true).1 : ℝ) ∨
          p = realPoint (anchor false) ∨ p = realPoint (anchor true) :=
        bendSubdivisionRasterCore_horizontal_interior hD hG hd hk₀ hx₀ hc
      cases target
      · exact h
      · rw [Set.uIoo_comm] at h
        tauto
    rcases hi with hi | hp | hp
    · rw [he] at hi
      exact (Set.left_notMem_uIoo hi).elim
    · exact hp
    · exact (hgap (Int.cast_inj.mp (he.symm.trans (congrArg Prod.fst hp)))).elim

/-- At an incident vertex, a raster core avoids the fans of all other incidences. -/
theorem bendSubdivisionRasterCore_disjointOtherFan {D : PeriodicDrawing G}
    (hD : D.IsPlanar) (hG : G.IsWellFormed) (hd : D.bendSubdivisionGraph.DegreeAtMost 4)
    {k m : ℕ} (hk : 20 ≤ k) (hm : 0 < m) {e : D.bendSubdivisionGraph.EdgeCopy} (target : Bool)
    {i : PeriodicGraph.Incidence D.bendSubdivisionGraph.EdgeCopy}
    (hv : i.vertexCopy = (⟨e, target⟩ : PeriodicGraph.Incidence _).vertexCopy)
    (hne : i ≠ ⟨e, target⟩) :
    Disjoint (support (D.bendSubdivisionRasterCore hG hd k m e))
      (support (D.bendSubdivisionLiftedFan hG hd k m i)) := by
  let j : PeriodicGraph.Incidence D.bendSubdivisionGraph.EdgeCopy := ⟨e, target⟩
  refine Set.disjoint_left.mpr fun p hc hf => ?_
  have hp := bendSubdivisionRasterCore_contactFan hD hG hd hk target hv hc hf
  have hj : p ∈ support (D.bendSubdivisionLiftedFan hG hd k m j) := by
    rw [hp]
    exact Or.inl ⟨_, List.mem_of_getLast? (D.bendSubdivisionLiftedFan_endpoints hG hd k m j).2, rfl⟩
  have he := bendSubdivisionLiftedFan_contact hD hG hd k m hv.symm hne.symm hj hf
  change p = realPoint (m • D.bendSubdivisionLiftedAnchor hG hd k j) at hp
  have h := realPoint_injective (hp.symm.trans he)
  rw [mul_smul] at h
  have h := nsmul_right_injective hm.ne' h
  have hs := bendSubdivisionLiftedAnchor_side hD hG hd k j
  dsimp only at hs
  rw [h, sub_self] at hs
  cases hr : D.bendSubdivisionRay j
  · norm_num [hr] at hs
  · norm_num [hr] at hs
  · have hz : (0 : Point) = (0, 10) := by simpa only [hr] using hs
    have hn : (0 : ℤ) = 10 := congrArg Prod.snd hz
    norm_num at hn
  · have hz : (0 : Point) = (0, -10) := by simpa only [hr] using hs
    have hn : (0 : ℤ) = -10 := congrArg Prod.snd hz
    norm_num at hn

/-- An anchor shifts by the same scaled period as its lifted incidence. -/
theorem bendSubdivisionLiftedAnchor_translate (D : PeriodicDrawing G) (hG : G.IsWellFormed)
    (hd : D.bendSubdivisionGraph.DegreeAtMost 4) (k : ℕ)
    (i : PeriodicGraph.Incidence D.bendSubdivisionGraph.EdgeCopy) (z : Fin d → ℤ) :
    D.bendSubdivisionLiftedAnchor hG hd k (i.translate z) =
      D.bendSubdivisionLiftedAnchor hG hd k i + k • D.bendSubdivisionDrawing.cellOffset z := by
  have h := congrArg (fun v => k • D.bendSubdivisionDrawing.liftPoint v)
    (i.vertexCopy_translate z)
  simp only [PeriodicDrawing.liftPoint_translate, nsmul_add] at h
  unfold bendSubdivisionLiftedAnchor
  dsimp only
  rw [h, ← add_assoc]
  congr 1
  cases i with
  | mk e target => cases target <;> rfl

/-- Translating an edge copy translates its entire raster core by the scaled period. -/
theorem bendSubdivisionRasterCore_translate (D : PeriodicDrawing G) (hG : G.IsWellFormed)
    (hd : D.bendSubdivisionGraph.DegreeAtMost 4) (k m : ℕ) (e : D.bendSubdivisionGraph.EdgeCopy)
    (z : Fin d → ℤ) :
    D.bendSubdivisionRasterCore hG hd k m (e.translate z) =
      translate ((m * k) • D.bendSubdivisionDrawing.cellOffset z)
        (D.bendSubdivisionRasterCore hG hd k m e) := by
  unfold bendSubdivisionRasterCore
  change rasterSegmentWithHorizontalEnds
    (m • D.bendSubdivisionLiftedAnchor hG hd k
      ((⟨e, false⟩ : PeriodicGraph.Incidence D.bendSubdivisionGraph.EdgeCopy).translate z))
    (m • D.bendSubdivisionLiftedAnchor hG hd k
      ((⟨e, true⟩ : PeriodicGraph.Incidence D.bendSubdivisionGraph.EdgeCopy).translate z)) = _
  rw [D.bendSubdivisionLiftedAnchor_translate, D.bendSubdivisionLiftedAnchor_translate,
    nsmul_add, nsmul_add, ← mul_smul, rasterSegmentWithHorizontalEnds_translate]

private theorem bendSubdivisionLiftedAnchor_dist (D : PeriodicDrawing G) (hG : G.IsWellFormed)
    (hd : D.bendSubdivisionGraph.DegreeAtMost 4) (k m : ℕ)
    (i : PeriodicGraph.Incidence D.bendSubdivisionGraph.EdgeCopy) :
    dist (realPoint (m • D.bendSubdivisionLiftedAnchor hG hd k i))
      (realPoint ((m * k) • D.bendSubdivisionDrawing.liftPoint i.vertexCopy)) ≤ 10 * (m : ℝ) := by
  have hlast := (D.bendSubdivisionLiftedFan_endpoints hG hd k m i).2
  have hn : D.bendSubdivisionLiftedFan hG hd k m i ≠ [] := fun h => by
    simp only [h, List.getLast?_nil, reduceCtorEq] at hlast
  rw [List.getLast?_eq_getLast_of_ne_nil hn] at hlast
  exact D.bendSubdivisionLiftedFan_near hG hd k m
    (.inl ⟨_, Option.some.inj hlast ▸ List.getLast_mem hn, rfl⟩)

/-- Every point of a rasterized core lies within `10 * m + 3` of the original straight segment
scaled by both dilation factors. -/
theorem bendSubdivisionRasterCore_near (D : PeriodicDrawing G) (hG : G.IsWellFormed)
    (hd : D.bendSubdivisionGraph.DegreeAtMost 4) (k m : ℕ)
    {e : D.bendSubdivisionGraph.EdgeCopy} {p : ℝ × ℝ}
    (hp : p ∈ support (D.bendSubdivisionRasterCore hG hd k m e)) :
    ∃ q ∈ segment ((m * k) • D.bendSubdivisionDrawing.liftPoint e.source)
        ((m * k) • D.bendSubdivisionDrawing.liftPoint e.target),
      dist p q ≤ 10 * (m : ℝ) + 3 := by
  obtain ⟨q, hq, hpq⟩ := rasterSegmentWithHorizontalEnds_near hp
  obtain ⟨x, hx, hqx⟩ := segment_near_of_endpoints_near
    (D.bendSubdivisionLiftedAnchor_dist hG hd k m ⟨e, false⟩)
    (D.bendSubdivisionLiftedAnchor_dist hG hd k m ⟨e, true⟩) hq
  exact ⟨x, hx, (dist_triangle p q x).trans (by linarith only [hpq, hqx])⟩

omit [DecidableEq V] in
/-- Every lifted subdivision segment spans at most twice the grid size in each coordinate. -/
theorem bendSubdivision_span_le {D : PeriodicDrawing G} (hD : D.HasEndpoints)
    (hL : D.IsLocal) (e : D.bendSubdivisionGraph.EdgeCopy) :
    let a := D.bendSubdivisionDrawing.liftPoint e.source
    let b := D.bendSubdivisionDrawing.liftPoint e.target
    |b.1 - a.1| ≤ 2 * (D.gridSize : ℤ) ∧ |b.2 - a.2| ≤ 2 * (D.gridSize : ℤ) := by
  have h := (D.liftRoute_bendSubdivision_eq_endpoints e).symm.trans
    (liftRoute_bendSubdivision_eq hD e)
  obtain ⟨ha, hb⟩ := List.cons.inj h
  have hb' := (List.cons.inj hb).1
  rw [ha, hb']
  exact (D.bendSegmentCopy e).coordinate_span_le hL

/-- Moving the scaled subdivision endpoints to their fan anchors preserves the strict
order of nonvertical slopes measured per unit of outward horizontal displacement. The
anchored slopes remain bounded by a linear function of the original grid size. -/
private theorem bendSubdivisionLiftedAnchors_slope_order {D : PeriodicDrawing G}
    (hD : D.HasEndpoints) (hG : G.IsWellFormed) (hL : D.IsLocal)
    (hd : D.bendSubdivisionGraph.DegreeAtMost 4)
    {k : ℕ} (hk : 160 * (D.gridSize : ℤ) + 800 < k)
    (i j : PeriodicGraph.Incidence D.bendSubdivisionGraph.EdgeCopy) :
    let opposite := fun l : PeriodicGraph.Incidence D.bendSubdivisionGraph.EdgeCopy =>
      (⟨l.edge, !l.atTarget⟩ : PeriodicGraph.Incidence D.bendSubdivisionGraph.EdgeCopy)
    let u := fun l => D.bendSubdivisionDrawing.liftPoint (opposite l).vertexCopy -
      D.bendSubdivisionDrawing.liftPoint l.vertexCopy
    let w := fun l => D.bendSubdivisionLiftedAnchor hG hd k (opposite l) -
      D.bendSubdivisionLiftedAnchor hG hd k l
    let slope := fun p : Point => (p.2 : ℝ) / |(p.1 : ℝ)|
    (u i).1 ≠ 0 → (u j).1 ≠ 0 → slope (u i) < slope (u j) →
      (w i).1 ≠ 0 ∧ (w j).1 ≠ 0 ∧ slope (w i) < slope (w j) ∧
        |slope (w j)| ≤ 4 * (D.gridSize : ℝ) + 1 := by
  let opposite := fun l : PeriodicGraph.Incidence D.bendSubdivisionGraph.EdgeCopy =>
    (⟨l.edge, !l.atTarget⟩ : PeriodicGraph.Incidence D.bendSubdivisionGraph.EdgeCopy)
  let u := fun l => D.bendSubdivisionDrawing.liftPoint (opposite l).vertexCopy -
    D.bendSubdivisionDrawing.liftPoint l.vertexCopy
  let w := fun l => D.bendSubdivisionLiftedAnchor hG hd k (opposite l) -
    D.bendSubdivisionLiftedAnchor hG hd k l
  let slope := fun p : Point => (p.2 : ℝ) / |(p.1 : ℝ)|
  let n := fun p : Point => ((|p.1|, p.2) : Point)
  let δ := fun l : PeriodicGraph.Incidence D.bendSubdivisionGraph.EdgeCopy =>
    ((n (w l)).1 - (k : ℤ) * (n (u l)).1, (n (w l)).2 - (k : ℤ) * (n (u l)).2)
  let B : ℤ := 2 * (D.gridSize : ℤ)
  change (u i).1 ≠ 0 → (u j).1 ≠ 0 → slope (u i) < slope (u j) →
    (w i).1 ≠ 0 ∧ (w j).1 ≠ 0 ∧ slope (w i) < slope (w j) ∧ _
  intro hi hj horder
  have hspan (l : PeriodicGraph.Incidence D.bendSubdivisionGraph.EdgeCopy) :
      |(n (u l)).1| ≤ B ∧ |(n (u l)).2| ≤ B := by
    have h := bendSubdivision_span_le hD hL l.edge
    obtain ⟨e, target⟩ := l
    cases target
    · change abs (|(D.bendSubdivisionDrawing.liftPoint e.target).1 -
        (D.bendSubdivisionDrawing.liftPoint e.source).1|) ≤ B ∧
        |(D.bendSubdivisionDrawing.liftPoint e.target).2 -
          (D.bendSubdivisionDrawing.liftPoint e.source).2| ≤ B
      simpa only [abs_abs] using h
    · change |(D.bendSubdivisionDrawing.liftPoint e.target).1 -
        (D.bendSubdivisionDrawing.liftPoint e.source).1| ≤ B ∧
        |(D.bendSubdivisionDrawing.liftPoint e.target).2 -
          (D.bendSubdivisionDrawing.liftPoint e.source).2| ≤ B at h
      change abs (|(D.bendSubdivisionDrawing.liftPoint e.source).1 -
        (D.bendSubdivisionDrawing.liftPoint e.target).1|) ≤ B ∧
        |(D.bendSubdivisionDrawing.liftPoint e.source).2 -
          (D.bendSubdivisionDrawing.liftPoint e.target).2| ≤ B
      simpa only [abs_abs, abs_sub_comm] using h
  have herror (l : PeriodicGraph.Incidence D.bendSubdivisionGraph.EdgeCopy) :
      |(δ l).1| ≤ 20 ∧ |(δ l).2| ≤ 20 := by
    have he := D.bendSubdivisionLiftedAnchor_displacement_error hG hd k l
    change |(w l).1 - (k : ℤ) * (u l).1| ≤ 10 ∧ |(w l).2 - (k : ℤ) * (u l).2| ≤ 20 at he
    refine ⟨?_, he.2⟩
    change abs (|(w l).1| - (k : ℤ) * |(u l).1|) ≤ 20
    rw [← abs_of_nonneg (Int.natCast_nonneg k), ← abs_mul]
    exact (abs_abs_sub_abs_le_abs_sub _ _).trans (he.1.trans (by decide))
  have hcancel (l : PeriodicGraph.Incidence D.bendSubdivisionGraph.EdgeCopy) :
      (k : ℤ) * (n (u l)).1 + (δ l).1 = (n (w l)).1 ∧
        (k : ℤ) * (n (u l)).2 + (δ l).2 = (n (w l)).2 := by
    simp only [δ]
    omega
  have hi₀ : 0 < (n (u i)).1 := abs_pos.mpr hi
  have hj₀ : 0 < (n (u j)).1 := abs_pos.mpr hj
  have hk₀ : (2 * 20 : ℤ) < k := by
    have hM : 0 ≤ (D.gridSize : ℤ) := Int.natCast_nonneg _
    omega
  have hk₁ : 4 * B * 20 + 2 * 20 * 20 < (k : ℤ) := by
    dsimp only [B]
    omega
  have hu₀ := horizontal_slope_bound_of_perturbation hi₀ (hspan i).2 (herror i).1 (herror i).2 hk₀
  have hv₀ := horizontal_slope_bound_of_perturbation hj₀ (hspan j).2 (herror j).1 (herror j).2 hk₀
  rw [(hcancel i).1, (hcancel i).2] at hu₀
  rw [(hcancel j).1, (hcancel j).2] at hv₀
  dsimp only [slope] at horder
  rw [← Int.cast_abs, ← Int.cast_abs] at horder
  change ((n (u i)).2 : ℝ) / (n (u i)).1 < ((n (u j)).2 : ℝ) / (n (u j)).1 at horder
  have hdet : 0 < (n (u i)).1 * (n (u j)).2 - (n (u i)).2 * (n (u j)).1 := by
    have hz := (div_lt_div_iff₀ (by exact_mod_cast hi₀) (by exact_mod_cast hj₀)).mp horder
    have hz' : (0 : ℝ) < (n (u i)).1 * ((n (u j)).2 : ℝ) -
        (n (u i)).2 * ((n (u j)).1 : ℝ) := by linarith only [hz]
    exact_mod_cast hz'
  have hd' := det_pos_of_bounded_perturbation (hspan i) (hspan j) (herror i) (herror j) hk₁ hdet
  rw [(hcancel i).1, (hcancel i).2, (hcancel j).1, (hcancel j).2] at hd'
  refine ⟨abs_pos.mp hu₀.1, abs_pos.mp hv₀.1, ?_, ?_⟩
  · dsimp only [slope]
    rw [← Int.cast_abs, ← Int.cast_abs]
    change ((n (w i)).2 : ℝ) / (n (w i)).1 < ((n (w j)).2 : ℝ) / (n (w j)).1
    apply (div_lt_div_iff₀ (by exact_mod_cast hu₀.1) (by exact_mod_cast hv₀.1)).mpr
    rw [mul_comm ((n (w j)).2 : ℝ)]
    exact_mod_cast (sub_pos.mp hd')
  · dsimp only [slope]
    rw [← Int.cast_abs]
    change abs (((n (w j)).2 : ℝ) / (n (w j)).1) ≤ 4 * (D.gridSize : ℝ) + 1
    have hpos : (0 : ℝ) < (n (w j)).1 := by exact_mod_cast hv₀.1
    rw [abs_div, abs_of_pos hpos]
    apply (div_le_iff₀ hpos).mpr
    have h : |(n (w j)).2| ≤ (4 * (D.gridSize : ℤ) + 1) * (n (w j)).1 := by
      rw [show 4 * (D.gridSize : ℤ) + 1 = 2 * B + 1 by dsimp only [B]; ring]
      exact hv₀.2
    exact_mod_cast h

/-- At a shared vertex, two cores leaving through the same vertical side are disjoint
when the outgoing slopes are distinct and both dilations meet the indicated bounds.
The order is taken from the lower ray to the higher ray as viewed from the vertex. -/
private theorem bendSubdivisionRasterCore_disjoint_of_ordered_sameSide {D : PeriodicDrawing G}
    (hD : D.IsPlanar) (hG : G.IsWellFormed) (hL : D.IsLocal)
    (hd : D.bendSubdivisionGraph.DegreeAtMost 4) {k m : ℕ}
    (hk : 160 * (D.gridSize : ℤ) + 800 < k) (hm : 12 * D.gridSize + 6 < m)
    {i j : PeriodicGraph.Incidence D.bendSubdivisionGraph.EdgeCopy}
    (hv : i.vertexCopy = j.vertexCopy) (right : Bool) {s t : ℚ}
    (hs : if right then s < t else t < s)
    (hi : D.bendSubdivisionRay i = if right then .right s else .left s)
    (hj : D.bendSubdivisionRay j = if right then .right t else .left t) :
    Disjoint (support (D.bendSubdivisionRasterCore hG hd k m i.edge))
      (support (D.bendSubdivisionRasterCore hG hd k m j.edge)) := by
  let opposite := fun l : PeriodicGraph.Incidence D.bendSubdivisionGraph.EdgeCopy =>
    (⟨l.edge, !l.atTarget⟩ : PeriodicGraph.Incidence D.bendSubdivisionGraph.EdgeCopy)
  let N := D.bendSubdivisionDrawing
  let u := fun l => N.liftPoint (opposite l).vertexCopy - N.liftPoint l.vertexCopy
  let A := fun l => D.bendSubdivisionLiftedAnchor hG hd k l
  let w := fun l => A (opposite l) - A l
  let a := fun l => m • A l
  let b := fun l => a (opposite l)
  let slope := fun p : Point => (p.2 : ℝ) / |(p.1 : ℝ)|
  have raw (l : PeriodicGraph.Incidence D.bendSubdivisionGraph.EdgeCopy) {r : ℚ}
      (h : D.bendSubdivisionRay l = if right then .right r else .left r) :
      (u l).1 ≠ 0 ∧ slope (u l) = if right then (r : ℝ) else -r := by
    change StraightRay.ofDisplacement (u l) = (if right then .right r else .left r) at h
    cases right
    · have ⟨hx, hy⟩ := StraightRay.ofDisplacement_eq_left_iff.mp h
      refine ⟨hx.ne, ?_⟩
      have hx' : ((u l).1 : ℝ) < 0 := by exact_mod_cast hx
      have hy' : ((u l).2 : ℝ) / (u l).1 = (r : ℝ) := by exact_mod_cast hy
      change ((u l).2 : ℝ) / |((u l).1 : ℝ)| = -(r : ℝ)
      rw [abs_of_neg hx', div_neg, hy']
    · have ⟨hx, hy⟩ := StraightRay.ofDisplacement_eq_right_iff.mp h
      refine ⟨hx.ne', ?_⟩
      have hx' : 0 < ((u l).1 : ℝ) := by exact_mod_cast hx
      change ((u l).2 : ℝ) / |((u l).1 : ℝ)| = (r : ℝ)
      rw [abs_of_pos hx']
      exact_mod_cast hy
  obtain ⟨hui, hsi⟩ := raw i hi
  obtain ⟨huj, hsj⟩ := raw j hj
  have hlt : slope (u i) < slope (u j) := by
    rw [hsi, hsj]
    cases right
    · change -(s : ℝ) < -(t : ℝ)
      exact neg_lt_neg (by exact_mod_cast (show t < s from hs))
    · change (s : ℝ) < (t : ℝ)
      exact_mod_cast (show s < t from hs)
  obtain ⟨hwi, hwj, hwlt, hwbound⟩ :=
    bendSubdivisionLiftedAnchors_slope_order hD.1.endpoints hG hL hd hk i j hui huj hlt
  have hports : (A i).2 + 2 ≤ (A j).2 := by
    cases right
    · exact bendSubdivisionLiftedAnchor_height_order hD hG hd k hv.symm false hs hj hi
    · exact bendSubdivisionLiftedAnchor_height_order hD hG hd k hv true hs hi hj
  have hcolumn : (A i).1 = (A j).1 := by
    have hxi := bendSubdivisionLiftedAnchor_side hD hG hd k i
    have hxj := bendSubdivisionLiftedAnchor_side hD hG hd k j
    dsimp only at hxi hxj
    rw [hi] at hxi
    rw [hj] at hxj
    have hcenter := congrArg (fun v => (k • N.liftPoint v).1) hv
    cases right
    · change (A i).1 - (k • N.liftPoint i.vertexCopy).1 = -5 at hxi
      change (A j).1 - (k • N.liftPoint j.vertexCopy).1 = -5 at hxj
      omega
    · change (A i).1 - (k • N.liftPoint i.vertexCopy).1 = 5 at hxi
      change (A j).1 - (k • N.liftPoint j.vertexCopy).1 = 5 at hxj
      omega
  have hcol : (a i).1 = (a j).1 := by
    change (m : ℤ) * (A i).1 = (m : ℤ) * (A j).1
    rw [hcolumn]
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hscale (l : PeriodicGraph.Incidence D.bendSubdivisionGraph.EdgeCopy) :
      b l - a l = m • w l := by rw [smul_sub]
  have hx (l : PeriodicGraph.Incidence D.bendSubdivisionGraph.EdgeCopy) :
      ((b l).1 : ℝ) - (a l).1 = (m : ℝ) * (w l).1 := by
    exact_mod_cast (show (b l).1 - (a l).1 = (m : ℤ) * (w l).1 from congrArg Prod.fst (hscale l))
  have hy (l : PeriodicGraph.Incidence D.bendSubdivisionGraph.EdgeCopy) :
      ((b l).2 : ℝ) - (a l).2 = (m : ℝ) * (w l).2 := by
    exact_mod_cast (show (b l).2 - (a l).2 = (m : ℤ) * (w l).2 from congrArg Prod.snd (hscale l))
  have hwidth (l : PeriodicGraph.Incidence D.bendSubdivisionGraph.EdgeCopy) (hl : (w l).1 ≠ 0) :
      (a l).1 ≠ (b l).1 := by
    intro he
    have he' := hx l
    rw [he, sub_self] at he'
    exact (mul_ne_zero hm'.ne' (by exact_mod_cast hl)) he'.symm
  have scaledSlope (l : PeriodicGraph.Incidence D.bendSubdivisionGraph.EdgeCopy) :
      (((b l).2 : ℝ) - (a l).2) / |((b l).1 : ℝ) - (a l).1| = slope (w l) := by
    rw [hy, hx, abs_mul, abs_of_pos hm', mul_div_mul_left _ _ hm'.ne']
  have hnear (l : PeriodicGraph.Incidence D.bendSubdivisionGraph.EdgeCopy) (p : ℝ × ℝ)
      (hp : p ∈ support (D.bendSubdivisionRasterCore hG hd k m l.edge)) :
      ∃ q ∈ segment (a l) (b l), dist p q ≤ 3 := by
    obtain ⟨e, _ | _⟩ := l
    · exact rasterSegmentWithHorizontalEnds_near hp
    · obtain ⟨q, hq, hdist⟩ := rasterSegmentWithHorizontalEnds_near hp
      refine ⟨q, ?_, hdist⟩
      rw [segment, segment_symm]
      exact hq
  have hgap : 2 * (m : ℝ) ≤ ((a j).2 : ℝ) - (a i).2 := by
    have h := mul_le_mul_of_nonneg_left hports (Int.natCast_nonneg m)
    have h' : (m : ℝ) * ((A i).2 + (2 : ℝ)) ≤ (m : ℝ) * (A j).2 := by exact_mod_cast h
    change 2 * (m : ℝ) ≤ ↑((m : ℤ) * (A j).2) - ↑((m : ℤ) * (A i).2)
    push_cast
    linarith only [h']
  apply disjoint_of_ordered_segment_neighborhoods (hwidth i hwi) (hwidth j hwj) hcol
    (hnear i) (hnear j)
  · rw [scaledSlope, scaledSlope]
    exact hwlt.le
  · rw [scaledSlope]
    have hm₁ : 12 * (D.gridSize : ℝ) + 6 < m := by exact_mod_cast hm
    linarith only [hgap, hwbound, hm₁]

private theorem straightRay_sign_ofDisplacement (p : Point) :
    match StraightRay.ofDisplacement p with
    | .right _ => p.1.sign = 1
    | .left _ => p.1.sign = -1
    | .up | .down => p.1.sign = 0 := by
  rcases lt_trichotomy p.1 0 with h | h | h
  · simp [StraightRay.ofDisplacement, h, h.not_gt, Int.sign_eq_neg_one_of_neg h]
  · by_cases hy : 0 < p.2 <;> simp [StraightRay.ofDisplacement, h, hy]
  · simp [StraightRay.ofDisplacement, h, Int.sign_eq_one_of_pos h]

/-- Distinct incidences at a common lifted vertex have disjoint raster cores after the
two indicated linear dilations. -/
private theorem bendSubdivisionRasterCore_disjoint_of_incident {D : PeriodicDrawing G}
    (hD : D.IsPlanar) (hG : G.IsWellFormed) (hL : D.IsLocal)
    (hd : D.bendSubdivisionGraph.DegreeAtMost 4) {k m : ℕ}
    (hk : 160 * (D.gridSize : ℤ) + 800 < k) (hm : 12 * D.gridSize + 6 < m)
    {i j : PeriodicGraph.Incidence D.bendSubdivisionGraph.EdgeCopy}
    (hv : i.vertexCopy = j.vertexCopy) (hne : i ≠ j) :
    Disjoint (support (D.bendSubdivisionRasterCore hG hd k m i.edge))
      (support (D.bendSubdivisionRasterCore hG hd k m j.edge)) := by
  have hGrid : 0 ≤ (D.gridSize : ℤ) := Int.natCast_nonneg _
  have hk₀ : 20 ≤ k := by omega
  have hm₀ : 0 < m := by omega
  have hrays : D.bendSubdivisionRay i ≠ D.bendSubdivisionRay j := fun h =>
    hne (bendSubdivisionRay_injOn hD i.vertexCopy rfl hv.symm h)
  let x := fun l : PeriodicGraph.Incidence D.bendSubdivisionGraph.EdgeCopy =>
    (D.bendSubdivisionDrawing.liftPoint l.vertexCopy).1
  let s := fun l : PeriodicGraph.Incidence D.bendSubdivisionGraph.EdgeCopy =>
    (x ⟨l.edge, !l.atTarget⟩ - x l).sign
  have hsign (l : PeriodicGraph.Incidence D.bendSubdivisionGraph.EdgeCopy) :
      match D.bendSubdivisionRay l with
      | .right _ => s l = 1
      | .left _ => s l = -1
      | .up | .down => s l = 0 :=
    straightRay_sign_ofDisplacement (D.bendSubdivisionDrawing.liftPoint
      (⟨l.edge, !l.atTarget⟩ : PeriodicGraph.Incidence _).vertexCopy -
      D.bendSubdivisionDrawing.liftPoint l.vertexCopy)
  have hsi := hsign i
  have hsj := hsign j
  cases hi : D.bendSubdivisionRay i <;> cases hj : D.bendSubdivisionRay j
  all_goals try
    first
    | exact (hrays (hi.trans hj.symm)).elim
    | exact bendSubdivisionRasterCore_disjoint_of_vertical_opposites hD hG hd hk₀ hm₀ hv hi hj
    | exact (bendSubdivisionRasterCore_disjoint_of_vertical_opposites hD hG hd hk₀ hm₀
        hv.symm hj hi).symm
    | apply bendSubdivisionRasterCore_disjoint_of_horizontalSign_ne hD hG hd (by omega) hm₀ hv
      change s i ≠ s j
      rw [hi] at hsi
      rw [hj] at hsj
      rw [hsi, hsj]
      decide
  case right.right a b =>
    have hab : a ≠ b := fun h => hrays (hi.trans ((congrArg StraightRay.right h).trans hj.symm))
    rcases lt_or_gt_of_ne hab with h | h
    · exact bendSubdivisionRasterCore_disjoint_of_ordered_sameSide hD hG hL hd hk hm hv true h hi hj
    · exact (bendSubdivisionRasterCore_disjoint_of_ordered_sameSide hD hG hL hd hk hm
        hv.symm true h hj hi).symm
  case left.left a b =>
    have hab : a ≠ b := fun h => hrays (hi.trans ((congrArg StraightRay.left h).trans hj.symm))
    rcases lt_or_gt_of_ne hab with h | h
    · exact (bendSubdivisionRasterCore_disjoint_of_ordered_sameSide hD hG hL hd hk hm
        hv.symm false h hj hi).symm
    · exact bendSubdivisionRasterCore_disjoint_of_ordered_sameSide hD hG hL hd hk hm
        hv false h hi hj

/-- Under a linear first dilation, disjoint subdivision edges have disjoint raster cores
for every positive second dilation. -/
theorem bendSubdivisionRasterCore_disjoint {D : PeriodicDrawing G} (hD : D.HasEndpoints)
    (hG : G.IsWellFormed) (hL : D.IsLocal) (hd : D.bendSubdivisionGraph.DegreeAtMost 4)
    {k m : ℕ} (hk : 52 * (2 * (D.gridSize : ℝ) + 1) < k) (hm : 0 < m)
    {e f : D.bendSubdivisionGraph.EdgeCopy}
    (he : Disjoint (support (D.bendSubdivisionDrawing.liftRoute e))
      (support (D.bendSubdivisionDrawing.liftRoute f))) :
    Disjoint (support (D.bendSubdivisionRasterCore hG hd k m e))
      (support (D.bendSubdivisionRasterCore hG hd k m f)) := by
  rw [D.liftRoute_bendSubdivision_eq_endpoints, D.liftRoute_bendSubdivision_eq_endpoints,
    support_pair, support_pair] at he
  let B : ℤ := 2 * (D.gridSize : ℤ) + 1
  have hB : 1 ≤ B := by
    dsimp only [B]
    omega
  have hB' : 0 ≤ (B : ℝ) := by exact_mod_cast (show 0 ≤ B by omega)
  have hM : (2 * (D.gridSize : ℤ)) ≤ B := le_add_of_nonneg_right zero_le_one
  obtain ⟨hex, hey⟩ := bendSubdivision_span_le hD hL e
  obtain ⟨hfx, hfy⟩ := bendSubdivision_span_le hD hL f
  refine Set.disjoint_left.mpr fun p hpe hpf => ?_
  obtain ⟨x, hx, hpx⟩ := D.bendSubdivisionRasterCore_near hG hd k m hpe
  obtain ⟨y, hy, hpy⟩ := D.bendSubdivisionRasterCore_near hG hd k m hpf
  have hdist : dist x y ≤ 26 * (m : ℝ) := by
    have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have htri := dist_triangle x p y
    rw [dist_comm x p] at htri
    linarith only [htri, hpx, hpy, hm']
  have hsep := dist_dilated_grid_segments_ge hB (hex.trans hM) (hey.trans hM)
    (hfx.trans hM) (hfy.trans hM) he hx hy
  have hupper := mul_le_mul_of_nonneg_left hdist (show 0 ≤ 2 * (B : ℝ) by positivity)
  have hscale : 52 * (B : ℝ) < k := by simpa only [B, Int.cast_add, Int.cast_mul,
    Int.cast_ofNat, Int.cast_natCast, Int.cast_one] using hk
  have hlt := mul_lt_mul_of_pos_left hscale (Nat.cast_pos.mpr hm : 0 < (m : ℝ))
  push_cast at hsep
  nlinarith only [hsep, hupper, hlt]

/-- Distinct lifted subdivision edges of a planar local drawing have disjoint raster cores
after the two indicated linear dilations. -/
theorem bendSubdivisionRasterCore_disjoint_of_ne {D : PeriodicDrawing G} (hD : D.IsPlanar)
    (hG : G.IsWellFormed) (hL : D.IsLocal) (hd : D.bendSubdivisionGraph.DegreeAtMost 4)
    {k m : ℕ} (hk : 160 * (D.gridSize : ℤ) + 800 < k) (hm : 12 * D.gridSize + 6 < m)
    {e f : D.bendSubdivisionGraph.EdgeCopy} (hne : e ≠ f) :
    Disjoint (support (D.bendSubdivisionRasterCore hG hd k m e))
      (support (D.bendSubdivisionRasterCore hG hd k m f)) := by
  by_cases hs : Disjoint (support (D.bendSubdivisionDrawing.liftRoute e))
    (support (D.bendSubdivisionDrawing.liftRoute f))
  · have hk' : 160 * (D.gridSize : ℝ) + 800 < k := by exact_mod_cast hk
    have hM : 0 ≤ (D.gridSize : ℝ) := Nat.cast_nonneg _
    have hk'' : 52 * (2 * (D.gridSize : ℝ) + 1) < k := by linarith only [hk', hM]
    exact bendSubdivisionRasterCore_disjoint hD.1.endpoints hG hL hd hk'' (by omega) hs
  · obtain ⟨p, he, hf⟩ := Set.not_disjoint_iff.mp hs
    obtain ⟨v, he | he, hf | hf, _⟩ := isSharedEndpoint_bendSubdivision hD hG hne he hf
    · exact bendSubdivisionRasterCore_disjoint_of_incident hD hG hL hd hk hm
        (i := ⟨e, false⟩) (j := ⟨f, false⟩) (he.symm.trans hf) (fun h => hne (congrArg (·.edge) h))
    · exact bendSubdivisionRasterCore_disjoint_of_incident hD hG hL hd hk hm
        (i := ⟨e, false⟩) (j := ⟨f, true⟩) (he.symm.trans hf) (fun h => hne (congrArg (·.edge) h))
    · exact bendSubdivisionRasterCore_disjoint_of_incident hD hG hL hd hk hm
        (i := ⟨e, true⟩) (j := ⟨f, false⟩) (he.symm.trans hf) (fun h => hne (congrArg (·.edge) h))
    · exact bendSubdivisionRasterCore_disjoint_of_incident hD hG hL hd hk hm
        (i := ⟨e, true⟩) (j := ⟨f, true⟩) (he.symm.trans hf) (fun h => hne (congrArg (·.edge) h))

/-- After a sufficiently large first dilation, fans at different lifted vertices are disjoint. -/
theorem bendSubdivisionLiftedFan_disjoint {D : PeriodicDrawing G} (hD : D.IsPlanar)
    (hG : G.IsWellFormed) (hd : D.bendSubdivisionGraph.DegreeAtMost 4)
    {k m : ℕ} (hk : 20 < k) (hm : 0 < m)
    {i j : PeriodicGraph.Incidence D.bendSubdivisionGraph.EdgeCopy}
    (hne : i.vertexCopy ≠ j.vertexCopy) :
    Disjoint (support (D.bendSubdivisionLiftedFan hG hd k m i))
      (support (D.bendSubdivisionLiftedFan hG hd k m j)) := by
  let N := D.bendSubdivisionDrawing
  let a := N.liftPoint i.vertexCopy
  let b := N.liftPoint j.vertexCopy
  have hG' := D.bendSubdivisionGraph_wellFormed hG
  have hab : a ≠ b := fun h => hne (D.liftPoint_bendSubdivision_injOn hD
    (i.vertex_mem hG') (j.vertex_mem hG') h)
  have hsep := dist_dilated_points_ge hab (m * k)
  refine Set.disjoint_left.mpr fun p hi hj => ?_
  have hx := bendSubdivisionLiftedFan_near D hG hd k m hi
  have hy := bendSubdivisionLiftedFan_near D hG hd k m hj
  have ht := dist_triangle (realPoint ((m * k) • a)) p (realPoint ((m * k) • b))
  rw [dist_comm _ p] at ht
  have hk' : (20 : ℝ) < k := by exact_mod_cast hk
  have hlt := mul_lt_mul_of_pos_left hk' (Nat.cast_pos.mpr hm : (0 : ℝ) < m)
  change dist p (realPoint ((m * k) • a)) ≤ _ at hx
  change dist p (realPoint ((m * k) • b)) ≤ _ at hy
  push_cast at hsep
  linarith only [hx, hy, ht, hsep, hlt]

/-- A raster core avoids the fan at any lifted vertex other than its incident endpoints. -/
theorem bendSubdivisionRasterCore_disjointFan {D : PeriodicDrawing G} (hD : D.IsPlanar)
    (hG : G.IsWellFormed) (hL : D.IsLocal) (hd : D.bendSubdivisionGraph.DegreeAtMost 4)
    {k m : ℕ} (hk : 46 * (2 * (D.gridSize : ℝ) + 1) < k) (hm : 0 < m)
    {e : D.bendSubdivisionGraph.EdgeCopy}
    {i : PeriodicGraph.Incidence D.bendSubdivisionGraph.EdgeCopy}
    (hs : i.vertexCopy ≠ e.source) (ht : i.vertexCopy ≠ e.target) :
    Disjoint (support (D.bendSubdivisionRasterCore hG hd k m e))
      (support (D.bendSubdivisionLiftedFan hG hd k m i)) := by
  let N := D.bendSubdivisionDrawing
  let v := N.liftPoint i.vertexCopy
  let a := N.liftPoint e.source
  let b := N.liftPoint e.target
  have hoff : realPoint v ∉ segment a b := by
    intro h
    have hp := mem_support_pair.mpr h
    rw [← D.liftRoute_bendSubdivision_eq_endpoints e] at hp
    exact (bendSubdivisionDrawing_avoidsVertices hD hG e i.vertexCopy
      (i.vertex_mem (D.bendSubdivisionGraph_wellFormed hG)) hp).elim hs ht
  let B : ℤ := 2 * (D.gridSize : ℤ) + 1
  have hB : 1 ≤ B := by
    dsimp only [B]
    omega
  have hB' : 0 ≤ (B : ℝ) := by exact_mod_cast (show 0 ≤ B by omega)
  have hM : (2 * (D.gridSize : ℤ)) ≤ B := le_add_of_nonneg_right zero_le_one
  obtain ⟨hex, hey⟩ := bendSubdivision_span_le hD.1.endpoints hL e
  refine Set.disjoint_left.mpr fun p hcore hfan => ?_
  obtain ⟨q, hq, hpq⟩ := D.bendSubdivisionRasterCore_near hG hd k m hcore
  have hpv := D.bendSubdivisionLiftedFan_near hG hd k m hfan
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hdist : dist q (realPoint ((m * k) • v)) ≤ 23 * (m : ℝ) := by
    have htri := dist_triangle q p (realPoint ((m * k) • v))
    rw [dist_comm q p] at htri
    linarith only [htri, hpq, hpv, hm']
  have hsep := dist_dilated_vertex_segment_ge hB (hex.trans hM) (hey.trans hM) hoff hq
  have hupper := mul_le_mul_of_nonneg_left hdist (show 0 ≤ 2 * (B : ℝ) by positivity)
  have hscale : 46 * (B : ℝ) < k := by
    simpa only [B, Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast, Int.cast_one]
      using hk
  have hlt := mul_lt_mul_of_pos_left hscale (Nat.cast_pos.mpr hm : 0 < (m : ℝ))
  push_cast at hsep
  nlinarith only [hsep, hupper, hlt]

/-- Any contact between a raster core and a lifted fan occurs at one of the core's own
incidences and at that incidence's anchor. -/
theorem bendSubdivisionRasterCore_fanContact {D : PeriodicDrawing G} (hD : D.IsPlanar)
    (hG : G.IsWellFormed) (hL : D.IsLocal) (hd : D.bendSubdivisionGraph.DegreeAtMost 4)
    {k m : ℕ} (hk : 46 * (2 * (D.gridSize : ℝ) + 1) < k) (hm : 0 < m)
    {e : D.bendSubdivisionGraph.EdgeCopy}
    {i : PeriodicGraph.Incidence D.bendSubdivisionGraph.EdgeCopy} {p : ℝ × ℝ}
    (hc : p ∈ support (D.bendSubdivisionRasterCore hG hd k m e))
    (hf : p ∈ support (D.bendSubdivisionLiftedFan hG hd k m i)) :
    i.edge = e ∧ p = realPoint (m • D.bendSubdivisionLiftedAnchor hG hd k i) := by
  have hk' : 20 ≤ k := by
    have hM : 0 ≤ (D.gridSize : ℝ) := Nat.cast_nonneg _
    have h : (20 : ℝ) ≤ k := by linarith only [hk, hM]
    exact_mod_cast h
  have atEnd (target : Bool) (hv : i.vertexCopy =
      (⟨e, target⟩ : PeriodicGraph.Incidence _).vertexCopy) :
      i.edge = e ∧ p = realPoint (m • D.bendSubdivisionLiftedAnchor hG hd k i) := by
    have he : i = ⟨e, target⟩ := by
      by_contra hne
      exact Set.disjoint_left.mp
        (bendSubdivisionRasterCore_disjointOtherFan hD hG hd hk' hm target hv hne) hc hf
    subst i
    exact ⟨rfl, bendSubdivisionRasterCore_contactFan hD hG hd hk' target rfl hc hf⟩
  by_cases hs : i.vertexCopy = e.source
  · exact atEnd false hs
  by_cases ht : i.vertexCopy = e.target
  · exact atEnd true ht
  exact (Set.disjoint_left.mp (bendSubdivisionRasterCore_disjointFan hD hG hL hd hk hm hs ht)
    hc hf).elim

private def rasterExampleGraph : PeriodicGraph Bool 1 :=
  ⟨[false, true], [⟨false, true, 0⟩]⟩

private def rasterExampleDrawing : PeriodicDrawing rasterExampleGraph :=
  ⟨4, (fun v => if v then (3, 1) else (1, 1)), fun _ => [(1, 1), (3, 1)]⟩

-- Two translated copies of a local horizontal edge give nonempty separated raster cores.
private example :
    ∃ (hG : rasterExampleGraph.IsWellFormed)
      (hd : rasterExampleDrawing.bendSubdivisionGraph.DegreeAtMost 4)
      (e f : rasterExampleDrawing.bendSubdivisionGraph.EdgeCopy),
      (support (rasterExampleDrawing.bendSubdivisionRasterCore hG hd 500 2 e)).Nonempty ∧
        (support (rasterExampleDrawing.bendSubdivisionRasterCore hG hd 500 2 f)).Nonempty ∧
        Disjoint (support (rasterExampleDrawing.bendSubdivisionRasterCore hG hd 500 2 e))
          (support (rasterExampleDrawing.bendSubdivisionRasterCore hG hd 500 2 f)) := by
  let D := rasterExampleDrawing
  have hG : rasterExampleGraph.IsWellFormed := by
    refine ⟨by decide, ?_⟩
    intro e he
    simp only [rasterExampleGraph, List.mem_singleton] at he
    subst e
    decide
  have hd : D.bendSubdivisionGraph.DegreeAtMost 4 := by
    apply D.bendSubdivision_degreeAtMost (by decide)
    intro v _
    have hcard : Fintype.card (PeriodicGraph.Incidence (Fin rasterExampleGraph.edges.length)) = 2 :=
      calc
        _ = Fintype.card (Fin rasterExampleGraph.edges.length × Bool) :=
          (Fintype.card_congr (PeriodicGraph.Incidence.equivProd _)).symm
        _ = 2 := by simp [rasterExampleGraph]
    exact (Fintype.card_le_of_injective (fun i : rasterExampleGraph.ProtoEnds v => i.val)
      Subtype.val_injective).trans (hcard.le.trans (by decide))
  have hD : D.HasEndpoints := by
    intro i
    fin_cases i
    simp [D, rasterExampleDrawing, rasterExampleGraph]
  have hL : D.IsLocal := by
    constructor
    · intro e he
      simp only [rasterExampleGraph, List.mem_singleton] at he
      subst e
      simp
    · intro i p hp
      have ⟨hx, hy⟩ := mem_segment_bounds (mem_support_pair.mp hp)
      norm_num [Set.mem_uIcc, min_def, max_def, realPoint] at hx hy
      left
      norm_num [cellBox, realPoint, Prod.zero_eq_mk, D, rasterExampleDrawing]
      exact ⟨by linarith only [hx.1], by linarith only [hx.2],
        by linarith only [hy], by linarith only [hy]⟩
  let s : BendSegment D := ⟨⟨0, by decide⟩, ⟨0, by decide⟩⟩
  obtain ⟨e, he⟩ := D.bendSegmentCopy_surjective ⟨s, 0⟩
  obtain ⟨f, hf⟩ := D.bendSegmentCopy_surjective ⟨s, fun _ => 1⟩
  have nonempty (a : D.bendSubdivisionGraph.EdgeCopy) :
      (support (D.bendSubdivisionRasterCore hG hd 500 2 a)).Nonempty := by
    have ha := (D.bendSubdivisionRasterCore_endpoints hG hd 500 2 a).1
    rw [List.head?_eq_getElem?] at ha
    exact ⟨_, .inl ⟨_, List.mem_of_getElem? ha, rfl⟩⟩
  refine ⟨hG, hd, e, f, nonempty e, nonempty f,
    bendSubdivisionRasterCore_disjoint hD hG hL hd (by norm_num [D, rasterExampleDrawing])
      (by decide) ?_⟩
  rw [liftRoute_bendSubdivision_eq hD, liftRoute_bendSubdivision_eq hD, he, hf]
  have he' : (⟨s, 0⟩ : BendSegmentCopy D).route = [(1, 1), (3, 1)] := by
    simp [BendSegmentCopy.route, BendSegmentCopy.start, BendSegmentCopy.finish, s,
      D, rasterExampleDrawing]
  have hf' : (⟨s, fun _ => 1⟩ : BendSegmentCopy D).route = [(5, 1), (7, 1)] := by
    norm_num [BendSegmentCopy.route, BendSegmentCopy.start, BendSegmentCopy.finish, s,
      cellOffset_one, D, rasterExampleDrawing]
  rw [he', hf', support_pair, support_pair]
  refine Set.disjoint_left.mpr fun p hp hq => ?_
  have hx := (mem_segment_bounds hp).1.2
  have hy := (mem_segment_bounds hq).1.1
  norm_num [realPoint, min_def, max_def] at hx hy
  linarith only [hx, hy]

end Cslib.Orthogonal.PeriodicDrawing
