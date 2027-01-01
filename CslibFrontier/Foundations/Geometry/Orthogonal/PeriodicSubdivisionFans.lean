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
import Mathlib.Analysis.Normed.Module.Convex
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

## References

Adapted from `PeriodicGridDrawingRawBendFanAssignment` and
`PeriodicGridDrawingRawBendFanGeometry` in the lean-trominoes companion at revision
`96661a4d0aec857da619478f5f6ac0e3b4011f9c`.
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
  have hl := (D.bendSubdivisionFanRoute_endpoints h i).2
  cases v with
  | inl v =>
    let ends := D.bendSubdivisionEndsClockwise (Sum.inl v)
    let n := ends.idxOf i.val
    let A := D.bendSubdivisionAnchors (Sum.inl v)
    have hp : A.points[n]? = some p :=
      (bendSubdivisionRectangleRoute_endpoints hD h i).2.symm.trans hl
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
    have hp : p = b.fanProfile.port s :=
      Option.some.inj (hl.symm.trans (BendFan.Profile.endpoints b.fanProfile s).2)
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
  have hj : H.liftIncidence j.val i.vertexCopy.cell = i :=
    congrArg Subtype.val ((H.incidenceEquiv i.vertexCopy).apply_symm_apply ⟨i, rfl⟩)
  have hr : D.bendSubdivisionProtoRay j.val = D.bendSubdivisionRay i :=
    (D.bendSubdivisionRay_liftIncidence j.val i.vertexCopy.cell).symm.trans
      (congrArg D.bendSubdivisionRay hj)
  have ha := bendSubdivisionFanAnchor_side hD
    (hd _ (i.vertex_mem (D.bendSubdivisionGraph_wellFormed hG))) j
  dsimp only at ha
  rw [hr] at ha
  simpa only [bendSubdivisionLiftedAnchor, add_sub_cancel_right] using ha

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

/-- Rasterize between a lifted edge's two anchors after a second dilation by `m`. -/
@[expose] def bendSubdivisionRasterCore (D : PeriodicDrawing G) (hG : G.IsWellFormed)
    (hd : D.bendSubdivisionGraph.DegreeAtMost 4) (k m : ℕ)
    (e : D.bendSubdivisionGraph.EdgeCopy) : Route :=
  rasterSegment (m • D.bendSubdivisionLiftedAnchor hG hd k ⟨e, false⟩)
    (m • D.bendSubdivisionLiftedAnchor hG hd k ⟨e, true⟩)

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
  have hx := (rasterSegment_box hp).1
  change p.1 ∈ Set.uIcc (↑(m • (D.bendSubdivisionLiftedAnchor hG hd k ⟨e, false⟩).1) : ℝ)
    (↑(m • (D.bendSubdivisionLiftedAnchor hG hd k ⟨e, true⟩).1) : ℝ) at hx
  rw [bendSubdivisionLiftedAnchor_x hD hG hd k, bendSubdivisionLiftedAnchor_x hD hG hd k] at hx
  exact hx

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
  change rasterSegment
    (m • D.bendSubdivisionLiftedAnchor hG hd k
      ((⟨e, false⟩ : PeriodicGraph.Incidence D.bendSubdivisionGraph.EdgeCopy).translate z))
    (m • D.bendSubdivisionLiftedAnchor hG hd k
      ((⟨e, true⟩ : PeriodicGraph.Incidence D.bendSubdivisionGraph.EdgeCopy).translate z)) = _
  rw [D.bendSubdivisionLiftedAnchor_translate, D.bendSubdivisionLiftedAnchor_translate,
    nsmul_add, nsmul_add, ← mul_smul, rasterSegment_translate]

private theorem segment_near_of_endpoints_near {a b a' b' p : ℝ × ℝ} {r : ℝ}
    (ha : dist a' a ≤ r) (hb : dist b' b ≤ r) (hp : p ∈ _root_.segment ℝ a' b') :
    ∃ q ∈ _root_.segment ℝ a b, dist p q ≤ r := by
  rw [segment_eq_image_lineMap] at hp
  obtain ⟨t, ht, rfl⟩ := hp
  refine ⟨AffineMap.lineMap a b t, lineMap_mem_segment ℝ _ _ ht, ?_⟩
  have ha' : a' - a ∈ Metric.closedBall (0 : ℝ × ℝ) r := by
    rwa [Metric.mem_closedBall, dist_zero_right, ← dist_eq_norm]
  have hb' : b' - b ∈ Metric.closedBall (0 : ℝ × ℝ) r := by
    rwa [Metric.mem_closedBall, dist_zero_right, ← dist_eq_norm]
  have h := (convex_closedBall (0 : ℝ × ℝ) r).segment_subset ha' hb'
    (lineMap_mem_segment ℝ _ _ ht)
  have he : AffineMap.lineMap (a' - a) (b' - b) t =
      AffineMap.lineMap a' b' t - AffineMap.lineMap a b t :=
    (AffineMap.lineMap_vsub_lineMap a' b' a b t).symm
  rwa [he, Metric.mem_closedBall, dist_zero_right, ← dist_eq_norm] at h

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

/-- Every point of a rasterized core lies within `10 * m + 2` of the original straight segment
scaled by both dilation factors. -/
theorem bendSubdivisionRasterCore_near (D : PeriodicDrawing G) (hG : G.IsWellFormed)
    (hd : D.bendSubdivisionGraph.DegreeAtMost 4) (k m : ℕ)
    {e : D.bendSubdivisionGraph.EdgeCopy} {p : ℝ × ℝ}
    (hp : p ∈ support (D.bendSubdivisionRasterCore hG hd k m e)) :
    ∃ q ∈ segment ((m * k) • D.bendSubdivisionDrawing.liftPoint e.source)
        ((m * k) • D.bendSubdivisionDrawing.liftPoint e.target),
      dist p q ≤ 10 * (m : ℝ) + 2 := by
  obtain ⟨q, hq, hpq⟩ := rasterSegment_near _ _ hp
  obtain ⟨x, hx, hqx⟩ := segment_near_of_endpoints_near
    (D.bendSubdivisionLiftedAnchor_dist hG hd k m ⟨e, false⟩)
    (D.bendSubdivisionLiftedAnchor_dist hG hd k m ⟨e, true⟩) hq
  exact ⟨x, hx, (dist_triangle p q x).trans (by linarith only [hpq, hqx])⟩

omit [DecidableEq V] in
private theorem bendSubdivision_span_le {D : PeriodicDrawing G} (hD : D.HasEndpoints)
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

/-- Under a linear first dilation, disjoint subdivision edges have disjoint raster cores
for every positive second dilation. -/
theorem bendSubdivisionRasterCore_disjoint {D : PeriodicDrawing G} (hD : D.HasEndpoints)
    (hG : G.IsWellFormed) (hL : D.IsLocal) (hd : D.bendSubdivisionGraph.DegreeAtMost 4)
    {k m : ℕ} (hk : 48 * (2 * (D.gridSize : ℝ) + 1) < k) (hm : 0 < m)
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
  have hdist : dist x y ≤ 24 * (m : ℝ) := by
    have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have htri := dist_triangle x p y
    rw [dist_comm x p] at htri
    linarith only [htri, hpx, hpy, hm']
  have hsep := dist_dilated_grid_segments_ge hB (hex.trans hM) (hey.trans hM)
    (hfx.trans hM) (hfy.trans hM) he hx hy
  have hupper := mul_le_mul_of_nonneg_left hdist (show 0 ≤ 2 * (B : ℝ) by positivity)
  have hscale : 48 * (B : ℝ) < k := by simpa only [B, Int.cast_add, Int.cast_mul,
    Int.cast_ofNat, Int.cast_natCast, Int.cast_one] using hk
  have hlt := mul_lt_mul_of_pos_left hscale (Nat.cast_pos.mpr hm : 0 < (m : ℝ))
  push_cast at hsep
  nlinarith only [hsep, hupper, hlt]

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
  have hseg : Disjoint (segment a a) (segment b b) := by
    simp only [segment, segment_same, Set.disjoint_singleton]
    exact realPoint_injective.ne hab
  have hsep : (m * k : ℕ) ≤ dist (realPoint ((m * k) • a)) (realPoint ((m * k) • b)) :=
    dist_dilated_segments_ge (Or.inl rfl) (Or.inl rfl) hseg
      (left_mem_segment ℝ _ _) (left_mem_segment ℝ _ _)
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
    {k m : ℕ} (hk : 44 * (2 * (D.gridSize : ℝ) + 1) < k) (hm : 0 < m)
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
  have hdist : dist q (realPoint ((m * k) • v)) ≤ 22 * (m : ℝ) := by
    have htri := dist_triangle q p (realPoint ((m * k) • v))
    rw [dist_comm q p] at htri
    linarith only [htri, hpq, hpv, hm']
  have hsep := dist_dilated_vertex_segment_ge hB (hex.trans hM) (hey.trans hM) hoff hq
  have hupper := mul_le_mul_of_nonneg_left hdist (show 0 ≤ 2 * (B : ℝ) by positivity)
  have hscale : 44 * (B : ℝ) < k := by
    simpa only [B, Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast, Int.cast_one]
      using hk
  have hlt := mul_lt_mul_of_pos_left hscale (Nat.cast_pos.mpr hm : 0 < (m : ℝ))
  push_cast at hsep
  nlinarith only [hsep, hupper, hlt]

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
    have ha := (rasterSegment_endpoints (2 • D.bendSubdivisionLiftedAnchor hG hd 500 ⟨a, false⟩)
      (2 • D.bendSubdivisionLiftedAnchor hG hd 500 ⟨a, true⟩)).1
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
