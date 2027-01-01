/-
Copyright (c) 2026 lean-trominoes contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean-trominoes contributors, Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Geometry.Orthogonal.PeriodicSubdivisionRefinement
public import CslibFrontier.Foundations.Geometry.Orthogonal.PolygonalJoin

/-!
# Contracting the orthogonal bend subdivision

List the refined pieces of each original lifted edge in segment order and join them
at their shared bend vertices. Period shifts commute with both operations, so the joined
routes can be stored as a finite periodic drawing of the original graph.

Adapted from `PeriodicGridDrawingRawBendContractionPieces` and
`PeriodicGridDrawingRawBendContractionDrawing` in the lean-trominoes companion at revision
`96661a4d0aec857da619478f5f6ac0e3b4011f9c`.
-/

public section

namespace Cslib.Orthogonal.PeriodicDrawing

variable {V : Type*} {d : ℕ} {G : PeriodicGraph V d} [DecidableEq V]

/-- The refined route of one segment of an original edge copy. -/
@[expose] def bendSubdivisionPiece (D : PeriodicDrawing G) (hG : G.IsWellFormed)
    (hd : D.bendSubdivisionGraph.DegreeAtMost 4) (k m : ℕ)
    (e : G.EdgeCopy) (i : Fin ((D.protoRoute e.index).length - 1)) : Route :=
  (D.bendSubdivisionRefinement hG hd k m).liftRoute
    (⟨⟨e.index, i⟩, e.cell⟩ : BendSegmentCopy D).subdivisionEdge

/-- The refined pieces in order along an original lifted edge. -/
@[expose] def bendSubdivisionPieces (D : PeriodicDrawing G) (hG : G.IsWellFormed)
    (hd : D.bendSubdivisionGraph.DegreeAtMost 4) (k m : ℕ) (e : G.EdgeCopy) : List Route :=
  List.ofFn (D.bendSubdivisionPiece hG hd k m e)

/-- Contract the inserted bends by joining the consecutive refined pieces. -/
@[expose] def bendContractionRoute (D : PeriodicDrawing G) (hG : G.IsWellFormed)
    (hd : D.bendSubdivisionGraph.DegreeAtMost 4) (k m : ℕ) (e : G.EdgeCopy) : Route :=
  joinRouteChain (D.bendSubdivisionPieces hG hd k m e)

/-- A contracted periodic drawing keeps the original vertices at their scaled positions. -/
@[expose] def bendContractionDrawing (D : PeriodicDrawing G) (hG : G.IsWellFormed)
    (hd : D.bendSubdivisionGraph.DegreeAtMost 4) (k m : ℕ) : PeriodicDrawing G :=
  { D.dilate (m * k) with protoRoute := fun i => D.bendContractionRoute hG hd k m ⟨i, 0⟩ }

private theorem bendSubdivisionPiece_lift_endpoints {D : PeriodicDrawing G}
    (hG : G.IsWellFormed) (hd : D.bendSubdivisionGraph.DegreeAtMost 4) (k m : ℕ)
    (e : G.EdgeCopy) (i : Fin ((D.protoRoute e.index).length - 1)) :
    let s : BendSegmentCopy D := ⟨⟨e.index, i⟩, e.cell⟩
    let N := D.bendSubdivisionDrawing
    (D.bendSubdivisionPiece hG hd k m e i).head? =
        some ((m * k) • N.liftPoint s.subdivisionEdge.source) ∧
      (D.bendSubdivisionPiece hG hd k m e i).getLast? =
        some ((m * k) • N.liftPoint s.subdivisionEdge.target) := by
  rw [bendSubdivisionPiece, liftRoute_bendSubdivisionRefinement]
  exact D.bendSubdivisionRefinementRoute_endpoints hG hd k m _

private theorem bendSubdivisionPiece_endpoints {D : PeriodicDrawing G} (hD : D.HasEndpoints)
    (hG : G.IsWellFormed) (hd : D.bendSubdivisionGraph.DegreeAtMost 4) (k m : ℕ)
    (e : G.EdgeCopy) (i : Fin ((D.protoRoute e.index).length - 1)) :
    let s : BendSegmentCopy D := ⟨⟨e.index, i⟩, e.cell⟩
    (D.bendSubdivisionPiece hG hd k m e i).head? = some ((m * k) • s.start) ∧
      (D.bendSubdivisionPiece hG hd k m e i).getLast? = some ((m * k) • s.finish) := by
  let s : BendSegmentCopy D := ⟨⟨e.index, i⟩, e.cell⟩
  have h := bendSubdivisionPiece_lift_endpoints hG hd k m e i
  dsimp only at h
  have ⟨hs, ht⟩ := bendSubdivisionDrawing_segmentEnds hD s.subdivisionEdge
  rw [bendSegmentCopy_subdivisionEdge] at hs ht
  rw [← hs, ← ht] at h
  exact h

/-- Two refined pieces from consecutive segments have the same point at their joint. -/
theorem bendSubdivisionPieces_chain {D : PeriodicDrawing G}
    (hG : G.IsWellFormed) (hd : D.bendSubdivisionGraph.DegreeAtMost 4) (k m : ℕ)
    (e : G.EdgeCopy) : (D.bendSubdivisionPieces hG hd k m e).IsChain
      (fun a b => a.getLast? = b.head?) := by
  apply List.isChain_iff_getElem.mpr
  intro i hi
  have hi' : i + 1 < (D.protoRoute e.index).length - 1 := by
    simpa only [bendSubdivisionPieces, List.length_ofFn] using hi
  simp only [bendSubdivisionPieces, List.getElem_ofFn]
  rw [(bendSubdivisionPiece_lift_endpoints hG hd k m e ⟨i, by omega⟩).2,
    (bendSubdivisionPiece_lift_endpoints hG hd k m e ⟨i + 1, hi'⟩).1,
    BendSegmentCopy.subdivisionEdge_target_eq_source e ⟨i, by omega⟩ ⟨i + 1, hi'⟩ rfl]

/-- The joined route contains exactly the supports of the original edge's refined pieces. -/
theorem mem_support_bendContractionRoute {D : PeriodicDrawing G}
    (hG : G.IsWellFormed) (hd : D.bendSubdivisionGraph.DegreeAtMost 4) (k m : ℕ)
    (e : G.EdgeCopy) {p : ℝ × ℝ} : p ∈ support (D.bendContractionRoute hG hd k m e) ↔
      ∃ i, p ∈ support (D.bendSubdivisionPiece hG hd k m e i) := by
  rw [bendContractionRoute, mem_support_joinRouteChain (bendSubdivisionPieces_chain hG hd k m e)]
  constructor
  · rintro ⟨r, hr, hp⟩
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hr
    exact ⟨i, hp⟩
  · rintro ⟨i, hi⟩
    exact ⟨_, List.mem_ofFn.mpr ⟨i, rfl⟩, hi⟩

private theorem bendSubdivisionPiece_translate (D : PeriodicDrawing G) (hG : G.IsWellFormed)
    (hd : D.bendSubdivisionGraph.DegreeAtMost 4) (k m : ℕ) (e : G.EdgeCopy)
    (i : Fin ((D.protoRoute e.index).length - 1)) (z : Fin d → ℤ) :
    D.bendSubdivisionPiece hG hd k m (e.translate z) i =
      translate ((m * k) • D.cellOffset z) (D.bendSubdivisionPiece hG hd k m e i) := by
  let s : BendSegmentCopy D := ⟨⟨e.index, i⟩, e.cell⟩
  change (D.bendSubdivisionRefinement hG hd k m).liftRoute
    (⟨s.segment, s.cell + z⟩ : BendSegmentCopy D).subdivisionEdge =
      translate ((m * k) • D.cellOffset z)
        ((D.bendSubdivisionRefinement hG hd k m).liftRoute s.subdivisionEdge)
  have h := cellOffset_eq_of_gridSize_eq (D := D.bendSubdivisionRefinement hG hd k m)
    (D' := D.dilate (m * k)) (D.bendSubdivisionRefinement_gridSize hG hd k m) z
  rw [BendSegmentCopy.subdivisionEdge_translate, liftRoute_translate, h, cellOffset_dilate]

/-- Contraction commutes with translation by a period. -/
theorem bendContractionRoute_translate (D : PeriodicDrawing G) (hG : G.IsWellFormed)
    (hd : D.bendSubdivisionGraph.DegreeAtMost 4) (k m : ℕ) (e : G.EdgeCopy) (z : Fin d → ℤ) :
    D.bendContractionRoute hG hd k m (e.translate z) =
      translate ((m * k) • D.cellOffset z) (D.bendContractionRoute hG hd k m e) := by
  simp only [bendContractionRoute, ← joinRouteChain_translate, bendSubdivisionPieces, List.map_ofFn]
  congr 1
  apply congrArg List.ofFn
  funext i
  exact D.bendSubdivisionPiece_translate hG hd k m e i z

/-- The lifted routes of the contracted drawing are the directly contracted lifts. -/
theorem liftRoute_bendContractionDrawing (D : PeriodicDrawing G) (hG : G.IsWellFormed)
    (hd : D.bendSubdivisionGraph.DegreeAtMost 4) (k m : ℕ) (e : G.EdgeCopy) :
    (D.bendContractionDrawing hG hd k m).liftRoute e = D.bendContractionRoute hG hd k m e := by
  have h := cellOffset_eq_of_gridSize_eq (D := D.bendContractionDrawing hG hd k m)
    (D' := D.dilate (m * k)) rfl e.cell
  rw [liftRoute, h, cellOffset_dilate]
  change translate ((m * k) • D.cellOffset e.cell)
    (D.bendContractionRoute hG hd k m ⟨e.index, 0⟩) = _
  rw [← D.bendContractionRoute_translate]
  congr 1
  obtain ⟨i, z⟩ := e
  simp [PeriodicGraph.EdgeCopy.translate]

/-- Contraction preserves the orthogonality of the refined pieces. -/
theorem bendContractionDrawing_isOrthogonal {D : PeriodicDrawing G}
    (hG : G.IsWellFormed) (hd : D.bendSubdivisionGraph.DegreeAtMost 4) (k : ℕ)
    {m : ℕ} (hm : m ≠ 0) : (D.bendContractionDrawing hG hd k m).IsOrthogonal := by
  intro i
  let e : G.EdgeCopy := ⟨i, 0⟩
  change Orthogonal.IsOrthogonal (joinRouteChain (D.bendSubdivisionPieces hG hd k m e))
  refine isOrthogonal_joinRouteChain (bendSubdivisionPieces_chain hG hd k m e) fun r hr => ?_
  obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hr
  rw [bendSubdivisionPiece, liftRoute_bendSubdivisionRefinement]
  exact D.bendSubdivisionRefinementRoute_orthogonal hG hd k hm _

omit [DecidableEq V] in
private theorem bendSegmentCopy_point_mem_parent_of_endpoint {D : PeriodicDrawing G}
    (hD : D.HasEndpoints) (s : BendSegmentCopy D) (v : PeriodicGraph.VertexCopy (V ⊕ Bend D) d)
    (hv : v = s.subdivisionEdge.source ∨ v = s.subdivisionEdge.target) :
    realPoint (D.bendSubdivisionDrawing.liftPoint v) ∈ support (D.liftRoute s.parent) := by
  apply s.support_subset_parent
  rw [← bendSegmentCopy_subdivisionEdge (D := D) s, ← liftRoute_bendSubdivision_eq hD,
    D.liftRoute_bendSubdivision_eq_endpoints, support_pair]
  rcases hv with rfl | rfl
  · exact left_mem_segment ℝ _ _
  · exact right_mem_segment ℝ _ _

/-- The contracted drawing places each original vertex at its scaled lift position. -/
theorem liftPoint_bendContractionDrawing (D : PeriodicDrawing G) (hG : G.IsWellFormed)
    (hd : D.bendSubdivisionGraph.DegreeAtMost 4) (k m : ℕ) (v : PeriodicGraph.VertexCopy V d) :
    (D.bendContractionDrawing hG hd k m).liftPoint v = (m * k) • D.liftPoint v := by
  have h := cellOffset_eq_of_gridSize_eq (D := D.bendContractionDrawing hG hd k m)
    (D' := D.dilate (m * k)) rfl v.cell
  rw [liftPoint, h, cellOffset_dilate, liftPoint, smul_add]
  rfl

/-- The joined pieces begin and end at the scaled vertices of the original lifted edge. -/
theorem bendContractionRoute_endpoints {D : PeriodicDrawing G}
    (hG : G.IsWellFormed) (hd : D.bendSubdivisionGraph.DegreeAtMost 4) (k m : ℕ) (e : G.EdgeCopy)
    (hlen : 2 ≤ (D.protoRoute e.index).length) :
    (D.bendContractionRoute hG hd k m e).head? = some ((m * k) • D.liftPoint e.source) ∧
      (D.bendContractionRoute hG hd k m e).getLast? = some ((m * k) • D.liftPoint e.target) := by
  let r := D.protoRoute e.index
  let n := r.length - 1
  let p := D.bendSubdivisionPieces hG hd k m e
  have hlen' : 2 ≤ r.length := hlen
  let i : Fin n := ⟨0, by dsimp only [n]; omega⟩
  let j : Fin n := ⟨n - 1, by dsimp only [n]; omega⟩
  have hp : p.length = n := List.length_ofFn
  have hp₀ : 0 < p.length := by rw [hp]; exact i.isLt
  have hp₁ : p.length - 1 < p.length := by omega
  have hf : p.head? = some (D.bendSubdivisionPiece hG hd k m e i) := by
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hp₀]
    simp only [p, bendSubdivisionPieces, List.getElem_ofFn]
    rfl
  have hl : p.getLast? = some (D.bendSubdivisionPiece hG hd k m e j) := by
    rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem hp₁]
    simp only [p, bendSubdivisionPieces, List.getElem_ofFn, List.length_ofFn]
    rfl
  have hs := (bendSubdivisionPiece_lift_endpoints hG hd k m e i).1
  have ht := (bendSubdivisionPiece_lift_endpoints hG hd k m e j).2
  rw [BendSegmentCopy.subdivisionEdge_source_first e i rfl,
    D.liftPoint_bendSubdivision_original e.source] at hs
  have hj : j.val + 2 = (D.protoRoute e.index).length := by
    dsimp only [j, n, r]
    omega
  rw [BendSegmentCopy.subdivisionEdge_target_last e j hj,
    D.liftPoint_bendSubdivision_original e.target] at ht
  change (joinRouteChain p).head? = _ ∧ (joinRouteChain p).getLast? = _
  constructor
  · cases hpdef : p with
    | nil => rw [hpdef] at hf; contradiction
    | cons q qs =>
      rw [hpdef] at hf
      have hq : q = D.bendSubdivisionPiece hG hd k m e i := Option.some.inj hf
      have hn : q ≠ [] := fun he => by simp [← hq, he] at hs
      rw [joinRouteChain_head_cons hn, hq]
      exact hs
  · rw [joinRouteChain_last (bendSubdivisionPieces_chain hG hd k m e), hl, Option.bind_some]
    exact ht

/-- The stored contracted routes reach their prescribed source and target positions. -/
theorem bendContractionDrawing_endpoints {D : PeriodicDrawing G}
    (hlen : ∀ i, 2 ≤ (D.protoRoute i).length)
    (hG : G.IsWellFormed) (hd : D.bendSubdivisionGraph.DegreeAtMost 4) (k m : ℕ) :
    (D.bendContractionDrawing hG hd k m).HasEndpoints := by
  intro i
  let e : G.EdgeCopy := ⟨i, 0⟩
  have h := bendContractionRoute_endpoints hG hd k m e (hlen i)
  rw [← D.liftPoint_bendContractionDrawing hG hd k m e.source,
    ← D.liftPoint_bendContractionDrawing hG hd k m e.target] at h
  change (D.bendContractionRoute hG hd k m e).head? = _ ∧
    (D.bendContractionRoute hG hd k m e).getLast? = _
  simpa only [liftPoint, PeriodicGraph.EdgeCopy.source, PeriodicGraph.EdgeCopy.target, e,
    cellOffset_zero, add_zero, zero_add] using h

/-- Distinct contracted lifted routes meet only at scaled shared endpoints of their
original edges. -/
theorem isSharedEndpoint_bendContractionDrawing {D : PeriodicDrawing G} (hD : D.IsPlanar)
    (hG : G.IsWellFormed) (hL : D.IsLocal) (hd : D.bendSubdivisionGraph.DegreeAtMost 4)
    {k m : ℕ} (hk : 160 * (D.gridSize : ℤ) + 800 < k) (hm : 12 * D.gridSize + 6 < m)
    {e f : G.EdgeCopy} (hn : e ≠ f) {p : ℝ × ℝ}
    (he : p ∈ support ((D.bendContractionDrawing hG hd k m).liftRoute e))
    (hf : p ∈ support ((D.bendContractionDrawing hG hd k m).liftRoute f)) :
    (D.bendContractionDrawing hG hd k m).IsSharedEndpoint e f p := by
  rw [liftRoute_bendContractionDrawing, mem_support_bendContractionRoute] at he hf
  obtain ⟨i, hi⟩ := he
  obtain ⟨j, hj⟩ := hf
  let s : BendSegmentCopy D := ⟨⟨e.index, i⟩, e.cell⟩
  let t : BendSegmentCopy D := ⟨⟨f.index, j⟩, f.cell⟩
  have hne : s.subdivisionEdge ≠ t.subdivisionEdge := by
    intro h
    have heq := congrArg (fun g => (D.bendSegmentCopy g).parent) h
    rw [bendSegmentCopy_subdivisionEdge, bendSegmentCopy_subdivisionEdge] at heq
    exact hn heq
  have hs := isSharedEndpoint_bendSubdivisionRefinement hD hG hL hd hk hm hne hi hj
  obtain ⟨v, hv₁, hv₂, hp⟩ := hs
  let q := realPoint (D.bendSubdivisionDrawing.liftPoint v)
  have hq₁ : q ∈ support (D.liftRoute e) := bendSegmentCopy_point_mem_parent_of_endpoint
    hD.1.endpoints s v hv₁
  have hq₂ : q ∈ support (D.liftRoute f) := bendSegmentCopy_point_mem_parent_of_endpoint
    hD.1.endpoints t v hv₂
  obtain ⟨w, hw₁, hw₂, hw⟩ := hD.2 e f hn q hq₁ hq₂
  refine ⟨w, hw₁, hw₂, ?_⟩
  rw [liftPoint_bendContractionDrawing, realPoint_nsmul, ← hw]
  dsimp only [q]
  rw [← realPoint_nsmul, ← liftPoint_bendSubdivisionRefinement]
  exact hp

/-- Contraction preserves avoidance of all original vertices other than the two endpoints. -/
theorem bendContractionDrawing_avoidsVertices {D : PeriodicDrawing G} (hD : D.IsPlanar)
    (hG : G.IsWellFormed) (hL : D.IsLocal) (hd : D.bendSubdivisionGraph.DegreeAtMost 4)
    {k m : ℕ} (hk : 26 * (2 * (D.gridSize : ℝ) + 1) < k) (hm : 0 < m)
    (e : G.EdgeCopy) (v : PeriodicGraph.VertexCopy V d) (hv : v.vertex ∈ G.vertices)
    (hp : realPoint ((D.bendContractionDrawing hG hd k m).liftPoint v) ∈
      support ((D.bendContractionDrawing hG hd k m).liftRoute e)) :
    v = e.source ∨ v = e.target := by
  rw [liftRoute_bendContractionDrawing, mem_support_bendContractionRoute] at hp
  obtain ⟨i, hi⟩ := hp
  let s : BendSegmentCopy D := ⟨⟨e.index, i⟩, e.cell⟩
  let w : PeriodicGraph.VertexCopy (V ⊕ Bend D) d := ⟨Sum.inl v.vertex, v.cell⟩
  have hw : w.vertex ∈ D.bendSubdivisionGraph.vertices :=
    (D.original_mem_bendSubdivisionGraph v.vertex).2 hv
  have he : (D.bendContractionDrawing hG hd k m).liftPoint v =
      (D.bendSubdivisionRefinement hG hd k m).liftPoint w := by
    rw [liftPoint_bendContractionDrawing, liftPoint_bendSubdivisionRefinement,
      D.liftPoint_bendSubdivision_original v]
  rw [he] at hi
  have hj := bendSubdivisionRefinement_avoidsVertices hD hG hL hd hk hm s.subdivisionEdge w hw hi
  have hq : realPoint (D.bendSubdivisionDrawing.liftPoint w) ∈ support (D.liftRoute e) :=
    bendSegmentCopy_point_mem_parent_of_endpoint hD.1.endpoints s w hj
  rw [D.liftPoint_bendSubdivision_original v] at hq
  exact hD.1.avoidsVertices e v hv hq

/-- The joined route of each original edge is simple as a polygonal route, including
when the original edge is a closed loop. -/
theorem bendContractionRoute_simple {D : PeriodicDrawing G} (hD : D.IsPlanar)
    (hG : G.IsWellFormed) (hL : D.IsLocal) (hd : D.bendSubdivisionGraph.DegreeAtMost 4)
    {k m : ℕ} (hk : 160 * (D.gridSize : ℤ) + 800 < k) (hm : 12 * D.gridSize + 6 < m)
    (e : G.EdgeCopy) : ∃ hl : 2 ≤ (D.bendContractionRoute hG hd k m e).length,
      (toPolygonalRoute (D.bendContractionRoute hG hd k m e) hl).IsSimple := by
  let r := D.protoRoute e.index
  let P := D.bendSubdivisionPieces hG hd k m e
  let R := D.bendSubdivisionRefinement hG hd k m
  let x := fun j : ℕ => (m * k) • (r[j]?.getD 0 + D.cellOffset e.cell)
  let seg := fun i : Fin (r.length - 1) => (⟨⟨e.index, i⟩, e.cell⟩ : BendSegmentCopy D)
  obtain ⟨hLen, hSimple⟩ := hD.1.simple e.index
  change 2 ≤ r.length at hLen
  have hP : P.length = r.length - 1 := List.length_ofFn
  have hP₀ : P ≠ [] := List.ne_nil_of_length_pos (by rw [hP]; omega)
  have hk₀ : 20 < k := by
    have hM : 0 ≤ (D.gridSize : ℤ) := Int.natCast_nonneg _
    omega
  have hm₀ : 0 < m := by omega
  have hinj := nsmul_point_injective (Nat.mul_ne_zero hm₀.ne' (by omega : k ≠ 0))
  have get (i : ℕ) (hi : i < r.length) : x i = (m * k) • (r[i] + D.cellOffset e.cell) := by
    simp only [x, List.getElem?_eq_getElem hi, Option.getD_some]
  have piece (i : ℕ) (hi : i < P.length) :
      P[i] = R.liftRoute (seg ⟨i, by rwa [← hP]⟩).subdivisionEdge := by
    simp only [P, bendSubdivisionPieces, List.getElem_ofFn, R, seg, bendSubdivisionPiece]
  have hh (i : ℕ) (hi : i < P.length) : P[i].head? = some (x i) := by
    simp only [P, bendSubdivisionPieces, List.getElem_ofFn]
    rw [(bendSubdivisionPiece_endpoints hD.1.endpoints hG hd k m e ⟨i, by rwa [← hP]⟩).1]
    rw [get i (by omega)]
    rfl
  have ht (i : ℕ) (hi : i < P.length) : P[i].getLast? = some (x (i + 1)) := by
    simp only [P, bendSubdivisionPieces, List.getElem_ofFn]
    rw [(bendSubdivisionPiece_endpoints hD.1.endpoints hG hd k m e ⟨i, by rwa [← hP]⟩).2]
    rw [get (i + 1) (by omega)]
    rfl
  have hl (q : Route) (hq : q ∈ P) : 2 ≤ q.length := by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hq
    let a := (seg i).subdivisionEdge
    have ⟨ha, hb⟩ := R.liftRoute_endpoints (D.bendSubdivisionRefinement_endpoints hG hd k m) a
    have hne : R.liftPoint a.source ≠ R.liftPoint a.target := by
      dsimp only [R]
      rw [liftPoint_bendSubdivisionRefinement, liftPoint_bendSubdivisionRefinement]
      exact hinj.ne (bendSubdivisionDrawing_liftPoint_ne hD.1 a)
    change 2 ≤ (R.liftRoute a).length
    cases he : R.liftRoute a with
    | nil => rw [he] at ha; contradiction
    | cons v vs =>
      cases vs with
      | nil =>
        rw [he] at ha hb
        exact (hne ((Option.some.inj ha).symm.trans (Option.some.inj hb))).elim
      | cons w vs => simp
  have hs (q : Route) (hq : q ∈ P) : IsSimple q := by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hq
    rw [bendSubdivisionPiece, liftRoute_bendSubdivisionRefinement]
    exact bendSubdivisionRefinementRoute_simple hD hG hd hk₀ hm₀ _
  have hv (i j : ℕ) (hij : i < j) (hj : j ≤ P.length) (he : x i = x j) :
      i = 0 ∧ j = P.length := by
    rw [get i (by omega), get j (by omega)] at he
    have he' : r[i]'(by omega) = r[j]'(by omega) := add_right_cancel (hinj he)
    constructor
    · by_contra hi
      have heq := index_eq_of_internal_gridPoint_eq hSimple (by omega : 0 < i)
        (by omega : i + 1 < r.length) (by omega : j < r.length) he'
      omega
    · by_contra hj'
      have heq := index_eq_of_internal_gridPoint_eq hSimple (by omega : 0 < j)
        (by omega : j + 1 < r.length) (by omega : i < r.length) he'.symm
      omega
  have atPiece (i : ℕ) (hi : i < P.length) {v : PeriodicGraph.VertexCopy (V ⊕ Bend D) d}
      (hv : v = (seg ⟨i, by rwa [← hP]⟩).subdivisionEdge.source ∨
        v = (seg ⟨i, by rwa [← hP]⟩).subdivisionEdge.target) :
      realPoint (R.liftPoint v) = realPoint (x i) ∨
        realPoint (R.liftPoint v) = realPoint (x (i + 1)) := by
    have ha := hh i hi
    have hb := ht i hi
    rw [piece i hi] at ha hb
    have ⟨hsa, hsb⟩ := R.liftRoute_endpoints (D.bendSubdivisionRefinement_endpoints hG hd k m)
      (seg ⟨i, by rwa [← hP]⟩).subdivisionEdge
    rcases hv with rfl | rfl
    · exact Or.inl (congrArg realPoint (Option.some.inj (hsa.symm.trans ha)))
    · exact Or.inr (congrArg realPoint (Option.some.inj (hsb.symm.trans hb)))
  refine isSimple_toPolygonalRoute_joinRouteChain hP₀ hl hs x hh ht hv ?_
  intro i j hi hj hij p hpi hpj
  rw [piece i hi] at hpi
  rw [piece j hj] at hpj
  have hne : (seg ⟨i, by rwa [← hP]⟩).subdivisionEdge ≠
      (seg ⟨j, by rwa [← hP]⟩).subdivisionEdge := by
    intro he
    have he' := congrArg (fun a => (D.bendSegmentCopy a).segment.index.val) he
    rw [bendSegmentCopy_subdivisionEdge, bendSegmentCopy_subdivisionEdge] at he'
    exact hij.ne he'
  obtain ⟨v, hvi, hvj, hcv⟩ :=
    isSharedEndpoint_bendSubdivisionRefinement hD hG hL hd hk hm hne hpi hpj
  rw [hcv]
  exact ⟨atPiece i hi hvi, atPiece j hj hvj⟩

/-- Contraction yields a planar drawing of the original graph. -/
theorem bendContractionDrawing_isPlanar {D : PeriodicDrawing G} (hD : D.IsPlanar)
    (hG : G.IsWellFormed) (hL : D.IsLocal) (hd : D.bendSubdivisionGraph.DegreeAtMost 4)
    {k m : ℕ} (hk : 160 * (D.gridSize : ℤ) + 800 < k) (hm : 12 * D.gridSize + 6 < m) :
    (D.bendContractionDrawing hG hd k m).IsPlanar := by
  have hGrid : 0 ≤ (D.gridSize : ℤ) := Int.natCast_nonneg _
  have h₀ : m * k ≠ 0 := Nat.mul_ne_zero (by omega) (by omega)
  have h := hD.1.dilate h₀
  refine ⟨⟨h.dimension, h.gridSize_pos, h.injective, h.interior,
    bendContractionDrawing_endpoints (fun i => (hD.1.simple i).choose) hG hd k m, ?_, ?_⟩, ?_⟩
  · intro i
    exact bendContractionRoute_simple hD hG hL hd hk hm ⟨i, 0⟩
  · have hk' : 160 * (D.gridSize : ℝ) + 800 < k := by exact_mod_cast hk
    have hM : 0 ≤ (D.gridSize : ℝ) := Nat.cast_nonneg _
    exact bendContractionDrawing_avoidsVertices hD hG hL hd
      (by linarith only [hk', hM]) (by omega)
  · intro e f hne p he hf
    exact isSharedEndpoint_bendContractionDrawing hD hG hL hd hk hm hne he hf

end Cslib.Orthogonal.PeriodicDrawing
