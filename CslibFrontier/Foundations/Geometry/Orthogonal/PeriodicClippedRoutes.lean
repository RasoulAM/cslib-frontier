/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Geometry.Orthogonal.ClipEnds
public import CslibFrontier.Foundations.Geometry.Orthogonal.PeriodicIncidenceRoutes

/-!
# Clipped routes in a periodic drawing

After dilation and positive clipping, the remaining parts of distinct lifted edges are
disjoint. They also avoid all old vertex positions, including the endpoints of a loop.
These exterior routes are the parts retained when replacing the vertex neighborhoods.
-/

public section

namespace Cslib.Orthogonal.PeriodicDrawing

variable {V : Type*} {d : ℕ} {G : PeriodicGraph V d} {D : PeriodicDrawing G}

/-- The clipped endpoint at an incidence lies the cut radius from its dilated vertex,
in the original outward direction. -/
theorem clipped_route_endpoint (hD : D.IsDrawing) (i : PeriodicGraph.Incidence G.EdgeCopy)
    (k radius : ℕ) :
    (let r := clipEnds k radius (D.liftRoute i.edge)
      if i.atTarget then r.getLast? else r.head?) =
      some (k • D.liftPoint i.vertexCopy + radius • D.exitDirection i) := by
  let r := D.liftRoute i.edge
  have hr : 2 ≤ r.length := (hD.liftRoute_simple i.edge).choose
  have hends := incidenceRoute_head hD.endpoints i
  have hc := clipEnds_endpoints k radius hr
  cases hb : i.atTarget
  · have ha : r[0] = D.liftPoint i.vertexCopy := by
      rw [List.head?_eq_getElem?] at hends
      apply (List.getElem_eq_iff (by omega : 0 < r.length)).mpr
      simpa only [incidenceRoute, hb, Bool.false_eq_true, ↓reduceIte] using hends
    change (clipEnds k radius r).head? = _
    rw [hc.1]
    simp only [exitDirection, incidenceRoute, hb, Bool.false_eq_true, ↓reduceIte]
    change some (cutPoint k radius r[0] r[1]) =
      some (k • D.liftPoint i.vertexCopy + radius •
        direction (D.liftPoint i.vertexCopy) (r[1]?.getD (D.liftPoint i.vertexCopy)))
    rw [cutPoint, ha, List.getElem?_eq_getElem (by omega), Option.getD_some]
  · have ha : r[r.length - 1] = D.liftPoint i.vertexCopy := by
      simp only [incidenceRoute, hb, ↓reduceIte, List.head?_reverse,
        List.getLast?_eq_getElem?] at hends
      exact (List.getElem_eq_iff (by omega : r.length - 1 < r.length)).mpr hends
    change (clipEnds k radius r).getLast? = _
    rw [hc.2]
    simp only [exitDirection, incidenceRoute, hb, ↓reduceIte]
    change some (cutPoint k radius r[r.length - 1] r[r.length - 2]) =
      some (k • D.liftPoint i.vertexCopy + radius •
        direction (D.liftPoint i.vertexCopy) (r.reverse[1]?.getD (D.liftPoint i.vertexCopy)))
    rw [cutPoint, ha, List.getElem?_reverse (by omega), List.getElem?_eq_getElem (by omega),
      Option.getD_some]
    rw [getElem_congr rfl (show r.length - 1 - 1 = r.length - 2 by omega)]

private theorem clipped_support (hO : D.IsOrthogonal) (e : G.EdgeCopy)
    {k radius : ℕ} (hk : 2 * radius < k) :
    support (clipEnds k radius (D.liftRoute e)) ⊆ support ((D.dilate k).liftRoute e) := by
  rw [liftRoute_dilate]
  exact support_clipEnds_subset (hO.lift e) hk

private theorem clip_avoids_endpoint (hD : D.IsDrawing) (hO : D.IsOrthogonal) (e : G.EdgeCopy)
    {k radius : ℕ} (hr : 0 < radius) (hk : 2 * radius < k) (b : Bool) :
    realPoint ((D.dilate k).liftPoint (if b then e.target else e.source)) ∉
      support (clipEnds k radius (D.liftRoute e)) := by
  obtain ⟨hlen, _⟩ := hD.liftRoute_simple e
  have hdlen : 2 ≤ (dilateRoute k (D.liftRoute e)).length := by
    simpa [dilateRoute] using hlen
  have hs' := (hD.dilate (by omega : k ≠ 0)).liftRoute_simple e
  rw [liftRoute_dilate] at hs'
  obtain ⟨_, hs⟩ := hs'
  let r := dilateRoute k (D.liftRoute e)
  have hrlen : 2 ≤ r.length := hdlen
  have hpoints := (D.dilate k).liftRoute_endpoints (hD.endpoints.dilate k) e
  rw [liftRoute_dilate] at hpoints
  have hpoint : Complex.equivRealProdCLM ((toPolygonalRoute r hdlen).endpoint b) =
      realPoint ((D.dilate k).liftPoint (if b then e.target else e.source)) := by
    cases b
    · rw [Polygonal.Route.endpoint, ite_eq_right Bool.false_ne_true, start_toPolygonalRoute]
      rw [List.head?_eq_getElem?] at hpoints
      exact (equivRealProd_complexPoint _).trans (congrArg realPoint
        ((List.getElem_eq_iff (by omega : 0 < r.length)).mpr hpoints.1))
    · rw [Polygonal.Route.endpoint, ite_eq_left rfl, finish_toPolygonalRoute]
      rw [List.getLast?_eq_getElem?] at hpoints
      exact (equivRealProd_complexPoint _).trans (congrArg realPoint
        ((List.getElem_eq_iff (by omega : r.length - 1 < r.length)).mpr hpoints.2))
  rw [← hpoint]
  exact endpoint_notMem_support_clipEnds hlen (hO.lift e) hr hk hs b

/-- After positive clipping, distinct planar lifted edges have disjoint continuous supports. -/
theorem IsPlanar.disjoint_clipped_routes (hD : D.IsPlanar) (hO : D.IsOrthogonal)
    {e f : G.EdgeCopy} (hef : e ≠ f) {k radius : ℕ} (hr : 0 < radius) (hk : 2 * radius < k) :
    Disjoint (support (clipEnds k radius (D.liftRoute e)))
      (support (clipEnds k radius (D.liftRoute f))) := by
  rw [Set.disjoint_left]
  intro p hp hq
  obtain ⟨v, hv, _, rfl⟩ := (hD.dilate (by omega : k ≠ 0)).2 e f hef p
    (clipped_support hO e hk hp) (clipped_support hO f hk hq)
  rcases hv with rfl | rfl
  · exact clip_avoids_endpoint hD.1 hO e hr hk false hp
  · exact clip_avoids_endpoint hD.1 hO e hr hk true hp

/-- A clipped lifted route misses every dilated vertex, including its former endpoints. -/
theorem IsDrawing.clipped_route_avoids_vertex (hD : D.IsDrawing) (hO : D.IsOrthogonal)
    (e : G.EdgeCopy) (v : PeriodicGraph.VertexCopy V d) (hv : v.vertex ∈ G.vertices)
    {k radius : ℕ} (hr : 0 < radius) (hk : 2 * radius < k) :
    realPoint ((D.dilate k).liftPoint v) ∉ support (clipEnds k radius (D.liftRoute e)) := by
  intro hp
  rcases (hD.dilate (by omega : k ≠ 0)).avoidsVertices e v hv
      (clipped_support hO e hk hp) with rfl | rfl
  · exact clip_avoids_endpoint hD hO e hr hk false hp
  · exact clip_avoids_endpoint hD hO e hr hk true hp

/-- A clipped route misses the entire small box around each nonincident vertex. -/
theorem IsDrawing.disjoint_clipped_route_vertexBox (hD : D.IsDrawing) (hO : D.IsOrthogonal)
    (e : G.EdgeCopy) (v : PeriodicGraph.VertexCopy V d) (hv : v.vertex ∈ G.vertices)
    (hsource : v ≠ e.source) (htarget : v ≠ e.target)
    {k radius : ℕ} (hk : 2 * radius < k) :
    Disjoint (support (clipEnds k radius (D.liftRoute e)))
      {p | inPointBox ((D.dilate k).liftPoint v) radius p} := by
  rw [Set.disjoint_left]
  intro p hp hbox
  have hp' := clipped_support hO e hk hp
  rw [liftRoute_dilate, support_dilateRoute] at hp'
  obtain ⟨q, hq, rfl⟩ := hp'
  change inPointBox ((D.dilate k).liftPoint v) radius ((k : ℝ) • q) at hbox
  rw [liftPoint_dilate] at hbox
  have hnear := near_of_scaled_box (by omega : radius < k) hbox
  exact (hD.avoidsVertices e v hv
    (gridPoint_mem_support_of_near (hO.lift e) hq hnear)).elim hsource htarget

/-- Any contact between a clipped edge and a listed vertex box is a cut point of an
incidence of that edge at the vertex. A loop can have two cut points in the same box. -/
theorem IsDrawing.clipped_route_vertexBox_contact (hD : D.IsDrawing) (hO : D.IsOrthogonal)
    (hG : G.IsWellFormed) (e : G.EdgeCopy) (v : PeriodicGraph.VertexCopy V d)
    (hv : v.vertex ∈ G.vertices) {k radius : ℕ} (hk : 2 * radius < k)
    {p : ℝ × ℝ} (hp : p ∈ support (clipEnds k radius (D.liftRoute e)))
    (hb : inPointBox ((D.dilate k).liftPoint v) radius p) :
    ∃ i : PeriodicGraph.Incidence G.EdgeCopy, i.edge = e ∧ i.vertexCopy = v ∧
      p = realPoint (k • D.liftPoint v + radius • D.exitDirection i) := by
  have hincident : v = e.source ∨ v = e.target := by
    by_contra h
    push Not at h
    exact Set.disjoint_left.mp
      (hD.disjoint_clipped_route_vertexBox hO e v hv h.1 h.2 hk) hp hb
  have hends := D.liftRoute_endpoints hD.endpoints e
  let r := D.liftRoute e
  obtain ⟨hlen, hS⟩ := hD.liftRoute_simple e
  have hl : 2 ≤ r.length := hlen
  have hsource : r[0] = D.liftPoint e.source := by
    rw [List.head?_eq_getElem?] at hends
    exact (List.getElem_eq_iff (by omega : 0 < r.length)).mpr hends.1
  have htarget : r[r.length - 1] = D.liftPoint e.target := by
    rw [List.getLast?_eq_getElem?] at hends
    exact (List.getElem_eq_iff (by omega : r.length - 1 < r.length)).mpr hends.2
  have hpart (b : Bool) : (if b then r[r.length - 1] else r[0]) =
      D.liftPoint (⟨e, b⟩ : PeriodicGraph.Incidence G.EdgeCopy).vertexCopy := by
    cases b
    · exact hsource
    · exact htarget
  obtain ⟨b, hvertex⟩ : ∃ b, (⟨e, b⟩ : PeriodicGraph.Incidence G.EdgeCopy).vertexCopy = v :=
    hincident.elim (fun h => ⟨false, h.symm⟩) (fun h => ⟨true, h.symm⟩)
  have hpbox : inPointBox (k • (if b then r[r.length - 1] else r[0])) radius p := by
    rw [hpart, hvertex, ← liftPoint_dilate]
    exact hb
  obtain ⟨c, x, hcenter, hcut, hp'⟩ :=
    clipEnds_endpointBox_contact hl (hO.lift e) hS hk b hp hpbox
  let i : PeriodicGraph.Incidence G.EdgeCopy := ⟨e, c⟩
  have hi : i.vertexCopy = v := by
    rw [hpart, hpart, hvertex] at hcenter
    exact hD.liftPoint_injOn (i.vertex_mem hG) hv hcenter
  have hx := Option.some.inj (hcut.symm.trans (clipped_route_endpoint hD i k radius))
  rw [hi] at hx
  exact ⟨i, rfl, hi, hp'.trans (congrArg realPoint hx)⟩

end Cslib.Orthogonal.PeriodicDrawing
