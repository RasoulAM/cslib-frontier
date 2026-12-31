/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Combinatorics.PeriodicGraph.Incidence
public import CslibFrontier.Foundations.Geometry.Orthogonal.PeriodicDrawing
import CslibFrontier.Foundations.Data.List.ConsecutivePairs
import CslibFrontier.Foundations.Geometry.Polygonal.Segment

/-!
# Orienting periodic routes at their incidences

At a source incidence the lifted route is traversed from its original head. At a target
incidence it is traversed in reverse. This lets local vertex constructions inspect both ends
of a loop independently, using the same outward orientation for every incidence.
-/

public section

namespace Cslib.Orthogonal.PeriodicDrawing

variable {V : Type*} {d : ℕ} {G : PeriodicGraph V d}

/-- The lifted route oriented away from the chosen edge end. -/
@[expose] def incidenceRoute (D : PeriodicDrawing G) (i : PeriodicGraph.Incidence G.EdgeCopy) :
    Route :=
  if i.atTarget then (D.liftRoute i.edge).reverse else D.liftRoute i.edge

/-- The oriented route starts at the position of its incident vertex copy. -/
theorem incidenceRoute_head {D : PeriodicDrawing G} (hD : D.HasEndpoints)
    (i : PeriodicGraph.Incidence G.EdgeCopy) :
    (D.incidenceRoute i).head? = some (D.liftPoint i.vertexCopy) := by
  obtain ⟨hs, ht⟩ := D.liftRoute_endpoints hD i.edge
  cases h : i.atTarget <;> simp [incidenceRoute, PeriodicGraph.Incidence.vertexCopy, h,
    List.head?_reverse, hs, ht]

/-- Orienting the lifted route retains its original number of listed points. -/
theorem incidenceRoute_length (D : PeriodicDrawing G) (i : PeriodicGraph.Incidence G.EdgeCopy) :
    (D.incidenceRoute i).length = (D.protoRoute i.edge.index).length := by
  cases h : i.atTarget <;> simp [incidenceRoute, h, liftRoute, translate]

/-- The route at either end of an orthogonal drawing is still orthogonal. -/
theorem IsOrthogonal.incidenceRoute {D : PeriodicDrawing G} (hD : D.IsOrthogonal)
    (i : PeriodicGraph.Incidence G.EdgeCopy) : Orthogonal.IsOrthogonal (D.incidenceRoute i) := by
  cases h : i.atTarget <;>
    simpa [PeriodicDrawing.incidenceRoute, h, isOrthogonal_reverse_iff] using hD.lift i.edge

/-- Orienting an edge from either end retains its full continuous support. -/
theorem support_incidenceRoute (D : PeriodicDrawing G) (i : PeriodicGraph.Incidence G.EdgeCopy) :
    support (D.incidenceRoute i) = support (D.liftRoute i.edge) := by
  cases h : i.atTarget <;> simp [incidenceRoute, h, support_reverse]

/-- Translating an incidence translates its entire outward-oriented route. -/
theorem incidenceRoute_translate (D : PeriodicDrawing G)
    (i : PeriodicGraph.Incidence G.EdgeCopy) (z : Fin d → ℤ) :
    D.incidenceRoute (i.translate z) = translate (D.cellOffset z) (D.incidenceRoute i) := by
  cases h : i.atTarget <;>
    simp [incidenceRoute, PeriodicGraph.Incidence.translate, h, liftRoute_translate,
      translate, List.map_reverse]

/-- Lifting preserves polygonal simplicity of each edge, including the closure of loops. -/
theorem IsDrawing.liftRoute_simple {D : PeriodicDrawing G} (hD : D.IsDrawing) (e : G.EdgeCopy) :
    ∃ h : 2 ≤ (D.liftRoute e).length, (toPolygonalRoute (D.liftRoute e) h).IsSimple := by
  obtain ⟨hp, hs⟩ := hD.simple e.index
  have hl : 2 ≤ (D.liftRoute e).length := by simpa [liftRoute, translate] using hp
  refine ⟨hl, ?_⟩
  let r := D.protoRoute e.index
  let a := D.cellOffset e.cell
  have he : toPolygonalRoute (D.liftRoute e) hl = (toPolygonalRoute r hp).translate
      (complexPoint a) := by
    change toPolygonalRoute (translate a r) hl = _
    simp only [translate, toPolygonalRoute, Polygonal.Route.translate, List.getElem_map]
    congr 1
    · simp
    apply Function.hfunext (by simp)
    intro i j hij
    have hv := (Fin.heq_ext_iff (by simp)).mp hij
    simp only [hv]
    apply heq_of_eq
    apply Complex.equivRealProdCLM.injective
    rw [map_add, equivRealProd_complexPoint, equivRealProd_complexPoint,
      equivRealProd_complexPoint, realPoint_add, add_comm]
  rw [he]
  exact hs.translate _

/-- The cardinal direction from the vertex toward the next listed point of its oriented route.
For a malformed route with no next point, use the direction at a zero displacement. -/
@[expose] def exitDirection (D : PeriodicDrawing G) (i : PeriodicGraph.Incidence G.EdgeCopy) :
    Point :=
  direction (D.liftPoint i.vertexCopy)
    ((D.incidenceRoute i)[1]?.getD (D.liftPoint i.vertexCopy))

/-- Every exit direction belongs to the four cardinal directions. -/
theorem exitDirection_unit (D : PeriodicDrawing G) (i : PeriodicGraph.Incidence G.EdgeCopy) :
    UnitVector (D.exitDirection i) := direction_unit _ _

/-- The outgoing direction of an incidence depends only on its orbit. -/
theorem exitDirection_translate (D : PeriodicDrawing G) (i : PeriodicGraph.Incidence G.EdgeCopy)
    (z : Fin d → ℤ) : D.exitDirection (i.translate z) = D.exitDirection i := by
  rw [exitDirection, exitDirection, PeriodicGraph.Incidence.vertexCopy_translate,
    liftPoint_translate, incidenceRoute_translate]
  simp only [translate, List.getElem?_map]
  cases (D.incidenceRoute i)[1]? <;> simp [direction]

private theorem incidenceRoute_first {D : PeriodicDrawing G} (hD : D.IsDrawing)
    (i : PeriodicGraph.Incidence G.EdgeCopy) :
    ∃ b, (D.incidenceRoute i)[1]? = some b ∧
      (D.liftPoint i.vertexCopy, b) ∈ (D.incidenceRoute i).consecutivePairs := by
  have hlen : 2 ≤ (D.incidenceRoute i).length := by
    rw [incidenceRoute_length]
    exact (hD.simple i.edge.index).choose
  have hd := incidenceRoute_head hD.endpoints i
  rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hd
  refine ⟨(D.incidenceRoute i)[1], List.getElem?_eq_getElem (by omega), ?_⟩
  rw [← Option.some.inj hd]
  exact List.getElem_mem_consecutivePairs _ 0 (by omega)

private theorem grid_contact_of_closed_liftRoute {D : PeriodicDrawing G} (hD : D.IsDrawing)
    (e : G.EdgeCopy) {a b c : Point} (hhead : (D.liftRoute e)[0]? = some a)
    (hsecond : (D.liftRoute e)[1]? = some b)
    (hlast : (D.liftRoute e).reverse[0]? = some a)
    (hnext : (D.liftRoute e).reverse[1]? = some c)
    {p : ℝ × ℝ} (hp : p ∈ segment a b) (hq : p ∈ segment a c) : ∃ v : Point, p = realPoint v := by
  let r := D.liftRoute e
  obtain ⟨hr, hs⟩ := hD.liftRoute_simple e
  change 2 ≤ r.length at hr
  let q := toPolygonalRoute r hr
  have h0 : r[0] = a := by
    change r[0]? = some a at hhead
    exact (List.getElem_eq_iff (by omega)).mpr hhead
  have h1 : r[1] = b := by
    change r[1]? = some b at hsecond
    exact (List.getElem_eq_iff (by omega)).mpr hsecond
  have hend : r[r.length - 1] = a := by
    change r.reverse[0]? = some a at hlast
    rw [List.getElem?_reverse (by omega), List.getElem?_eq_getElem (by omega)] at hlast
    exact Option.some.inj hlast
  have hprev : r[r.length - 2] = c := by
    change r.reverse[1]? = some c at hnext
    rw [List.getElem?_reverse (by omega), List.getElem?_eq_getElem (by omega)] at hnext
    exact Option.some.inj hnext
  have hlong : 2 < r.length := by
    by_contra h
    have hn : r.length = 2 := by omega
    have hstart : q.point (0 : Fin q.segments).castSucc = complexPoint a := by
      exact congrArg complexPoint h0
    have hfinish : q.point (0 : Fin q.segments).succ = complexPoint a := by
      change complexPoint r[1] = complexPoint a
      simpa only [hn, Nat.reduceSub] using congrArg complexPoint hend
    exact hs.segment_ne 0 (hstart.trans hfinish.symm)
  have hne : (0 : Fin q.segments) ≠ Fin.last q.bends := by
    intro h
    have hb : 0 = r.length - 2 := congrArg Fin.val h
    omega
  apply grid_contact_of_distinct_segments hs hne
  · change p ∈ segment r[0] r[1]
    simpa only [h0, h1] using hp
  · rw [segment, _root_.segment_symm] at hq
    change p ∈ segment (r[r.length - 2]'(by omega)) (r[r.length - 2 + 1]'(by omega))
    have hh : r.length - 2 + 1 = r.length - 1 := by omega
    simpa only [hprev, getElem_congr rfl hh, hend, segment] using hq

/-- Two distinct edge ends at a vertex of a planar orthogonal drawing have distinct
outgoing cardinal directions. This also applies to the two ends of a loop. -/
theorem exitDirection_injective {D : PeriodicDrawing G} (hD : D.IsPlanar)
    (hOrth : D.IsOrthogonal) (v : PeriodicGraph.VertexCopy V d) :
    Set.InjOn D.exitDirection {i | i.vertexCopy = v} := by
  intro i hi j hj he
  by_contra hij
  obtain ⟨b, hb, hib⟩ := incidenceRoute_first hD.1 i
  obtain ⟨c, hc, hjc⟩ := incidenceRoute_first hD.1 j
  change i.vertexCopy = v at hi
  change j.vertexCopy = v at hj
  have hbi : AxisAligned (D.liftPoint v) b := hi ▸ hOrth.incidenceRoute i _ hib
  have hcj : AxisAligned (D.liftPoint v) c := hj ▸ hOrth.incidenceRoute j _ hjc
  have hd : direction (D.liftPoint v) b = direction (D.liftPoint v) c := by
    simpa only [exitDirection, hi, hj, hb, hc, Option.getD_some] using he
  have grid {p : ℝ × ℝ} (hp : p ∈ segment (D.liftPoint v) b)
      (hq : p ∈ segment (D.liftPoint v) c) : ∃ w : Point, p = realPoint w := by
    by_cases hedge : i.edge = j.edge
    · have hends : i.atTarget ≠ j.atTarget := by
        cases i; cases j
        intro hend
        exact hij (congrArg₂ PeriodicGraph.Incidence.mk hedge hend)
      have hhi := incidenceRoute_head hD.1.endpoints i
      have hhj := incidenceRoute_head hD.1.endpoints j
      rw [List.head?_eq_getElem?, hi] at hhi
      rw [List.head?_eq_getElem?, hj] at hhj
      cases hti : i.atTarget <;> cases htj : j.atTarget
      · exact (hends (hti.trans htj.symm)).elim
      · simp only [incidenceRoute, hti, htj, Bool.false_eq_true, ↓reduceIte, ← hedge]
          at hhi hhj hb hc
        exact grid_contact_of_closed_liftRoute hD.1 _ hhi hb hhj hc hp hq
      · simp only [incidenceRoute, hti, htj, Bool.false_eq_true, ↓reduceIte, hedge]
          at hhi hhj hb hc
        exact grid_contact_of_closed_liftRoute hD.1 _ hhj hc hhi hb hq hp
      · exact (hends (hti.trans htj.symm)).elim
    · have hp' : p ∈ support (D.liftRoute i.edge) :=
        support_incidenceRoute D i ▸ Or.inr ⟨_, hib, by simpa only [hi] using hp⟩
      have hq' : p ∈ support (D.liftRoute j.edge) :=
        support_incidenceRoute D j ▸ Or.inr ⟨_, hjc, by simpa only [hj] using hq⟩
      obtain ⟨w, _, _, hw⟩ := hD.2 _ _ hedge p hp' hq'
      exact ⟨D.liftPoint w, hw⟩
  exact direction_ne_of_grid_contacts hbi hcj (fun _ => grid) hd

end Cslib.Orthogonal.PeriodicDrawing
