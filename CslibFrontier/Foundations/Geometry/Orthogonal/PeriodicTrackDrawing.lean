/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Combinatorics.PeriodicGraph.Incidence
public import CslibFrontier.Foundations.Geometry.Orthogonal.PeriodicCrossings
import CslibFrontier.Foundations.Data.List.ConsecutivePairs
import CslibFrontier.Foundations.Geometry.Orthogonal.PeriodicEdgeTracks
import CslibFrontier.Foundations.Geometry.Orthogonal.PeriodicPortFans
import CslibFrontier.Foundations.Geometry.Orthogonal.Trim
import CslibFrontier.Foundations.Geometry.Orthogonal.PolygonalJoin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Periodic track drawing

Join each edge's private track core to the fans at its two endpoints. The arbitrary-degree
variant uses straight spokes. The degree-four variant uses orthogonal spokes at every vertex.
Both variants have the same linear period and keep each route in its endpoint cells.

This is the track construction for [Tromino2025, Theorem 2.1]. -/

public section

namespace Cslib.Orthogonal.PeriodicTrackDrawing

open PeriodicDrawing PeriodicEdgeTracks PeriodicPortColumns PeriodicPortFans

variable {V : Type*} {d : ℕ} {G : PeriodicGraph V d} [DecidableEq V]

private noncomputable def fan (hG : G.IsWellFormed) (orthogonal : Bool)
    (hdegree : orthogonal = true → G.DegreeAtMost 4)
    (i : PeriodicGraph.Incidence (Fin G.edges.length)) : Route :=
  if h : orthogonal = true then
    orthogonalFan i ((incidenceRank_lt G i).trans_le (hdegree h _ (hG.protoVertex_mem i)))
  else straightFan i

private theorem fan_endpoints (hG : G.IsWellFormed) (orthogonal : Bool)
    (hdegree : orthogonal = true → G.DegreeAtMost 4)
    (i : PeriodicGraph.Incidence (Fin G.edges.length)) :
    (fan hG orthogonal hdegree i).head? = some (position G (G.protoVertex i)) ∧
      (fan hG orthogonal hdegree i).getLast? = some ((portColumn G i : ℤ), 3) := by
  unfold fan
  split
  · exact orthogonalFan_endpoints i _
  · exact straightFan_endpoints i

private def cellShift (z : Fin d → ℤ) : Point :=
  ((period G : ℤ) * (cellCoordinates z).1, (period G : ℤ) * (cellCoordinates z).2)

omit [DecidableEq V] in
private theorem cellShift_add (z w : Fin d → ℤ) :
    cellShift (G := G) (z + w) = cellShift (G := G) z + cellShift (G := G) w := by
  simp only [cellShift, cellCoordinates_add, Prod.fst_add, Prod.snd_add, Prod.mk_add_mk, mul_add]

private noncomputable def liftedCore (e : G.EdgeCopy) : Route :=
  translate (cellShift (G := G) e.cell) (core e.index (cellCoordinates G.edges[e.index].offset))

private noncomputable def liftedFan (hG : G.IsWellFormed) (orthogonal : Bool)
    (hdegree : orthogonal = true → G.DegreeAtMost 4) (i : PeriodicGraph.Incidence G.EdgeCopy) :
    Route :=
  translate (cellShift (G := G) i.vertexCopy.cell)
    (fan hG orthogonal hdegree ⟨i.edge.index, i.atTarget⟩)

private noncomputable def liftedPort (i : PeriodicGraph.Incidence G.EdgeCopy) : Point :=
  ((portColumn G ⟨i.edge.index, i.atTarget⟩ : ℤ), 3) + cellShift (G := G) i.vertexCopy.cell

private noncomputable def route (hG : G.IsWellFormed) (orthogonal : Bool)
    (hdegree : orthogonal = true → G.DegreeAtMost 4) (i : Fin G.edges.length) : Route :=
  let z := G.edges[i].offset
  fan hG orthogonal hdegree ⟨i, false⟩ ++ (core i (cellCoordinates z)).tail ++
    (translate (cellShift (G := G) z) (fan hG orthogonal hdegree ⟨i, true⟩).reverse).tail

/-- The finite track drawing, with equal period in each active coordinate. -/
noncomputable def drawing (hG : G.IsWellFormed) (orthogonal : Bool)
    (hdegree : orthogonal = true → G.DegreeAtMost 4) : PeriodicDrawing G where
  gridSize := period G
  vertexPosition := position G
  protoRoute := route hG orthogonal hdegree

/-- The track drawing uses a linear period, including an empty-cell allowance. -/
theorem drawing_gridSize (hG : G.IsWellFormed) (orthogonal : Bool)
    (hdegree : orthogonal = true → G.DegreeAtMost 4) :
    (drawing hG orthogonal hdegree).gridSize = 16 * (G.vertices.length + G.edges.length + 1) := by
  simp only [drawing, period]

/-- When the presentation is nonempty, the period is at most 32 times its size. -/
theorem drawing_gridSize_le (hG : G.IsWellFormed) (orthogonal : Bool)
    (hdegree : orthogonal = true → G.DegreeAtMost 4)
    (h : 0 < G.vertices.length + G.edges.length) :
    (drawing hG orthogonal hdegree).gridSize ≤ 32 * (G.vertices.length + G.edges.length) := by
  rw [drawing_gridSize]
  omega

private theorem liftRoute_eq (hG : G.IsWellFormed) (orthogonal : Bool)
    (hdegree : orthogonal = true → G.DegreeAtMost 4) (e : G.EdgeCopy) :
    (drawing hG orthogonal hdegree).liftRoute e =
      (liftedFan hG orthogonal hdegree ⟨e, false⟩ ++ (liftedCore e).tail) ++
        (liftedFan hG orthogonal hdegree ⟨e, true⟩).reverse.tail := by
  have hc : (drawing hG orthogonal hdegree).cellOffset e.cell = cellShift (G := G) e.cell :=
    (drawing hG orthogonal hdegree).cellOffset_eq_cellCoordinates e.cell
  rw [liftRoute, hc]
  simp only [drawing, route, liftedFan, liftedCore,
    PeriodicGraph.Incidence.vertexCopy, PeriodicGraph.EdgeCopy.source,
    PeriodicGraph.EdgeCopy.target,
    Bool.false_eq_true, ↓reduceIte, cellShift_add, translate, List.map_append, List.map_tail,
    List.map_map, List.map_reverse, Function.comp_def, add_assoc,
    add_comm (cellShift (G := G) G.edges[e.index].offset) (cellShift (G := G) e.cell)]

private theorem liftedFan_last (hG : G.IsWellFormed) (orthogonal : Bool)
    (hdegree : orthogonal = true → G.DegreeAtMost 4) (i : PeriodicGraph.Incidence G.EdgeCopy) :
    (liftedFan hG orthogonal hdegree i).getLast? = some (liftedPort i) := by
  simp only [liftedFan, liftedPort, translate, List.getLast?_map,
    (fan_endpoints hG orthogonal hdegree ⟨i.edge.index, i.atTarget⟩).2, Option.map_some]

private theorem liftedCore_endpoints (e : G.EdgeCopy) :
    (liftedCore e).head? = some (liftedPort ⟨e, false⟩) ∧
      (liftedCore e).getLast? = some (liftedPort ⟨e, true⟩) := by
  obtain ⟨hhead, hlast⟩ := core_endpoints e.index (cellCoordinates G.edges[e.index].offset)
  change (core e.index (cellCoordinates G.edges[e.index].offset)).getLast? =
    some (((portColumn G ⟨e.index, true⟩ : ℤ), 3) + cellShift (G := G) G.edges[e.index].offset)
    at hlast
  simp only [liftedCore, liftedPort, translate, List.head?_map, List.getLast?_map, hhead, hlast,
    Option.map_some, PeriodicGraph.Incidence.vertexCopy, PeriodicGraph.EdgeCopy.source,
    PeriodicGraph.EdgeCopy.target, Bool.false_eq_true, ↓reduceIte, cellShift_add, add_assoc,
    add_comm (cellShift (G := G) G.edges[e.index].offset) (cellShift (G := G) e.cell), and_self]

private theorem liftRoute_support (hG : G.IsWellFormed) (orthogonal : Bool)
    (hdegree : orthogonal = true → G.DegreeAtMost 4) (e : G.EdgeCopy) :
    support ((drawing hG orthogonal hdegree).liftRoute e) =
      support (liftedFan hG orthogonal hdegree ⟨e, false⟩) ∪ support (liftedCore e) ∪
        support (liftedFan hG orthogonal hdegree ⟨e, true⟩) := by
  have hs := liftedFan_last hG orthogonal hdegree ⟨e, false⟩
  obtain ⟨ha, hb⟩ := liftedCore_endpoints e
  have ht := List.head?_reverse.trans (liftedFan_last hG orthogonal hdegree ⟨e, true⟩)
  rw [liftRoute_eq, support_join ((last_join hs ha).trans hb) ht, support_join hs ha,
    support_reverse]

private theorem liftedCore_segment_mem (hG : G.IsWellFormed) (orthogonal : Bool)
    (hdegree : orthogonal = true → G.DegreeAtMost 4) (e : G.EdgeCopy)
    {g : Point × Point} (hg : g ∈ (liftedCore e).consecutivePairs) :
    g ∈ ((drawing hG orthogonal hdegree).liftRoute e).consecutivePairs := by
  have hs := liftedFan_last hG orthogonal hdegree ⟨e, false⟩
  obtain ⟨ha, hb⟩ := liftedCore_endpoints e
  have ht := List.head?_reverse.trans (liftedFan_last hG orthogonal hdegree ⟨e, true⟩)
  rw [liftRoute_eq, consecutivePairs_join ((last_join hs ha).trans hb) ht,
    consecutivePairs_join hs ha]
  exact List.mem_append_left _ (List.mem_append_right _ hg)

private theorem target_endpoints (hG : G.IsWellFormed) (orthogonal : Bool)
    (hdegree : orthogonal = true → G.DegreeAtMost 4) (i : Fin G.edges.length) :
    let z := G.edges[i].offset
    let target := translate (cellShift (G := G) z) (fan hG orthogonal hdegree ⟨i, true⟩).reverse
    target.head? = some (((portColumn G ⟨i, true⟩ : ℤ), 3) + cellShift (G := G) z) ∧
      target.getLast? = some (position G G.edges[i].target + cellShift (G := G) z) := by
  obtain ⟨hhead, hlast⟩ := fan_endpoints hG orthogonal hdegree ⟨i, true⟩
  simp only [translate, List.head?_map, List.head?_reverse, List.getLast?_map,
    List.getLast?_reverse, hhead, hlast, PeriodicGraph.protoVertex, ↓reduceIte, Option.map_some,
    true_and]

/-- Joining the track core to the two fans preserves the endpoints of the original edge. -/
theorem drawing_hasEndpoints (hG : G.IsWellFormed) (orthogonal : Bool)
    (hdegree : orthogonal = true → G.DegreeAtMost 4) :
    (drawing hG orthogonal hdegree).HasEndpoints := by
  intro i
  obtain ⟨hs, hsl⟩ := fan_endpoints hG orthogonal hdegree ⟨i, false⟩
  obtain ⟨hc, hcl⟩ := core_endpoints i (cellCoordinates G.edges[i].offset)
  obtain ⟨ht, htl⟩ := target_endpoints hG orthogonal hdegree i
  constructor
  · simp only [drawing, route, List.head?_append, hs,
      PeriodicGraph.protoVertex, Bool.false_eq_true, ↓reduceIte]
    rfl
  · simp only [drawing, route]
    rw [last_join (last_join hsl hc |>.trans hcl) ht, htl, cellOffset_eq_cellCoordinates]
    rfl

private theorem fan_bounds (hG : G.IsWellFormed) (orthogonal : Bool)
    (hdegree : orthogonal = true → G.DegreeAtMost 4)
    (i : PeriodicGraph.Incidence (Fin G.edges.length)) {p : ℝ × ℝ}
    (hp : p ∈ support (fan hG orthogonal hdegree i)) :
    (vertexColumn G (G.protoVertex i) : ℝ) - 1 ≤ p.1 ∧
      p.1 ≤ max (vertexColumn G (G.protoVertex i) : ℝ) (portColumn G i) ∧
      1 ≤ p.2 ∧ p.2 ≤ 3 := by
  unfold fan at hp
  split at hp
  · exact orthogonalFan_support_bounds hp
  · exact straightFan_support_bounds hp

private theorem fan_in_strip (hG : G.IsWellFormed) (orthogonal : Bool)
    (hdegree : orthogonal = true → G.DegreeAtMost 4)
    (i : PeriodicGraph.Incidence (Fin G.edges.length)) {p : ℝ × ℝ}
    (hp : p ∈ support (fan hG orthogonal hdegree i)) :
    0 ≤ p.1 ∧ p.1 < (2 + 3 * G.vertices.length + 2 * G.edges.length : ℕ) ∧
      1 ≤ p.2 ∧ p.2 ≤ 3 := by
  have hb := fan_bounds hG orthogonal hdegree i hp
  have hv := vertexColumn_bounds hG (hG.protoVertex_mem i)
  have hp' := portColumn_bounds hG i
  have hleft : (1 : ℝ) ≤ vertexColumn G (G.protoVertex i) := by
    exact_mod_cast hv.1
  have hright : max (vertexColumn G (G.protoVertex i) : ℝ) (portColumn G i) <
      (2 + 3 * G.vertices.length + 2 * G.edges.length : ℕ) :=
    max_lt_iff.mpr ⟨by exact_mod_cast hv.2, by exact_mod_cast hp'.2⟩
  exact ⟨by linarith only [hb.1, hleft], hb.2.1.trans_lt hright, hb.2.2⟩

private theorem fan_in_base (hG : G.IsWellFormed) (orthogonal : Bool)
    (hdegree : orthogonal = true → G.DegreeAtMost 4)
    (i : PeriodicGraph.Incidence (Fin G.edges.length)) {p : ℝ × ℝ}
    (hp : p ∈ support (fan hG orthogonal hdegree i)) :
    p.1 ∈ Set.Ico 0 (period G : ℝ) ∧ p.2 ∈ Set.Ico 0 (period G : ℝ) := by
  obtain ⟨hx, hx', hy, hy'⟩ := fan_in_strip hG orthogonal hdegree i hp
  have hg := gateColumn_bounds G i.edge
  have hright : ((2 + 3 * G.vertices.length + 2 * G.edges.length : ℕ) : ℝ) < period G := by
    exact_mod_cast hg.1.trans hg.2
  have htop : (3 : ℝ) < period G := by
    exact_mod_cast (show 3 < period G by unfold period; omega)
  exact ⟨⟨hx, hx'.trans hright⟩, ⟨le_trans (by norm_num) hy, hy'.trans_lt htop⟩⟩

/-- Each drawn edge stays inside the union of its source and target cells. -/
theorem drawing_isLocal (hG : G.IsWellFormed) (hlocal : G.IsLocal) (orthogonal : Bool)
    (hdegree : orthogonal = true → G.DegreeAtMost 4) :
    (drawing hG orthogonal hdegree).IsLocal := by
  refine ⟨hlocal, ?_⟩
  intro i p hp
  have hsl := (fan_endpoints hG orthogonal hdegree ⟨i, false⟩).2
  obtain ⟨hc, hcl⟩ := core_endpoints i (cellCoordinates G.edges[i].offset)
  have ht := (target_endpoints hG orthogonal hdegree i).1
  simp only [drawing, route, support_join (last_join hsl hc |>.trans hcl) ht, support_join hsl hc]
    at hp
  have hbase (h : 0 ≤ p.1 ∧ p.1 ≤ period G ∧ 0 ≤ p.2 ∧ p.2 ≤ period G) :
      p ∈ (drawing hG orthogonal hdegree).cellBox 0 := by
    simpa only [cellBox, Set.mem_ofPred_eq, cellOffset_zero, Prod.zero_eq_mk, realPoint,
      Int.cast_zero, zero_add, drawing] using h
  rcases hp with (hs | hc') | ht'
  · obtain ⟨⟨hxl, hxu⟩, ⟨hyl, hyu⟩⟩ := fan_in_base hG orthogonal hdegree ⟨i, false⟩ hs
    exact .inl (hbase ⟨hxl, hxu.le, hyl, hyu.le⟩)
  · have hstep := cellCoordinates_local (hlocal _ (List.getElem_mem i.isLt))
    have hcore := core_support_in_endpoint_cells hG i _ hstep hc'
    refine hcore.imp hbase ?_
    intro h
    rw [show G.edges[i] = G.edges[i.val] from rfl]
    simpa only [cellBox, Set.mem_ofPred_eq, cellOffset_eq_cellCoordinates, drawing, realPoint,
      Int.cast_mul, Int.cast_natCast] using h
  · right
    simp only [support_translate, support_reverse, Set.mem_image] at ht'
    obtain ⟨q, hq, rfl⟩ := ht'
    obtain ⟨⟨hxl, hxu⟩, ⟨hyl, hyu⟩⟩ := fan_in_base hG orthogonal hdegree ⟨i, true⟩ hq
    simp only [cellBox, Set.mem_ofPred_eq, cellOffset_eq_cellCoordinates, drawing,
      cellShift, Prod.fst_add, Prod.snd_add]
    exact ⟨by linarith only [hxl], by linarith only [hxu],
      by linarith only [hyl], by linarith only [hyu]⟩

/-- At degree at most four, the local track drawing uses proper orthogonal segments throughout. -/
theorem drawing_isOrthogonal (hG : G.IsWellFormed) (hlocal : G.IsLocal)
    (hdegree : G.DegreeAtMost 4) :
    (drawing hG true (fun _ => hdegree)).IsOrthogonal := by
  intro i
  have hstep := cellCoordinates_local (hlocal _ (List.getElem_mem i.isLt))
  let hd : true = true → G.DegreeAtMost 4 := fun _ => hdegree
  have hfan (j : PeriodicGraph.Incidence (Fin G.edges.length)) :
      Orthogonal.IsOrthogonal (fan hG true hd j) := by
    simpa only [fan, ↓reduceDIte] using orthogonalFan_orthogonal j
      ((incidenceRank_lt G j).trans_le (hdegree _ (hG.protoVertex_mem j)))
  have hsl := (fan_endpoints hG true hd ⟨i, false⟩).2
  obtain ⟨hc, hcl⟩ := core_endpoints i (cellCoordinates G.edges[i].offset)
  have ht := (target_endpoints hG true hd i).1
  exact isOrthogonal_join (last_join hsl hc |>.trans hcl) ht
    (isOrthogonal_join hsl hc (hfan ⟨i, false⟩) (core_orthogonal hG i _ hstep))
    ((isOrthogonal_translate_iff ..).2 ((isOrthogonal_reverse_iff _).2 (hfan ⟨i, true⟩)))

private theorem shift_eq_zero_of_interval {M x y : ℝ} (hM : 0 ≤ M) (z : ℤ)
    (hx : 0 ≤ x ∧ x < M) (hy : 0 ≤ y ∧ y < M) (he : x = y + M * z) : z = 0 := by
  rcases lt_trichotomy z 0 with h | h | h
  · have hz : (z : ℝ) ≤ -1 := by exact_mod_cast (show z ≤ -1 by omega)
    have hshift := mul_le_mul_of_nonneg_left hz hM
    linarith only [hshift, he, hx.1, hy.2]
  · exact h
  · have hz : (1 : ℝ) ≤ z := by exact_mod_cast (show 1 ≤ z by omega)
    have hshift := mul_le_mul_of_nonneg_left hz hM
    linarith only [hshift, he, hx.2, hy.1]

private theorem port_row_of_translate {M y : ℝ} (hM : 3 < M) (z t : ℤ)
    (hy : 1 ≤ y ∧ y ≤ 3) (he : y + M * z = M * t + 3) : y = 3 := by
  have hz := shift_eq_zero_of_interval (x := y) (y := 3)
    (by linarith only [hM]) (t - z)
    ⟨by linarith only [hy.1], hy.2.trans_lt hM⟩ ⟨by norm_num, hM⟩ (by
      push_cast
      linarith only [he])
  rw [sub_eq_zero.mp hz] at he
  linarith only [he]

omit [DecidableEq V] in
private theorem translated_strip_ne_gate (i : Fin G.edges.length) {x : ℝ}
    (hx : 0 ≤ x) (hx' : x < (2 + 3 * G.vertices.length + 2 * G.edges.length : ℕ)) (z : ℤ) :
    x + (period G : ℝ) * z ≠ gateColumn G i := by
  have hg : ((2 + 3 * G.vertices.length + 2 * G.edges.length : ℕ) : ℝ) < gateColumn G i ∧
      (gateColumn G i : ℝ) < period G := by
    exact_mod_cast gateColumn_bounds G i
  have hM : (0 : ℝ) ≤ period G := Nat.cast_nonneg _
  intro h
  have hz := shift_eq_zero_of_interval hM z
    ⟨Nat.cast_nonneg _, hg.2⟩ ⟨hx, hx'.trans (hg.1.trans hg.2)⟩ h.symm
  subst z
  simp only [Int.cast_zero, mul_zero, add_zero] at h
  exact hg.1.not_ge (h ▸ hx'.le)

private theorem fan_top_contact (hG : G.IsWellFormed) (orthogonal : Bool)
    (hdegree : orthogonal = true → G.DegreeAtMost 4)
    (i : PeriodicGraph.Incidence (Fin G.edges.length)) {p : ℝ × ℝ}
    (hp : p ∈ support (fan hG orthogonal hdegree i)) (hy : p.2 = 3) :
    p = realPoint (portColumn G i, 3) := by
  unfold fan at hp
  split at hp
  · exact orthogonalFan_top_contact hp hy
  · exact straightFan_top_contact hp hy

private theorem core_strip_contact (i : Fin G.edges.length) (step : Point)
    (hstep : step = 0 ∨ UnitVector step) (z : Fin d → ℤ) {q : ℝ × ℝ}
    (hx : 0 ≤ q.1) (hx' : q.1 < (2 + 3 * G.vertices.length + 2 * G.edges.length : ℕ))
    (hy : 1 ≤ q.2) (hy' : q.2 ≤ 3)
    (hp : q + realPoint (cellShift (G := G) z) ∈ support (core i step)) :
    q.2 = 3 ∧
      (q + realPoint (cellShift (G := G) z) = realPoint ((portColumn G ⟨i, false⟩ : ℤ), 3) ∨
        q + realPoint (cellShift (G := G) z) =
          realPoint ((portColumn G ⟨i, true⟩ : ℤ) + period G * step.1, 3 + period G * step.2)) := by
  have hcoord :
      q + realPoint (cellShift (G := G) z) =
        (q.1 + (period G : ℝ) * (cellCoordinates z).1,
          q.2 + (period G : ℝ) * (cellCoordinates z).2) := by
    simp only [cellShift, realPoint, Int.cast_mul, Int.cast_natCast]
    rfl
  have hs : (period G : ℝ) * (cellCoordinates z).2 + 1 ≤
        (q + realPoint (cellShift (G := G) z)).2 ∧
      (q + realPoint (cellShift (G := G) z)).2 ≤ (period G : ℝ) * (cellCoordinates z).2 + 3 := by
    rw [hcoord]
    exact ⟨by linarith only [hy], by linarith only [hy']⟩
  have hM : (3 : ℝ) < period G := by
    exact_mod_cast (show 3 < period G by unfold period; omega)
  rcases core_port_strip_contact i step hstep hp (cellCoordinates z).2 hs with h | h | h
  · refine ⟨?_, .inl h⟩
    have he := congrArg Prod.snd (hcoord.symm.trans h)
    exact port_row_of_translate hM (cellCoordinates z).2 0 ⟨hy, hy'⟩ (by
      simpa only [realPoint, Int.cast_ofNat, Int.cast_zero, mul_zero, zero_add] using he)
  · refine ⟨?_, .inr h⟩
    have he := congrArg Prod.snd (hcoord.symm.trans h)
    exact port_row_of_translate hM (cellCoordinates z).2 step.2 ⟨hy, hy'⟩ (by
      simpa only [realPoint, Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_ofNat,
        add_comm (3 : ℝ)] using he)
  · exact False.elim (translated_strip_ne_gate i hx hx' (cellCoordinates z).1
      (congrArg Prod.fst hcoord.symm |>.trans h))

private theorem core_translated_fan_contact (hG : G.IsWellFormed) (orthogonal : Bool)
    (hdegree : orthogonal = true → G.DegreeAtMost 4) (i : Fin G.edges.length)
    (j : PeriodicGraph.Incidence (Fin G.edges.length)) (step : Point)
    (hstep : step = 0 ∨ UnitVector step) (z : Fin d → ℤ) {p : ℝ × ℝ}
    (hp : p ∈ support (core i step))
    (hf : p ∈ support (translate (cellShift (G := G) z) (fan hG orthogonal hdegree j))) :
    p = realPoint (((portColumn G j : ℤ), 3) + cellShift (G := G) z) ∧
      (p = realPoint ((portColumn G ⟨i, false⟩ : ℤ), 3) ∨
        p = realPoint ((portColumn G ⟨i, true⟩ : ℤ) + period G * step.1,
          3 + period G * step.2)) := by
  rw [support_translate] at hf
  obtain ⟨q, hq, rfl⟩ := hf
  obtain ⟨hx, hx', hy, hy'⟩ := fan_in_strip hG orthogonal hdegree j hq
  obtain ⟨hqrow, hends⟩ := core_strip_contact i step hstep z hx hx' hy hy' hp
  exact ⟨by rw [fan_top_contact hG orthogonal hdegree j hq hqrow, realPoint_add], hends⟩

private theorem fan_simple (hG : G.IsWellFormed) (orthogonal : Bool)
    (hdegree : orthogonal = true → G.DegreeAtMost 4)
    (i : PeriodicGraph.Incidence (Fin G.edges.length)) :
    IsSimple (fan hG orthogonal hdegree i) := by
  unfold fan
  split
  · exact orthogonalFan_simple ..
  · exact straightFan_simple ..

private theorem source_core_simple (hG : G.IsWellFormed) (hlocal : G.IsLocal) (orthogonal : Bool)
    (hdegree : orthogonal = true → G.DegreeAtMost 4) (i : Fin G.edges.length) :
    IsSimple (fan hG orthogonal hdegree ⟨i, false⟩ ++
      (core i (cellCoordinates G.edges[i].offset)).tail) := by
  have hlocalStep := cellCoordinates_local (hlocal _ (List.getElem_mem i.isLt))
  have hfan := (fan_endpoints hG orthogonal hdegree ⟨i, false⟩).2
  have hcore := (core_endpoints i (cellCoordinates G.edges[i].offset)).1
  refine isSimple_join hfan hcore (fan_simple hG orthogonal hdegree _)
    (core_simple hG i _ hlocalStep) ?_
  intro p hp hq
  have hz : cellShift (G := G) 0 = 0 :=
    ((drawing hG orthogonal hdegree).cellOffset_eq_cellCoordinates 0).symm.trans
      ((drawing hG orthogonal hdegree).cellOffset_zero)
  have ht := core_translated_fan_contact hG orthogonal hdegree i ⟨i, false⟩ _
    hlocalStep 0 hq (by simpa [hz, translate] using hp)
  simpa only [hz, add_zero] using ht.1

private theorem fan_same_cell_contact (hG : G.IsWellFormed) (orthogonal : Bool)
    (hdegree : orthogonal = true → G.DegreeAtMost 4)
    {i j : PeriodicGraph.Incidence (Fin G.edges.length)} (hij : i ≠ j) {p : ℝ × ℝ}
    (hi : p ∈ support (fan hG orthogonal hdegree i))
    (hj : p ∈ support (fan hG orthogonal hdegree j)) :
    G.protoVertex i = G.protoVertex j ∧ p = realPoint (position G (G.protoVertex j)) := by
  have hblock {a b : PeriodicGraph.Incidence (Fin G.edges.length)}
      (ha : p ∈ support (fan hG orthogonal hdegree a))
      (hb : p ∈ support (fan hG orthogonal hdegree b))
      (hlt : G.vertices.idxOf (G.protoVertex a) < G.vertices.idxOf (G.protoVertex b)) : False := by
    have hgap : max (vertexColumn G (G.protoVertex a) : ℝ) (portColumn G a) + 1 <
        vertexColumn G (G.protoVertex b) := by exact_mod_cast fanColumn_separated hlt
    have hleft := (fan_bounds hG orthogonal hdegree a ha).2.1
    have hright := (fan_bounds hG orthogonal hdegree b hb).1
    linarith only [hgap, hleft, hright]
  have hv : G.protoVertex i = G.protoVertex j := by
    rcases lt_trichotomy (G.vertices.idxOf (G.protoVertex i))
        (G.vertices.idxOf (G.protoVertex j)) with h | h | h
    · exact (hblock hi hj h).elim
    · exact (List.idxOf_inj (hG.protoVertex_mem i)).mp h
    · exact (hblock hj hi h).elim
  refine ⟨hv, ?_⟩
  cases orthogonal
  · simp only [fan, Bool.false_eq_true, ↓reduceDIte] at hi hj
    exact straightFan_pair_contact hv hij hi hj
  · simp only [fan, ↓reduceDIte] at hi hj
    exact orthogonalFan_pair_contact hv hij hi hj

private theorem fan_translated_fan_cell (hG : G.IsWellFormed) (orthogonal : Bool)
    (hdegree : orthogonal = true → G.DegreeAtMost 4)
    {i j : PeriodicGraph.Incidence (Fin G.edges.length)}
    (z : Fin d → ℤ) {p : ℝ × ℝ}
    (hi : p ∈ support (fan hG orthogonal hdegree i))
    (hj : p ∈ support (translate (cellShift (G := G) z) (fan hG orthogonal hdegree j))) :
    cellShift (G := G) z = 0 ∧ p ∈ support (fan hG orthogonal hdegree j) := by
  rw [support_translate] at hj
  obtain ⟨q, hq, he⟩ := hj
  have hpi := fan_in_base hG orthogonal hdegree i hi
  have hqj := fan_in_base hG orthogonal hdegree j hq
  have hM : (0 : ℝ) ≤ period G := Nat.cast_nonneg _
  have hx := shift_eq_zero_of_interval hM (cellCoordinates z).1 hpi.1 hqj.1
    (by simpa only [Prod.fst_add, cellShift, realPoint, Int.cast_mul, Int.cast_natCast]
      using congrArg Prod.fst he.symm)
  have hy := shift_eq_zero_of_interval hM (cellCoordinates z).2 hpi.2 hqj.2
    (by simpa only [Prod.snd_add, cellShift, realPoint, Int.cast_mul, Int.cast_natCast]
      using congrArg Prod.snd he.symm)
  have hshift : cellShift (G := G) z = 0 := by
    simp only [cellShift, hx, hy, mul_zero, Prod.zero_eq_mk]
  have hreal : realPoint 0 = 0 := by simp [realPoint, Prod.zero_eq_mk]
  have hpq : q = p := by simpa only [hshift, hreal, add_zero] using he
  exact ⟨hshift, hpq ▸ hq⟩

private theorem fan_translated_fan_contact (hG : G.IsWellFormed) (orthogonal : Bool)
    (hdegree : orthogonal = true → G.DegreeAtMost 4)
    {i j : PeriodicGraph.Incidence (Fin G.edges.length)} (hij : i ≠ j)
    (z : Fin d → ℤ) {p : ℝ × ℝ}
    (hi : p ∈ support (fan hG orthogonal hdegree i))
    (hj : p ∈ support (translate (cellShift (G := G) z) (fan hG orthogonal hdegree j))) :
    cellShift (G := G) z = 0 ∧ G.protoVertex i = G.protoVertex j ∧
      p = realPoint (position G (G.protoVertex j)) := by
  obtain ⟨hz, hj'⟩ := fan_translated_fan_cell hG orthogonal hdegree z hi hj
  exact ⟨hz, fan_same_cell_contact hG orthogonal hdegree hij hi hj'⟩

private theorem fan_length (hG : G.IsWellFormed) (orthogonal : Bool)
    (hdegree : orthogonal = true → G.DegreeAtMost 4)
    (i : PeriodicGraph.Incidence (Fin G.edges.length)) :
    2 ≤ (fan hG orthogonal hdegree i).length := by
  obtain ⟨hhead, hlast⟩ := fan_endpoints hG orthogonal hdegree i
  generalize fan hG orthogonal hdegree i = r at hhead hlast ⊢
  rcases r with _ | ⟨a, _ | ⟨b, r⟩⟩
  · simp at hhead
  · have hy := congrArg Prod.snd ((Option.some.inj hhead).symm.trans (Option.some.inj hlast))
    simp [position] at hy
  · simp

private theorem simple_ends_ne {r : Route} (hs : IsSimple r) (h : 2 ≤ r.length) {a b : Point}
    (ha : r.head? = some a) (hb : r.getLast? = some b) : a ≠ b := by
  intro he
  have hr : r ≠ [] := fun hr => by simp [hr] at h
  rw [List.head?_eq_some_head hr] at ha
  rw [List.getLast?_eq_some_getLast hr] at hb
  obtain ⟨q, hq⟩ := (List.Nodup.head_eq_getLast_iff hr hs.1).mp
    ((Option.some.inj ha).trans (he.trans (Option.some.inj hb).symm))
  simp [hq] at h

/-- Each assembled route is simple as a continuous polygonal curve, allowing a loop
to close at its original vertex. -/
theorem drawing_route_simple (hG : G.IsWellFormed) (hlocal : G.IsLocal) (orthogonal : Bool)
    (hdegree : orthogonal = true → G.DegreeAtMost 4) (i : Fin G.edges.length) :
    ∃ h : 2 ≤ ((drawing hG orthogonal hdegree).protoRoute i).length,
      (toPolygonalRoute ((drawing hG orthogonal hdegree).protoRoute i) h).IsSimple := by
  let s : PeriodicGraph.Incidence (Fin G.edges.length) := ⟨i, false⟩
  let t : PeriodicGraph.Incidence (Fin G.edges.length) := ⟨i, true⟩
  let z := G.edges[i].offset
  let first := fan hG orthogonal hdegree s
  let middle := core i (cellCoordinates z)
  let last := translate (cellShift (G := G) z) (fan hG orthogonal hdegree t).reverse
  let x := position G (G.protoVertex s)
  let y : Point := ((portColumn G t : ℤ), 3) + cellShift (G := G) z
  let w := position G (G.protoVertex t) + cellShift (G := G) z
  have hstep := cellCoordinates_local (hlocal _ (List.getElem_mem i.isLt))
  obtain ⟨ha, hb⟩ := fan_endpoints hG orthogonal hdegree s
  obtain ⟨hc, hd⟩ := core_endpoints i (cellCoordinates z)
  obtain ⟨he, hf⟩ := target_endpoints hG orthogonal hdegree i
  have hfirst : 2 ≤ first.length := fan_length hG orthogonal hdegree s
  have hmid : 2 ≤ (first ++ middle.tail).length := by
    simp only [List.length_append]
    omega
  have hlast : 2 ≤ last.length := by
    simpa only [last, translate, List.length_map, List.length_reverse] using
      fan_length hG orthogonal hdegree t
  have hstart : (first ++ middle.tail).head? = some x := by
    simp only [first, List.head?_append, ha, Option.some_or, x]
  have hjoint : (first ++ middle.tail).getLast? = some y := (last_join hb hc).trans hd
  have hs := source_core_simple hG hlocal orthogonal hdegree i
  have htarget : IsSimple last :=
    (isSimple_translate_iff ..).mpr
      ((isSimple_reverse_iff _).mpr (fan_simple hG orthogonal hdegree t))
  have hcontacts (p : ℝ × ℝ) (hp : p ∈ support (first ++ middle.tail))
      (hq : p ∈ support last) : p = realPoint y ∨ (p = realPoint x ∧ p = realPoint w) := by
    have hq' : p ∈ support (translate (cellShift (G := G) z) (fan hG orthogonal hdegree t)) := by
      simpa only [last, support_translate, support_reverse] using hq
    rw [support_join hb hc, Set.mem_union] at hp
    rcases hp with hp | hp
    · have hne : s ≠ t := fun h => Bool.false_ne_true (congrArg PeriodicGraph.Incidence.atTarget h)
      obtain ⟨hshift, hv, hp⟩ := fan_translated_fan_contact hG orthogonal hdegree hne z hp hq'
      exact Or.inr ⟨by simpa only [x, hv] using hp, by simpa only [w, hshift, add_zero] using hp⟩
    · exact Or.inl (core_translated_fan_contact hG orthogonal hdegree i t _ hstep z hp hq').1
  have htotal : 2 ≤ ((first ++ middle.tail) ++ last.tail).length := by
    simp only [List.length_append]
    omega
  refine ⟨htotal, ?_⟩
  exact isSimple_toPolygonalRoute_join hmid hlast (isSimple_toPolygonalRoute hs hmid)
    (isSimple_toPolygonalRoute htarget hlast) hstart hjoint he hf
    (simple_ends_ne hs hmid hstart hjoint) (simple_ends_ne htarget hlast he hf) hcontacts

omit [DecidableEq V] in
private theorem cellShift_eq_zero (hd : d = 1 ∨ d = 2) {z : Fin d → ℤ}
    (hz : cellShift (G := G) z = 0) : z = 0 := by
  have hM : (period G : ℤ) ≠ 0 := by unfold period; omega
  apply cellCoordinates_injective (by omega)
  rw [cellCoordinates_zero]
  refine Prod.ext (mul_left_cancel₀ hM ?_) (mul_left_cancel₀ hM ?_)
  · simpa only [cellShift, Prod.zero_eq_mk, mul_zero] using congrArg Prod.fst hz
  · simpa only [cellShift, Prod.zero_eq_mk, mul_zero] using congrArg Prod.snd hz

private theorem fan_vertex_contact (hG : G.IsWellFormed) (hd : d = 1 ∨ d = 2)
    (orthogonal : Bool) (hdegree : orthogonal = true → G.DegreeAtMost 4)
    (i : PeriodicGraph.Incidence (Fin G.edges.length)) {v : V} (hv : v ∈ G.vertices)
    {z : Fin d → ℤ}
    (hp : realPoint (position G v) + realPoint (cellShift (G := G) z) ∈
      support (fan hG orthogonal hdegree i)) :
    v = G.protoVertex i ∧ z = 0 := by
  obtain ⟨hx, hx', hy, hy'⟩ := fan_in_strip hG orthogonal hdegree i hp
  have hv' := vertexColumn_bounds hG hv
  have hg := gateColumn_bounds G i.edge
  have hM : (0 : ℝ) ≤ period G := Nat.cast_nonneg _
  have hw : ((2 + 3 * G.vertices.length + 2 * G.edges.length : ℕ) : ℝ) < period G := by
    exact_mod_cast hg.1.trans hg.2
  have hpos : (vertexColumn G v : ℝ) < period G := by
    exact (show (vertexColumn G v : ℝ) < (2 + 3 * G.vertices.length + 2 * G.edges.length : ℕ) by
      exact_mod_cast hv'.2).trans hw
  have ht : (3 : ℝ) < period G := by
    exact_mod_cast (show 3 < period G by unfold period; omega)
  have hx0 := shift_eq_zero_of_interval hM (cellCoordinates z).1
    ⟨hx, hx'.trans hw⟩ ⟨Nat.cast_nonneg _, hpos⟩ (by
      simp only [position, realPoint, cellShift, Prod.fst_add, Int.cast_mul, Int.cast_natCast])
  have hy0 := shift_eq_zero_of_interval (y := 2) hM (cellCoordinates z).2
    ⟨(by linarith only [hy]), hy'.trans_lt ht⟩ ⟨by norm_num, by linarith only [ht]⟩ (by
      simp only [position, realPoint, cellShift, Prod.snd_add, Int.cast_mul, Int.cast_natCast,
        Int.cast_ofNat])
  have hshift : cellShift (G := G) z = 0 := by
    simp only [cellShift, hx0, hy0, mul_zero, Prod.zero_eq_mk]
  have hreal : realPoint 0 = 0 := by simp [realPoint, Prod.zero_eq_mk]
  rw [hshift, hreal, add_zero] at hp
  have hb := fan_bounds hG orthogonal hdegree i hp
  simp only [position, realPoint, Int.cast_natCast] at hb
  refine ⟨?_, cellShift_eq_zero hd hshift⟩
  rcases lt_trichotomy (G.vertices.idxOf v) (G.vertices.idxOf (G.protoVertex i)) with h | h | h
  · have hc : (vertexColumn G v : ℝ) + 1 < vertexColumn G (G.protoVertex i) := by
      exact_mod_cast vertexColumn_separated G h
    linarith only [hc, hb.1]
  · exact (List.idxOf_inj hv).mp h
  · have hc : max (vertexColumn G (G.protoVertex i) : ℝ) (portColumn G i) + 1 <
        vertexColumn G v := by exact_mod_cast fanColumn_separated h
    linarith only [hc, hb.2.1]

private theorem core_avoids_translated_vertex (hG : G.IsWellFormed) (i : Fin G.edges.length)
    (step : Point) (hstep : step = 0 ∨ UnitVector step) {v : V} (hv : v ∈ G.vertices)
    (z : Fin d → ℤ) :
    realPoint (position G v) + realPoint (cellShift (G := G) z) ∉ support (core i step) := by
  intro hp
  have hcol := (vertexColumn_bounds hG hv).2
  have h := (core_strip_contact i step hstep z (by simp [position, realPoint])
    (by simpa only [position, realPoint, Int.cast_natCast] using (show
      (vertexColumn G v : ℝ) < (2 + 3 * G.vertices.length + 2 * G.edges.length : ℕ) by
        exact_mod_cast hcol))
    (by norm_num [position, realPoint]) (by norm_num [position, realPoint]) hp).1
  norm_num [position, realPoint] at h

private theorem drawing_vertex_contact (hG : G.IsWellFormed) (hd : d = 1 ∨ d = 2)
    (hlocal : G.IsLocal) (orthogonal : Bool) (hdegree : orthogonal = true → G.DegreeAtMost 4)
    (e : G.EdgeCopy) (v : PeriodicGraph.VertexCopy V d) (hv : v.vertex ∈ G.vertices)
    (hp : realPoint ((drawing hG orthogonal hdegree).liftPoint v) ∈
      support ((drawing hG orthogonal hdegree).liftRoute e)) : v = e.source ∨ v = e.target := by
  let D := drawing hG orthogonal hdegree
  let z := G.edges[e.index].offset
  let w := v.cell - e.cell
  let s : PeriodicGraph.Incidence (Fin G.edges.length) := ⟨e.index, false⟩
  let t : PeriodicGraph.Incidence (Fin G.edges.length) := ⟨e.index, true⟩
  have hdisp (u : Fin d → ℤ) : D.cellOffset u = cellShift (G := G) u :=
    D.cellOffset_eq_cellCoordinates u
  have hadd (a b : Fin d → ℤ) :
      cellShift (G := G) (a + b) = cellShift (G := G) a + cellShift (G := G) b := by
    simp only [← hdisp, cellOffset_add]
  rw [liftRoute, support_translate] at hp
  obtain ⟨p, hp, he⟩ := hp
  have he' : p = realPoint (position G v.vertex) + realPoint (cellShift (G := G) w) := by
    apply add_right_cancel (b := realPoint (D.cellOffset e.cell))
    rw [← hdisp, add_assoc, ← realPoint_add, ← cellOffset_add, sub_add_cancel]
    simpa only [liftPoint, D, drawing, realPoint_add] using he
  rw [he'] at hp
  have hsl := (fan_endpoints hG orthogonal hdegree s).2
  obtain ⟨hc, hcl⟩ := core_endpoints e.index (cellCoordinates z)
  have ht := (target_endpoints hG orthogonal hdegree e.index).1
  change _ ∈ support ((fan hG orthogonal hdegree s ++ (core e.index (cellCoordinates z)).tail) ++
    (translate (cellShift (G := G) z) (fan hG orthogonal hdegree t).reverse).tail) at hp
  rw [support_join (last_join hsl hc |>.trans hcl) ht, support_join hsl hc,
    Set.mem_union, Set.mem_union] at hp
  rcases hp with (hs | hm) | ht'
  · obtain ⟨he, hcell⟩ := fan_vertex_contact hG hd orthogonal hdegree s hv hs
    exact Or.inl (congrArg₂ PeriodicGraph.VertexCopy.mk he (sub_eq_zero.mp hcell))
  · have hstep := cellCoordinates_local (hlocal _ (List.getElem_mem e.index.isLt))
    exact (core_avoids_translated_vertex hG e.index _ hstep hv w hm).elim
  · have hm : realPoint (position G v.vertex) + realPoint (cellShift (G := G) (w - z)) ∈
        support (fan hG orthogonal hdegree t) := by
      rw [← support_reverse (r := fan hG orthogonal hdegree t)]
      apply (mem_support_translate_iff (cellShift (G := G) z) ..).mp
      rw [add_assoc, ← realPoint_add, ← hadd, sub_add_cancel]
      exact ht'
    obtain ⟨he, hcell⟩ := fan_vertex_contact hG hd orthogonal hdegree t hv hm
    have hw : w = z := sub_eq_zero.mp hcell
    have hvcell : v.cell = e.cell + z := by
      rw [add_comm]
      exact sub_eq_iff_eq_add.mp hw
    exact Or.inr (congrArg₂ PeriodicGraph.VertexCopy.mk he hvcell)

/-- A well-formed local presentation with one or two periods has a valid track drawing. -/
theorem drawing_isDrawing (hG : G.IsWellFormed) (hd : d = 1 ∨ d = 2) (hlocal : G.IsLocal)
    (orthogonal : Bool) (hdegree : orthogonal = true → G.DegreeAtMost 4) :
    (drawing hG orthogonal hdegree).IsDrawing where
  dimension := hd
  gridSize_pos := by rw [drawing_gridSize]; omega
  injective := fun _ hu _ hv h =>
    vertexColumn_injOn G hu hv (Int.ofNat.inj (congrArg Prod.fst h))
  interior v hv := by
    have hb := vertexColumn_bounds hG hv
    simp only [drawing, position, period]
    omega
  endpoints := drawing_hasEndpoints hG orthogonal hdegree
  simple := drawing_route_simple hG hlocal orthogonal hdegree
  avoidsVertices := drawing_vertex_contact hG hd hlocal orthogonal hdegree

private theorem translated_interval_bounds {M a b x : ℝ} (z : ℤ)
    (hspan : |b - a| < M) (hx : x ∈ Set.uIcc (a + M * z) (b + M * z)) :
    0 ≤ x - min a b - M * z ∧ x - min a b - M * z < M := by
  change min (a + M * z) (b + M * z) ≤ x ∧ x ≤ max (a + M * z) (b + M * z) at hx
  rw [min_add_add_right, max_add_add_right] at hx
  have hdiff : max a b - min a b < M := by
    rwa [max_sub_min_eq_abs]
  exact ⟨by linarith only [hx.1], by linarith only [hx.2, hdiff]⟩

private theorem periodic_interval_shift_eq {M a b x : ℝ} {z w : ℤ}
    (hM : 0 ≤ M) (hspan : |b - a| < M)
    (hz : x ∈ Set.uIcc (a + M * z) (b + M * z))
    (hw : x ∈ Set.uIcc (a + M * w) (b + M * w)) : z = w := by
  have h := shift_eq_zero_of_interval hM (w - z)
    (translated_interval_bounds z hspan hz) (translated_interval_bounds w hspan hw)
    (by push_cast; ring)
  exact (sub_eq_zero.mp h).symm

omit [DecidableEq V] in
private theorem horizontal_segment_row_at {e : Point × Point} (hh : e.1.2 = e.2.2)
    (z : Fin d → ℤ) {p : ℝ × ℝ}
    (hp : p ∈ segment (e.1 + cellShift (G := G) z) (e.2 + cellShift (G := G) z)) :
    p.2 = (e.1.2 : ℝ) + (cellCoordinates z).2 * period G := by
  simpa only [cellShift, Prod.snd_add, hh, Int.cast_add, Int.cast_mul, Int.cast_natCast,
    Set.uIcc_self, Set.mem_singleton_iff, mul_comm (period G : ℝ)] using (mem_segment_bounds hp).2

private theorem horizontal_core_occurrence_eq (hG : G.IsWellFormed)
    (hd : d = 1 ∨ d = 2) (hlocal : G.IsLocal) {i j : Fin G.edges.length}
    {e f : Point × Point}
    (he : e ∈ (core i (cellCoordinates G.edges[i].offset)).consecutivePairs)
    (hf : f ∈ (core j (cellCoordinates G.edges[j].offset)).consecutivePairs)
    (hh : e.1.2 = e.2.2) (hh' : f.1.2 = f.2.2)
    {z w : Fin d → ℤ} {p : ℝ × ℝ}
    (hp : p ∈ segment (e.1 + cellShift (G := G) z) (e.2 + cellShift (G := G) z))
    (hq : p ∈ segment (f.1 + cellShift (G := G) w) (f.2 + cellShift (G := G) w)) :
    i = j ∧ z = w ∧ e = f := by
  let step (i : Fin G.edges.length) := cellCoordinates G.edges[i].offset
  have hstep (i : Fin G.edges.length) : step i = 0 ∨ UnitVector (step i) :=
    cellCoordinates_local (hlocal _ (List.getElem_mem i.isLt))
  have hp₂ := horizontal_segment_row_at hh z hp
  have hq₂ := horizontal_segment_row_at hh' w hq
  have hrow :
      e.1.2 + (cellCoordinates z).2 * period G = f.1.2 + (cellCoordinates w).2 * period G := by
    exact_mod_cast hp₂.symm.trans hq₂
  obtain ⟨rfl, hy, hsegment⟩ :=
    translated_core_horizontal_track_unique step (hstep i) (hstep j) he hf hh hh' hrow
  have hef : e = f := hsegment
  subst f
  have hspan : |(e.2.1 : ℝ) - e.1.1| < period G := by
    exact_mod_cast (core_segment_span hG i _ (hstep i) he).1
  have hx := periodic_interval_shift_eq (Nat.cast_nonneg (period G)) hspan
    (by simpa only [cellShift, Prod.fst_add, Int.cast_add, Int.cast_mul, Int.cast_natCast]
      using (mem_segment_bounds hp).1)
    (by simpa only [cellShift, Prod.fst_add, Int.cast_add, Int.cast_mul, Int.cast_natCast]
      using (mem_segment_bounds hq).1)
  exact ⟨rfl, cellCoordinates_injective (by omega) (Prod.ext hx hy), rfl⟩

omit [DecidableEq V] in
private theorem seam_intervals_same_edge {i j : Fin G.edges.length} {y : ℝ} {z w : ℤ}
    (hi : (trackRow i false : ℝ) + period G * z ≤ y ∧
      y ≤ (trackRow i true : ℝ) + period G * z)
    (hj : (trackRow j false : ℝ) + period G * w ≤ y ∧
      y ≤ (trackRow j true : ℝ) + period G * w) : i = j := by
  have bounds (a : Fin G.edges.length) (u : ℤ)
      (hlo : (trackRow a false : ℝ) + period G * u ≤ y)
      (hhi : y ≤ (trackRow a true : ℝ) + period G * u) :
      0 ≤ y - (period G : ℝ) * u ∧ y - (period G : ℝ) * u < period G := by
    have hk : (trackRow a true : ℝ) < period G := by exact_mod_cast (trackRow_bounds a true).2
    have hn : (0 : ℝ) ≤ trackRow a false := Nat.cast_nonneg _
    exact ⟨by linarith only [hlo, hn], by linarith only [hhi, hk]⟩
  have hrow := shift_eq_zero_of_interval (Nat.cast_nonneg (period G)) (w - z)
    (bounds i z hi.1 hi.2) (bounds j w hj.1 hj.2) (by push_cast; ring)
  have hzw : w = z := sub_eq_zero.mp hrow
  subst w
  have sep {a b : Fin G.edges.length} (hab : a < b) : (trackRow a true : ℝ) < trackRow b false := by
    have hab' : a.val < b.val := hab
    exact_mod_cast (show trackRow a true < trackRow b false by
      simp only [trackRow, Bool.toNat_true, Bool.toNat_false]
      omega)
  rcases lt_trichotomy i j with h | h | h
  · exact False.elim (by linarith only [sep h, hi.2, hj.1])
  · exact h
  · exact False.elim (by linarith only [sep h, hj.2, hi.1])

private theorem vertical_core_column_eq (hG : G.IsWellFormed) (hlocal : G.IsLocal)
    {i j : Fin G.edges.length} {e f : Point × Point}
    (he : e ∈ (core i (cellCoordinates G.edges[i].offset)).consecutivePairs)
    (hf : f ∈ (core j (cellCoordinates G.edges[j].offset)).consecutivePairs)
    (hv : e.1.1 = e.2.1) (hv' : f.1.1 = f.2.1) {z w : Fin d → ℤ} {p : ℝ × ℝ}
    (hp : p ∈ segment (e.1 + cellShift (G := G) z) (e.2 + cellShift (G := G) z))
    (hq : p ∈ segment (f.1 + cellShift (G := G) w) (f.2 + cellShift (G := G) w)) :
    i = j ∧ (cellCoordinates z).1 = (cellCoordinates w).1 ∧ e.1.1 = f.1.1 := by
  let step (i : Fin G.edges.length) := cellCoordinates G.edges[i].offset
  have hstep (i : Fin G.edges.length) : step i = 0 ∨ UnitVector (step i) :=
    cellCoordinates_local (hlocal _ (List.getElem_mem i.isLt))
  let xz := (cellCoordinates z).1
  let xw := (cellCoordinates w).1
  have hp₁ : p.1 = (e.1.1 : ℝ) + xz * period G := by
    simpa only [xz, cellShift, Prod.fst_add, hv, Int.cast_add, Int.cast_mul, Int.cast_natCast,
      Set.uIcc_self, Set.mem_singleton_iff, mul_comm (period G : ℝ)] using (mem_segment_bounds hp).1
  have hq₁ : p.1 = (f.1.1 : ℝ) + xw * period G := by
    simpa only [xw, cellShift, Prod.fst_add, hv', Int.cast_add, Int.cast_mul, Int.cast_natCast,
      Set.uIcc_self, Set.mem_singleton_iff, mul_comm (period G : ℝ)] using (mem_segment_bounds hq).1
  have hx : e.1.1 + xz * period G = f.1.1 + xw * period G := by
    exact_mod_cast hp₁.symm.trans hq₁
  have addShift {x a k u : ℤ} (h : x = a + k * period G) :
      x + u * period G = a + (k + u) * period G := by rw [h, add_mul, add_assoc]
  have seamShift {x k u : ℤ} (h : x = k * period G) :
      x + u * period G = (k + u) * period G := by rw [h, add_mul]
  rcases core_vertical_column hG i (step i) (hstep i) he hv with ⟨b, hb⟩ | hg | ⟨hs, hl, hh⟩ <;>
    rcases core_vertical_column hG j (step j) (hstep j) hf hv' with ⟨c, hc⟩ | hg' | ⟨hs', hl', hh'⟩
  · rw [addShift hb, addShift hc] at hx
    obtain ⟨hbc, haddr⟩ := portColumn_translate_injective hG hx
    have hij : i = j := congrArg PeriodicGraph.Incidence.edge hbc
    have htag : b = c := congrArg PeriodicGraph.Incidence.atTarget hbc
    subst j
    subst c
    exact ⟨rfl, add_left_cancel haddr, hb.trans hc.symm⟩
  · rw [addShift hb, hg'] at hx
    exact (gateColumn_ne_portColumn hG j ⟨i, b⟩ _ _ hx.symm).elim
  · rw [addShift hb, seamShift hs'] at hx
    exact (portColumn_translate_ne_seam hG ⟨i, b⟩ _ _ hx).elim
  · rw [hg, addShift hc] at hx
    exact (gateColumn_ne_portColumn hG i ⟨j, c⟩ _ _ hx).elim
  · rw [hg, hg'] at hx
    obtain ⟨rfl, hw⟩ := gateColumn_translate_injective hx
    exact ⟨rfl, hw, hg.trans hg'.symm⟩
  · rw [hg, seamShift hs'] at hx
    exact (gateColumn_translate_ne_seam G i _ _ hx).elim
  · rw [seamShift hs, addShift hc] at hx
    exact (portColumn_translate_ne_seam hG ⟨j, c⟩ _ _ hx.symm).elim
  · rw [seamShift hs, hg'] at hx
    exact (gateColumn_translate_ne_seam G j _ _ hx.symm).elim
  · have hseam (a : Fin G.edges.length) {g : Point × Point} (u : Fin d → ℤ)
        (hlo : g.1.2 = trackRow a false) (hhi : g.2.2 = trackRow a true)
        (hr : p ∈ segment (g.1 + cellShift (G := G) u) (g.2 + cellShift (G := G) u)) :
        (trackRow a false : ℝ) + period G * (cellCoordinates u).2 ≤ p.2 ∧
          p.2 ≤ (trackRow a true : ℝ) + period G * (cellCoordinates u).2 := by
      have hle : (trackRow a false : ℝ) + period G * (cellCoordinates u).2 ≤
          (trackRow a true : ℝ) + period G * (cellCoordinates u).2 := by
        have hb : (trackRow a false : ℝ) ≤ trackRow a true := by
          exact_mod_cast (show trackRow a false ≤ trackRow a true by simp [trackRow])
        linarith only [hb]
      simpa only [Set.uIcc_of_le hle, Set.mem_Icc, cellShift, Prod.snd_add, hlo, hhi, Int.cast_add,
        Int.cast_mul, Int.cast_natCast] using (mem_segment_bounds hr).2
    obtain rfl := seam_intervals_same_edge (hseam i z hl hh hp) (hseam j w hl' hh' hq)
    rw [seamShift hs, seamShift hs'] at hx
    have hM : (period G : ℤ) ≠ 0 := by unfold period; omega
    exact ⟨rfl, add_left_cancel (mul_right_cancel₀ hM hx), hs.trans hs'.symm⟩

private theorem vertical_core_occurrence_eq (hG : G.IsWellFormed)
    (hd : d = 1 ∨ d = 2) (hlocal : G.IsLocal) {i j : Fin G.edges.length}
    {e f : Point × Point}
    (he : e ∈ (core i (cellCoordinates G.edges[i].offset)).consecutivePairs)
    (hf : f ∈ (core j (cellCoordinates G.edges[j].offset)).consecutivePairs)
    (hv : e.1.1 = e.2.1) (hv' : f.1.1 = f.2.1) {z w : Fin d → ℤ} {p : ℝ × ℝ}
    (hp : p ∈ segment (e.1 + cellShift (G := G) z) (e.2 + cellShift (G := G) z))
    (hq : p ∈ segment (f.1 + cellShift (G := G) w) (f.2 + cellShift (G := G) w)) :
    i = j ∧ z = w ∧ e = f := by
  obtain ⟨rfl, hx, hcol⟩ := vertical_core_column_eq hG hlocal he hf hv hv' hp hq
  have hstep := cellCoordinates_local (hlocal _ (List.getElem_mem i.isLt))
  have hef : e = f := core_vertical_eq_of_column hG i _ hstep he hf hv hv' hcol
  subst f
  have hspan : |(e.2.2 : ℝ) - e.1.2| < period G := by
    exact_mod_cast (core_segment_span hG i _ hstep he).2
  have hy := periodic_interval_shift_eq (Nat.cast_nonneg (period G)) hspan
    (by simpa only [cellShift, Prod.snd_add, Int.cast_add, Int.cast_mul, Int.cast_natCast]
      using (mem_segment_bounds hp).2)
    (by simpa only [cellShift, Prod.snd_add, Int.cast_add, Int.cast_mul, Int.cast_natCast]
      using (mem_segment_bounds hq).2)
  exact ⟨rfl, cellCoordinates_injective (by omega) (Prod.ext hx hy), rfl⟩

private theorem core_listed_point_notMem_other_segment (hG : G.IsWellFormed)
    (hd : d = 1 ∨ d = 2) (hlocal : G.IsLocal) {i j : Fin G.edges.length}
    {a : Point} (ha : a ∈ core i (cellCoordinates G.edges[i].offset)) {f : Point × Point}
    (hf : f ∈ (core j (cellCoordinates G.edges[j].offset)).consecutivePairs)
    {z w : Fin d → ℤ} (hne : ¬(i = j ∧ z = w)) :
    realPoint (a + cellShift (G := G) z) ∉
      segment (f.1 + cellShift (G := G) w) (f.2 + cellShift (G := G) w) := by
  intro hp
  let step (i : Fin G.edges.length) := cellCoordinates G.edges[i].offset
  have hstep (i : Fin G.edges.length) : step i = 0 ∨ UnitVector (step i) :=
    cellCoordinates_local (hlocal _ (List.getElem_mem i.isLt))
  have atEndpoint {e : Point × Point} (he : a = e.1 ∨ a = e.2) :
      realPoint (a + cellShift (G := G) z) ∈
        segment (e.1 + cellShift (G := G) z) (e.2 + cellShift (G := G) z) := by
    rcases he with rfl | rfl
    · exact left_mem_segment ℝ _ _
    · exact right_mem_segment ℝ _ _
  obtain ⟨hver, hhor⟩ := core_segments_at_listed_point i (step i) (hstep i) ha
  rcases (core_orthogonal hG j (step j) (hstep j) f hf).1 with hfv | hfh
  · obtain ⟨start, finish, he, hev, hae⟩ := hver
    obtain ⟨hij, hzw, _⟩ :=
      vertical_core_occurrence_eq hG hd hlocal he hf hev hfv (atEndpoint hae) hp
    exact hne ⟨hij, hzw⟩
  · have hr : f.1.2 + (cellCoordinates w).2 * period G =
        a.2 + (cellCoordinates z).2 * period G := by
      have h := horizontal_segment_row_at hfh w hp
      exact_mod_cast (by
        simpa only [cellShift, realPoint, Prod.snd_add, Int.cast_add, Int.cast_mul,
          Int.cast_natCast, mul_comm (period G : ℝ)] using h.symm :
        (f.1.2 : ℝ) + (cellCoordinates w).2 * period G = a.2 + (cellCoordinates z).2 * period G)
    rcases hhor with rfl | rfl | ⟨start, finish, he, heh, hae⟩
    · exact core_horizontal_ne_port_row j (step j) (hstep j) hf hfh _ _ hr
    · apply core_horizontal_ne_port_row j (step j) (hstep j) hf hfh _ ((step i).2 + _)
      simpa only [add_mul, ← add_assoc, mul_comm (period G : ℤ)] using hr
    · obtain ⟨hij, hzw, _⟩ :=
        horizontal_core_occurrence_eq hG hd hlocal he hf heh hfh (atEndpoint hae) hp
      exact hne ⟨hij, hzw⟩

private theorem perpendicular_contact_bounds {a b c d : Point} {p : ℝ × ℝ}
    (horiz : a.2 = b.2) (vert : c.1 = d.1) (hp : p ∈ segment a b) (hq : p ∈ segment c d)
    (ha : p ≠ realPoint a) (hb : p ≠ realPoint b) (hc : p ≠ realPoint c) (hd : p ≠ realPoint d) :
    p = realPoint (c.1, a.2) ∧ min a.1 b.1 < c.1 ∧ c.1 < max a.1 b.1 ∧
      min c.2 d.2 < a.2 ∧ a.2 < max c.2 d.2 := by
  have hx : p.1 = (c.1 : ℝ) := by
    simpa only [vert, Set.uIcc_self, Set.mem_singleton_iff] using (mem_segment_bounds hq).1
  have hy : p.2 = (a.2 : ℝ) := by
    simpa only [horiz, Set.uIcc_self, Set.mem_singleton_iff] using (mem_segment_bounds hp).2
  have hpoint : p = realPoint (c.1, a.2) := Prod.ext hx hy
  subst p
  have hxa : c.1 ≠ a.1 := fun h => ha (congrArg realPoint (Prod.ext h rfl))
  have hxb : c.1 ≠ b.1 := fun h => hb (congrArg realPoint (Prod.ext h horiz))
  have hyc : a.2 ≠ c.2 := fun h => hc (congrArg realPoint (Prod.ext rfl h))
  have hyd : a.2 ≠ d.2 := fun h => hd (congrArg realPoint (Prod.ext vert h))
  have hab := (realPoint_mem_segment_iff (Or.inr horiz)).mp hp
  have hcd := (realPoint_mem_segment_iff (Or.inl vert)).mp hq
  exact ⟨rfl, by omega, by omega, by omega, by omega⟩

private theorem core_segment_transverse (hG : G.IsWellFormed) (hd : d = 1 ∨ d = 2)
    (hlocal : G.IsLocal) {i j : Fin G.edges.length} {e f : Point × Point}
    (he : e ∈ (core i (cellCoordinates G.edges[i].offset)).consecutivePairs)
    (hf : f ∈ (core j (cellCoordinates G.edges[j].offset)).consecutivePairs)
    {z w : Fin d → ℤ} (hne : ¬(i = j ∧ z = w)) {p : ℝ × ℝ}
    (hp : p ∈ segment (e.1 + cellShift (G := G) z) (e.2 + cellShift (G := G) z))
    (hq : p ∈ segment (f.1 + cellShift (G := G) w) (f.2 + cellShift (G := G) w)) :
    Transverse (e.1 + cellShift (G := G) z) (e.2 + cellShift (G := G) z)
      (f.1 + cellShift (G := G) w) (f.2 + cellShift (G := G) w) p := by
  have he₁ : p ≠ realPoint (e.1 + cellShift (G := G) z) := fun h =>
    core_listed_point_notMem_other_segment hG hd hlocal (List.fst_mem_of_mem_consecutivePairs he)
      hf hne (h ▸ hq)
  have he₂ : p ≠ realPoint (e.2 + cellShift (G := G) z) := fun h =>
    core_listed_point_notMem_other_segment hG hd hlocal (List.snd_mem_of_mem_consecutivePairs he)
      hf hne (h ▸ hq)
  have hne' : ¬(j = i ∧ w = z) := fun h => hne ⟨h.1.symm, h.2.symm⟩
  have hf₁ : p ≠ realPoint (f.1 + cellShift (G := G) w) := fun h =>
    core_listed_point_notMem_other_segment hG hd hlocal (List.fst_mem_of_mem_consecutivePairs hf)
      he hne' (h ▸ hp)
  have hf₂ : p ≠ realPoint (f.2 + cellShift (G := G) w) := fun h =>
    core_listed_point_notMem_other_segment hG hd hlocal (List.snd_mem_of_mem_consecutivePairs hf)
      he hne' (h ▸ hp)
  let step (i : Fin G.edges.length) := cellCoordinates G.edges[i].offset
  have hstep (i : Fin G.edges.length) : step i = 0 ∨ UnitVector (step i) :=
    cellCoordinates_local (hlocal _ (List.getElem_mem i.isLt))
  rcases (core_orthogonal hG i (step i) (hstep i) e he).1 with hev | heh <;>
    rcases (core_orthogonal hG j (step j) (hstep j) f hf).1 with hfv | hfh
  · obtain ⟨hij, hzw, _⟩ := vertical_core_occurrence_eq hG hd hlocal he hf hev hfv hp hq
    exact (hne ⟨hij, hzw⟩).elim
  · have he' := congrArg (· + (cellShift (G := G) z).1) hev
    have hf' := congrArg (· + (cellShift (G := G) w).2) hfh
    exact .inr ⟨he', hf', perpendicular_contact_bounds hf' he' hq hp hf₁ hf₂ he₁ he₂⟩
  · have he' := congrArg (· + (cellShift (G := G) z).2) heh
    have hf' := congrArg (· + (cellShift (G := G) w).1) hfv
    exact .inl ⟨he', hf', perpendicular_contact_bounds he' hf' hp hq he₁ he₂ hf₁ hf₂⟩
  · obtain ⟨hij, hzw, _⟩ := horizontal_core_occurrence_eq hG hd hlocal he hf heh hfh hp hq
    exact (hne ⟨hij, hzw⟩).elim

omit [DecidableEq V] in
private theorem mem_relative_frame (z w : Fin d → ℤ) (r : Route) (p : ℝ × ℝ) :
    p + realPoint (cellShift (G := G) z) ∈ support (translate (cellShift (G := G) w) r) ↔
      p ∈ support (translate (cellShift (G := G) (w - z)) r) := by
  have h := mem_support_translate_iff (cellShift (G := G) z)
    (translate (cellShift (G := G) (w - z)) r) p
  have he : translate (cellShift (G := G) z) (translate (cellShift (G := G) (w - z)) r) =
      translate (cellShift (G := G) w) r := by
    simp only [translate, List.map_map, Function.comp_def, add_assoc, ← cellShift_add,
      sub_add_cancel]
  simpa only [he] using h

private theorem port_position_eq (hG : G.IsWellFormed) (hd : d = 1 ∨ d = 2)
    {i j : PeriodicGraph.Incidence (Fin G.edges.length)} {z w : Fin d → ℤ}
    (h : ((portColumn G i : ℤ), 3) + cellShift (G := G) z =
      ((portColumn G j : ℤ), 3) + cellShift (G := G) w) : i = j ∧ z = w := by
  have hx : (portColumn G i : ℤ) + (cellCoordinates z).1 * period G =
      (portColumn G j : ℤ) + (cellCoordinates w).1 * period G := by
    simpa only [cellShift, Prod.fst_add, mul_comm (period G : ℤ)] using congrArg Prod.fst h
  obtain ⟨hi, hx⟩ := portColumn_translate_injective hG hx
  have hy : (period G : ℤ) * (cellCoordinates z).2 =
      (period G : ℤ) * (cellCoordinates w).2 := add_left_cancel (congrArg Prod.snd h)
  have hM : (period G : ℤ) ≠ 0 := by unfold period; omega
  exact ⟨hi, cellCoordinates_injective (by omega) (Prod.ext hx (mul_left_cancel₀ hM hy))⟩

omit [DecidableEq V] in
private theorem edge_eq_of_incidence_address {i : PeriodicGraph.Incidence G.EdgeCopy}
    {e : G.EdgeCopy} (b : Bool)
    (he : (⟨i.edge.index, i.atTarget⟩ : PeriodicGraph.Incidence (Fin G.edges.length)) =
      ⟨e.index, b⟩)
    (hc : i.vertexCopy.cell - e.cell = if b then G.edges[e.index].offset else 0) : i.edge = e := by
  have hidx : i.edge.index = e.index := congrArg PeriodicGraph.Incidence.edge he
  have hflag : i.atTarget = b := congrArg PeriodicGraph.Incidence.atTarget he
  refine congrArg₂ PeriodicGraph.EdgeCopy.mk hidx ?_
  cases b
  · exact sub_eq_zero.mp (by
      simpa only [PeriodicGraph.Incidence.vertexCopy, hflag, Bool.false_eq_true, ↓reduceIte,
        PeriodicGraph.EdgeCopy.source] using hc)
  · have h := sub_eq_iff_eq_add.mp hc
    simp only [PeriodicGraph.Incidence.vertexCopy, hflag, ↓reduceIte,
      PeriodicGraph.EdgeCopy.target, hidx, add_comm G.edges[e.index].offset e.cell] at h
    exact add_right_cancel h

private theorem liftedCore_disjoint_liftedFan (hG : G.IsWellFormed) (hd : d = 1 ∨ d = 2)
    (hlocal : G.IsLocal) (orthogonal : Bool) (hdegree : orthogonal = true → G.DegreeAtMost 4)
    (e : G.EdgeCopy) (i : PeriodicGraph.Incidence G.EdgeCopy) (hne : e ≠ i.edge) :
    Disjoint (support (liftedCore e)) (support (liftedFan hG orthogonal hdegree i)) := by
  rw [Set.disjoint_left]
  intro p hp hf
  rw [liftedCore, support_translate] at hp
  obtain ⟨q, hq, rfl⟩ := hp
  let step := cellCoordinates G.edges[e.index].offset
  let j : PeriodicGraph.Incidence (Fin G.edges.length) := ⟨i.edge.index, i.atTarget⟩
  let z := i.vertexCopy.cell - e.cell
  have hq' := (mem_relative_frame e.cell i.vertexCopy.cell (fan hG orthogonal hdegree j) q).mp hf
  have hstep := cellCoordinates_local (hlocal _ (List.getElem_mem e.index.isLt))
  obtain ⟨hport, hfirst | hlast⟩ := core_translated_fan_contact hG orthogonal hdegree
    e.index j step hstep z hq hq'
  · have he := realPoint_injective (hport.symm.trans hfirst)
    have he' : ((portColumn G j : ℤ), 3) + cellShift (G := G) z =
        ((portColumn G ⟨e.index, false⟩ : ℤ), 3) + cellShift (G := G) 0 := by
      simpa only [cellShift, cellCoordinates_zero, Prod.zero_eq_mk, mul_zero, Prod.mk_add_mk,
        add_zero] using he
    obtain ⟨hj, hz⟩ := port_position_eq hG hd he'
    exact hne (edge_eq_of_incidence_address false hj hz).symm
  · have he := realPoint_injective (hport.symm.trans hlast)
    obtain ⟨hj, hz⟩ := port_position_eq hG hd (w := G.edges[e.index].offset) he
    exact hne (edge_eq_of_incidence_address true hj hz).symm

omit [DecidableEq V] in
private theorem incidence_address_injective {i j : PeriodicGraph.Incidence G.EdgeCopy}
    (h : (⟨i.edge.index, i.atTarget⟩ : PeriodicGraph.Incidence (Fin G.edges.length)) =
      ⟨j.edge.index, j.atTarget⟩) (hc : i.vertexCopy.cell = j.vertexCopy.cell) : i = j := by
  have he := edge_eq_of_incidence_address j.atTarget h (by
    rw [hc]
    cases hj : j.atTarget <;>
      simp [PeriodicGraph.Incidence.vertexCopy, hj, PeriodicGraph.EdgeCopy.source,
        PeriodicGraph.EdgeCopy.target])
  have hflag : i.atTarget = j.atTarget :=
    congrArg (fun a : PeriodicGraph.Incidence (Fin G.edges.length) => a.atTarget) h
  exact congrArg₂ PeriodicGraph.Incidence.mk he hflag

omit [DecidableEq V] in
private theorem incidence_vertex (i : PeriodicGraph.Incidence G.EdgeCopy) :
    i.vertexCopy.vertex = G.protoVertex ⟨i.edge.index, i.atTarget⟩ := by
  cases h : i.atTarget <;>
    simp [PeriodicGraph.Incidence.vertexCopy, PeriodicGraph.protoVertex, h,
      PeriodicGraph.EdgeCopy.source, PeriodicGraph.EdgeCopy.target]

private theorem liftedFans_contact (hG : G.IsWellFormed) (hd : d = 1 ∨ d = 2)
    (orthogonal : Bool) (hdegree : orthogonal = true → G.DegreeAtMost 4)
    {i j : PeriodicGraph.Incidence G.EdgeCopy} (hne : i ≠ j) {p : ℝ × ℝ}
    (hi : p ∈ support (liftedFan hG orthogonal hdegree i))
    (hj : p ∈ support (liftedFan hG orthogonal hdegree j)) :
    i.vertexCopy = j.vertexCopy ∧
      p = realPoint ((drawing hG orthogonal hdegree).liftPoint i.vertexCopy) := by
  rw [liftedFan, support_translate] at hi
  obtain ⟨q, hq, rfl⟩ := hi
  let a : PeriodicGraph.Incidence (Fin G.edges.length) := ⟨i.edge.index, i.atTarget⟩
  let b : PeriodicGraph.Incidence (Fin G.edges.length) := ⟨j.edge.index, j.atTarget⟩
  let z := j.vertexCopy.cell - i.vertexCopy.cell
  have hj' := (mem_relative_frame i.vertexCopy.cell j.vertexCopy.cell
    (fan hG orthogonal hdegree b) q).mp hj
  obtain ⟨hshift, hq'⟩ := fan_translated_fan_cell hG orthogonal hdegree z hq hj'
  have hc : i.vertexCopy.cell = j.vertexCopy.cell :=
    (sub_eq_zero.mp (cellShift_eq_zero hd hshift)).symm
  obtain ⟨hv, hqpos⟩ := fan_same_cell_contact hG orthogonal hdegree
    (fun h : a = b => hne (incidence_address_injective h hc)) hq hq'
  have hv' : i.vertexCopy.vertex = j.vertexCopy.vertex :=
    (incidence_vertex i).trans (hv.trans (incidence_vertex j).symm)
  refine ⟨congrArg₂ PeriodicGraph.VertexCopy.mk hv' hc, ?_⟩
  have hcell : (drawing hG orthogonal hdegree).cellOffset i.vertexCopy.cell =
      cellShift (G := G) i.vertexCopy.cell :=
    (drawing hG orthogonal hdegree).cellOffset_eq_cellCoordinates i.vertexCopy.cell
  rw [liftPoint, realPoint_add, hcell, hqpos]
  change realPoint (position G (G.protoVertex b)) + _ =
    realPoint (position G i.vertexCopy.vertex) + _
  rw [← hv, ← incidence_vertex i]

private theorem liftedCore_contact_segment (e : G.EdgeCopy) {p : ℝ × ℝ}
    (hp : p ∈ support (liftedCore e)) :
    ∃ g ∈ (core e.index (cellCoordinates G.edges[e.index].offset)).consecutivePairs,
      p ∈ segment (g.1 + cellShift (G := G) e.cell) (g.2 + cellShift (G := G) e.cell) := by
  rw [liftedCore, support_translate] at hp
  obtain ⟨q, hq, rfl⟩ := hp
  obtain ⟨g, hg, hq⟩ := mem_support_segment (core_length ..) hq
  exact ⟨g, hg, (mem_segment_translate_iff ..).mpr hq⟩

private theorem liftedCores_cross (hG : G.IsWellFormed) (hd : d = 1 ∨ d = 2)
    (hlocal : G.IsLocal) (orthogonal : Bool) (hdegree : orthogonal = true → G.DegreeAtMost 4)
    {e f : G.EdgeCopy} (hn : e ≠ f) {p : ℝ × ℝ}
    (he : p ∈ support (liftedCore e)) (hf : p ∈ support (liftedCore f)) :
    (drawing hG orthogonal hdegree).CrossesAt e f p := by
  obtain ⟨a, ha, hap⟩ := liftedCore_contact_segment e he
  obtain ⟨b, hb, hbp⟩ := liftedCore_contact_segment f hf
  have hm {g : G.EdgeCopy} {a : Point × Point}
      (ha : a ∈ (core g.index (cellCoordinates G.edges[g.index].offset)).consecutivePairs) :
      (a.1 + cellShift (G := G) g.cell, a.2 + cellShift (G := G) g.cell) ∈
        ((drawing hG orthogonal hdegree).liftRoute g).consecutivePairs := by
    apply liftedCore_segment_mem hG orthogonal hdegree g
    simp only [liftedCore, translate, List.consecutivePairs_map]
    exact List.mem_map_of_mem ha
  have hn' : ¬(e.index = f.index ∧ e.cell = f.cell) := fun h =>
    hn (congrArg₂ PeriodicGraph.EdgeCopy.mk h.1 h.2)
  exact ⟨_, hm ha, _, hm hb, core_segment_transverse hG hd hlocal ha hb hn' hap hbp⟩

private theorem liftedCores_no_triple (hG : G.IsWellFormed) (hd : d = 1 ∨ d = 2)
    (hlocal : G.IsLocal) {e f g : G.EdgeCopy} (hef : e ≠ f) (heg : e ≠ g) (hfg : f ≠ g)
    {p : ℝ × ℝ} (he : p ∈ support (liftedCore e)) (hf : p ∈ support (liftedCore f))
    (hg : p ∈ support (liftedCore g)) : False := by
  obtain ⟨a, ha, hap⟩ := liftedCore_contact_segment e he
  obtain ⟨b, hb, hbp⟩ := liftedCore_contact_segment f hf
  obtain ⟨c, hc, hcp⟩ := liftedCore_contact_segment g hg
  have axes (e : G.EdgeCopy) {a : Point × Point}
      (ha : a ∈ (core e.index (cellCoordinates G.edges[e.index].offset)).consecutivePairs) :
      a.1.1 = a.2.1 ∨ a.1.2 = a.2.2 :=
    (core_orthogonal hG e.index _ (cellCoordinates_local (hlocal _ (List.getElem_mem e.index.isLt)))
      a ha).1
  have impossible {e f : G.EdgeCopy} (hne : e ≠ f) {a b : Point × Point}
      (ha : a ∈ (core e.index (cellCoordinates G.edges[e.index].offset)).consecutivePairs)
      (hb : b ∈ (core f.index (cellCoordinates G.edges[f.index].offset)).consecutivePairs)
      (hap : p ∈ segment (a.1 + cellShift (G := G) e.cell) (a.2 + cellShift (G := G) e.cell))
      (hbp : p ∈ segment (b.1 + cellShift (G := G) f.cell) (b.2 + cellShift (G := G) f.cell))
      (h : (a.1.1 = a.2.1 ∧ b.1.1 = b.2.1) ∨ (a.1.2 = a.2.2 ∧ b.1.2 = b.2.2)) : False := by
    have heq : e.index = f.index ∧ e.cell = f.cell ∧ a = b := h.elim
      (fun h => vertical_core_occurrence_eq hG hd hlocal ha hb h.1 h.2 hap hbp)
      (fun h => horizontal_core_occurrence_eq hG hd hlocal ha hb h.1 h.2 hap hbp)
    exact hne (congrArg₂ PeriodicGraph.EdgeCopy.mk heq.1 heq.2.1)
  rcases axes e ha with hav | hah <;>
    rcases axes f hb with hbv | hbh <;>
    rcases axes g hc with hcv | hch
  all_goals
    first
    | exact impossible hef ha hb hap hbp (.inl ⟨hav, hbv⟩)
    | exact impossible hef ha hb hap hbp (.inr ⟨hah, hbh⟩)
    | exact impossible heg ha hc hap hcp (.inl ⟨hav, hcv⟩)
    | exact impossible heg ha hc hap hcp (.inr ⟨hah, hch⟩)
    | exact impossible hfg hb hc hbp hcp (.inl ⟨hbv, hcv⟩)
    | exact impossible hfg hb hc hbp hcp (.inr ⟨hbh, hch⟩)

private theorem liftRoute_fan_or_core (hG : G.IsWellFormed) (orthogonal : Bool)
    (hdegree : orthogonal = true → G.DegreeAtMost 4) (e : G.EdgeCopy) {p : ℝ × ℝ}
    (hp : p ∈ support ((drawing hG orthogonal hdegree).liftRoute e)) :
    (∃ b : Bool, p ∈ support (liftedFan hG orthogonal hdegree ⟨e, b⟩)) ∨
      p ∈ support (liftedCore e) := by
  rw [liftRoute_support, Set.mem_union, Set.mem_union] at hp
  rcases hp with (hp | hp) | hp
  · exact .inl ⟨false, hp⟩
  · exact .inr hp
  · exact .inl ⟨true, hp⟩

private theorem liftRoute_contact_cases (hG : G.IsWellFormed) (hd : d = 1 ∨ d = 2)
    (hlocal : G.IsLocal) (orthogonal : Bool) (hdegree : orthogonal = true → G.DegreeAtMost 4)
    {e f : G.EdgeCopy} (hne : e ≠ f) {p : ℝ × ℝ}
    (he : p ∈ support ((drawing hG orthogonal hdegree).liftRoute e))
    (hf : p ∈ support ((drawing hG orthogonal hdegree).liftRoute f)) :
    (drawing hG orthogonal hdegree).IsSharedEndpoint e f p ∨
      (p ∈ support (liftedCore e) ∧ p ∈ support (liftedCore f)) := by
  rcases liftRoute_fan_or_core hG orthogonal hdegree e he with ⟨b, he⟩ | he <;>
    rcases liftRoute_fan_or_core hG orthogonal hdegree f hf with ⟨c, hf⟩ | hf
  · let i : PeriodicGraph.Incidence G.EdgeCopy := ⟨e, b⟩
    let j : PeriodicGraph.Incidence G.EdgeCopy := ⟨f, c⟩
    have heq : i ≠ j := fun h => hne (congrArg PeriodicGraph.Incidence.edge h)
    obtain ⟨hv, hp⟩ := liftedFans_contact hG hd orthogonal hdegree heq he hf
    exact .inl ⟨i.vertexCopy, by cases b <;> simp [i, PeriodicGraph.Incidence.vertexCopy],
      by rw [hv]; cases c <;> simp [j, PeriodicGraph.Incidence.vertexCopy], hp⟩
  · exact (Set.disjoint_left.mp
      (liftedCore_disjoint_liftedFan hG hd hlocal orthogonal hdegree f ⟨e, b⟩ hne.symm) hf he).elim
  · exact (Set.disjoint_left.mp
      (liftedCore_disjoint_liftedFan hG hd hlocal orthogonal hdegree e ⟨f, c⟩ hne) he hf).elim
  · exact .inr ⟨he, hf⟩

/-- The complete track drawing has proper orthogonal crossings and no triple crossing. -/
theorem drawing_isOrthocrossing (hG : G.IsWellFormed) (hd : d = 1 ∨ d = 2)
    (hlocal : G.IsLocal) (orthogonal : Bool) (hdegree : orthogonal = true → G.DegreeAtMost 4) :
    (drawing hG orthogonal hdegree).IsOrthocrossing := by
  have hD := drawing_isDrawing hG hd hlocal orthogonal hdegree
  refine ⟨hD, ?_, ?_⟩
  · intro e f h p he hf
    have hcases := liftRoute_contact_cases hG hd hlocal orthogonal hdegree h he hf
    exact hcases.imp id fun ⟨he, hf⟩ =>
      liftedCores_cross hG hd hlocal orthogonal hdegree h he hf
  · intro e f g hef heg hfg p he hf hg
    rcases liftRoute_contact_cases hG hd hlocal orthogonal hdegree hef he hf with h | ⟨he', hf'⟩
    · exact h
    rcases liftRoute_contact_cases hG hd hlocal orthogonal hdegree heg he hg with
      ⟨v, hve, _, hpoint⟩ | ⟨_, hg'⟩
    · have hv : v.vertex ∈ G.vertices := by
        rcases hve with rfl | rfl
        · exact (e.endpoints_mem hG).1
        · exact (e.endpoints_mem hG).2
      exact ⟨v, hve, hD.avoidsVertices f v hv (hpoint ▸ hf), hpoint⟩
    · exact (liftedCores_no_triple hG hd hlocal hef heg hfg he' hf' hg').elim

omit [DecidableEq V] in
/-- [Tromino2025, Theorem 2.1], arbitrary degree: a well-formed local graph with one
or two periods admits a local orthocrossing drawing on a linear grid. -/
theorem exists_local_orthocrossing_drawing (hG : G.IsWellFormed) (hd : d = 1 ∨ d = 2)
    (hlocal : G.IsLocal) :
    ∃ D : PeriodicDrawing G, D.IsOrthocrossing ∧ D.IsLocal ∧
      D.gridSize ≤ 16 * (G.vertices.length + G.edges.length + 1) ∧
      (0 < G.vertices.length + G.edges.length →
        D.gridSize ≤ 32 * (G.vertices.length + G.edges.length)) := by
  classical
  have hdegree : false = true → G.DegreeAtMost 4 := fun h => (Bool.false_ne_true h).elim
  exact ⟨drawing hG false hdegree, drawing_isOrthocrossing hG hd hlocal false hdegree,
    drawing_isLocal hG hlocal false hdegree, (drawing_gridSize hG false hdegree).le,
    drawing_gridSize_le hG false hdegree⟩

/-- [Tromino2025, Theorem 2.1], degree at most four: the linear-grid local drawing
can also be chosen orthogonal. -/
theorem exists_local_orthogonal_orthocrossing_drawing (hG : G.IsWellFormed) (hd : d = 1 ∨ d = 2)
    (hlocal : G.IsLocal) (hdegree : G.DegreeAtMost 4) :
    ∃ D : PeriodicDrawing G, D.IsOrthocrossing ∧ D.IsLocal ∧ D.IsOrthogonal ∧
      D.gridSize ≤ 16 * (G.vertices.length + G.edges.length + 1) ∧
      (0 < G.vertices.length + G.edges.length →
        D.gridSize ≤ 32 * (G.vertices.length + G.edges.length)) :=
  ⟨drawing hG true (fun _ => hdegree),
    drawing_isOrthocrossing hG hd hlocal true (fun _ => hdegree),
    drawing_isLocal hG hlocal true (fun _ => hdegree), drawing_isOrthogonal hG hlocal hdegree,
    (drawing_gridSize hG true (fun _ => hdegree)).le,
    drawing_gridSize_le hG true (fun _ => hdegree)⟩

end Cslib.Orthogonal.PeriodicTrackDrawing
