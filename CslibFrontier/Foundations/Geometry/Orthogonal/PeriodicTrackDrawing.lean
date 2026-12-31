/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Combinatorics.PeriodicGraph.Incidence
public import CslibFrontier.Foundations.Geometry.Orthogonal.PeriodicDrawing
import CslibFrontier.Foundations.Geometry.Orthogonal.PeriodicEdgeTracks
import CslibFrontier.Foundations.Geometry.Orthogonal.PeriodicPortFans
import CslibFrontier.Foundations.Geometry.Orthogonal.Trim
import CslibFrontier.Foundations.Geometry.Orthogonal.PolygonalJoin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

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

private theorem core_strip_row (i : Fin G.edges.length) (step : Point)
    (hstep : step = 0 ∨ UnitVector step) (z : Fin d → ℤ) {q : ℝ × ℝ}
    (hx : 0 ≤ q.1) (hx' : q.1 < (2 + 3 * G.vertices.length + 2 * G.edges.length : ℕ))
    (hy : 1 ≤ q.2) (hy' : q.2 ≤ 3)
    (hp : q + realPoint (cellShift (G := G) z) ∈ support (core i step)) : q.2 = 3 := by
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
  · have he := congrArg Prod.snd (hcoord.symm.trans h)
    exact port_row_of_translate hM (cellCoordinates z).2 0 ⟨hy, hy'⟩ (by
      simpa only [realPoint, Int.cast_ofNat, Int.cast_zero, mul_zero, zero_add] using he)
  · have he := congrArg Prod.snd (hcoord.symm.trans h)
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
    p = realPoint (((portColumn G j : ℤ), 3) + cellShift (G := G) z) := by
  rw [support_translate] at hf
  obtain ⟨q, hq, rfl⟩ := hf
  obtain ⟨hx, hx', hy, hy'⟩ := fan_in_strip hG orthogonal hdegree j hq
  have hqrow := core_strip_row i step hstep z hx hx' hy hy' hp
  rw [fan_top_contact hG orthogonal hdegree j hq hqrow, realPoint_add]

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
  simpa only [hz, add_zero] using ht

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

private theorem fan_translated_fan_contact (hG : G.IsWellFormed) (orthogonal : Bool)
    (hdegree : orthogonal = true → G.DegreeAtMost 4)
    {i j : PeriodicGraph.Incidence (Fin G.edges.length)} (hij : i ≠ j)
    (z : Fin d → ℤ) {p : ℝ × ℝ}
    (hi : p ∈ support (fan hG orthogonal hdegree i))
    (hj : p ∈ support (translate (cellShift (G := G) z) (fan hG orthogonal hdegree j))) :
    cellShift (G := G) z = 0 ∧ G.protoVertex i = G.protoVertex j ∧
      p = realPoint (position G (G.protoVertex j)) := by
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
  exact ⟨hshift, fan_same_cell_contact hG orthogonal hdegree hij hi (hpq ▸ hq)⟩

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
    · exact Or.inl (core_translated_fan_contact hG orthogonal hdegree i t _ hstep z hp hq')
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
  have h := core_strip_row i step hstep z (by simp [position, realPoint])
    (by simpa only [position, realPoint, Int.cast_natCast] using (show
      (vertexColumn G v : ℝ) < (2 + 3 * G.vertices.length + 2 * G.edges.length : ℕ) by
        exact_mod_cast hcol))
    (by norm_num [position, realPoint]) (by norm_num [position, realPoint]) hp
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

end Cslib.Orthogonal.PeriodicTrackDrawing
