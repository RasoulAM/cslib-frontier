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

private theorem fan_in_base (hG : G.IsWellFormed) (orthogonal : Bool)
    (hdegree : orthogonal = true → G.DegreeAtMost 4)
    (i : PeriodicGraph.Incidence (Fin G.edges.length)) {p : ℝ × ℝ}
    (hp : p ∈ support (fan hG orthogonal hdegree i)) :
    0 ≤ p.1 ∧ p.1 ≤ period G ∧ 0 ≤ p.2 ∧ p.2 ≤ period G := by
  have hb : (vertexColumn G (G.protoVertex i) : ℝ) - 1 ≤ p.1 ∧
      p.1 ≤ max (vertexColumn G (G.protoVertex i) : ℝ) (portColumn G i) ∧
      1 ≤ p.2 ∧ p.2 ≤ 3 := by
    unfold fan at hp
    split at hp
    · exact orthogonalFan_support_bounds hp
    · exact straightFan_support_bounds hp
  have hv := vertexColumn_bounds hG (hG.protoVertex_mem i)
  have hp' := portColumn_bounds hG i
  have hleft : (1 : ℝ) ≤ vertexColumn G (G.protoVertex i) := by
    exact_mod_cast hv.1
  have hright : max (vertexColumn G (G.protoVertex i) : ℝ) (portColumn G i) ≤ period G := by
    apply max_le
    · exact_mod_cast (show vertexColumn G (G.protoVertex i) ≤ period G by unfold period; omega)
    · exact_mod_cast (show portColumn G i ≤ period G by unfold period; omega)
  have htop : (3 : ℝ) ≤ period G := by
    exact_mod_cast (show 3 ≤ period G by unfold period; omega)
  exact ⟨by linarith only [hb.1, hleft], hb.2.1.trans hright,
    le_trans (by norm_num) hb.2.2.1, hb.2.2.2.trans htop⟩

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
  · exact .inl (hbase (fan_in_base hG orthogonal hdegree ⟨i, false⟩ hs))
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
    obtain ⟨hxl, hxu, hyl, hyu⟩ := fan_in_base hG orthogonal hdegree ⟨i, true⟩ hq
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

end Cslib.Orthogonal.PeriodicTrackDrawing
