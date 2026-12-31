/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Geometry.Orthogonal.DegreeThreeFan
public import CslibFrontier.Foundations.Geometry.Orthogonal.PeriodicClippedRoutes
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.EquivFin

/-!
# Assigning replacement fans at degree-three periodic vertices

In a planar orthogonal drawing the three ends at a degree-three vertex occupy distinct
cardinal sides. Match those sides to the exterior ports of the replacement fan. The match
depends only on the incidence orbit, and sends a selected end to the fan's westward route.
-/

public section

namespace Cslib.Orthogonal.PeriodicDrawing

variable {V : Type*} {d : ℕ} {G : PeriodicGraph V d}

/-- Assignment of a degree-three vertex's edge ends to a local replacement fan. -/
structure VertexFan (D : PeriodicDrawing G) (v : V) (selected : G.ProtoEnds v) where
  /-- The cardinal side unused by the original edge ends. -/
  omitted : Fin 4
  /-- The exterior side used by the selected end. -/
  selectedSide : Fin 4
  /-- The routes leaving the center to the west, north, and east. -/
  fan : DegreeThreeFan omitted selectedSide
  /-- The fan route assigned to each edge end. -/
  port : G.ProtoEnds v ≃ Fin 3
  /-- The selected end uses the westward fan route. -/
  selected_port : port selected = 0
  /-- At every translated copy, each route ends on the old direction of its assigned end. -/
  port_direction (i : G.ProtoEnds v) (z : Fin d → ℤ) :
    PairedPorts.neighbor (fan.side (port i)) = D.exitDirection (G.liftIncidence i.val z)

private def sideOfDirection (p : Point) : Fin 4 :=
  if p = (-1, 0) then 0 else if p = (1, 0) then 1 else if p = (0, -1) then 2 else 3

private theorem neighbor_sideOfDirection {p : Point} (hp : UnitVector p) :
    PairedPorts.neighbor (sideOfDirection p) = p := by
  rcases hp with rfl | rfl | rfl | rfl <;> decide

/-- Every selected end of a degree-three vertex determines a fan assignment that works in
all cells of the periodic drawing. -/
noncomputable def VertexFan.ofDrawing [DecidableEq V] {D : PeriodicDrawing G}
    (hD : D.IsPlanar) (hOrth : D.IsOrthogonal) {v : V} (hv : G.degree v = 3)
    (selected : G.ProtoEnds v) : VertexFan D v selected :=
  let lift := G.incidenceEquiv (⟨v, 0⟩ : PeriodicGraph.VertexCopy V d)
  let side (i : G.ProtoEnds v) := sideOfDirection (D.exitDirection (lift i).val)
  have hneighbor (i : G.ProtoEnds v) :
      PairedPorts.neighbor (side i) = D.exitDirection (lift i).val :=
    neighbor_sideOfDirection (D.exitDirection_unit (lift i).val)
  have hside : Function.Injective side := by
    intro i j hij
    apply lift.injective
    apply Subtype.ext
    apply exitDirection_injective hD hOrth ⟨v, 0⟩ (lift i).property (lift j).property
    rw [← hneighbor i, ← hneighbor j, hij]
  have hcard : (Finset.univ.image side).card < (Finset.univ : Finset (Fin 4)).card := by
    rw [Finset.card_image_of_injective _ hside, Finset.card_univ, Finset.card_univ,
      Fintype.card_fin]
    change G.degree v < 4
    rw [hv]
    decide
  let omitted := (Finset.exists_mem_notMem_of_card_lt_card hcard).choose
  have homit (i : G.ProtoEnds v) : side i ≠ omitted := fun he =>
    (Finset.exists_mem_notMem_of_card_lt_card hcard).choose_spec.2
      (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, he⟩)
  let fan := DegreeThreeFan.normalize (homit selected)
  let S := {s : Fin 4 // s ≠ omitted}
  have hS : Fintype.card S = 3 := by
    change Fintype.card {s : Fin 4 // ¬s = omitted} = 3
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_fin]
  let sideToS (i : G.ProtoEnds v) : S := ⟨side i, homit i⟩
  let fanToS (p : Fin 3) : S := ⟨fan.side p, fan.side_ne_omitted p⟩
  let E := Equiv.ofBijective sideToS ((Fintype.bijective_iff_injective_and_card _).2
    ⟨fun _ _ h => hside (congrArg Subtype.val h), hv.trans hS.symm⟩)
  let F := Equiv.ofBijective fanToS ((Fintype.bijective_iff_injective_and_card _).2
    ⟨fun _ _ h => fan.sides_injective (congrArg Subtype.val h),
      (Fintype.card_fin 3).trans hS.symm⟩)
  let port := E.trans F.symm
  have hport (i : G.ProtoEnds v) : fan.side (port i) = side i :=
    congrArg Subtype.val (F.apply_symm_apply (E i))
  { omitted := omitted
    selectedSide := side selected
    fan := fan
    port := port
    selected_port := fan.sides_injective (by rw [hport, fan.west_side])
    port_direction := fun i z => by
      rw [hport, hneighbor, G.liftIncidence_eq_translate i.val z, D.exitDirection_translate]
      rfl }

/-- The fan route for a lifted edge end has the same joint as the radius-eight clipped core. -/
theorem VertexFan.clipped_route_joint {D : PeriodicDrawing G} {v : V}
    {selected : G.ProtoEnds v} (F : VertexFan D v selected) (hD : D.IsDrawing)
    (i : G.ProtoEnds v) (z : Fin d → ℤ) :
    let j := G.liftIncidence i.val z
    let fanRoute := translate (32 • D.liftPoint j.vertexCopy) (F.fan.route (F.port i))
    let core := clipEnds 32 8 (D.liftRoute j.edge)
    fanRoute.getLast? = if j.atTarget then core.getLast? else core.head? := by
  dsimp only
  rw [clipped_route_endpoint hD, translate, List.getLast?_map,
    (F.fan.endpoints (F.port i)).2, Option.map_some, F.port_direction i z, add_comm]

private noncomputable def replacementAt [DecidableEq V] {D : PeriodicDrawing G}
    (hD : D.IsPlanar) (hO : D.IsOrthogonal) (chosen : ∀ v, G.degree v = 3 → G.ProtoEnds v)
    (j : PeriodicGraph.Incidence G.EdgeCopy) : Route :=
  let v := j.vertexCopy
  let i := (G.incidenceEquiv v).symm ⟨j, rfl⟩
  translate (32 • D.liftPoint v) (if hv : G.degree v.vertex = 3 then
    let F := VertexFan.ofDrawing hD hO hv (chosen v.vertex hv)
    F.fan.route (F.port i)
  else [0, 8 • D.exitDirection j])

private theorem replacementAt_endpoints [DecidableEq V] {D : PeriodicDrawing G}
    (hD : D.IsPlanar) (hO : D.IsOrthogonal) (chosen : ∀ v, G.degree v = 3 → G.ProtoEnds v)
    (j : PeriodicGraph.Incidence G.EdgeCopy) :
    (replacementAt hD hO chosen j).head? = some (32 • D.liftPoint j.vertexCopy) ∧
    (replacementAt hD hO chosen j).getLast? =
      some (32 • D.liftPoint j.vertexCopy + 8 • D.exitDirection j) := by
  unfold replacementAt
  dsimp only
  rw [translate, List.head?_map, List.getLast?_map]
  split
  · rename_i hv
    let i := (G.incidenceEquiv j.vertexCopy).symm ⟨j, rfl⟩
    let F := VertexFan.ofDrawing hD hO hv (chosen j.vertexCopy.vertex hv)
    have h := F.fan.endpoints (F.port i)
    have hj : G.liftIncidence i.val j.vertexCopy.cell = j :=
      congrArg Subtype.val ((G.incidenceEquiv j.vertexCopy).apply_symm_apply ⟨j, rfl⟩)
    have hd := F.port_direction i j.vertexCopy.cell
    rw [hj] at hd
    change (F.fan.route (F.port i)).head?.map _ = _ ∧
      (F.fan.route (F.port i)).getLast?.map _ = _
    exact ⟨by simp [h.1], by simp only [h.2, Option.map_some, hd, add_comm]⟩
  · simp [add_comm]

private theorem replacementAt_translate [DecidableEq V] {D : PeriodicDrawing G}
    (hD : D.IsPlanar) (hO : D.IsOrthogonal) (chosen : ∀ v, G.degree v = 3 → G.ProtoEnds v)
    (j : PeriodicGraph.Incidence G.EdgeCopy) (z : Fin d → ℤ) :
    replacementAt hD hO chosen (j.translate z) =
      translate (32 • D.cellOffset z) (replacementAt hD hO chosen j) := by
  have hdir := D.exitDirection_translate j z
  have hcenter : D.liftPoint (j.translate z).vertexCopy =
      D.liftPoint j.vertexCopy + D.cellOffset z := by
    rw [PeriodicGraph.Incidence.vertexCopy_translate, liftPoint_translate]
  rcases j with ⟨e, b⟩
  cases b <;> unfold replacementAt <;> dsimp only
  all_goals
    rw [hcenter, smul_add, hdir]
    simp only [translate, List.map_map, Function.comp_def, add_assoc]
    rfl

private theorem replacementAt_orthogonal [DecidableEq V] {D : PeriodicDrawing G}
    (hD : D.IsPlanar) (hO : D.IsOrthogonal) (chosen : ∀ v, G.degree v = 3 → G.ProtoEnds v)
    (i : PeriodicGraph.Incidence G.EdgeCopy) : Orthogonal.IsOrthogonal
      (replacementAt hD hO chosen i) := by
  unfold replacementAt
  rw [isOrthogonal_translate_iff]
  split
  · exact DegreeThreeFan.orthogonal _ _
  · have hd := D.exitDirection_unit i
    generalize D.exitDirection i = u at hd ⊢
    rcases hd with rfl | rfl | rfl | rfl <;> decide

private theorem replacementAt_length [DecidableEq V] {D : PeriodicDrawing G}
    (hD : D.IsPlanar) (hO : D.IsOrthogonal) (chosen : ∀ v, G.degree v = 3 → G.ProtoEnds v)
    (j : PeriodicGraph.Incidence G.EdgeCopy) : 2 ≤ (replacementAt hD hO chosen j).length := by
  obtain ⟨hs, ht⟩ := replacementAt_endpoints hD hO chosen j
  have hd := nsmul_unit_injective (32 • D.liftPoint j.vertexCopy) _ (D.exitDirection_unit j)
  cases he : replacementAt hD hO chosen j with
  | nil => simp [he] at hs
  | cons a r =>
    cases r with
    | nil =>
      rw [he] at hs ht
      simp only [List.head?_cons, List.getLast?_singleton, Option.some_inj] at hs ht
      have h := hd (by simpa only [zero_smul, add_zero] using hs.symm.trans ht :
        32 • D.liftPoint j.vertexCopy + 0 • D.exitDirection j =
          32 • D.liftPoint j.vertexCopy + 8 • D.exitDirection j)
      omega
    | cons b r => simp

private theorem reverse_join {p : Point} {a b : Route}
    (ha : a.getLast? = some p) (hb : b.head? = some p) :
    (a ++ b.tail).reverse = b.reverse ++ a.reverse.tail := by
  rw [← List.head?_reverse] at ha
  obtain ⟨ar, har⟩ := List.head?_eq_some_iff.mp ha
  obtain ⟨br, rfl⟩ := List.head?_eq_some_iff.mp hb
  simp only [List.reverse_append, har, List.tail_cons, List.reverse_cons, List.append_assoc,
    List.singleton_append]

/-- Replace the two ends of a lifted edge by the fans at their vertices. At degrees other
than three, restore the straight initial ray instead of changing its direction. -/
noncomputable def replaceVertexEnds [DecidableEq V] {D : PeriodicDrawing G}
    (hD : D.IsPlanar) (hO : D.IsOrthogonal) (chosen : ∀ v, G.degree v = 3 → G.ProtoEnds v)
    (e : G.EdgeCopy) : Route :=
  let source := replacementAt hD hO chosen ⟨e, false⟩
  let target := replacementAt hD hO chosen ⟨e, true⟩
  (source ++ (clipEnds 32 8 (D.liftRoute e)).tail) ++ target.reverse.tail

/-- The two fan replacements retain the source and target positions at scale 32. -/
theorem replaceVertexEnds_endpoints [DecidableEq V] {D : PeriodicDrawing G}
    (hD : D.IsPlanar) (hO : D.IsOrthogonal) (chosen : ∀ v, G.degree v = 3 → G.ProtoEnds v)
    (e : G.EdgeCopy) :
    (replaceVertexEnds hD hO chosen e).head? = some (32 • D.liftPoint e.source) ∧
      (replaceVertexEnds hD hO chosen e).getLast? = some (32 • D.liftPoint e.target) := by
  let src : PeriodicGraph.Incidence G.EdgeCopy := ⟨e, false⟩
  let dst : PeriodicGraph.Incidence G.EdgeCopy := ⟨e, true⟩
  let first := replacementAt hD hO chosen src
  let last := replacementAt hD hO chosen dst
  let core := clipEnds 32 8 (D.liftRoute e)
  obtain ⟨ha, hb⟩ := replacementAt_endpoints hD hO chosen src
  obtain ⟨hc, hd⟩ := replacementAt_endpoints hD hO chosen dst
  have hsource : core.head? = some (32 • D.liftPoint src.vertexCopy + 8 • D.exitDirection src) :=
    clipped_route_endpoint hD.1 src 32 8
  have htarget : core.getLast? = some (32 • D.liftPoint dst.vertexCopy + 8 • D.exitDirection dst) :=
    clipped_route_endpoint hD.1 dst 32 8
  have he : last.reverse.head? = some (32 • D.liftPoint dst.vertexCopy + 8 • D.exitDirection dst) :=
    List.head?_reverse.trans hd
  change ((first ++ core.tail) ++ last.reverse.tail).head? = _ ∧
    ((first ++ core.tail) ++ last.reverse.tail).getLast? = _
  constructor
  · simp only [List.head?_append, show first.head? = _ from ha, Option.some_or]
    rfl
  · rw [last_join ((last_join hb hsource).trans htarget) he, List.getLast?_reverse]
    exact hc

private theorem replaceVertexEnds_second [DecidableEq V] {D : PeriodicDrawing G}
    (hD : D.IsPlanar) (hO : D.IsOrthogonal) (chosen : ∀ v, G.degree v = 3 → G.ProtoEnds v)
    (j : PeriodicGraph.Incidence G.EdgeCopy) :
    (let r := replaceVertexEnds hD hO chosen j.edge
      if j.atTarget then r.reverse else r)[1]? = (replacementAt hD hO chosen j)[1]? := by
  rcases j with ⟨e, b⟩
  let src : PeriodicGraph.Incidence G.EdgeCopy := ⟨e, false⟩
  let dst : PeriodicGraph.Incidence G.EdgeCopy := ⟨e, true⟩
  let first := replacementAt hD hO chosen src
  let last := replacementAt hD hO chosen dst
  let core := clipEnds 32 8 (D.liftRoute e)
  cases b
  · have h : 2 ≤ first.length := replacementAt_length hD hO chosen src
    change ((first ++ core.tail) ++ last.reverse.tail)[1]? = first[1]?
    rw [List.append_assoc, List.getElem?_append_left (by omega)]
  · have h : 2 ≤ last.length := replacementAt_length hD hO chosen dst
    have ha : first.getLast? = some (32 • D.liftPoint src.vertexCopy + 8 • D.exitDirection src) :=
      (replacementAt_endpoints hD hO chosen src).2
    have hb : core.head? = some (32 • D.liftPoint src.vertexCopy + 8 • D.exitDirection src) :=
      clipped_route_endpoint hD.1 src 32 8
    have hc : core.getLast? = some (32 • D.liftPoint dst.vertexCopy + 8 • D.exitDirection dst) :=
      clipped_route_endpoint hD.1 dst 32 8
    have hd : last.reverse.head? =
        some (32 • D.liftPoint dst.vertexCopy + 8 • D.exitDirection dst) :=
      List.head?_reverse.trans (replacementAt_endpoints hD hO chosen dst).2
    change ((first ++ core.tail) ++ last.reverse.tail).reverse[1]? = last[1]?
    rw [reverse_join ((last_join ha hb).trans hc) hd, List.reverse_reverse,
      List.getElem?_append_left (by omega)]

/-- Replacing edge ends commutes with shifts by the dilated period. -/
theorem replaceVertexEnds_translate [DecidableEq V] {D : PeriodicDrawing G}
    (hD : D.IsPlanar) (hO : D.IsOrthogonal) (chosen : ∀ v, G.degree v = 3 → G.ProtoEnds v)
    (e : G.EdgeCopy) (z : Fin d → ℤ) :
    replaceVertexEnds hD hO chosen (e.translate z) =
      translate (32 • D.cellOffset z) (replaceVertexEnds hD hO chosen e) := by
  unfold replaceVertexEnds
  dsimp only
  rw [show (⟨e.translate z, false⟩ : PeriodicGraph.Incidence G.EdgeCopy) =
    (⟨e, false⟩ : PeriodicGraph.Incidence G.EdgeCopy).translate z from rfl]
  rw [show (⟨e.translate z, true⟩ : PeriodicGraph.Incidence G.EdgeCopy) =
    (⟨e, true⟩ : PeriodicGraph.Incidence G.EdgeCopy).translate z from rfl]
  rw [replacementAt_translate, replacementAt_translate, liftRoute_translate, clipEnds_translate]
  simp only [translate, List.map_append, List.map_tail, List.map_reverse]

/-- Store the replaced routes starting in cell zero, with positions and period scaled by 32. -/
@[expose] noncomputable def replaceVertices [DecidableEq V] {D : PeriodicDrawing G}
    (hD : D.IsPlanar) (hO : D.IsOrthogonal) (chosen : ∀ v, G.degree v = 3 → G.ProtoEnds v) :
    PeriodicDrawing G :=
  { D.dilate 32 with protoRoute := fun e => replaceVertexEnds hD hO chosen ⟨e, 0⟩ }

/-- Lifting the stored replacement gives the same route as replacing the lifted edge's ends. -/
theorem liftRoute_replaceVertices [DecidableEq V] {D : PeriodicDrawing G}
    (hD : D.IsPlanar) (hO : D.IsOrthogonal) (chosen : ∀ v, G.degree v = 3 → G.ProtoEnds v)
    (e : G.EdgeCopy) :
    (replaceVertices hD hO chosen).liftRoute e = replaceVertexEnds hD hO chosen e := by
  have hcell : (replaceVertices hD hO chosen).cellOffset e.cell = 32 • D.cellOffset e.cell := by
    rw [← D.cellOffset_dilate]
    exact cellOffset_eq_of_gridSize_eq (D := replaceVertices hD hO chosen) (D' := D.dilate 32)
      rfl e.cell
  rw [liftRoute, hcell]
  change translate (32 • D.cellOffset e.cell) (replaceVertexEnds hD hO chosen ⟨e.index, 0⟩) = _
  rw [← replaceVertexEnds_translate]
  cases e
  simp [PeriodicGraph.EdgeCopy.translate]

/-- Every degree-three incidence uses its assigned canonical fan direction after replacement. -/
theorem exitDirection_replaceVertices [DecidableEq V] {D : PeriodicDrawing G}
    (hD : D.IsPlanar) (hO : D.IsOrthogonal) (chosen : ∀ v, G.degree v = 3 → G.ProtoEnds v)
    (j : PeriodicGraph.Incidence G.EdgeCopy) (hv : G.degree j.vertexCopy.vertex = 3) :
    let F := VertexFan.ofDrawing hD hO hv (chosen j.vertexCopy.vertex hv)
    let i := (G.incidenceEquiv j.vertexCopy).symm ⟨j, rfl⟩
    (replaceVertices hD hO chosen).exitDirection j = Layout.portStep (F.port i) := by
  dsimp only
  have hpos : (replaceVertices hD hO chosen).liftPoint j.vertexCopy =
      32 • D.liftPoint j.vertexCopy := by
    rw [← D.liftPoint_dilate]
    have hcell := cellOffset_eq_of_gridSize_eq (D := replaceVertices hD hO chosen)
      (D' := D.dilate 32) rfl j.vertexCopy.cell
    simp only [liftPoint, hcell]
    rfl
  unfold exitDirection incidenceRoute
  rw [hpos, liftRoute_replaceVertices, replaceVertexEnds_second]
  unfold replacementAt
  simp only [hv, ↓reduceDIte, translate, List.getElem?_map]
  let F := VertexFan.ofDrawing hD hO hv (chosen j.vertexCopy.vertex hv)
  let i := (G.incidenceEquiv j.vertexCopy).symm ⟨j, rfl⟩
  let r := F.fan.route (F.port i)
  change direction (32 • D.liftPoint j.vertexCopy)
      ((r[1]?.map (· + 32 • D.liftPoint j.vertexCopy)).getD (32 • D.liftPoint j.vertexCopy)) = _
  have h : direction 0 (r[1]?.getD 0) = Layout.portStep (F.port i) := by
    simpa only [List.headD_eq_head?_getD, List.head?_eq_getElem?, List.getElem?_tail, Nat.zero_add]
      using F.fan.direction_eq (F.port i)
  rw [← h]
  cases r[1]? <;> simp [direction]

/-- In each cell, the selected degree-three incidence leaves its replacement vertex west. -/
theorem exitDirection_replaceVertices_selected [DecidableEq V] {D : PeriodicDrawing G}
    (hD : D.IsPlanar) (hO : D.IsOrthogonal) (chosen : ∀ v, G.degree v = 3 → G.ProtoEnds v)
    (v : V) (hv : G.degree v = 3) (z : Fin d → ℤ) :
    (replaceVertices hD hO chosen).exitDirection (G.liftIncidence (chosen v hv).val z) =
      (-1, 0) := by
  let i := chosen v hv
  let c : PeriodicGraph.VertexCopy V d := ⟨v, z⟩
  have at_copy (w : PeriodicGraph.VertexCopy V d)
      (j : {j : PeriodicGraph.Incidence G.EdgeCopy // j.vertexCopy = w})
      (hw : G.degree w.vertex = 3) :
      (replaceVertices hD hO chosen).exitDirection j.val = Layout.portStep
        ((VertexFan.ofDrawing hD hO hw (chosen w.vertex hw)).port ((G.incidenceEquiv w).symm j)) :=
    match w, j, hw with
    | _, ⟨e, rfl⟩, hw => exitDirection_replaceVertices hD hO chosen e hw
  have hs := at_copy c (G.incidenceEquiv c i) hv
  rw [Equiv.symm_apply_apply, (VertexFan.ofDrawing hD hO hv i).selected_port] at hs
  exact hs

/-- All stored replacement routes reach the original vertex positions at scale 32. -/
theorem hasEndpoints_replaceVertices [DecidableEq V] {D : PeriodicDrawing G}
    (hD : D.IsPlanar) (hO : D.IsOrthogonal) (chosen : ∀ v, G.degree v = 3 → G.ProtoEnds v) :
    (replaceVertices hD hO chosen).HasEndpoints := by
  intro e
  have h := replaceVertexEnds_endpoints hD hO chosen (⟨e, 0⟩ : G.EdgeCopy)
  have hcell : (replaceVertices hD hO chosen).cellOffset G.edges[e].offset =
      32 • D.cellOffset G.edges[e].offset := by
    rw [← D.cellOffset_dilate]
    exact cellOffset_eq_of_gridSize_eq (D := replaceVertices hD hO chosen) (D' := D.dilate 32)
      rfl _
  change _ = some (32 • D.vertexPosition G.edges[e].source) ∧
    _ = some (32 • D.vertexPosition G.edges[e].target +
      (replaceVertices hD hO chosen).cellOffset G.edges[e].offset)
  rw [hcell]
  simpa only [replaceVertices, liftPoint, PeriodicGraph.EdgeCopy.source,
    PeriodicGraph.EdgeCopy.target, zero_add, cellOffset_zero, add_zero, smul_add] using h

/-- Every assembled replacement route has proper axis-aligned segments. -/
theorem isOrthogonal_replaceVertices [DecidableEq V] {D : PeriodicDrawing G}
    (hD : D.IsPlanar) (hO : D.IsOrthogonal) (chosen : ∀ v, G.degree v = 3 → G.ProtoEnds v) :
    (replaceVertices hD hO chosen).IsOrthogonal := by
  intro i
  let e : G.EdgeCopy := ⟨i, 0⟩
  let src : PeriodicGraph.Incidence G.EdgeCopy := ⟨e, false⟩
  let dst : PeriodicGraph.Incidence G.EdgeCopy := ⟨e, true⟩
  let first := replacementAt hD hO chosen src
  let last := replacementAt hD hO chosen dst
  let core := clipEnds 32 8 (D.liftRoute e)
  have hcore : Orthogonal.IsOrthogonal core := isOrthogonal_clipEnds (hO.lift e) (by decide)
  have hfirst : first.getLast? = some (32 • D.liftPoint src.vertexCopy + 8 • D.exitDirection src) :=
    (replacementAt_endpoints hD hO chosen src).2
  have hlast : last.reverse.head? =
      some (32 • D.liftPoint dst.vertexCopy + 8 • D.exitDirection dst) :=
    List.head?_reverse.trans (replacementAt_endpoints hD hO chosen dst).2
  have hstart : core.head? = some (32 • D.liftPoint src.vertexCopy + 8 • D.exitDirection src) :=
    clipped_route_endpoint hD.1 src 32 8
  have hend : core.getLast? = some (32 • D.liftPoint dst.vertexCopy + 8 • D.exitDirection dst) :=
    clipped_route_endpoint hD.1 dst 32 8
  change Orthogonal.IsOrthogonal ((first ++ core.tail) ++ last.reverse.tail)
  exact isOrthogonal_join ((last_join hfirst hstart).trans hend) hlast
    (isOrthogonal_join hfirst hstart (replacementAt_orthogonal hD hO chosen src) hcore)
    ((isOrthogonal_reverse_iff _).mpr (replacementAt_orthogonal hD hO chosen dst))

end Cslib.Orthogonal.PeriodicDrawing
