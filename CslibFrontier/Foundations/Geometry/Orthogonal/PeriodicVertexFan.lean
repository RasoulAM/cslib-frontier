/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Geometry.Orthogonal.DegreeThreeFan
public import CslibFrontier.Foundations.Geometry.Orthogonal.PeriodicClippedRoutes
import CslibFrontier.Foundations.Geometry.Orthogonal.PolygonalJoin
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

private noncomputable def centeredReplacement [DecidableEq V] {D : PeriodicDrawing G}
    (hD : D.IsPlanar) (hO : D.IsOrthogonal) (chosen : ∀ v, G.degree v = 3 → G.ProtoEnds v)
    (j : PeriodicGraph.Incidence G.EdgeCopy) : Route :=
  let v := j.vertexCopy
  let i := (G.incidenceEquiv v).symm ⟨j, rfl⟩
  if hv : G.degree v.vertex = 3 then
    let F := VertexFan.ofDrawing hD hO hv (chosen v.vertex hv)
    F.fan.route (F.port i)
  else [0, 8 • D.exitDirection j]

private noncomputable def replacementAt [DecidableEq V] {D : PeriodicDrawing G}
    (hD : D.IsPlanar) (hO : D.IsOrthogonal) (chosen : ∀ v, G.degree v = 3 → G.ProtoEnds v)
    (j : PeriodicGraph.Incidence G.EdgeCopy) : Route :=
  translate (32 • D.liftPoint j.vertexCopy) (centeredReplacement hD hO chosen j)

private theorem replacementAt_endpoints [DecidableEq V] {D : PeriodicDrawing G}
    (hD : D.IsPlanar) (hO : D.IsOrthogonal) (chosen : ∀ v, G.degree v = 3 → G.ProtoEnds v)
    (j : PeriodicGraph.Incidence G.EdgeCopy) :
    (replacementAt hD hO chosen j).head? = some (32 • D.liftPoint j.vertexCopy) ∧
    (replacementAt hD hO chosen j).getLast? =
      some (32 • D.liftPoint j.vertexCopy + 8 • D.exitDirection j) := by
  unfold replacementAt centeredReplacement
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
  cases b <;> unfold replacementAt centeredReplacement <;> dsimp only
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
  unfold centeredReplacement
  dsimp only
  split
  · exact DegreeThreeFan.orthogonal _ _
  · have hd := D.exitDirection_unit i
    generalize D.exitDirection i = u at hd ⊢
    rcases hd with rfl | rfl | rfl | rfl <;> decide

private theorem replacementAt_simple [DecidableEq V] {D : PeriodicDrawing G}
    (hD : D.IsPlanar) (hO : D.IsOrthogonal) (chosen : ∀ v, G.degree v = 3 → G.ProtoEnds v)
    (i : PeriodicGraph.Incidence G.EdgeCopy) : IsSimple (replacementAt hD hO chosen i) := by
  unfold replacementAt
  rw [isSimple_translate_iff]
  unfold centeredReplacement
  dsimp only
  split
  · exact DegreeThreeFan.simple _ _
  · have hd := D.exitDirection_unit i
    generalize D.exitDirection i = u at hd ⊢
    have hn : (8 • u : Point) ≠ 0 := by
      rcases hd with rfl | rfl | rfl | rfl <;> decide
    simpa [IsSimple, List.consecutivePairs] using hn.symm

private theorem cardinalPort_mem_perimeter {u : Point} (hu : UnitVector u) :
    realPoint (8 • u) ∈ support fanPerimeter := by
  rcases hu with rfl | rfl | rfl | rfl
  · exact .inr ⟨((8, -8), (8, 8)), by decide,
      (realPoint_mem_segment_iff (a := (8, -8)) (b := (8, 8)) (p := (8, 0))
        (.inl rfl)).mpr (by decide)⟩
  · rw [show (8 • (-1, 0) : Point) = (-8, 0) by decide]
    exact .inr ⟨((-8, 8), (-8, -8)), by decide,
      (realPoint_mem_segment_iff (a := (-8, 8)) (b := (-8, -8)) (p := (-8, 0))
        (.inl rfl)).mpr (by decide)⟩
  · exact .inr ⟨((8, 8), (-8, 8)), by decide,
      (realPoint_mem_segment_iff (a := (8, 8)) (b := (-8, 8)) (p := (0, 8))
        (.inr rfl)).mpr (by decide)⟩
  · rw [show (8 • (0, -1) : Point) = (0, -8) by decide]
    exact .inr ⟨((-8, -8), (8, -8)), by decide,
      (realPoint_mem_segment_iff (a := (-8, -8)) (b := (8, -8)) (p := (0, -8))
        (.inr rfl)).mpr (by decide)⟩

private theorem centeredReplacement_in_box [DecidableEq V] {D : PeriodicDrawing G}
    (hD : D.IsPlanar) (hO : D.IsOrthogonal) (chosen : ∀ v, G.degree v = 3 → G.ProtoEnds v)
    (j : PeriodicGraph.Incidence G.EdgeCopy) {p : ℝ × ℝ}
    (hp : p ∈ support (centeredReplacement hD hO chosen j)) : inPointBox 0 8 p := by
  unfold centeredReplacement at hp
  dsimp only at hp
  split at hp
  · exact DegreeThreeFan.in_box _ _ p hp
  · refine (show inPointBox 0 8 p from ?_)
    have hstep := D.exitDirection_unit j
    generalize D.exitDirection j = u at hstep hp
    have hbounds : ∀ q ∈ ([0, 8 • u] : Route), -8 ≤ q.1 ∧ q.1 ≤ 8 ∧ -8 ≤ q.2 ∧ q.2 ≤ 8 := by
      rcases hstep with rfl | rfl | rfl | rfl <;> decide
    simpa [inPointBox] using support_bounds_of_points hbounds hp

private theorem replacementAt_in_box [DecidableEq V] {D : PeriodicDrawing G}
    (hD : D.IsPlanar) (hO : D.IsOrthogonal) (chosen : ∀ v, G.degree v = 3 → G.ProtoEnds v)
    (j : PeriodicGraph.Incidence G.EdgeCopy) {p : ℝ × ℝ}
    (hp : p ∈ support (replacementAt hD hO chosen j)) :
    inPointBox (32 • D.liftPoint j.vertexCopy) 8 p := by
  rw [replacementAt, support_translate] at hp
  obtain ⟨q, hq, rfl⟩ := hp
  simpa only [zero_add] using
    (inPointBox_translate_iff 0 (32 • D.liftPoint j.vertexCopy) 8 q).mpr
      (centeredReplacement_in_box hD hO chosen j hq)

private theorem straight_cardinalPort {u v : Point} (hu : UnitVector u) (hv : UnitVector v)
    (hp : realPoint (8 • u) ∈ support [0, 8 • v]) : u = v := by
  rw [mem_support_pair, realPoint_mem_segment_iff] at hp
  · rcases hu with rfl | rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl | rfl <;>
      first | rfl | exact False.elim ((by decide : ¬(_ ∧ _ ∧ _ ∧ _)) hp)
  · rcases hv with rfl | rfl | rfl | rfl <;> decide

private theorem centeredReplacement_port [DecidableEq V] {D : PeriodicDrawing G}
    (hD : D.IsPlanar) (hO : D.IsOrthogonal) (chosen : ∀ v, G.degree v = 3 → G.ProtoEnds v)
    (j : PeriodicGraph.Incidence G.EdgeCopy) {u : Point} (hu : UnitVector u)
    (hp : realPoint (8 • u) ∈ support (centeredReplacement hD hO chosen j)) :
    u = D.exitDirection j := by
  unfold centeredReplacement at hp
  dsimp only at hp
  split at hp
  · rename_i hv
    let i := (G.incidenceEquiv j.vertexCopy).symm ⟨j, rfl⟩
    let F := VertexFan.ofDrawing hD hO hv (chosen j.vertexCopy.vertex hv)
    change realPoint (8 • u) ∈ support (F.fan.route (F.port i)) at hp
    have hj : G.liftIncidence i.val j.vertexCopy.cell = j :=
      congrArg Subtype.val ((G.incidenceEquiv j.vertexCopy).apply_symm_apply ⟨j, rfl⟩)
    have hdir := F.port_direction i j.vertexCopy.cell
    rw [hj] at hdir
    have h := realPoint_injective
      (F.fan.perimeter_contact (F.port i) _ hp (cardinalPort_mem_perimeter hu))
    rw [hdir] at h
    exact nsmul_point_injective (by decide : (8 : ℕ) ≠ 0) h
  · exact straight_cardinalPort hu (D.exitDirection_unit j) hp

private theorem replacementAt_contact_core [DecidableEq V] {D : PeriodicDrawing G}
    (hD : D.IsPlanar) (hO : D.IsOrthogonal) (hG : G.IsWellFormed)
    (chosen : ∀ v, G.degree v = 3 → G.ProtoEnds v)
    (j : PeriodicGraph.Incidence G.EdgeCopy) (e : G.EdgeCopy) {p : ℝ × ℝ}
    (hj : p ∈ support (replacementAt hD hO chosen j))
    (he : p ∈ support (clipEnds 32 8 (D.liftRoute e))) :
    j.edge = e ∧ p = realPoint (32 • D.liftPoint j.vertexCopy + 8 • D.exitDirection j) := by
  have hbox := replacementAt_in_box hD hO chosen j hj
  rw [← liftPoint_dilate] at hbox
  obtain ⟨i, hi, hv', hp⟩ :=
    hD.1.clipped_route_vertexBox_contact hO hG e j.vertexCopy (j.vertex_mem hG) (by decide) he hbox
  have hmem : realPoint (8 • D.exitDirection i) ∈ support (centeredReplacement hD hO chosen j) := by
    rw [hp, add_comm, realPoint_add] at hj
    exact (mem_support_translate_iff ..).mp hj
  have hdirection := centeredReplacement_port hD hO chosen j (D.exitDirection_unit i) hmem
  have hij := exitDirection_injective hD hO j.vertexCopy hv' rfl hdirection
  exact ⟨hij ▸ hi, hij ▸ hp⟩

private theorem straight_pair_contact {u v : Point} (hu : UnitVector u) (hv : UnitVector v)
    (hne : u ≠ v) {p : ℝ × ℝ} (hp : p ∈ support [0, 8 • u]) (hq : p ∈ support [0, 8 • v]) :
    p = realPoint 0 := by
  have hcheck : segmentContactCheck [0] 0 (8 • u) 0 (8 • v) = true := by
    revert hne
    rcases hu with rfl | rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl | rfl <;> decide
  rw [mem_support_pair] at hp hq
  obtain ⟨a, ha, rfl⟩ := segmentContactCheck_sound hcheck hp hq
  exact congrArg realPoint (List.mem_singleton.mp ha)

private theorem replacementAt_pair_contact [DecidableEq V] {D : PeriodicDrawing G}
    (hD : D.IsPlanar) (hO : D.IsOrthogonal) (hG : G.IsWellFormed)
    (chosen : ∀ v, G.degree v = 3 → G.ProtoEnds v)
    {i j : PeriodicGraph.Incidence G.EdgeCopy} (hne : i ≠ j)
    {p : ℝ × ℝ} (hp : p ∈ support (replacementAt hD hO chosen i))
    (hq : p ∈ support (replacementAt hD hO chosen j)) :
    i.vertexCopy = j.vertexCopy ∧ p = realPoint (32 • D.liftPoint i.vertexCopy) := by
  have hv := hD.1.liftPoint_injOn (i.vertex_mem hG) (j.vertex_mem hG)
    (eq_of_inPointBoxes (by decide : 2 * 8 < 32)
      (replacementAt_in_box hD hO chosen i hp) (replacementAt_in_box hD hO chosen j hq))
  refine ⟨hv, ?_⟩
  let v := i.vertexCopy
  have hq' : j.vertexCopy = v := hv.symm
  rw [replacementAt, support_translate] at hp
  rw [replacementAt] at hq
  obtain ⟨q, hp, rfl⟩ := hp
  rw [hq'] at hq
  have hq := (mem_support_translate_iff ..).mp hq
  have shape (w : PeriodicGraph.VertexCopy V d)
      (k : PeriodicGraph.Incidence G.EdgeCopy) (hk : k.vertexCopy = w) :
      centeredReplacement hD hO chosen k =
        if hd : G.degree w.vertex = 3 then
          let F := VertexFan.ofDrawing hD hO hd (chosen w.vertex hd)
          F.fan.route (F.port ((G.incidenceEquiv w).symm ⟨k, hk⟩))
        else [0, 8 • D.exitDirection k] := by
    subst w
    rfl
  rw [shape v i rfl] at hp
  rw [shape v j hq'] at hq
  have hcenter : q = realPoint 0 := by
    by_cases hd : G.degree v.vertex = 3
    · simp only [hd, ↓reduceDIte] at hp hq
      let F := VertexFan.ofDrawing hD hO hd (chosen v.vertex hd)
      have hn : F.port ((G.incidenceEquiv v).symm ⟨i, rfl⟩) ≠
          F.port ((G.incidenceEquiv v).symm ⟨j, hq'⟩) := fun h =>
        hne (congrArg Subtype.val ((G.incidenceEquiv v).symm.injective (F.port.injective h)))
      exact F.fan.pair_contacts _ _ hn _ hp hq
    · simp only [hd, ↓reduceDIte] at hp hq
      have hn := fun he => hne (exitDirection_injective hD hO v rfl hq' he)
      exact straight_pair_contact (D.exitDirection_unit i) (D.exitDirection_unit j) hn hp hq
  rw [hcenter]
  simp [realPoint]

private theorem vertex_ne_replacement_port (D : PeriodicDrawing G)
    (j : PeriodicGraph.Incidence G.EdgeCopy) :
    32 • D.liftPoint j.vertexCopy ≠ 32 • D.liftPoint j.vertexCopy + 8 • D.exitDirection j := by
  simpa only [zero_smul, add_zero] using
    (nsmul_unit_injective (32 • D.liftPoint j.vertexCopy) _ (D.exitDirection_unit j)).ne
      (by decide : (0 : ℕ) ≠ 8)

private theorem replacementAt_length [DecidableEq V] {D : PeriodicDrawing G}
    (hD : D.IsPlanar) (hO : D.IsOrthogonal) (chosen : ∀ v, G.degree v = 3 → G.ProtoEnds v)
    (j : PeriodicGraph.Incidence G.EdgeCopy) : 2 ≤ (replacementAt hD hO chosen j).length := by
  obtain ⟨hs, ht⟩ := replacementAt_endpoints hD hO chosen j
  cases he : replacementAt hD hO chosen j with
  | nil => simp [he] at hs
  | cons a r =>
    cases r with
    | nil =>
      rw [he] at hs ht
      simp only [List.head?_cons, List.getLast?_singleton, Option.some_inj] at hs ht
      exact (D.vertex_ne_replacement_port j (hs.symm.trans ht)).elim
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

private theorem replaceVertexEnds_joints [DecidableEq V] {D : PeriodicDrawing G}
    (hD : D.IsPlanar) (hO : D.IsOrthogonal) (chosen : ∀ v, G.degree v = 3 → G.ProtoEnds v)
    (e : G.EdgeCopy) :
    let src : PeriodicGraph.Incidence G.EdgeCopy := ⟨e, false⟩
    let dst : PeriodicGraph.Incidence G.EdgeCopy := ⟨e, true⟩
    let core := clipEnds 32 8 (D.liftRoute e)
    let sourcePort := 32 • D.liftPoint src.vertexCopy + 8 • D.exitDirection src
    let targetPort := 32 • D.liftPoint dst.vertexCopy + 8 • D.exitDirection dst
    (replacementAt hD hO chosen src).getLast? = some sourcePort ∧
      core.head? = some sourcePort ∧ core.getLast? = some targetPort ∧
      (replacementAt hD hO chosen dst).reverse.head? = some targetPort :=
  ⟨(replacementAt_endpoints hD hO chosen ⟨e, false⟩).2,
    clipped_route_endpoint hD.1 ⟨e, false⟩ 32 8, clipped_route_endpoint hD.1 ⟨e, true⟩ 32 8,
    List.head?_reverse.trans (replacementAt_endpoints hD hO chosen ⟨e, true⟩).2⟩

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
  have ha := (replacementAt_endpoints hD hO chosen src).1
  have hc := (replacementAt_endpoints hD hO chosen dst).1
  obtain ⟨hb, hsource, htarget, he⟩ := replaceVertexEnds_joints hD hO chosen e
  change ((first ++ core.tail) ++ last.reverse.tail).head? = _ ∧
    ((first ++ core.tail) ++ last.reverse.tail).getLast? = _
  constructor
  · simp only [List.head?_append, show first.head? = _ from ha, Option.some_or]
    rfl
  · rw [last_join ((last_join hb hsource).trans htarget) he, List.getLast?_reverse]
    exact hc

private theorem mem_support_replaceVertexEnds [DecidableEq V] {D : PeriodicDrawing G}
    (hD : D.IsPlanar) (hO : D.IsOrthogonal) (chosen : ∀ v, G.degree v = 3 → G.ProtoEnds v)
    (e : G.EdgeCopy) {p : ℝ × ℝ} :
    p ∈ support (replaceVertexEnds hD hO chosen e) ↔
      p ∈ support (clipEnds 32 8 (D.liftRoute e)) ∨
      ∃ b : Bool, p ∈ support (replacementAt hD hO chosen ⟨e, b⟩) := by
  let src : PeriodicGraph.Incidence G.EdgeCopy := ⟨e, false⟩
  let dst : PeriodicGraph.Incidence G.EdgeCopy := ⟨e, true⟩
  let first := replacementAt hD hO chosen src
  let last := replacementAt hD hO chosen dst
  let core := clipEnds 32 8 (D.liftRoute e)
  obtain ⟨ha, hb, hc, hd⟩ := replaceVertexEnds_joints hD hO chosen e
  change p ∈ support ((first ++ core.tail) ++ last.reverse.tail) ↔ _
  rw [support_join ((last_join ha hb).trans hc) hd, support_join ha hb, support_reverse]
  simp only [Set.mem_union, Bool.exists_bool]
  tauto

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
  · have h : 2 ≤ (replacementAt hD hO chosen ⟨e, true⟩).length :=
      replacementAt_length hD hO chosen dst
    obtain ⟨ha, hb, hc, hd⟩ := replaceVertexEnds_joints hD hO chosen e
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

private theorem liftPoint_replaceVertices [DecidableEq V] {D : PeriodicDrawing G}
    (hD : D.IsPlanar) (hO : D.IsOrthogonal) (chosen : ∀ v, G.degree v = 3 → G.ProtoEnds v)
    (v : PeriodicGraph.VertexCopy V d) :
    (replaceVertices hD hO chosen).liftPoint v = 32 • D.liftPoint v := by
  rw [← D.liftPoint_dilate]
  have hcell := cellOffset_eq_of_gridSize_eq (D := replaceVertices hD hO chosen)
    (D' := D.dilate 32) rfl v.cell
  simp only [liftPoint, hcell]
  rfl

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
  unfold exitDirection incidenceRoute
  rw [liftPoint_replaceVertices, liftRoute_replaceVertices, replaceVertexEnds_second]
  unfold replacementAt centeredReplacement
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

private theorem exitDirection_replaceVertices_atCopy [DecidableEq V] {D : PeriodicDrawing G}
    (hD : D.IsPlanar) (hO : D.IsOrthogonal) (chosen : ∀ v, G.degree v = 3 → G.ProtoEnds v)
    (w : PeriodicGraph.VertexCopy V d) (hw : G.degree w.vertex = 3)
    (j : {j : PeriodicGraph.Incidence G.EdgeCopy // j.vertexCopy = w}) :
    (replaceVertices hD hO chosen).exitDirection j.val = Layout.portStep
      ((VertexFan.ofDrawing hD hO hw (chosen w.vertex hw)).port ((G.incidenceEquiv w).symm j)) :=
  match w, j, hw with
  | _, ⟨e, rfl⟩, hw => exitDirection_replaceVertices hD hO chosen e hw

/-- In each cell, the selected degree-three incidence leaves its replacement vertex west. -/
theorem exitDirection_replaceVertices_selected [DecidableEq V] {D : PeriodicDrawing G}
    (hD : D.IsPlanar) (hO : D.IsOrthogonal) (chosen : ∀ v, G.degree v = 3 → G.ProtoEnds v)
    (v : V) (hv : G.degree v = 3) (z : Fin d → ℤ) :
    (replaceVertices hD hO chosen).exitDirection (G.liftIncidence (chosen v hv).val z) =
      (-1, 0) := by
  let i := chosen v hv
  let c : PeriodicGraph.VertexCopy V d := ⟨v, z⟩
  have hs := exitDirection_replaceVertices_atCopy hD hO chosen c hv (G.incidenceEquiv c i)
  rw [Equiv.symm_apply_apply, (VertexFan.ofDrawing hD hO hv i).selected_port] at hs
  exact hs

/-- The exit directions at every degree-three vertex copy are exactly west, north, and east. -/
theorem exitDirections_replaceVertices [DecidableEq V] {D : PeriodicDrawing G}
    (hD : D.IsPlanar) (hO : D.IsOrthogonal) (chosen : ∀ v, G.degree v = 3 → G.ProtoEnds v)
    (v : PeriodicGraph.VertexCopy V d) (hv : G.degree v.vertex = 3) :
    (replaceVertices hD hO chosen).exitDirection '' {j | j.vertexCopy = v} =
      Set.range Layout.portStep := by
  let F := VertexFan.ofDrawing hD hO hv (chosen v.vertex hv)
  let E := G.incidenceEquiv v
  ext p
  constructor
  · rintro ⟨j, hj, rfl⟩
    exact ⟨F.port (E.symm ⟨j, hj⟩), (exitDirection_replaceVertices_atCopy hD hO chosen v hv
      ⟨j, hj⟩).symm⟩
  · rintro ⟨k, rfl⟩
    let j := E (F.port.symm k)
    refine ⟨j.val, j.property, ?_⟩
    have hj := exitDirection_replaceVertices_atCopy hD hO chosen v hv j
    change _ = Layout.portStep (F.port (E.symm (E (F.port.symm k)))) at hj
    rwa [Equiv.symm_apply_apply, Equiv.apply_symm_apply] at hj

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
  obtain ⟨hfirst, hstart, hend, hlast⟩ := replaceVertexEnds_joints hD hO chosen e
  change Orthogonal.IsOrthogonal ((first ++ core.tail) ++ last.reverse.tail)
  exact isOrthogonal_join ((last_join hfirst hstart).trans hend) hlast
    (isOrthogonal_join hfirst hstart (replacementAt_orthogonal hD hO chosen src) hcore)
    ((isOrthogonal_reverse_iff _).mpr (replacementAt_orthogonal hD hO chosen dst))

/-- Different replaced edges meet only at the positions of graph vertices they share. -/
private theorem replaceVertices_isSharedEndpoint [DecidableEq V] {D : PeriodicDrawing G}
    (hD : D.IsPlanar) (hO : D.IsOrthogonal) (hG : G.IsWellFormed)
    (chosen : ∀ v, G.degree v = 3 → G.ProtoEnds v) {e f : G.EdgeCopy} (hef : e ≠ f)
    {p : ℝ × ℝ} (hp : p ∈ support ((replaceVertices hD hO chosen).liftRoute e))
    (hq : p ∈ support ((replaceVertices hD hO chosen).liftRoute f)) :
    (replaceVertices hD hO chosen).IsSharedEndpoint e f p := by
  rw [liftRoute_replaceVertices, mem_support_replaceVertexEnds] at hp hq
  rcases hp with hp | ⟨b, hp⟩ <;> rcases hq with hq | ⟨c, hq⟩
  · exact False.elim
      (Set.disjoint_left.mp (hD.disjoint_clipped_routes hO hef (by decide) (by decide)) hp hq)
  · exact (hef (replacementAt_contact_core hD hO hG chosen ⟨f, c⟩ e hq hp).1.symm).elim
  · exact (hef (replacementAt_contact_core hD hO hG chosen ⟨e, b⟩ f hp hq).1).elim
  · let i : PeriodicGraph.Incidence G.EdgeCopy := ⟨e, b⟩
    let j : PeriodicGraph.Incidence G.EdgeCopy := ⟨f, c⟩
    have hij : i ≠ j := fun h => hef (congrArg PeriodicGraph.Incidence.edge h)
    obtain ⟨hv, hp⟩ := replacementAt_pair_contact hD hO hG chosen hij hp hq
    exact ⟨i.vertexCopy, i.vertexCopy_eq_endpoint, hv.symm ▸ j.vertexCopy_eq_endpoint,
      by rwa [liftPoint_replaceVertices]⟩

private theorem replaceVertices_avoidsVertices [DecidableEq V] {D : PeriodicDrawing G}
    (hD : D.IsPlanar) (hO : D.IsOrthogonal) (hG : G.IsWellFormed)
    (chosen : ∀ v, G.degree v = 3 → G.ProtoEnds v)
    (e : G.EdgeCopy) (v : PeriodicGraph.VertexCopy V d) (hv : v.vertex ∈ G.vertices)
    (hp : realPoint ((replaceVertices hD hO chosen).liftPoint v) ∈
      support ((replaceVertices hD hO chosen).liftRoute e)) : v = e.source ∨ v = e.target := by
  rw [liftPoint_replaceVertices, liftRoute_replaceVertices, mem_support_replaceVertexEnds] at hp
  rcases hp with hp | ⟨b, hp⟩
  · exact False.elim (hD.1.clipped_route_avoids_vertex hO e v hv (k := 32) (radius := 8)
      (by decide) (by decide)
      (by rwa [liftPoint_dilate]))
  · let j : PeriodicGraph.Incidence G.EdgeCopy := ⟨e, b⟩
    have hbox := replacementAt_in_box hD hO chosen j hp
    have hvbox : inPointBox (32 • D.liftPoint v) 8 (realPoint (32 • D.liftPoint v)) := by
      simp only [inPointBox, realPoint]
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩
    have heq := hD.1.liftPoint_injOn hv (j.vertex_mem hG)
      (eq_of_inPointBoxes (by decide : 2 * 8 < 32) hvbox hbox)
    exact heq.symm ▸ j.vertexCopy_eq_endpoint

private theorem replaceVertexEnds_simple [DecidableEq V] {D : PeriodicDrawing G}
    (hD : D.IsPlanar) (hO : D.IsOrthogonal) (hG : G.IsWellFormed)
    (chosen : ∀ v, G.degree v = 3 → G.ProtoEnds v) (e : G.EdgeCopy) :
    ∃ h : 2 ≤ (replaceVertexEnds hD hO chosen e).length,
      (toPolygonalRoute (replaceVertexEnds hD hO chosen e) h).IsSimple := by
  let src : PeriodicGraph.Incidence G.EdgeCopy := ⟨e, false⟩
  let dst : PeriodicGraph.Incidence G.EdgeCopy := ⟨e, true⟩
  let first := replacementAt hD hO chosen src
  let last := (replacementAt hD hO chosen dst).reverse
  let core := clipEnds 32 8 (D.liftRoute e)
  let x := 32 • D.liftPoint src.vertexCopy
  let y := x + 8 • D.exitDirection src
  let z := 32 • D.liftPoint dst.vertexCopy
  let w := z + 8 • D.exitDirection dst
  have hfirst : 2 ≤ first.length := replacementAt_length hD hO chosen src
  have hlast : 2 ≤ last.length := by
    simp only [last, List.length_reverse]
    exact replacementAt_length hD hO chosen dst
  have hlen := (hD.1.liftRoute_simple e).choose
  have hcore : 2 ≤ core.length := by simpa only [core, length_clipEnds] using hlen
  have hmid : 2 ≤ (first ++ core.tail).length := by simp only [List.length_append]; omega
  have htotal : 2 ≤ ((first ++ core.tail) ++ last.tail).length := by
    simp only [List.length_append] at hmid ⊢
    omega
  have ha : first.head? = some x := (replacementAt_endpoints hD hO chosen src).1
  obtain ⟨hb, hc, hd, he⟩ := replaceVertexEnds_joints hD hO chosen e
  have hf : last.getLast? = some z :=
    List.getLast?_reverse.trans (replacementAt_endpoints hD hO chosen dst).1
  have hscaled := (hD.1.dilate (by decide : (32 : ℕ) ≠ 0)).liftRoute_simple e
  rw [liftRoute_dilate] at hscaled
  obtain ⟨_, hS⟩ := hscaled
  obtain ⟨hcSimple, hcEnds⟩ := isSimple_and_start_ne_finish_clipEnds hlen (hO.lift e)
    (by decide : (0 : ℕ) < 8) (by decide : 2 * 8 < (32 : ℕ)) hS
  have hyw : y ≠ w := fun h => hcEnds ((start_toPolygonalRoute_of_head hcore hc).trans
    ((congrArg complexPoint h).trans (finish_toPolygonalRoute_of_last hcore hd).symm))
  have hxw : x ≠ w := by
    intro h
    have hv : src.vertexCopy.vertex ∈ G.vertices := (e.endpoints_mem hG).1
    apply hD.1.clipped_route_avoids_vertex hO e src.vertexCopy hv
      (k := 32) (radius := 8) (by decide) (by decide)
    rw [liftPoint_dilate]
    exact .inl ⟨w, List.mem_of_getLast? hd, congrArg realPoint h⟩
  have hleft : (toPolygonalRoute (first ++ core.tail) hmid).IsSimple :=
    isSimple_toPolygonalRoute_join hfirst hcore
      (isSimple_toPolygonalRoute (replacementAt_simple hD hO chosen src) hfirst)
      hcSimple ha hb hc hd (D.vertex_ne_replacement_port src) hyw
      (fun _ hp hq => .inl (replacementAt_contact_core hD hO hG chosen src e hp hq).2)
  refine ⟨htotal, isSimple_toPolygonalRoute_join hmid hlast hleft
    (isSimple_toPolygonalRoute ((isSimple_reverse_iff _).mpr
      (replacementAt_simple hD hO chosen dst)) hlast) ?_ ((last_join hb hc).trans hd) he hf
    hxw (D.vertex_ne_replacement_port dst).symm ?_⟩
  · simp only [List.head?_append, ha, Option.some_or]
  · intro p hp hq
    rw [support_join hb hc, Set.mem_union] at hp
    rw [support_reverse] at hq
    rcases hp with hp | hp
    · have hne : src ≠ dst := fun h =>
        Bool.false_ne_true (congrArg PeriodicGraph.Incidence.atTarget h)
      obtain ⟨hCenters, hp⟩ := replacementAt_pair_contact hD hO hG chosen hne hp hq
      exact .inr ⟨hp, (congrArg (fun v => realPoint (32 • D.liftPoint v)) hCenters) ▸ hp⟩
    · exact .inl (replacementAt_contact_core hD hO hG chosen dst e hq hp).2

private theorem replacementAt_in_cell [DecidableEq V] {D : PeriodicDrawing G}
    (hD : D.IsPlanar) (hO : D.IsOrthogonal) (hG : G.IsWellFormed)
    (chosen : ∀ v, G.degree v = 3 → G.ProtoEnds v)
    (i : PeriodicGraph.Incidence G.EdgeCopy) {p : ℝ × ℝ}
    (hp : p ∈ support (replacementAt hD hO chosen i)) :
    p ∈ (D.dilate 32).cellBox i.vertexCopy.cell := by
  have hint := hD.1.interior i.vertexCopy.vertex (i.vertex_mem hG)
  have hbox := replacementAt_in_box hD hO chosen i hp
  have hx : (1 : ℤ) ≤ (D.vertexPosition i.vertexCopy.vertex).1 := by omega
  have hy : (1 : ℤ) ≤ (D.vertexPosition i.vertexCopy.vertex).2 := by omega
  have hX : (D.vertexPosition i.vertexCopy.vertex).1 + 1 ≤ (D.gridSize : ℤ) := by omega
  have hY : (D.vertexPosition i.vertexCopy.vertex).2 + 1 ≤ (D.gridSize : ℤ) := by omega
  have x : (1 : ℝ) ≤ (D.vertexPosition i.vertexCopy.vertex).1 := by exact_mod_cast hx
  have y : (1 : ℝ) ≤ (D.vertexPosition i.vertexCopy.vertex).2 := by exact_mod_cast hy
  have X : ((D.vertexPosition i.vertexCopy.vertex).1 : ℝ) + 1 ≤ D.gridSize := by exact_mod_cast hX
  have Y : ((D.vertexPosition i.vertexCopy.vertex).2 : ℝ) + 1 ≤ D.gridSize := by exact_mod_cast hY
  rw [← liftPoint_dilate, liftPoint] at hbox
  simp only [cellBox, Set.mem_ofPred_eq, realPoint, dilate, Nat.cast_mul] at ⊢
  simp only [inPointBox, dilate, Prod.fst_add, Prod.snd_add, Int.cast_add, Prod.smul_fst,
    Prod.smul_snd, Int.nsmul_eq_mul, Int.cast_mul] at hbox
  norm_num at hbox ⊢
  exact ⟨by linarith only [x, hbox.1], by linarith only [X, hbox.2.1],
    by linarith only [y, hbox.2.2.1], by linarith only [Y, hbox.2.2.2]⟩

/-- The normalized routes preserve locality at both period seams. -/
theorem isLocal_replaceVertices [DecidableEq V] {D : PeriodicDrawing G}
    (hD : D.IsPlanar) (hO : D.IsOrthogonal) (hG : G.IsWellFormed)
    (chosen : ∀ v, G.degree v = 3 → G.ProtoEnds v) (hlocal : D.IsLocal) :
    (replaceVertices hD hO chosen).IsLocal := by
  refine (isLocal_iff_lift _).mpr ⟨hlocal.1, ?_⟩
  intro e p hp
  have cells (z : Fin d → ℤ) :
      (replaceVertices hD hO chosen).cellBox z = (D.dilate 32).cellBox z := by
    rw [cellBox, cellBox, cellOffset_eq_of_gridSize_eq
      (D := replaceVertices hD hO chosen) (D' := D.dilate 32) rfl]
    rfl
  rw [cells, cells]
  rw [liftRoute_replaceVertices, mem_support_replaceVertexEnds] at hp
  rcases hp with hp | ⟨b, hp⟩
  · have hsubset := support_clipEnds_subset (hO.lift e) (by decide : 2 * 8 < (32 : ℕ))
    exact (isLocal_iff_lift _).mp (hlocal.dilate 32) |>.2 e
      (by rw [liftRoute_dilate]; exact hsubset hp)
  · have hm := replacementAt_in_cell hD hO hG chosen ⟨e, b⟩ hp
    cases b
    · exact .inl hm
    · exact .inr hm

/-- The degree-three replacement preserves a planar drawing of the same periodic graph,
including the simplicity of individual loops. -/
theorem isPlanar_replaceVertices [DecidableEq V] {D : PeriodicDrawing G}
    (hD : D.IsPlanar) (hO : D.IsOrthogonal) (hG : G.IsWellFormed)
    (chosen : ∀ v, G.degree v = 3 → G.ProtoEnds v) :
    (replaceVertices hD hO chosen).IsPlanar := by
  have hd := hD.1.dilate (by decide : (32 : ℕ) ≠ 0)
  refine ⟨{ dimension := hd.dimension
            gridSize_pos := hd.gridSize_pos
            injective := hd.injective
            interior := hd.interior
            endpoints := hasEndpoints_replaceVertices hD hO chosen
            simple := fun e => replaceVertexEnds_simple hD hO hG chosen ⟨e, 0⟩
            avoidsVertices := replaceVertices_avoidsVertices hD hO hG chosen }, ?_⟩
  intro e f hef p hp hq
  exact replaceVertices_isSharedEndpoint hD hO hG chosen hef hp hq

/-- Degree-three vertex normalization [Tromino2025, Lemma 2.3]. The period and integer
placements grow by a factor of 32, preserving the rational placements. At every degree-three
vertex, the selected protoedge end goes west and the other two go north and east. The same
construction also works in drawings with vertices of degree four, and it preserves locality. -/
theorem exists_degreeThree_normalization [DecidableEq V] {D : PeriodicDrawing G}
    (hD : D.IsPlanar) (hO : D.IsOrthogonal) (hG : G.IsWellFormed)
    (chosen : ∀ v, G.degree v = 3 → G.ProtoEnds v) :
    ∃ N : PeriodicDrawing G, N.IsPlanar ∧ N.IsOrthogonal ∧
      N.gridSize = 32 * D.gridSize ∧ N.vertexPosition = (32 • D.vertexPosition) ∧
      (D.IsLocal → N.IsLocal) ∧
      (∀ v : PeriodicGraph.VertexCopy V d, G.degree v.vertex = 3 →
        N.exitDirection '' {i | i.vertexCopy = v} = Set.range Layout.portStep) ∧
      ∀ v (hv : G.degree v = 3) z,
        N.exitDirection (G.liftIncidence (chosen v hv).val z) = (-1, 0) :=
  ⟨replaceVertices hD hO chosen, isPlanar_replaceVertices hD hO hG chosen,
    isOrthogonal_replaceVertices hD hO chosen, rfl, rfl, isLocal_replaceVertices hD hO hG chosen,
    exitDirections_replaceVertices hD hO chosen,
    exitDirection_replaceVertices_selected hD hO chosen⟩

end Cslib.Orthogonal.PeriodicDrawing
