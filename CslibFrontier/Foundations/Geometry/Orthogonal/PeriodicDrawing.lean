/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Combinatorics.PeriodicGraph
public import CslibFrontier.Foundations.Geometry.Orthogonal.Macrocell
public import CslibFrontier.Foundations.Geometry.Orthogonal.Polygonal
public import Mathlib.Data.Finset.Defs
import Mathlib.Tactic.Linarith

/-!
# Polygonal drawings of periodic graphs

A positive integer grid size represents the length of one period in integer coordinates.
Protovertices lie inside the base square. Each protoedge is stored once, with its source in
the base square and its target shifted by the protoedge offset. In dimension one the lattice
has only a horizontal period. In dimension two it has horizontal and vertical periods.

The lift translates both the route and its endpoint placements. Locality is checked on the
finitely many protoedges, and `isLocal_iff_lift` shows this is equivalent to locality in the
infinite drawing. Drawn loops can close at their endpoints by using polygonal simplicity.
-/

public section

namespace Cslib.Orthogonal

/-- Integer grid data for drawing the edge and vertex orbits of a periodic graph in the plane. -/
structure PeriodicDrawing {V : Type*} {d : ℕ} (G : PeriodicGraph V d) where
  /-- The side length of each period square in integer coordinates. -/
  gridSize : ℕ
  /-- A base position for each protovertex. Only listed protovertices are drawn. -/
  vertexPosition : V → Point
  /-- The polygonal route for each protoedge, starting in the base period square. -/
  protoRoute : Fin G.edges.length → Route

namespace PeriodicDrawing

variable {V : Type*} {d : ℕ} {G : PeriodicGraph V d} (D : PeriodicDrawing G)

private def coordinate (z : Fin d → ℤ) (i : ℕ) : ℤ :=
  if hi : i < d then z ⟨i, hi⟩ else 0

private theorem coordinate_zero (i : ℕ) : coordinate (0 : Fin d → ℤ) i = 0 := by
  unfold coordinate
  split <;> rfl

private theorem coordinate_add (z w : Fin d → ℤ) (i : ℕ) :
    coordinate (z + w) i = coordinate z i + coordinate w i := by
  by_cases hi : i < d
  · simp only [coordinate, hi, ↓reduceDIte, Pi.add_apply]
  · simp only [coordinate, hi, ↓reduceDIte, add_zero]

/-- The lower-left corner of a cell. A missing coordinate of the period vector is zero. -/
def cellOffset (z : Fin d → ℤ) : Point :=
  ((D.gridSize : ℤ) * coordinate z 0, (D.gridSize : ℤ) * coordinate z 1)

@[simp] theorem cellOffset_zero : D.cellOffset 0 = 0 := by
  simp [cellOffset, coordinate_zero, Prod.zero_eq_mk]

/-- Cell offsets add under composition of lattice shifts. -/
theorem cellOffset_add (z w : Fin d → ℤ) :
    D.cellOffset (z + w) = D.cellOffset z + D.cellOffset w := by
  simp only [cellOffset, coordinate_add, mul_add, Prod.mk_add_mk]

/-- One-dimensional cells translate only along the horizontal axis. -/
theorem cellOffset_one {H : PeriodicGraph V 1} (D : PeriodicDrawing H) (z : Fin 1 → ℤ) :
    D.cellOffset z = ((D.gridSize : ℤ) * z 0, 0) := by
  simp [cellOffset, coordinate]

/-- In two dimensions, each cell coordinate counts periods along one coordinate axis. -/
theorem cellOffset_two {H : PeriodicGraph V 2} (D : PeriodicDrawing H) (z : Fin 2 → ℤ) :
    D.cellOffset z = ((D.gridSize : ℤ) * z 0, (D.gridSize : ℤ) * z 1) := by
  simp [cellOffset, coordinate]

/-- Position of a vertex in the lifted drawing. -/
@[expose] def liftPoint (v : PeriodicGraph.VertexCopy V d) : Point :=
  D.vertexPosition v.vertex + D.cellOffset v.cell

/-- Route of an edge in the lifted drawing. -/
@[expose] def liftRoute (e : G.EdgeCopy) : Route :=
  translate (D.cellOffset e.cell) (D.protoRoute e.index)

/-- One period shift translates a vertex placement by the corresponding grid vector. -/
theorem liftPoint_translate (v : PeriodicGraph.VertexCopy V d) (z : Fin d → ℤ) :
    D.liftPoint (v.translate z) = D.liftPoint v + D.cellOffset z := by
  simp only [liftPoint, PeriodicGraph.VertexCopy.translate, cellOffset_add, add_assoc]

/-- Changing the cell of an edge translates its entire route. -/
theorem liftRoute_translate (e : G.EdgeCopy) (z : Fin d → ℤ) :
    D.liftRoute (e.translate z) = translate (D.cellOffset z) (D.liftRoute e) := by
  simp only [liftRoute, PeriodicGraph.EdgeCopy.translate, cellOffset_add,
    translate, List.map_map, Function.comp_def, add_assoc]

/-- A protoedge route reaches the placements of its own source and target. -/
@[expose] def HasEndpoints : Prop :=
  ∀ i : Fin G.edges.length,
    (D.protoRoute i).head? = some (D.vertexPosition G.edges[i].source) ∧
    (D.protoRoute i).getLast? =
      some (D.vertexPosition G.edges[i].target + D.cellOffset G.edges[i].offset)

/-- Endpoint checks on all protoedges give the correct endpoints in every translated lift. -/
theorem liftRoute_endpoints (hD : D.HasEndpoints) (e : G.EdgeCopy) :
    (D.liftRoute e).head? = some (D.liftPoint e.source) ∧
    (D.liftRoute e).getLast? = some (D.liftPoint e.target) := by
  have h := hD e.index
  simp only [liftRoute, translate, List.head?_map, List.getLast?_map, h.1, h.2, Option.map_some,
    liftPoint, PeriodicGraph.EdgeCopy.source, PeriodicGraph.EdgeCopy.target, cellOffset_add,
    add_assoc, true_and]
  rw [add_comm (D.cellOffset G.edges[e.index].offset) (D.cellOffset e.cell)]

/-- The closed square of a cell in real coordinates, including its seams. -/
@[expose] def cellBox (z : Fin d → ℤ) : Set (ℝ × ℝ) :=
  {p | (realPoint (D.cellOffset z)).1 ≤ p.1 ∧
    p.1 ≤ (realPoint (D.cellOffset z)).1 + D.gridSize ∧
    (realPoint (D.cellOffset z)).2 ≤ p.2 ∧
    p.2 ≤ (realPoint (D.cellOffset z)).2 + D.gridSize}

private theorem mem_cellBox_add_iff (z w : Fin d → ℤ) (p : ℝ × ℝ) :
    p + realPoint (D.cellOffset w) ∈ D.cellBox (z + w) ↔ p ∈ D.cellBox z := by
  simp only [cellBox, Set.mem_ofPred_eq, cellOffset_add, realPoint_add, Prod.fst_add,
    Prod.snd_add, add_right_comm _ _ (D.gridSize : ℝ), add_le_add_iff_right]

/-- Each protoedge of a local graph stays within its two endpoint cells. -/
@[expose] def IsLocal : Prop :=
  G.IsLocal ∧ ∀ i : Fin G.edges.length,
    support (D.protoRoute i) ⊆ D.cellBox 0 ∪ D.cellBox G.edges[i].offset

/-- The finite definition of drawing locality controls every lifted edge, including at seams. -/
theorem isLocal_iff_lift :
    D.IsLocal ↔
      G.IsLocal ∧ ∀ e : G.EdgeCopy,
        support (D.liftRoute e) ⊆ D.cellBox e.source.cell ∪ D.cellBox e.target.cell := by
  refine ⟨fun h => ⟨h.1, ?_⟩, fun h => ⟨h.1, ?_⟩⟩
  · intro e p hp
    rw [liftRoute, support_translate] at hp
    obtain ⟨q, hq, rfl⟩ := hp
    rcases h.2 e.index hq with hq | hq
    · exact Or.inl (by
        simpa only [PeriodicGraph.EdgeCopy.source, zero_add] using
          (D.mem_cellBox_add_iff 0 e.cell q).2 hq)
    · exact Or.inr (by
        simpa only [PeriodicGraph.EdgeCopy.target, add_comm e.cell] using
          (D.mem_cellBox_add_iff G.edges[e.index].offset e.cell q).2 hq)
  · intro i p hp
    have hp' : p ∈ support (D.liftRoute ⟨i, 0⟩) := by simpa [liftRoute, translate] using hp
    simpa only [PeriodicGraph.EdgeCopy.source, PeriodicGraph.EdgeCopy.target, zero_add] using
      h.2 ⟨i, 0⟩ hp'

/-- A local drawing with two distinct points on a lifted route has positive grid size. -/
theorem IsLocal.gridSize_pos_of_mem_support_ne {D : PeriodicDrawing G} (hD : D.IsLocal)
    {e : G.EdgeCopy} {p q : ℝ × ℝ} (hp : p ∈ support (D.liftRoute e))
    (hq : q ∈ support (D.liftRoute e)) (hpq : p ≠ q) : 0 < D.gridSize := by
  by_contra! hs
  have hzero : D.gridSize = 0 := by omega
  have collapse (z : Fin d → ℤ) {x : ℝ × ℝ} (hx : x ∈ D.cellBox z) :
      x = realPoint (0, 0) := by
    have hz : D.cellOffset z = (0, 0) := by simp [cellOffset, hzero]
    simp only [cellBox, Set.mem_ofPred_eq, hz, hzero, Nat.cast_zero, add_zero] at hx
    exact Prod.ext (le_antisymm hx.2.1 hx.1) (le_antisymm hx.2.2.2 hx.2.2.1)
  have point_eq {x : ℝ × ℝ} (hx : x ∈ support (D.liftRoute e)) :
      x = realPoint (0, 0) :=
    ((D.isLocal_iff_lift.mp hD).2 e hx).elim (collapse _) (collapse _)
  exact hpq ((point_eq hp).trans (point_eq hq).symm)

/-- Every protoedge is drawn using proper axis-aligned segments. -/
@[expose] def IsOrthogonal : Prop := ∀ i, Orthogonal.IsOrthogonal (D.protoRoute i)

/-- An orthogonal protoedge drawing gives orthogonal routes throughout the lift. -/
theorem IsOrthogonal.lift {D : PeriodicDrawing G} (hD : D.IsOrthogonal) (e : G.EdgeCopy) :
    Orthogonal.IsOrthogonal (D.liftRoute e) :=
  (isOrthogonal_translate_iff ..).2 (hD e.index)

/-- A point shared by two routes is an actual shared endpoint if the edges share a vertex
copy placed at that point. -/
@[expose] def IsSharedEndpoint (e f : G.EdgeCopy) (p : ℝ × ℝ) : Prop :=
  ∃ v, (v = e.source ∨ v = e.target) ∧ (v = f.source ∨ v = f.target) ∧
    p = realPoint (D.liftPoint v)

/-- Shared endpoints are preserved by translating both edge copies. -/
theorem IsSharedEndpoint.translate {D : PeriodicDrawing G} {e f : G.EdgeCopy} {p : ℝ × ℝ}
    (h : D.IsSharedEndpoint e f p) (z : Fin d → ℤ) :
    D.IsSharedEndpoint (e.translate z) (f.translate z) (p + realPoint (D.cellOffset z)) := by
  obtain ⟨v, he, hf, rfl⟩ := h
  simp only [IsSharedEndpoint, PeriodicGraph.EdgeCopy.source_translate,
    PeriodicGraph.EdgeCopy.target_translate]
  refine ⟨v.translate z, he.imp (congrArg _) (congrArg _), hf.imp (congrArg _) (congrArg _), ?_⟩
  rw [liftPoint_translate, realPoint_add]

/-- Validity of a one- or two-dimensional periodic polygonal drawing, allowing closed loops. -/
structure IsDrawing : Prop where
  /-- Only one or two independent periods fit this plane model. -/
  dimension : d = 1 ∨ d = 2
  /-- The base cell has positive size. -/
  gridSize_pos : 0 < D.gridSize
  /-- Base placements of listed protovertices are injective. -/
  injective : Set.InjOn D.vertexPosition {v | v ∈ G.vertices}
  /-- Each protovertex is placed in the interior of the base square. -/
  interior : ∀ v ∈ G.vertices, 0 < (D.vertexPosition v).1 ∧
    (D.vertexPosition v).1 < D.gridSize ∧ 0 < (D.vertexPosition v).2 ∧
    (D.vertexPosition v).2 < D.gridSize
  /-- Each route has the endpoints specified by its protoedge. -/
  endpoints : D.HasEndpoints
  /-- Polygonal simplicity allows an edge to close only at its first and last point. -/
  simple : ∀ i, ∃ h : 2 ≤ (D.protoRoute i).length, (toPolygonalRoute (D.protoRoute i) h).IsSimple
  /-- Each lifted edge avoids all vertex copies other than its own endpoints. -/
  avoidsVertices : ∀ e : G.EdgeCopy, ∀ v : PeriodicGraph.VertexCopy V d, v.vertex ∈ G.vertices →
    realPoint (D.liftPoint v) ∈ support (D.liftRoute e) → v = e.source ∨ v = e.target

/-- Distinct listed vertex copies in a valid drawing have distinct positions in the lift,
including when their cells differ. -/
theorem IsDrawing.liftPoint_injOn {D : PeriodicDrawing G} (hD : D.IsDrawing) :
    Set.InjOn D.liftPoint {v | v.vertex ∈ G.vertices} := by
  intro u hu v hv he
  have hu' := hD.interior u.vertex hu
  have hv' := hD.interior v.vertex hv
  have hn : (0 : ℤ) < D.gridSize := by exact_mod_cast hD.gridSize_pos
  have separate {x y a b : ℤ} (hx : x < D.gridSize) (hy : 0 < y) (hab : a < b) :
      x + (D.gridSize : ℤ) * a < y + (D.gridSize : ℤ) * b := by
    have h := mul_le_mul_of_nonneg_left (show a + 1 ≤ b by omega) hn.le
    rw [mul_add, mul_one] at h
    omega
  have unique {x y a b : ℤ} (hx : 0 < x ∧ x < D.gridSize) (hy : 0 < y ∧ y < D.gridSize)
      (h : x + (D.gridSize : ℤ) * a = y + (D.gridSize : ℤ) * b) : a = b := by
    rcases lt_trichotomy a b with hlt | heq | hgt
    · exact ((separate hx.2 hy.1 hlt).ne h).elim
    · exact heq
    · exact ((separate hy.2 hx.1 hgt).ne h.symm).elim
  have hc (i : Fin d) : u.cell i = v.cell i := by
    have hi := i.isLt
    have hcoordU : coordinate u.cell i.val = u.cell i := by
      simp only [coordinate, hi, ↓reduceDIte]
    have hcoordV : coordinate v.cell i.val = v.cell i := by
      simp only [coordinate, hi, ↓reduceDIte]
    have hi' : i.val = 0 ∨ i.val = 1 := by rcases hD.dimension with h | h <;> omega
    rcases hi' with h | h
    · rw [h] at hcoordU hcoordV
      exact unique ⟨hu'.1, hu'.2.1⟩ ⟨hv'.1, hv'.2.1⟩ (by
        simpa only [liftPoint, cellOffset, Prod.fst_add, hcoordU, hcoordV] using
          congrArg Prod.fst he)
    · rw [h] at hcoordU hcoordV
      exact unique hu'.2.2 hv'.2.2 (by
        simpa only [liftPoint, cellOffset, Prod.snd_add, hcoordU, hcoordV] using
          congrArg Prod.snd he)
  have hcell : u.cell = v.cell := funext hc
  have hver : u.vertex = v.vertex :=
    hD.injective hu hv (add_right_cancel (by simpa only [liftPoint, hcell] using he))
  cases u
  cases v
  exact congrArg₂ PeriodicGraph.VertexCopy.mk hver hcell

/-- Different lifted edges can meet only at shared graph endpoints. -/
@[expose] def IsPlanar : Prop :=
  D.IsDrawing ∧ ∀ e f : G.EdgeCopy, e ≠ f →
    ∀ p ∈ support (D.liftRoute e), p ∈ support (D.liftRoute f) → D.IsSharedEndpoint e f p

private def planeCoordinate (p : ℝ × ℝ) (i : ℕ) : ℝ := if i = 0 then p.1 else p.2

private theorem cellBox_coord_bounds {z : Fin d → ℤ} {p : ℝ × ℝ} (hp : p ∈ D.cellBox z)
    (i : Fin d) (hi : i.val < 2) :
    (D.gridSize : ℝ) * z i ≤ planeCoordinate p i.val ∧
      planeCoordinate p i.val ≤ (D.gridSize : ℝ) * z i + D.gridSize := by
  have hc : coordinate z i.val = z i := by simp only [coordinate, i.isLt, ↓reduceDIte]
  obtain hi | hi : i.val = 0 ∨ i.val = 1 := by omega
  · rw [hi] at hc
    simpa only [cellOffset, realPoint, Int.cast_mul, Int.cast_natCast, hc, hi,
      planeCoordinate, ↓reduceIte] using And.intro hp.1 hp.2.1
  · rw [hi] at hc
    simpa only [cellOffset, realPoint, Int.cast_mul, Int.cast_natCast, hc, hi,
      planeCoordinate, Nat.one_ne_zero, ↓reduceIte] using And.intro hp.2.2.1 hp.2.2.2

private theorem liftRoute_coord_bounds (hD : D.IsLocal) {e : G.EdgeCopy} {p : ℝ × ℝ}
    (hp : p ∈ support (D.liftRoute e)) (i : Fin d) (hi : i.val < 2) :
    (D.gridSize : ℝ) * e.cell i - D.gridSize ≤ planeCoordinate p i.val ∧
      planeCoordinate p i.val ≤ (D.gridSize : ℝ) * e.cell i + 2 * D.gridSize := by
  have hsize : (0 : ℝ) ≤ D.gridSize := Nat.cast_nonneg _
  rcases (D.isLocal_iff_lift.mp hD).2 e hp with hc | hc
  · have hb := D.cellBox_coord_bounds hc i hi
    change (D.gridSize : ℝ) * e.cell i ≤ _ ∧ _ ≤ (D.gridSize : ℝ) * e.cell i + _ at hb
    constructor <;> linarith only [hb.1, hb.2, hsize]
  · let offset := G.edges[e.index].offset
    have hspan : (∑ j : Fin d, (offset j).natAbs) ≤ 1 :=
      hD.1 _ (List.getElem_mem e.index.isLt)
    have habs : (offset i).natAbs ≤ 1 :=
      (Finset.single_le_sum (f := fun j => (offset j).natAbs)
        (fun j _ => Nat.zero_le (offset j).natAbs) (Finset.mem_univ i)).trans hspan
    have hlo : (-1 : ℝ) ≤ offset i := by exact_mod_cast (show (-1 : ℤ) ≤ offset i by omega)
    have hhi : (offset i : ℝ) ≤ 1 := by exact_mod_cast (show offset i ≤ (1 : ℤ) by omega)
    have hb := D.cellBox_coord_bounds hc i hi
    change (D.gridSize : ℝ) * ((e.cell i + offset i : ℤ) : ℝ) ≤ _ ∧
      _ ≤ (D.gridSize : ℝ) * ((e.cell i + offset i : ℤ) : ℝ) + _ at hb
    push_cast at hb
    have hlow := mul_le_mul_of_nonneg_left hlo hsize
    have hhigh := mul_le_mul_of_nonneg_left hhi hsize
    constructor <;> linarith only [hb.1, hb.2, hlow, hhigh]

private theorem offset_natAbs_le_three_of_intersect (hD : D.IsLocal) (hd : d ≤ 2)
    (hsize : 0 < D.gridSize) {e f : G.EdgeCopy} {p : ℝ × ℝ}
    (he : p ∈ support (D.liftRoute e)) (hf : p ∈ support (D.liftRoute f)) (i : Fin d) :
    (f.cell i - e.cell i).natAbs ≤ 3 := by
  have hi := i.isLt.trans_le hd
  have hb₁ := D.liftRoute_coord_bounds hD he i hi
  have hb₂ := D.liftRoute_coord_bounds hD hf i hi
  have hsize' : (0 : ℝ) < D.gridSize := Nat.cast_pos.mpr hsize
  have hlo : (D.gridSize : ℝ) * (-3) ≤ (D.gridSize : ℝ) * (f.cell i - e.cell i) := by
    linarith only [hb₁.1, hb₂.2]
  have hhi : (D.gridSize : ℝ) * (f.cell i - e.cell i) ≤ (D.gridSize : ℝ) * 3 := by
    linarith only [hb₁.2, hb₂.1]
  have hl : (-3 : ℤ) ≤ f.cell i - e.cell i := by
    exact_mod_cast le_of_mul_le_mul_left hlo hsize'
  have hu : f.cell i - e.cell i ≤ (3 : ℤ) := by
    exact_mod_cast le_of_mul_le_mul_left hhi hsize'
  omega

/-- All relative cell vectors that can support contacts between two local edge routes. -/
def contactOffsets (d : ℕ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset fun _ => Finset.Icc (-3 : ℤ) 3

/-- The contact offsets form the integer box of coordinate radius three. -/
theorem mem_contactOffsets_iff {z : Fin d → ℤ} :
    z ∈ contactOffsets d ↔ ∀ k, (z k).natAbs ≤ 3 := by
  simp only [contactOffsets, Fintype.mem_piFinset, Finset.mem_Icc]
  exact forall_congr' fun _ => by omega

/-- If two lifted edges of a local drawing intersect, the difference of their source cells
occurs in the finite contact box. The box includes contacts on the period seams. -/
theorem offset_mem_contactOffsets_of_intersect (hD : D.IsLocal) (hd : d ≤ 2)
    (hsize : 0 < D.gridSize) {e f : G.EdgeCopy} {p : ℝ × ℝ}
    (he : p ∈ support (D.liftRoute e)) (hf : p ∈ support (D.liftRoute f)) :
    f.cell - e.cell ∈ contactOffsets d :=
  mem_contactOffsets_iff.mpr (D.offset_natAbs_le_three_of_intersect hD hd hsize he hf)

/-- For a valid local drawing, plane contacts need only be checked between a protoedge
in the base cell and copies with every relative cell coordinate in `[-3, 3]`. -/
theorem isPlanar_iff_bounded_contacts (hD : D.IsDrawing) (hlocal : D.IsLocal) :
    D.IsPlanar ↔ ∀ i j : Fin G.edges.length, ∀ z ∈ contactOffsets d,
      (⟨i, 0⟩ : G.EdgeCopy) ≠ ⟨j, z⟩ →
      ∀ p ∈ support (D.liftRoute ⟨i, 0⟩), p ∈ support (D.liftRoute ⟨j, z⟩) →
        D.IsSharedEndpoint ⟨i, 0⟩ ⟨j, z⟩ p := by
  refine ⟨fun h i j z _ => h.2 ⟨i, 0⟩ ⟨j, z⟩, fun h => ⟨hD, ?_⟩⟩
  intro e f hef p he hf
  let z := f.cell - e.cell
  have hz : z ∈ contactOffsets d :=
    D.offset_mem_contactOffsets_of_intersect hlocal (by rcases hD.dimension with h | h <;> omega)
      hD.gridSize_pos he hf
  have hes : (⟨e.index, 0⟩ : G.EdgeCopy).translate e.cell = e := by
    cases e
    simp [PeriodicGraph.EdgeCopy.translate]
  have hfs : (⟨f.index, z⟩ : G.EdgeCopy).translate e.cell = f := by
    cases f
    simp [PeriodicGraph.EdgeCopy.translate, z]
  have hn : (⟨e.index, 0⟩ : G.EdgeCopy) ≠ ⟨f.index, z⟩ := fun h' =>
    hef (hes.symm.trans ((congrArg (PeriodicGraph.EdgeCopy.translate e.cell) h').trans hfs))
  let q := p - realPoint (D.cellOffset e.cell)
  have hq : q + realPoint (D.cellOffset e.cell) = p := sub_add_cancel _ _
  have hs (g : G.EdgeCopy) (hg : p ∈ support (D.liftRoute (g.translate e.cell))) :
      q ∈ support (D.liftRoute g) := by
    rw [D.liftRoute_translate, ← hq] at hg
    exact (mem_support_translate_iff ..).mp hg
  have hqEnd := h e.index f.index z hz hn q
    (hs _ (by simpa only [hes] using he)) (hs _ (by simpa only [hfs] using hf))
  simpa only [hes, hfs, hq] using hqEnd.translate e.cell

private def seamGraph : PeriodicGraph Unit 1 := ⟨[()], [⟨(), (), fun _ => 1⟩]⟩

private def seamDrawing : PeriodicDrawing seamGraph :=
  ⟨3, fun _ => (1, 1), fun _ => [(1, 1), (4, 1)]⟩

private theorem seam_edge (i : Fin seamGraph.edges.length) :
    seamGraph.edges[i.val] = ⟨(), (), fun _ => 1⟩ := by
  have hi : i = ⟨0, by decide⟩ := Fin.ext (Nat.lt_one_iff.mp i.isLt)
  rw [hi]
  rfl

private example : seamDrawing.IsDrawing := by
  refine ⟨Or.inl rfl, by decide, fun a _ b _ _ => Subsingleton.elim a b, ?_, ?_, ?_, ?_⟩
  · intro _ _
    exact (by decide : (0 : ℤ) < 1 ∧ (1 : ℤ) < 3 ∧ (0 : ℤ) < 1 ∧ (1 : ℤ) < 3)
  · intro i
    have hi := seam_edge i
    simp [seamDrawing, cellOffset_one, hi]
  · intro i
    have hs : IsSimple ([(1, 1), (4, 1)] : Route) := by
      refine ⟨by decide, fun a ha b hb h => ?_⟩
      exact (h ((List.mem_singleton.mp ha).trans (List.mem_singleton.mp hb).symm)).elim
    exact ⟨(by decide : 2 ≤ ([(1, 1), (4, 1)] : Route).length),
      isSimple_toPolygonalRoute hs (by decide)⟩
  · rintro ⟨i, c⟩ ⟨⟨⟩, z⟩ _ hp
    have hcell : z 0 = c 0 ∨ z 0 = c 0 + 1 := by
      simp only [liftPoint, liftRoute, cellOffset_one, seamDrawing, Orthogonal.translate,
        List.map_cons, List.map_nil, Prod.mk_add_mk, add_zero, mem_support_pair] at hp
      have hx := (realPoint_mem_segment_iff (a := (1 + 3 * c 0, 1))
        (b := (4 + 3 * c 0, 1)) (Or.inr rfl)).mp hp
      omega
    rcases hcell with h | h
    · left
      change (⟨(), z⟩ : PeriodicGraph.VertexCopy Unit 1) = ⟨seamGraph.edges[i.val].source, c⟩
      rw [seam_edge i]
      exact congrArg (PeriodicGraph.VertexCopy.mk ()) (funext fun j => by
        simpa only [Fin.eq_zero j] using h)
    · right
      change (⟨(), z⟩ : PeriodicGraph.VertexCopy Unit 1) =
        ⟨seamGraph.edges[i.val].target, c + seamGraph.edges[i.val].offset⟩
      rw [seam_edge i]
      exact congrArg (PeriodicGraph.VertexCopy.mk ()) (funext fun j => by
        simpa only [Fin.eq_zero j, Pi.add_apply] using h)

private example :
    (seamDrawing.liftRoute ⟨⟨0, by decide⟩, fun _ => 1⟩).getLast? = some (7, 1) := by
  decide

end PeriodicDrawing

end Cslib.Orthogonal
