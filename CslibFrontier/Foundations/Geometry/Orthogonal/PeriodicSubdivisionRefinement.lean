/-
Copyright (c) 2026 lean-trominoes contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean-trominoes contributors, Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Geometry.Orthogonal.PeriodicSubdivisionFans
import CslibFrontier.Foundations.Geometry.Orthogonal.Clearance
import CslibFrontier.Foundations.Geometry.Orthogonal.SegmentClearance

/-!
# Assembling orthogonal routes for the periodic bend subdivision

Join each raster core to the two fans of its incidences. In a planar local drawing,
the two fan pieces and the core meet at their prescribed joins. Routes of distinct
lifted edges meet only at their shared vertices.

Adapted from the route assembly in the lean-trominoes companion at revision
`96661a4d0aec857da619478f5f6ac0e3b4011f9c`.
-/

public section

namespace Cslib.Orthogonal.PeriodicDrawing

variable {V : Type*} {d : ℕ} {G : PeriodicGraph V d} [DecidableEq V]

/-- Join the source fan, raster core, and reversed target fan of a lifted subdivision edge. -/
@[expose] def bendSubdivisionRefinementRoute (D : PeriodicDrawing G) (hG : G.IsWellFormed)
    (hd : D.bendSubdivisionGraph.DegreeAtMost 4) (k m : ℕ) (e : D.bendSubdivisionGraph.EdgeCopy) :
    Route :=
  (D.bendSubdivisionLiftedFan hG hd k m ⟨e, false⟩ ++
    (D.bendSubdivisionRasterCore hG hd k m e).tail) ++
      (D.bendSubdivisionLiftedFan hG hd k m ⟨e, true⟩).reverse.tail

/-- The assembled route joins the scaled source and target of the subdivision edge. -/
theorem bendSubdivisionRefinementRoute_endpoints (D : PeriodicDrawing G) (hG : G.IsWellFormed)
    (hd : D.bendSubdivisionGraph.DegreeAtMost 4) (k m : ℕ) (e : D.bendSubdivisionGraph.EdgeCopy) :
    (D.bendSubdivisionRefinementRoute hG hd k m e).head? =
      some ((m * k) • D.bendSubdivisionDrawing.liftPoint e.source) ∧
    (D.bendSubdivisionRefinementRoute hG hd k m e).getLast? =
      some ((m * k) • D.bendSubdivisionDrawing.liftPoint e.target) := by
  obtain ⟨hh, hs⟩ := D.bendSubdivisionLiftedFan_endpoints hG hd k m ⟨e, false⟩
  obtain ⟨hl, ht⟩ := D.bendSubdivisionLiftedFan_endpoints hG hd k m ⟨e, true⟩
  obtain ⟨hca, hcb⟩ := D.bendSubdivisionRasterCore_endpoints hG hd k m e
  have hth := List.head?_reverse.trans ht
  unfold bendSubdivisionRefinementRoute
  constructor
  · simp only [List.head?_append, hh, Option.some_or]
    rfl
  · rw [last_join ((last_join hs hca).trans hcb) hth, List.getLast?_reverse]
    exact hl

/-- The continuous support of the assembled route is the union of its three pieces. -/
theorem support_bendSubdivisionRefinementRoute (D : PeriodicDrawing G) (hG : G.IsWellFormed)
    (hd : D.bendSubdivisionGraph.DegreeAtMost 4) (k m : ℕ)
    (e : D.bendSubdivisionGraph.EdgeCopy) :
    support (D.bendSubdivisionRefinementRoute hG hd k m e) =
      support (D.bendSubdivisionLiftedFan hG hd k m ⟨e, false⟩) ∪
        support (D.bendSubdivisionRasterCore hG hd k m e) ∪
        support (D.bendSubdivisionLiftedFan hG hd k m ⟨e, true⟩) := by
  have hs := (D.bendSubdivisionLiftedFan_endpoints hG hd k m ⟨e, false⟩).2
  have ht := List.head?_reverse.trans (D.bendSubdivisionLiftedFan_endpoints hG hd k m ⟨e, true⟩).2
  obtain ⟨hca, hcb⟩ := D.bendSubdivisionRasterCore_endpoints hG hd k m e
  rw [bendSubdivisionRefinementRoute, support_join ((last_join hs hca).trans hcb) ht,
    support_join hs hca, support_reverse]

/-- The assembly commutes with period translation. -/
theorem bendSubdivisionRefinementRoute_translate (D : PeriodicDrawing G) (hG : G.IsWellFormed)
    (hd : D.bendSubdivisionGraph.DegreeAtMost 4) (k m : ℕ)
    (e : D.bendSubdivisionGraph.EdgeCopy) (z : Fin d → ℤ) :
    D.bendSubdivisionRefinementRoute hG hd k m (e.translate z) =
      translate ((m * k) • D.bendSubdivisionDrawing.cellOffset z)
        (D.bendSubdivisionRefinementRoute hG hd k m e) := by
  let s : PeriodicGraph.Incidence D.bendSubdivisionGraph.EdgeCopy := ⟨e, false⟩
  let t : PeriodicGraph.Incidence D.bendSubdivisionGraph.EdgeCopy := ⟨e, true⟩
  unfold bendSubdivisionRefinementRoute
  change (D.bendSubdivisionLiftedFan hG hd k m (s.translate z) ++
    (D.bendSubdivisionRasterCore hG hd k m (e.translate z)).tail) ++
      (D.bendSubdivisionLiftedFan hG hd k m (t.translate z)).reverse.tail = _
  rw [D.bendSubdivisionLiftedFan_translate, D.bendSubdivisionRasterCore_translate,
    D.bendSubdivisionLiftedFan_translate]
  simp only [translate, List.map_append, List.map_tail, List.map_reverse, s, t]

/-- Assembly preserves orthogonality of the two fans and the raster core. -/
theorem bendSubdivisionRefinementRoute_orthogonal (D : PeriodicDrawing G) (hG : G.IsWellFormed)
    (hd : D.bendSubdivisionGraph.DegreeAtMost 4) (k : ℕ) {m : ℕ} (hm : m ≠ 0)
    (e : D.bendSubdivisionGraph.EdgeCopy) :
    Orthogonal.IsOrthogonal (D.bendSubdivisionRefinementRoute hG hd k m e) := by
  have hs := (D.bendSubdivisionLiftedFan_endpoints hG hd k m ⟨e, false⟩).2
  have ht := List.head?_reverse.trans (D.bendSubdivisionLiftedFan_endpoints hG hd k m ⟨e, true⟩).2
  obtain ⟨hca, hcb⟩ := D.bendSubdivisionRasterCore_endpoints hG hd k m e
  have hc : Orthogonal.IsOrthogonal (D.bendSubdivisionRasterCore hG hd k m e) :=
    fun _ he => axisAligned_of_length_eq_one (rasterSegmentWithHorizontalEnds_unit he)
  exact isOrthogonal_join ((last_join hs hca).trans hcb) ht
    (isOrthogonal_join hs hca (D.bendSubdivisionLiftedFan_orthogonal hG hd k hm ⟨e, false⟩) hc)
    ((isOrthogonal_reverse_iff _).2 (D.bendSubdivisionLiftedFan_orthogonal hG hd k hm ⟨e, true⟩))

/-- The assembled route is simple when its fans and core have room to meet only at the
two designated anchors. -/
theorem bendSubdivisionRefinementRoute_simple {D : PeriodicDrawing G} (hD : D.IsPlanar)
    (hG : G.IsWellFormed) (hd : D.bendSubdivisionGraph.DegreeAtMost 4)
    {k m : ℕ} (hk : 20 < k) (hm : 0 < m) (e : D.bendSubdivisionGraph.EdgeCopy) :
    IsSimple (D.bendSubdivisionRefinementRoute hG hd k m e) := by
  let F := D.bendSubdivisionLiftedFan hG hd k m ⟨e, false⟩
  let C := D.bendSubdivisionRasterCore hG hd k m e
  let T := D.bendSubdivisionLiftedFan hG hd k m ⟨e, true⟩
  have hs := (D.bendSubdivisionLiftedFan_endpoints hG hd k m ⟨e, false⟩).2
  have ht := List.head?_reverse.trans (D.bendSubdivisionLiftedFan_endpoints hG hd k m ⟨e, true⟩).2
  obtain ⟨hca, hcb⟩ := D.bendSubdivisionRasterCore_endpoints hG hd k m e
  have hF : IsSimple F := D.bendSubdivisionLiftedFan_simple hG hd k hm.ne' ⟨e, false⟩
  have hC : IsSimple C := rasterSegmentWithHorizontalEnds_simple ..
  have hT : IsSimple T.reverse := (isSimple_reverse_iff T).2
    (D.bendSubdivisionLiftedFan_simple hG hd k hm.ne' ⟨e, true⟩)
  have hne : e.source ≠ e.target := fun he =>
    bendSubdivisionDrawing_liftPoint_ne hD.1 e (congrArg D.bendSubdivisionDrawing.liftPoint he)
  have hf : Disjoint (support F) (support T) :=
    bendSubdivisionLiftedFan_disjoint hD hG hd hk hm hne
  have hk' : 20 ≤ k := hk.le
  have hFC := isSimple_join hs hca hF hC fun _ hp hq =>
    bendSubdivisionRasterCore_contactFan hD hG hd hk' false (i := ⟨e, false⟩) rfl hq hp
  refine isSimple_join ((last_join hs hca).trans hcb) ht hFC hT fun p hp hq => ?_
  change p ∈ support (F ++ C.tail) at hp
  change p ∈ support T.reverse at hq
  rw [support_join hs hca] at hp
  rw [support_reverse] at hq
  rcases hp with hp | hp
  · exact (Set.disjoint_left.mp hf hp hq).elim
  · exact bendSubdivisionRasterCore_contactFan hD hG hd hk' true (i := ⟨e, true⟩) rfl hp hq

/-- The periodic drawing obtained by storing the assembled routes in their base cells. -/
@[expose] def bendSubdivisionRefinement (D : PeriodicDrawing G) (hG : G.IsWellFormed)
    (hd : D.bendSubdivisionGraph.DegreeAtMost 4) (k m : ℕ) :
    PeriodicDrawing D.bendSubdivisionGraph :=
  { D.bendSubdivisionDrawing.dilate (m * k) with
    protoRoute := fun i => D.bendSubdivisionRefinementRoute hG hd k m ⟨i, 0⟩ }

/-- The assembled drawing has the scaled period of the original drawing. -/
theorem bendSubdivisionRefinement_gridSize (D : PeriodicDrawing G) (hG : G.IsWellFormed)
    (hd : D.bendSubdivisionGraph.DegreeAtMost 4) (k m : ℕ) :
    (D.bendSubdivisionRefinement hG hd k m).gridSize = (m * k) * D.gridSize := by
  simp only [bendSubdivisionRefinement, dilate, bendSubdivisionDrawing_gridSize]

private theorem cellOffset_bendSubdivisionRefinement (D : PeriodicDrawing G)
    (hG : G.IsWellFormed) (hd : D.bendSubdivisionGraph.DegreeAtMost 4) (k m : ℕ)
    (z : Fin d → ℤ) : (D.bendSubdivisionRefinement hG hd k m).cellOffset z =
      (m * k) • D.bendSubdivisionDrawing.cellOffset z :=
  (cellOffset_eq_of_gridSize_eq (D := D.bendSubdivisionRefinement hG hd k m)
    (D' := D.bendSubdivisionDrawing.dilate (m * k)) rfl z).trans
    (D.bendSubdivisionDrawing.cellOffset_dilate (m * k) z)

/-- The assembled periodic drawing has the scaled positions of the subdivision vertices. -/
theorem liftPoint_bendSubdivisionRefinement (D : PeriodicDrawing G) (hG : G.IsWellFormed)
    (hd : D.bendSubdivisionGraph.DegreeAtMost 4) (k m : ℕ)
    (v : PeriodicGraph.VertexCopy (V ⊕ Bend D) d) :
    (D.bendSubdivisionRefinement hG hd k m).liftPoint v =
      (m * k) • D.bendSubdivisionDrawing.liftPoint v := by
  rw [liftPoint, liftPoint, cellOffset_bendSubdivisionRefinement, smul_add]
  rfl

/-- Lifting a stored route gives the assembly made directly at that edge copy. -/
theorem liftRoute_bendSubdivisionRefinement (D : PeriodicDrawing G) (hG : G.IsWellFormed)
    (hd : D.bendSubdivisionGraph.DegreeAtMost 4) (k m : ℕ)
    (e : D.bendSubdivisionGraph.EdgeCopy) :
    (D.bendSubdivisionRefinement hG hd k m).liftRoute e =
      D.bendSubdivisionRefinementRoute hG hd k m e := by
  rw [liftRoute, cellOffset_bendSubdivisionRefinement]
  change translate ((m * k) • D.bendSubdivisionDrawing.cellOffset e.cell)
    (D.bendSubdivisionRefinementRoute hG hd k m ⟨e.index, 0⟩) = _
  rw [← D.bendSubdivisionRefinementRoute_translate]
  congr 1
  obtain ⟨i, z⟩ := e
  simp [PeriodicGraph.EdgeCopy.translate]

/-- The stored assembly agrees with the source and target positions of each protoedge. -/
theorem bendSubdivisionRefinement_endpoints (D : PeriodicDrawing G) (hG : G.IsWellFormed)
    (hd : D.bendSubdivisionGraph.DegreeAtMost 4) (k m : ℕ) :
    (D.bendSubdivisionRefinement hG hd k m).HasEndpoints := by
  intro i
  let e : D.bendSubdivisionGraph.EdgeCopy := ⟨i, 0⟩
  have h := D.bendSubdivisionRefinementRoute_endpoints hG hd k m e
  rw [← D.liftPoint_bendSubdivisionRefinement hG hd k m e.source,
    ← D.liftPoint_bendSubdivisionRefinement hG hd k m e.target] at h
  change (D.bendSubdivisionRefinementRoute hG hd k m e).head? = _ ∧
    (D.bendSubdivisionRefinementRoute hG hd k m e).getLast? = _
  simpa only [liftPoint, PeriodicGraph.EdgeCopy.source, PeriodicGraph.EdgeCopy.target, e,
    cellOffset_zero, add_zero, zero_add] using h

/-- The stored routes of the assembled drawing are orthogonal at positive second dilation. -/
theorem bendSubdivisionRefinement_isOrthogonal (D : PeriodicDrawing G) (hG : G.IsWellFormed)
    (hd : D.bendSubdivisionGraph.DegreeAtMost 4) (k : ℕ) {m : ℕ} (hm : m ≠ 0) :
    (D.bendSubdivisionRefinement hG hd k m).IsOrthogonal :=
  fun i => D.bendSubdivisionRefinementRoute_orthogonal hG hd k hm ⟨i, 0⟩

/-- A route of the assembled drawing avoids every lifted vertex other than its own endpoints. -/
theorem bendSubdivisionRefinement_avoidsVertices {D : PeriodicDrawing G} (hD : D.IsPlanar)
    (hG : G.IsWellFormed) (hL : D.IsLocal) (hd : D.bendSubdivisionGraph.DegreeAtMost 4)
    {k m : ℕ} (hk : 26 * (2 * (D.gridSize : ℝ) + 1) < k) (hm : 0 < m)
    (e : D.bendSubdivisionGraph.EdgeCopy) (v : PeriodicGraph.VertexCopy (V ⊕ Bend D) d)
    (hv : v.vertex ∈ D.bendSubdivisionGraph.vertices)
    (hp : realPoint ((D.bendSubdivisionRefinement hG hd k m).liftPoint v) ∈
      support ((D.bendSubdivisionRefinement hG hd k m).liftRoute e)) :
    v = e.source ∨ v = e.target := by
  by_contra hn
  have hs : v ≠ e.source := fun he => hn (Or.inl he)
  have ht : v ≠ e.target := fun he => hn (Or.inr he)
  let N := D.bendSubdivisionDrawing
  let x := N.liftPoint v
  let a := N.liftPoint e.source
  let b := N.liftPoint e.target
  let B : ℤ := 2 * (D.gridSize : ℤ) + 1
  have hM : 0 ≤ (D.gridSize : ℝ) := Nat.cast_nonneg _
  have hm' : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  have hfan (target : Bool)
      (hf : realPoint ((m * k) • x) ∈ support (D.bendSubdivisionLiftedFan hG hd k m ⟨e, target⟩)) :
      False := by
    let i : PeriodicGraph.Incidence D.bendSubdivisionGraph.EdgeCopy := ⟨e, target⟩
    let y := N.liftPoint i.vertexCopy
    have hvw : v ≠ i.vertexCopy := by
      cases target
      · exact hs
      · exact ht
    have hxy : x ≠ y := fun he => hvw (D.liftPoint_bendSubdivision_injOn hD hv
      (i.vertex_mem (D.bendSubdivisionGraph_wellFormed hG)) he)
    have hsep := dist_dilated_points_ge hxy (m * k)
    have hnear : dist (realPoint ((m * k) • x)) (realPoint ((m * k) • y)) ≤ 10 * (m : ℝ) :=
      D.bendSubdivisionLiftedFan_near hG hd k m hf
    have hpos := mul_lt_mul_of_pos_left (show (10 : ℝ) < k by linarith only [hk, hM]) hm'
    push_cast at hsep
    linarith only [hnear, hsep, hpos]
  rw [liftPoint_bendSubdivisionRefinement, liftRoute_bendSubdivisionRefinement,
    support_bendSubdivisionRefinementRoute] at hp
  rcases hp with (hp | hp) | hp
  · exact hfan false hp
  · have hoff : realPoint x ∉ segment a b := fun hx => by
      have he := mem_support_pair.mpr hx
      rw [← D.liftRoute_bendSubdivision_eq_endpoints e] at he
      exact hn (bendSubdivisionDrawing_avoidsVertices hD hG e v hv he)
    have hB : 1 ≤ B := by dsimp only [B]; omega
    have hM' : (2 * (D.gridSize : ℤ)) ≤ B := le_add_of_nonneg_right zero_le_one
    obtain ⟨hx, hy⟩ := bendSubdivision_span_le hD.1.endpoints hL e
    obtain ⟨q, hq, hnear⟩ := D.bendSubdivisionRasterCore_near hG hd k m hp
    have hsep := dist_dilated_vertex_segment_ge hB (hx.trans hM') (hy.trans hM') hoff hq
    rw [dist_comm] at hsep
    have hupper := mul_le_mul_of_nonneg_left hnear (show 0 ≤ 2 * (B : ℝ) by positivity)
    have hm₁ : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
    have hB' : 0 ≤ (B : ℝ) := by exact_mod_cast (show 0 ≤ B by omega)
    have hk₁ : 26 * (B : ℝ) < k := by
      simpa only [B, Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast, Int.cast_one]
        using hk
    have hscl := mul_lt_mul_of_pos_left hk₁ hm'
    have hextra := mul_nonneg hB' (show 0 ≤ (m : ℝ) - 1 by linarith only [hm₁])
    push_cast at hsep
    nlinarith only [hsep, hupper, hscl, hextra]
  · exact hfan true hp

/-- Every contact between distinct lifted assembled edges is at the scaled position of
a shared endpoint. -/
theorem isSharedEndpoint_bendSubdivisionRefinement {D : PeriodicDrawing G} (hD : D.IsPlanar)
    (hG : G.IsWellFormed) (hL : D.IsLocal) (hd : D.bendSubdivisionGraph.DegreeAtMost 4)
    {k m : ℕ} (hk : 160 * (D.gridSize : ℤ) + 800 < k) (hm : 12 * D.gridSize + 6 < m)
    {e f : D.bendSubdivisionGraph.EdgeCopy} (hn : e ≠ f) {p : ℝ × ℝ}
    (he : p ∈ support ((D.bendSubdivisionRefinement hG hd k m).liftRoute e))
    (hf : p ∈ support ((D.bendSubdivisionRefinement hG hd k m).liftRoute f)) :
    (D.bendSubdivisionRefinement hG hd k m).IsSharedEndpoint e f p := by
  have hm' : 0 < m := by omega
  have hk₀ : 20 < k := by
    have hM : 0 ≤ (D.gridSize : ℤ) := Int.natCast_nonneg _
    omega
  have hk₁ : 46 * (2 * (D.gridSize : ℝ) + 1) < k := by
    have hk' : 160 * (D.gridSize : ℝ) + 800 < k := by exact_mod_cast hk
    have hM : 0 ≤ (D.gridSize : ℝ) := Nat.cast_nonneg _
    linarith only [hk', hM]
  have pieces (l : D.bendSubdivisionGraph.EdgeCopy)
      (h : p ∈ support ((D.bendSubdivisionRefinement hG hd k m).liftRoute l)) :
      (∃ target : Bool, p ∈ support (D.bendSubdivisionLiftedFan hG hd k m ⟨l, target⟩)) ∨
        p ∈ support (D.bendSubdivisionRasterCore hG hd k m l) := by
    rw [liftRoute_bendSubdivisionRefinement, support_bendSubdivisionRefinementRoute] at h
    rcases h with (h | h) | h
    · exact Or.inl ⟨false, h⟩
    · exact Or.inr h
    · exact Or.inl ⟨true, h⟩
  rcases pieces e he with ⟨i, hi⟩ | he
  · rcases pieces f hf with ⟨j, hj⟩ | hf
    · let a : PeriodicGraph.Incidence D.bendSubdivisionGraph.EdgeCopy := ⟨e, i⟩
      let b : PeriodicGraph.Incidence D.bendSubdivisionGraph.EdgeCopy := ⟨f, j⟩
      by_cases hv : a.vertexCopy = b.vertexCopy
      · have hne : a ≠ b := fun h => hn (congrArg (·.edge) h)
        have hp := bendSubdivisionLiftedFan_contact hD hG hd k m hv hne hi hj
        refine ⟨a.vertexCopy, ?_, ?_, ?_⟩
        · cases i
          · exact Or.inl rfl
          · exact Or.inr rfl
        · rw [hv]
          cases j
          · exact Or.inl rfl
          · exact Or.inr rfl
        · rw [liftPoint_bendSubdivisionRefinement]
          exact hp
      · exact (Set.disjoint_left.mp (bendSubdivisionLiftedFan_disjoint hD hG hd hk₀ hm' hv)
          hi hj).elim
    · exact (hn (bendSubdivisionRasterCore_fanContact hD hG hL hd hk₁ hm' hf hi).1).elim
  · rcases pieces f hf with ⟨j, hj⟩ | hf
    · exact (hn (bendSubdivisionRasterCore_fanContact hD hG hL hd hk₁ hm' he hj).1.symm).elim
    · exact (Set.disjoint_left.mp (bendSubdivisionRasterCore_disjoint_of_ne hD hG hL hd hk hm hn)
        he hf).elim

end Cslib.Orthogonal.PeriodicDrawing
