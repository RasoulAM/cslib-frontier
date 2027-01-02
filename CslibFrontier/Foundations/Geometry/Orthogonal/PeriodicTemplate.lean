/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Geometry.Orthogonal.CellTemplate
public import CslibFrontier.Foundations.Geometry.Orthogonal.PairedPorts
public import CslibFrontier.Foundations.Geometry.Orthogonal.PeriodicDrawing
import CslibFrontier.Foundations.Data.List.ConsecutivePairs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Matched geometric templates of periodic grid drawings

Subdividing a drawing into unit steps determines which sides of each grid cell need ports.
A template can carry distinct geometry for a vertex, crossing, bend, or straight section
with the same port set. Once the ports match the drawing, the placed templates touch exactly
along the used unit steps. Restricting the global support to a closed cell recovers that
cell's placed template, including its ports. Assignment periods give periods of the global
geometry after scaling by the template side length.

The construction and its compatibility proofs are original.
-/

public section

namespace Cslib.Orthogonal.PeriodicDrawing

variable {V : Type*} {d : ℕ} {G : PeriodicGraph V d} (D : PeriodicDrawing G)

/-- The lift of the unit subdivision uses the grid step from either end to the other. -/
@[expose] def UsesGridStep (a b : Point) : Prop :=
  ∃ e : G.EdgeCopy, (a, b) ∈ (D.subdivideRoutes.liftRoute e).consecutivePairs ∨
    (b, a) ∈ (D.subdivideRoutes.liftRoute e).consecutivePairs

/-- A used step may be viewed from either end. -/
theorem UsesGridStep.symm {D : PeriodicDrawing G} {a b : Point} (h : D.UsesGridStep a b) :
    D.UsesGridStep b a := by
  obtain ⟨e, he⟩ := h
  exact ⟨e, he.symm⟩

/-- A step used by an orthogonal drawing joins points at Manhattan distance one. -/
theorem UsesGridStep.length_eq_one {D : PeriodicDrawing G} (ho : D.IsOrthogonal) {a b : Point}
    (h : D.UsesGridStep a b) : length a b = 1 := by
  obtain ⟨e, he | he⟩ := h
  · exact ho.subdivideRoutes_unit e he
  · have hlen := ho.subdivideRoutes_unit e he
    change length b a = 1 at hlen
    simp only [length] at hlen ⊢
    omega

private theorem mem_lift_step_add_iff (e : G.EdgeCopy) (z : Fin d → ℤ) (a b : Point) :
    (a + D.cellOffset z, b + D.cellOffset z) ∈
        (D.subdivideRoutes.liftRoute (e.translate z)).consecutivePairs ↔
      (a, b) ∈ (D.subdivideRoutes.liftRoute e).consecutivePairs := by
  rw [liftRoute_translate, translate, List.consecutivePairs_map]
  simp only [cellOffset_subdivideRoutes, List.mem_map, Prod.mk.injEq, add_right_cancel_iff]
  exact ⟨by rintro ⟨⟨a', b'⟩, h, rfl, rfl⟩; exact h, fun h => ⟨(a, b), h, rfl, rfl⟩⟩

/-- The used grid steps are invariant under period shifts, even across the base-cell seam. -/
theorem usesGridStep_add_iff (z : Fin d → ℤ) (a b : Point) :
    D.UsesGridStep (a + D.cellOffset z) (b + D.cellOffset z) ↔ D.UsesGridStep a b := by
  have hstep (e : G.EdgeCopy) :=
    or_congr (D.mem_lift_step_add_iff e z a b) (D.mem_lift_step_add_iff e z b a)
  constructor
  · rintro ⟨e, he⟩
    exact ⟨e.translate (-z), (hstep (e.translate (-z))).mp (by
      have hback := PeriodicGraph.EdgeCopy.translate_neg_translate (-z) e
      rw [neg_neg] at hback
      rwa [hback])⟩
  · rintro ⟨e, he⟩
    exact ⟨e.translate z, (hstep e).mpr he⟩

/-- The sides where the drawing's subdivided routes leave the grid point. -/
noncomputable def templatePorts (c : Point) : Finset (Fin 4) :=
  @Finset.filter _ (fun s => D.UsesGridStep c (c + PairedPorts.neighbor s))
    (Classical.decPred _) Finset.univ

/-- A side needs a port exactly when the drawing uses the step to its neighbor. -/
theorem mem_templatePorts_iff (c : Point) (s : Fin 4) :
    s ∈ D.templatePorts c ↔ D.UsesGridStep c (c + PairedPorts.neighbor s) := by
  simp [templatePorts]

/-- The required port set is unchanged by a period shift of the source drawing. -/
theorem templatePorts_add_period (z : Fin d → ℤ) (c : Point) :
    D.templatePorts (c + D.cellOffset z) = D.templatePorts c := by
  ext s
  rw [mem_templatePorts_iff, mem_templatePorts_iff,
    add_right_comm c (D.cellOffset z) (PairedPorts.neighbor s), usesGridStep_add_iff]

private theorem neighbor_opposite (c : Point) (s : Fin 4) :
    c + PairedPorts.neighbor s + PairedPorts.neighbor (PairedPorts.oppositeSide s) = c := by
  fin_cases s <;> ext <;> norm_num [PairedPorts.neighbor, PairedPorts.oppositeSide]

private theorem cellPort_neighbor (r : ℤ) (c : Point) (s : Fin 4) :
    cellPort r c s = cellPort r (c + PairedPorts.neighbor s) (PairedPorts.oppositeSide s) := by
  fin_cases s <;> ext <;>
    norm_num [cellPort, cellOrigin, PairedPorts.neighbor, PairedPorts.oppositeSide] <;> ring

private theorem eq_neighbor_of_cellPort_eq {r : ℤ} (hr : 0 < r) {c c' : Point} (hne : c ≠ c')
    {s t : Fin 4} (h : cellPort r c s = cellPort r c' t) :
    c' = c + PairedPorts.neighbor s := by
  rcases cellPort_eq_cases hr hne h with ⟨rfl, _, h⟩ | ⟨rfl, _, h⟩ | ⟨rfl, _, h⟩ | ⟨rfl, _, h⟩ <;>
    simpa [PairedPorts.neighbor] using h

/-- When templates have the prescribed port sets, distinct cells meet exactly at the midpoint
of a used grid step. The equality records the contact in the scaled drawing. -/
theorem mem_inter_templates_iff {r : ℤ} (hr : 0 < r) (T : Point → CellTemplate r)
    (hT : ∀ c, (T c).ports = D.templatePorts c) {c c' : Point} (hne : c ≠ c')
    {p : ℝ × ℝ} :
    p ∈ (T c).placedSupport c ∩ (T c').placedSupport c' ↔
      D.UsesGridStep c c' ∧ ∃ s : Fin 4,
        c' = c + PairedPorts.neighbor s ∧ p = realPoint (cellPort r c s) := by
  rw [CellTemplate.mem_inter_placedSupport_iff _ _ hr hne, hT, hT]
  constructor
  · rintro ⟨s, hs, t, _, hp, hport⟩
    have h := eq_neighbor_of_cellPort_eq hr hne hport
    exact ⟨h ▸ (D.mem_templatePorts_iff c s).mp hs, s, h, hp⟩
  · rintro ⟨h, s, rfl, rfl⟩
    refine ⟨s, (D.mem_templatePorts_iff c s).mpr h, PairedPorts.oppositeSide s, ?_, rfl,
      cellPort_neighbor r c s⟩
    rw [D.mem_templatePorts_iff, neighbor_opposite]
    exact h.symm

private theorem exists_neighbor_of_length_eq_one {a b : Point} (h : length a b = 1) :
    ∃ s : Fin 4, b = a + PairedPorts.neighbor s := by
  simp only [length] at h
  have hcases : (b.1 = a.1 - 1 ∧ b.2 = a.2) ∨ (b.1 = a.1 + 1 ∧ b.2 = a.2) ∨
      (b.1 = a.1 ∧ b.2 = a.2 - 1) ∨ (b.1 = a.1 ∧ b.2 = a.2 + 1) := by omega
  rcases hcases with h | h | h | h
  · use 0
    ext <;> norm_num [PairedPorts.neighbor] <;> omega
  · use 1
    ext <;> norm_num [PairedPorts.neighbor] <;> omega
  · use 2
    ext <;> norm_num [PairedPorts.neighbor] <;> omega
  · use 3
    ext <;> norm_num [PairedPorts.neighbor] <;> omega

/-- For an orthogonal drawing with matching ports, two distinct cells touch if and only if
the drawing uses the unit step joining their grid points. -/
theorem inter_templates_nonempty_iff {r : ℤ} (hr : 0 < r) (ho : D.IsOrthogonal)
    (T : Point → CellTemplate r) (hT : ∀ c, (T c).ports = D.templatePorts c)
    {c c' : Point} (hne : c ≠ c') :
    ((T c).placedSupport c ∩ (T c').placedSupport c').Nonempty ↔ D.UsesGridStep c c' := by
  constructor
  · rintro ⟨p, hp⟩
    exact ((D.mem_inter_templates_iff hr T hT hne).mp hp).1
  · intro h
    obtain ⟨s, hs⟩ := exists_neighbor_of_length_eq_one (h.length_eq_one ho)
    exact ⟨realPoint (cellPort r c s), (D.mem_inter_templates_iff hr T hT hne).mpr
      ⟨h, s, hs, rfl⟩⟩

/-- After substituting templates with matching ports, restricting the global geometry to a
closed cell recovers exactly the template placed there. A neighbor's geometry can contribute
only at a shared occupied port. The result applies also at period seams. -/
theorem globalSupport_inter_closedCell {r : ℤ} (hr : 0 < r) (T : Point → CellTemplate r)
    (hT : ∀ c, (T c).ports = D.templatePorts c) (c : Point) :
    CellTemplate.globalSupport T ∩ closedCell r c = (T c).placedSupport c := by
  ext p
  constructor
  · rintro ⟨hp, hc⟩
    obtain ⟨c', h'⟩ := Set.mem_iUnion.mp hp
    by_cases he : c' = c
    · exact he ▸ h'
    rcases (T c').placed_inside_or_port h' with ho | ⟨s, hs, rfl⟩
    · exact (he (cell_eq_of_mem_open_closed hr ho hc)).elim
    have hstep := (D.mem_templatePorts_iff c' s).mp (hT c' ▸ hs)
    obtain ⟨t, hport⟩ := exists_cellPort_eq_of_mem_closedCell hr hc
    have hneighbor := eq_neighbor_of_cellPort_eq hr he hport
    subst c
    have ht : PairedPorts.oppositeSide s ∈ (T (c' + PairedPorts.neighbor s)).ports := by
      rw [hT, D.mem_templatePorts_iff, neighbor_opposite]
      exact hstep.symm
    rw [cellPort_neighbor r c' s]
    exact (T _).realPoint_mem_placedSupport _ ht
  · intro hp
    exact ⟨Set.mem_iUnion.mpr ⟨c, hp⟩, (T c).placedSupport_subset_closedCell hr c hp⟩

/-- A template selection using the drawing's ports and periodic local labels has the scaled
period. Labels can distinguish sites with the same port set, such as a vertex and a crossing. -/
theorem mem_globalTemplates_add_period {r : ℤ} {L : Type*}
    (template : L → Finset (Fin 4) → CellTemplate r) (label : Point → L)
    (z : Fin d → ℤ) (hz : ∀ c, label (c + D.cellOffset z) = label c) (p : ℝ × ℝ) :
    let T := fun c => template (label c) (D.templatePorts c)
    p + realPoint (cellOrigin r (D.cellOffset z)) ∈ CellTemplate.globalSupport T ↔
      p ∈ CellTemplate.globalSupport T :=
  CellTemplate.mem_globalSupport_add_period _ (D.cellOffset z)
    (fun c => by rw [hz, D.templatePorts_add_period]) p

/-! Along a horizontal periodic route, the used step from `(1, 1)` to `(2, 1)`
crosses the period seam. The corresponding templates share the point `(4, 3)`. -/

private def straightTemplate : CellTemplate 1 where
  routes := [[(0, 1), (2, 1)]]
  ports := {0, 1}
  inside_or_port := by
    intro route hroute p hp
    rw [List.mem_singleton.mp hroute, mem_support_pair] at hp
    have hp' : p.2 = 1 ∧ p.1 ∈ Set.Icc 0 2 := by
      simpa only [Orthogonal.segment, realPoint, mem_horizontal, Int.cast_zero, Int.cast_one,
        Int.cast_ofNat,
        Set.uIcc_of_le (show (0 : ℝ) ≤ 2 by norm_num)] using hp
    have horigin : cellOrigin 1 0 = 0 := rfl
    rcases eq_or_lt_of_le hp'.2.1 with hl | hl
    · exact Or.inr ⟨0, by decide, by
        simpa [realPoint, cellPort, horigin] using Prod.ext hl.symm hp'.1⟩
    rcases eq_or_lt_of_le hp'.2.2 with hr | hr
    · exact Or.inr ⟨1, by decide, by
        simpa [realPoint, cellPort, horigin] using Prod.ext hr hp'.1⟩
    left
    simpa only [openCell, Set.mem_ofPred_eq, show (0 : Point).1 = 0 from rfl,
      show (0 : Point).2 = 0 from rfl, mul_zero, Int.cast_zero, zero_add, mul_one,
      Int.cast_ofNat] using
      (show (0 : ℝ) < p.1 ∧ p.1 < 2 ∧ 0 < p.2 ∧ p.2 < 2 from
        ⟨hl, hr, hp'.1 ▸ zero_lt_one, hp'.1 ▸ (by norm_num : (1 : ℝ) < 2)⟩)
  port_mem := by
    intro s hs
    refine ⟨_, List.mem_singleton_self _, ?_⟩
    rw [mem_support_pair]
    have h : s = 0 ∨ s = 1 := by simpa only [Finset.mem_insert, Finset.mem_singleton] using hs
    rcases h with rfl | rfl
    · exact left_mem_segment ℝ _ _
    · exact right_mem_segment ℝ _ _

private def straightGraph : PeriodicGraph Unit 1 := ⟨[()], [⟨(), (), fun _ => 1⟩]⟩

private def straightDrawing : PeriodicDrawing straightGraph :=
  ⟨2, fun _ => (1, 1), fun _ => [(1, 1), (3, 1)]⟩

private theorem straightDrawing_lift (e : straightGraph.EdgeCopy) :
    straightDrawing.subdivideRoutes.liftRoute e =
      [(1 + 2 * e.cell 0, 1), (2 + 2 * e.cell 0, 1), (3 + 2 * e.cell 0, 1)] := by
  have h : subdivide [(1, 1), (3, 1)] = [(1, 1), (2, 1), (3, 1)] := by decide +kernel
  rw [liftRoute, cellOffset_subdivideRoutes, cellOffset_one]
  change translate (2 * e.cell 0, 0) (subdivide [(1, 1), (3, 1)]) = _
  simp [h, translate, Prod.mk_add_mk]

private theorem straightDrawing_step_right (x : ℤ) :
    straightDrawing.UsesGridStep (x, 1) (x + 1, 1) := by
  let e : straightGraph.EdgeCopy := ⟨⟨0, by decide⟩, fun _ => (x - 1) / 2⟩
  refine ⟨e, Or.inl ?_⟩
  rw [straightDrawing_lift]
  change ((x, 1), (x + 1, 1)) ∈
    [((1 + 2 * e.cell 0, 1), (2 + 2 * e.cell 0, 1)),
      ((2 + 2 * e.cell 0, 1), (3 + 2 * e.cell 0, 1))]
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq, and_true, e]
  omega

private theorem straightDrawing_step_iff (x y u v : ℤ) :
    straightDrawing.UsesGridStep (x, y) (u, v) ↔
      y = 1 ∧ v = 1 ∧ (u = x + 1 ∨ x = u + 1) := by
  constructor
  · rintro ⟨e, h⟩
    rw [straightDrawing_lift] at h
    simp only [List.consecutivePairs, List.tail_cons, List.zip_cons_cons, List.zip_nil_right,
      List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    omega
  · rintro ⟨rfl, rfl, rfl | rfl⟩
    · exact straightDrawing_step_right x
    · exact (straightDrawing_step_right u).symm

private def straightTemplates (c : Point) : CellTemplate 1 :=
  if c.2 = 1 then straightTemplate else CellTemplate.empty 1

private theorem straightTemplates_ports (c : Point) :
    (straightTemplates c).ports = straightDrawing.templatePorts c := by
  obtain ⟨x, y⟩ := c
  ext s
  rw [mem_templatePorts_iff]
  by_cases hy : y = 1 <;> fin_cases s <;>
    norm_num [straightTemplates, straightTemplate, CellTemplate.empty,
      straightDrawing_step_iff, PairedPorts.neighbor, Prod.mk_add_mk, hy]

private example :
    realPoint (4, 3) ∈ (straightTemplates (1, 1)).placedSupport (1, 1) ∧
    realPoint (4, 3) ∈ CellTemplate.globalSupport straightTemplates ∩ closedCell 1 (2, 1) ∧
    realPoint (4, 3) ∈ (straightTemplates (2, 1)).placedSupport (2, 1) := by
  have hp : realPoint (4, 3) ∈ (straightTemplates (1, 1)).placedSupport (1, 1) :=
    (straightTemplates (1, 1)).realPoint_mem_placedSupport (s := 1) (1, 1) (by decide +kernel)
  have hm : realPoint (4, 3) ∈ CellTemplate.globalSupport straightTemplates ∩ closedCell 1 (2, 1) :=
    ⟨Set.mem_iUnion.mpr ⟨(1, 1), hp⟩, by norm_num [closedCell, realPoint]⟩
  exact ⟨hp, hm, (straightDrawing.globalSupport_inter_closedCell
    (by decide) straightTemplates straightTemplates_ports (2, 1)) ▸ hm⟩

end Cslib.Orthogonal.PeriodicDrawing
