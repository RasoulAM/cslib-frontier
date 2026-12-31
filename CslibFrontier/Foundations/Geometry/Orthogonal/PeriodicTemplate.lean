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
import Mathlib.Data.Finset.Filter
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Matched geometric templates of periodic grid drawings

Subdividing a drawing into unit steps determines which sides of each grid cell need ports.
A template can carry distinct geometry for a vertex, crossing, bend, or straight section
with the same port set. Once the ports match the drawing, the placed templates touch exactly
along the used unit steps. Assignment periods give periods of the global geometry after
scaling by the template side length.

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

end Cslib.Orthogonal.PeriodicDrawing
