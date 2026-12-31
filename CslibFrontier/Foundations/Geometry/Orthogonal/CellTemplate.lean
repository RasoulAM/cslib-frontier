/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Geometry.Orthogonal.Macrocell
public import Mathlib.Data.Finset.Defs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Placement of geometric templates in square cells

A template is a finite list of grid routes with prescribed side-midpoint ports. Every point of
the template is inside its cell or at one of its ports, and every declared port is occupied.

Placing a template in each cell gives a global geometric support. Two different cells can
touch exactly where their templates occupy the same side midpoint. A period of the template
assignment induces a period of the global geometry, with the same contact rule at the seam.

This geometric construction is original. Templates may encode vertices, crossings, bends, or
straight sections, with their local meaning supplied by the application.
-/

public section

namespace Cslib.Orthogonal

/-- Finite route geometry in a square of side twice the radius, with its exact occupied ports. -/
structure CellTemplate (radius : ℤ) where
  /-- The finite list of routes making up the template in local coordinates. -/
  routes : List Route
  /-- The occupied side midpoints in left, right, bottom, top order. -/
  ports : Finset (Fin 4)
  /-- Template geometry stays in the open cell except at declared ports. -/
  inside_or_port : ∀ route ∈ routes, ∀ p ∈ support route,
    p ∈ openCell radius 0 ∨ ∃ s ∈ ports, p = realPoint (cellPort radius 0 s)
  /-- Every declared port is reached by a route. -/
  port_mem : ∀ s ∈ ports, ∃ route ∈ routes, realPoint (cellPort radius 0 s) ∈ support route

namespace CellTemplate

variable {r : ℤ}

/-- The template for an unoccupied grid cell. -/
@[expose] def empty (r : ℤ) : CellTemplate r where
  routes := []
  ports := ∅
  inside_or_port := by simp
  port_mem := by simp

/-- A cell's geometry obtained by translating its local routes to the indexed cell. -/
@[expose] def placedSupport (T : CellTemplate r) (c : Point) : Set (ℝ × ℝ) :=
  {p | ∃ route ∈ T.routes, p - realPoint (cellOrigin r c) ∈ support route}

/-- Unoccupied cells add no geometry. -/
@[simp] theorem placedSupport_empty (c : Point) : (empty r).placedSupport c = ∅ := by
  ext p
  simp [placedSupport, empty]

private theorem origin_zero : cellOrigin r 0 = 0 := by
  change (2 * r * 0, 2 * r * 0) = (0, 0)
  simp only [mul_zero]

private theorem port_shift (c : Point) (s : Fin 4) :
    cellPort r 0 s + cellOrigin r c = cellPort r c s := by
  simp only [cellPort, origin_zero, zero_add, add_comm]

private theorem port_mem_closed (hr : 0 < r) (c : Point) (s : Fin 4) :
    realPoint (cellPort r c s) ∈ closedCell r c := by
  rw [← port_shift c s, realPoint_add, mem_closedCell_add_origin_iff]
  fin_cases s <;> norm_num [cellPort, origin_zero, realPoint] <;> norm_cast <;> omega

private theorem placed_inside_or_port (T : CellTemplate r) {c : Point} {p : ℝ × ℝ}
    (hp : p ∈ T.placedSupport c) :
    p ∈ openCell r c ∨ ∃ s ∈ T.ports, p = realPoint (cellPort r c s) := by
  obtain ⟨route, hroute, hp⟩ := hp
  rcases T.inside_or_port route hroute _ hp with hopen | ⟨s, hs, he⟩
  · left
    rw [← sub_add_cancel p (realPoint (cellOrigin r c)), mem_openCell_add_origin_iff]
    simpa only [openCell, Set.mem_ofPred_eq, show (0 : Point).1 = 0 from rfl,
      show (0 : Point).2 = 0 from rfl, mul_zero, Int.cast_zero, zero_add, mul_one] using hopen
  · exact Or.inr ⟨s, hs, by
      rw [← sub_add_cancel p (realPoint (cellOrigin r c)), he, ← realPoint_add, port_shift]⟩

/-- A declared port is occupied after placing the template. -/
theorem realPoint_mem_placedSupport (T : CellTemplate r) (c : Point) {s : Fin 4}
    (hs : s ∈ T.ports) : realPoint (cellPort r c s) ∈ T.placedSupport c := by
  obtain ⟨route, hroute, hp⟩ := T.port_mem s hs
  exact ⟨route, hroute, by rw [← port_shift c s, realPoint_add, add_sub_cancel_right]; exact hp⟩

/-- All placed route geometry stays inside the corresponding closed cell. -/
theorem placedSupport_subset_closedCell (T : CellTemplate r) (hr : 0 < r) (c : Point) :
    T.placedSupport c ⊆ closedCell r c := by
  intro p hp
  rcases T.placed_inside_or_port hp with h | ⟨s, _, rfl⟩
  · exact ⟨h.1.le, h.2.1.le, h.2.2.1.le, h.2.2.2.le⟩
  · exact port_mem_closed hr c s

/-- Different cells meet exactly at the side midpoints occupied by both templates.
By `cellPort_eq_cases`, the equal midpoints are on opposite sides of adjacent cells. -/
theorem mem_inter_placedSupport_iff (T U : CellTemplate r) (hr : 0 < r)
    {c d : Point} (hcd : c ≠ d) {p : ℝ × ℝ} :
    p ∈ T.placedSupport c ∩ U.placedSupport d ↔
      ∃ s ∈ T.ports, ∃ t ∈ U.ports, p = realPoint (cellPort r c s) ∧
        cellPort r c s = cellPort r d t := by
  constructor
  · rintro ⟨hc, hd⟩
    rcases T.placed_inside_or_port hc with hint | ⟨s, hs, hps⟩
    · exact False.elim (hcd (cell_eq_of_mem_open_closed hr hint
        (U.placedSupport_subset_closedCell hr d hd)))
    rcases U.placed_inside_or_port hd with hint | ⟨t, ht, hpt⟩
    · exact False.elim (hcd (cell_eq_of_mem_open_closed hr hint
        (T.placedSupport_subset_closedCell hr c hc)).symm)
    exact ⟨s, hs, t, ht, hps, realPoint_injective (hps.symm.trans hpt)⟩
  · rintro ⟨s, hs, t, ht, rfl, hst⟩
    exact ⟨T.realPoint_mem_placedSupport c hs, hst ▸ U.realPoint_mem_placedSupport d ht⟩

/-- Substitute a local template in each grid cell and take the union of the placed shapes. -/
@[expose] def globalSupport (T : Point → CellTemplate r) : Set (ℝ × ℝ) :=
  ⋃ c, (T c).placedSupport c

private theorem origin_add (c z : Point) :
    cellOrigin r (c + z) = cellOrigin r c + cellOrigin r z := by
  ext <;> simp [cellOrigin, mul_add]

/-- Every period of a template assignment is a period of its substituted real geometry. -/
theorem mem_globalSupport_add_period (T : Point → CellTemplate r) (z : Point)
    (hz : ∀ c, T (c + z) = T c) (p : ℝ × ℝ) :
    p + realPoint (cellOrigin r z) ∈ globalSupport T ↔ p ∈ globalSupport T := by
  have shift (c : Point) :
      p + realPoint (cellOrigin r z) ∈ (T (c + z)).placedSupport (c + z) ↔
        p ∈ (T c).placedSupport c := by
    rw [hz, placedSupport, placedSupport, origin_add, realPoint_add]
    simp only [Set.mem_ofPred_eq, add_sub_add_right_eq_sub]
  simp only [globalSupport, Set.mem_iUnion]
  constructor
  · rintro ⟨c, hc⟩
    exact ⟨c - z, (shift (c - z)).mp (by rwa [sub_add_cancel])⟩
  · rintro ⟨c, hc⟩
    exact ⟨c + z, (shift c).mpr hc⟩

private example : CellTemplate 1 where
  routes := [[(0, 1), (2, 1)]]
  ports := {0, 1}
  inside_or_port := by
    intro route hroute p hp
    rw [List.mem_singleton.mp hroute, mem_support_pair] at hp
    have hp' : p.2 = 1 ∧ p.1 ∈ Set.Icc 0 2 := by
      simpa only [Orthogonal.segment, realPoint, mem_horizontal, Int.cast_zero, Int.cast_one,
        Int.cast_ofNat,
        Set.uIcc_of_le (show (0 : ℝ) ≤ 2 by norm_num)] using hp
    rcases eq_or_lt_of_le hp'.2.1 with hl | hl
    · exact Or.inr ⟨0, by decide, by
        simpa [realPoint, cellPort, origin_zero] using Prod.ext hl.symm hp'.1⟩
    rcases eq_or_lt_of_le hp'.2.2 with hr | hr
    · exact Or.inr ⟨1, by decide, by
        simpa [realPoint, cellPort, origin_zero] using Prod.ext hr hp'.1⟩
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

end CellTemplate

end Cslib.Orthogonal
