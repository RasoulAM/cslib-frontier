/-
Copyright (c) 2026 lean-trominoes contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean-trominoes contributors, Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Geometry.Orthogonal.RectangleAnchors
import CslibFrontier.Foundations.Geometry.Orthogonal.Separation
import Mathlib.Tactic.FinCases

/-!
# Orthogonal vertex fans in anchor rectangles

A rectangle profile of total degree at most four has one simple orthogonal route from the
center to each assigned anchor. Routes meet only at the center and reach the perimeter only
at their own anchors.

The finite table comes from `OrthogonalVertexAnchorTemplates` in the lean-trominoes companion
at revision `96661a4d0aec857da619478f5f6ac0e3b4011f9c`.
-/

public section

namespace Cslib.Orthogonal.RectangleAnchors

private def routeTable : ℕ → ℕ → Bool → Bool → ℕ → Route
  | 0, 0, false, true, 0 => [(0, 0), (1, 0), (1, -9), (0, -9), (0, -10)]
  | 0, 0, true, false, 0 => [(0, 0), (1, 0), (1, 1), (0, 1), (0, 10)]
  | 0, 0, true, true, 0 => [(0, 0), (0, -10)]
  | 0, 0, true, true, 1 => [(0, 0), (1, 0), (1, 1), (0, 1), (0, 10)]
  | 0, 1, false, false, 0 => [(0, 0), (0, 1), (3, 1), (3, 7), (5, 7)]
  | 0, 1, false, true, 0 => [(0, 0), (-1, 0), (-1, 7), (5, 7)]
  | 0, 1, false, true, 1 => [(0, 0), (0, 1), (2, 1), (2, -6), (0, -6), (0, -10)]
  | 0, 1, true, false, 0 => [(0, 0), (-1, 0), (-1, 7), (5, 7)]
  | 0, 1, true, false, 1 => [(0, 0), (0, -1), (-2, -1), (-2, 9), (0, 9), (0, 10)]
  | 0, 1, true, true, 0 => [(0, 0), (3, 0), (3, 7), (5, 7)]
  | 0, 1, true, true, 1 => [(0, 0), (0, -10)]
  | 0, 1, true, true, 2 => [(0, 0), (-1, 0), (-1, 7), (0, 7), (0, 10)]
  | 0, 2, false, false, 0 => [(0, 0), (-2, 0), (-2, 7), (5, 7)]
  | 0, 2, false, false, 1 => [(0, 0), (0, 5), (5, 5)]
  | 0, 2, false, true, 0 => [(0, 0), (-1, 0), (-1, 4), (3, 4), (3, 7), (5, 7)]
  | 0, 2, false, true, 1 => [(0, 0), (0, 1), (4, 1), (4, 5), (5, 5)]
  | 0, 2, false, true, 2 => [(0, 0), (0, -10)]
  | 0, 2, true, false, 0 => [(0, 0), (2, 0), (2, 7), (5, 7)]
  | 0, 2, true, false, 1 => [(0, 0), (0, -1), (3, -1), (3, 5), (5, 5)]
  | 0, 2, true, false, 2 => [(0, 0), (-1, 0), (-1, 1), (0, 1), (0, 10)]
  | 0, 2, true, true, 0 => [(0, 0), (1, 0), (1, 7), (5, 7)]
  | 0, 2, true, true, 1 => [(0, 0), (0, -1), (3, -1), (3, 5), (5, 5)]
  | 0, 2, true, true, 2 => [(0, 0), (-1, 0), (-1, -9), (0, -9), (0, -10)]
  | 0, 2, true, true, 3 => [(0, 0), (0, 10)]
  | 0, 3, false, false, 0 => [(0, 0), (-1, 0), (-1, 7), (5, 7)]
  | 0, 3, false, false, 1 => [(0, 0), (0, 5), (5, 5)]
  | 0, 3, false, false, 2 => [(0, 0), (1, 0), (1, 2), (4, 2), (4, 3), (5, 3)]
  | 0, 3, false, true, 0 => [(0, 0), (0, 7), (5, 7)]
  | 0, 3, false, true, 1 => [(0, 0), (1, 0), (1, 5), (5, 5)]
  | 0, 3, false, true, 2 => [(0, 0), (0, -1), (2, -1), (2, 3), (5, 3)]
  | 0, 3, false, true, 3 => [(0, 0), (-1, 0), (-1, -9), (0, -9), (0, -10)]
  | 0, 3, true, false, 0 => [(0, 0), (0, 7), (5, 7)]
  | 0, 3, true, false, 1 => [(0, 0), (1, 0), (1, 5), (5, 5)]
  | 0, 3, true, false, 2 => [(0, 0), (0, -1), (2, -1), (2, 3), (5, 3)]
  | 0, 3, true, false, 3 => [(0, 0), (-2, 0), (-2, 9), (0, 9), (0, 10)]
  | 0, 4, false, false, 0 => [(0, 0), (-1, 0), (-1, 6), (2, 6), (2, 7), (5, 7)]
  | 0, 4, false, false, 1 => [(0, 0), (0, 5), (5, 5)]
  | 0, 4, false, false, 2 => [(0, 0), (2, 0), (2, 3), (5, 3)]
  | 0, 4, false, false, 3 => [(0, 0), (0, -1), (4, -1), (4, 1), (5, 1)]
  | 1, 0, false, false, 0 => [(0, 0), (0, -7), (-5, -7)]
  | 1, 0, false, true, 0 => [(0, 0), (1, 0), (1, -1), (0, -1), (0, -10)]
  | 1, 0, false, true, 1 => [(0, 0), (0, 1), (-3, 1), (-3, -7), (-5, -7)]
  | 1, 0, true, false, 0 => [(0, 0), (0, -7), (-5, -7)]
  | 1, 0, true, false, 1 => [(0, 0), (1, 0), (1, 2), (0, 2), (0, 10)]
  | 1, 0, true, true, 0 => [(0, 0), (1, 0), (1, -8), (0, -8), (0, -10)]
  | 1, 0, true, true, 1 => [(0, 0), (0, -1), (-3, -1), (-3, -7), (-5, -7)]
  | 1, 0, true, true, 2 => [(0, 0), (0, 10)]
  | 1, 1, false, false, 0 => [(0, 0), (3, 0), (3, 7), (5, 7)]
  | 1, 1, false, false, 1 => [(0, 0), (-1, 0), (-1, -4), (-4, -4), (-4, -7), (-5, -7)]
  | 1, 1, false, true, 0 => [(0, 0), (0, 7), (5, 7)]
  | 1, 1, false, true, 1 => [(0, 0), (2, 0), (2, -8), (0, -8), (0, -10)]
  | 1, 1, false, true, 2 => [(0, 0), (-3, 0), (-3, -7), (-5, -7)]
  | 1, 1, true, false, 0 => [(0, 0), (0, 7), (5, 7)]
  | 1, 1, true, false, 1 => [(0, 0), (1, 0), (1, -7), (-5, -7)]
  | 1, 1, true, false, 2 => [(0, 0), (0, -1), (-1, -1), (-1, 9), (0, 9), (0, 10)]
  | 1, 1, true, true, 0 => [(0, 0), (4, 0), (4, 7), (5, 7)]
  | 1, 1, true, true, 1 => [(0, 0), (0, -10)]
  | 1, 1, true, true, 2 => [(0, 0), (-4, 0), (-4, -7), (-5, -7)]
  | 1, 1, true, true, 3 => [(0, 0), (0, 10)]
  | 1, 2, false, false, 0 => [(0, 0), (-1, 0), (-1, 7), (5, 7)]
  | 1, 2, false, false, 1 => [(0, 0), (0, 2), (4, 2), (4, 5), (5, 5)]
  | 1, 2, false, false, 2 => [(0, 0), (1, 0), (1, -7), (-5, -7)]
  | 1, 2, false, true, 0 => [(0, 0), (-1, 0), (-1, 7), (5, 7)]
  | 1, 2, false, true, 1 => [(0, 0), (0, 5), (5, 5)]
  | 1, 2, false, true, 2 => [(0, 0), (1, 0), (1, -6), (0, -6), (0, -10)]
  | 1, 2, false, true, 3 => [(0, 0), (0, -1), (-4, -1), (-4, -7), (-5, -7)]
  | 1, 2, true, false, 0 => [(0, 0), (3, 0), (3, 7), (5, 7)]
  | 1, 2, true, false, 1 => [(0, 0), (0, -1), (4, -1), (4, 5), (5, 5)]
  | 1, 2, true, false, 2 => [(0, 0), (-1, 0), (-1, -7), (-5, -7)]
  | 1, 2, true, false, 3 => [(0, 0), (0, 10)]
  | 1, 3, false, false, 0 => [(0, 0), (0, 7), (5, 7)]
  | 1, 3, false, false, 1 => [(0, 0), (1, 0), (1, 5), (5, 5)]
  | 1, 3, false, false, 2 => [(0, 0), (0, -1), (2, -1), (2, 3), (5, 3)]
  | 1, 3, false, false, 3 => [(0, 0), (-1, 0), (-1, -7), (-5, -7)]
  | 2, 0, false, false, 0 => [(0, 0), (0, -3), (-3, -3), (-3, -7), (-5, -7)]
  | 2, 0, false, false, 1 => [(0, 0), (0, 1), (-4, 1), (-4, -5), (-5, -5)]
  | 2, 0, false, true, 0 => [(0, 0), (0, -10)]
  | 2, 0, false, true, 1 => [(0, 0), (-2, 0), (-2, -7), (-5, -7)]
  | 2, 0, false, true, 2 => [(0, 0), (1, 0), (1, 1), (-4, 1), (-4, -5), (-5, -5)]
  | 2, 0, true, false, 0 => [(0, 0), (1, 0), (1, -7), (-5, -7)]
  | 2, 0, true, false, 1 => [(0, 0), (0, -5), (-5, -5)]
  | 2, 0, true, false, 2 => [(0, 0), (-1, 0), (-1, 4), (0, 4), (0, 10)]
  | 2, 0, true, true, 0 => [(0, 0), (0, -10)]
  | 2, 0, true, true, 1 => [(0, 0), (-3, 0), (-3, -7), (-5, -7)]
  | 2, 0, true, true, 2 => [(0, 0), (0, 1), (-4, 1), (-4, -5), (-5, -5)]
  | 2, 0, true, true, 3 => [(0, 0), (1, 0), (1, 3), (0, 3), (0, 10)]
  | 2, 1, false, false, 0 => [(0, 0), (-1, 0), (-1, 7), (5, 7)]
  | 2, 1, false, false, 1 => [(0, 0), (0, 1), (3, 1), (3, -7), (-5, -7)]
  | 2, 1, false, false, 2 => [(0, 0), (0, -3), (-2, -3), (-2, -5), (-5, -5)]
  | 2, 1, false, true, 0 => [(0, 0), (4, 0), (4, 7), (5, 7)]
  | 2, 1, false, true, 1 => [(0, 0), (0, -10)]
  | 2, 1, false, true, 2 => [(0, 0), (-1, 0), (-1, -7), (-5, -7)]
  | 2, 1, false, true, 3 => [(0, 0), (0, 1), (-3, 1), (-3, -2), (-4, -2), (-4, -5), (-5, -5)]
  | 2, 1, true, false, 0 => [(0, 0), (4, 0), (4, 7), (5, 7)]
  | 2, 1, true, false, 1 => [(0, 0), (0, -7), (-5, -7)]
  | 2, 1, true, false, 2 => [(0, 0), (-2, 0), (-2, -5), (-5, -5)]
  | 2, 1, true, false, 3 => [(0, 0), (0, 10)]
  | 2, 2, false, false, 0 => [(0, 0), (0, 7), (5, 7)]
  | 2, 2, false, false, 1 => [(0, 0), (2, 0), (2, 5), (5, 5)]
  | 2, 2, false, false, 2 => [(0, 0), (0, -7), (-5, -7)]
  | 2, 2, false, false, 3 => [(0, 0), (-2, 0), (-2, -5), (-5, -5)]
  | 3, 0, false, false, 0 => [(0, 0), (1, 0), (1, -7), (-5, -7)]
  | 3, 0, false, false, 1 => [(0, 0), (0, -3), (-2, -3), (-2, -5), (-5, -5)]
  | 3, 0, false, false, 2 => [(0, 0), (-3, 0), (-3, -3), (-5, -3)]
  | 3, 0, false, true, 0 => [(0, 0), (1, 0), (1, -8), (0, -8), (0, -10)]
  | 3, 0, false, true, 1 => [(0, 0), (0, -7), (-5, -7)]
  | 3, 0, false, true, 2 => [(0, 0), (-3, 0), (-3, -5), (-5, -5)]
  | 3, 0, false, true, 3 => [(0, 0), (0, 1), (-4, 1), (-4, -3), (-5, -3)]
  | 3, 0, true, false, 0 => [(0, 0), (1, 0), (1, -2), (-1, -2), (-1, -7), (-5, -7)]
  | 3, 0, true, false, 1 => [(0, 0), (0, -1), (-2, -1), (-2, -5), (-5, -5)]
  | 3, 0, true, false, 2 => [(0, 0), (-3, 0), (-3, -3), (-5, -3)]
  | 3, 0, true, false, 3 => [(0, 0), (0, 10)]
  | 3, 1, false, false, 0 => [(0, 0), (1, 0), (1, 7), (5, 7)]
  | 3, 1, false, false, 1 => [(0, 0), (0, -7), (-5, -7)]
  | 3, 1, false, false, 2 => [(0, 0), (-3, 0), (-3, -5), (-5, -5)]
  | 3, 1, false, false, 3 => [(0, 0), (0, 1), (-4, 1), (-4, -3), (-5, -3)]
  | 4, 0, false, false, 0 => [(0, 0), (1, 0), (1, -7), (-5, -7)]
  | 4, 0, false, false, 1 => [(0, 0), (0, -1), (-1, -1), (-1, -5), (-5, -5)]
  | 4, 0, false, false, 2 => [(0, 0), (-3, 0), (-3, -3), (-5, -3)]
  | 4, 0, false, false, 3 => [(0, 0), (0, 1), (-4, 1), (-4, -1), (-5, -1)]
  | _, _, _, _, _ => [(0, 0), (1, 0)]

/-- The connector at one clockwise index. Outside the supported profiles the table uses
a single unit step as a default. -/
def route (A : RectangleAnchors) (i : Fin 4) : Route :=
  routeTable A.leftCount.val A.rightCount.val A.top A.bottom i.val

/-- Every connector starts at the rectangle center. -/
theorem route_head (A : RectangleAnchors) (i : Fin 4) : (A.route i).head? = some 0 := by
  obtain ⟨right, bottom, left, top⟩ := A
  fin_cases right <;> cases bottom <;> fin_cases left <;> cases top <;>
    fin_cases i <;> decide +kernel

/-- A valid connector reaches the anchor at its clockwise index. -/
theorem route_last {A : RectangleAnchors} (hA : A.points.length ≤ 4) (i : Fin 4)
    (hi : i.val < A.points.length) : (A.route i).getLast? = some A.points[i.val] := by
  revert hi hA
  obtain ⟨right, bottom, left, top⟩ := A
  fin_cases right <;> cases bottom <;> fin_cases left <;> cases top <;>
    fin_cases i <;> decide +kernel

/-- All connector segments are proper and axis aligned. -/
theorem route_orthogonal (A : RectangleAnchors) (i : Fin 4) : IsOrthogonal (A.route i) := by
  obtain ⟨right, bottom, left, top⟩ := A
  fin_cases right <;> cases bottom <;> fin_cases left <;> cases top <;>
    fin_cases i <;> decide +kernel

/-- Each rectangle connector is continuously simple. -/
theorem route_simple (A : RectangleAnchors) (i : Fin 4) : IsSimple (A.route i) := by
  apply isSimple_of_segmentContactCheck
  · obtain ⟨right, bottom, left, top⟩ := A
    fin_cases right <;> cases bottom <;> fin_cases left <;> cases top <;>
      fin_cases i <;> decide +kernel
  · obtain ⟨right, bottom, left, top⟩ := A
    fin_cases right <;> cases bottom <;> fin_cases left <;> cases top <;>
      fin_cases i <;> decide +kernel

/-- The continuous support of every connector stays inside the closed vertex rectangle. -/
theorem route_support_bounds {A : RectangleAnchors} {i : Fin 4} {p : ℝ × ℝ}
    (hp : p ∈ support (A.route i)) : -5 ≤ p.1 ∧ p.1 ≤ 5 ∧ -10 ≤ p.2 ∧ p.2 ≤ 10 := by
  have hb : ∀ q ∈ A.route i, -5 ≤ q.1 ∧ q.1 ≤ 5 ∧ -10 ≤ q.2 ∧ q.2 ≤ 10 := by
    obtain ⟨right, bottom, left, top⟩ := A
    fin_cases right <;> cases bottom <;> fin_cases left <;> cases top <;>
      fin_cases i <;> decide +kernel
  simpa using support_bounds_of_points hb hp

private theorem route_pair_check {A : RectangleAnchors} (hA : A.points.length ≤ 4)
    {i j : Fin 4} (hi : i.val < A.points.length) (hj : j.val < A.points.length) (hij : i ≠ j) :
    routeContactCheck [0] (A.route i) (A.route j) = true := by
  revert hi hj hij hA
  obtain ⟨right, bottom, left, top⟩ := A
  fin_cases right <;> cases bottom <;> fin_cases left <;> cases top <;>
    fin_cases i <;> fin_cases j <;> decide +kernel

/-- Distinct occupied connectors meet only at the rectangle center. -/
theorem route_pair_contact {A : RectangleAnchors} (hA : A.points.length ≤ 4) {i j : Fin 4}
    (hi : i.val < A.points.length) (hj : j.val < A.points.length) (hij : i ≠ j) {p : ℝ × ℝ}
    (hp : p ∈ support (A.route i)) (hq : p ∈ support (A.route j)) : p = realPoint 0 := by
  obtain ⟨q, hq', rfl⟩ := routeContactCheck_sound (route_pair_check hA hi hj hij) hp hq
  exact congrArg realPoint (List.mem_singleton.mp hq')

private def perimeter : Route := [(-5, -10), (5, -10), (5, 10), (-5, 10), (-5, -10)]

private theorem route_perimeter_check {A : RectangleAnchors} {i : Fin 4}
    (hi : i.val < A.points.length) :
    routeContactCheck [A.points[i.val]] (A.route i) perimeter = true := by
  revert hi
  obtain ⟨right, bottom, left, top⟩ := A
  fin_cases right <;> cases bottom <;> fin_cases left <;> cases top <;>
    fin_cases i <;> decide +kernel

/-- An occupied connector reaches the rectangle boundary only at its anchor. -/
theorem route_boundary_contact {A : RectangleAnchors} {i : Fin 4}
    (hi : i.val < A.points.length) {p : ℝ × ℝ} (hp : p ∈ support (A.route i))
    (hboundary : p.1 = -5 ∨ p.1 = 5 ∨ p.2 = -10 ∨ p.2 = 10) :
    p = realPoint A.points[i.val] := by
  obtain ⟨hx, hx', hy, hy'⟩ := route_support_bounds hp
  have ht : p ∈ support perimeter := by
    simp only [perimeter, support_cons_cons, Set.mem_union, segment, realPoint,
      Int.cast_neg, Int.cast_ofNat, mem_vertical, mem_horizontal, Set.mem_uIcc]
    rcases hboundary with h | h | h | h
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h, Or.inr ⟨hy, hy'⟩⟩)))
    · exact Or.inr (Or.inl ⟨h, Or.inl ⟨hy, hy'⟩⟩)
    · exact Or.inl ⟨h, Or.inl ⟨hx, hx'⟩⟩
    · exact Or.inr (Or.inr (Or.inl ⟨h, Or.inr ⟨hx, hx'⟩⟩))
  obtain ⟨q, hq, rfl⟩ := routeContactCheck_sound (route_perimeter_check hi) hp ht
  exact congrArg realPoint (List.mem_singleton.mp hq)

end Cslib.Orthogonal.RectangleAnchors
