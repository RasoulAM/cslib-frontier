/-
Copyright (c) 2026 lean-trominoes contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine, Stefan Langerman
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Geometry.Orthogonal.Neighborhood
public import CslibFrontier.Foundations.Geometry.Orthogonal.PairedPorts
public import CslibFrontier.Foundations.Geometry.Orthogonal.Trim
import Mathlib.Tactic.FinCases

/-!
# Local fans for degree-three vertex normalization

Three routes leave a vertex west, north, and east and meet the three occupied sides of a square
of radius eight. The selected old side is joined to the westward route. Each route is simple,
stays inside the square, and touches its perimeter at its prescribed port alone. Distinct
routes meet only at the center.

The table is adapted from
[`DegreeThreeVertexNormalizationSelectedTemplates.lean`](https://github.com/edemaine/lean-trominoes/blob/96661a4d0aec857da619478f5f6ac0e3b4011f9c/LeanTrominoes/SAT/Planar/OccurrenceSplit/DegreeThreeVertexNormalizationSelectedTemplates.lean),
the local construction for [Tromino2025, Lemma 2.3]. The global refinement of a periodic drawing
also requires clipping the original routes and proving the compatibility of all replacements.
-/

public section

namespace Cslib.Orthogonal

/-- The closed perimeter of the square of radius eight, represented as a polygonal route. -/
@[expose] def fanPerimeter : Route := [(-8, -8), (8, -8), (8, 8), (-8, 8), (-8, -8)]

/-- Three routes for replacing a degree-three vertex, indexed by the new west, north, and
east directions. Exterior sides use the same indices as `PairedPorts.neighbor`. -/
structure DegreeThreeFan (omitted selected : Fin 4) where
  /-- Exterior side reached by each route. -/
  side : Fin 3 → Fin 4
  /-- Route from the center to the exterior side midpoint. -/
  route : Fin 3 → Route
  /-- The three exterior sides are distinct. -/
  sides_injective : Function.Injective side
  /-- The unused old side is omitted. -/
  side_ne_omitted : ∀ i, side i ≠ omitted
  /-- The westward route reaches the selected exterior side. -/
  west_side : side 0 = selected
  /-- Each route begins at the center and ends at its side midpoint. -/
  endpoints : ∀ i, (route i).head? = some 0 ∧
    (route i).getLast? = some (8 • PairedPorts.neighbor (side i))
  /-- The outgoing directions at the center are west, north, and east in index order. -/
  direction_eq : ∀ i, direction 0 ((route i).tail.headD 0) = Layout.portStep i
  /-- Every route has proper axis-aligned segments. -/
  orthogonal : ∀ i, IsOrthogonal (route i)
  /-- Every route is continuously simple. -/
  simple : ∀ i, IsSimple (route i)
  /-- Every route stays in the closed square. -/
  in_box : ∀ i, ∀ p ∈ support (route i), inPointBox 0 8 p
  /-- Distinct routes have no common point except the center. -/
  pair_contacts : ∀ i j, i ≠ j → ∀ p ∈ support (route i), p ∈ support (route j) →
    p = realPoint 0
  /-- A route can reach the perimeter only at its own prescribed port. -/
  perimeter_contact : ∀ i, ∀ p ∈ support (route i), p ∈ support fanPerimeter →
    p = realPoint (8 • PairedPorts.neighbor (side i))

namespace DegreeThreeFan

private def baseSide : Fin 4 → Fin 3 → Fin 4
  | 0, 0 | 3, 0 => 2
  | 1, 0 | 2, 0 | 3, 1 => 0
  | 0, 1 | 1, 1 | 2, 1 => 3
  | 1, 2 => 2
  | _, _ => 1

private def sideFor (omitted selected : Fin 4) (i : Fin 3) : Fin 4 :=
  let shift : Fin 3 :=
    if baseSide omitted 0 = selected then 0 else if baseSide omitted 1 = selected then 1 else 2
  baseSide omitted (i + shift)

private def template : Fin 4 → Fin 4 → Fin 3 → Route
  | 1, 3, 0 => [(0, 0), (-1, 0), (-1, -1), (3, -1), (3, 4), (1, 4), (1, 6), (0, 6), (0, 8)]
  | 1, 3, 1 => [(0, 0), (0, 1), (-2, 1), (-2, -7), (0, -7), (0, -8)]
  | 1, 3, 2 => [(0, 0), (1, 0), (1, 2), (-3, 2), (-3, 1), (-5, 1), (-5, 0), (-8, 0)]
  | 1, 0, 0 => [(0, 0), (-8, 0)]
  | 1, 0, 1 => [(0, 0), (0, 8)]
  | 1, 0, 2 => [(0, 0), (1, 0), (1, -7), (0, -7), (0, -8)]
  | 1, 2, 0 => [(0, 0), (-1, 0), (-1, -6), (0, -6), (0, -8)]
  | 1, 2, 1 => [(0, 0), (0, 1), (-5, 1), (-5, 0), (-8, 0)]
  | 1, 2, 2 => [(0, 0), (1, 0), (1, 5), (0, 5), (0, 8)]
  | 3, 1, 0 => [(0, 0), (-1, 0), (-1, 2), (3, 2), (3, 0), (8, 0)]
  | 3, 1, 1 => [(0, 0), (0, 1), (2, 1), (2, -7), (0, -7), (0, -8)]
  | 3, 1, 2 => [(0, 0), (1, 0), (1, -1), (-3, -1), (-3, 0), (-8, 0)]
  | 3, 0, 0 => [(0, 0), (-1, 0), (-1, -1), (-2, -1), (-2, -2), (-7, -2), (-7, 0), (-8, 0)]
  | 3, 0, 1 => [(0, 0), (0, 1), (3, 1), (3, 0), (8, 0)]
  | 3, 0, 2 => [(0, 0), (1, 0), (1, -6), (0, -6), (0, -8)]
  | 3, 2, 0 => [(0, 0), (-1, 0), (-1, -1), (0, -1), (0, -8)]
  | 3, 2, 1 => [(0, 0), (0, 1), (-6, 1), (-6, 0), (-8, 0)]
  | 3, 2, 2 => [(0, 0), (8, 0)]
  | 0, 1, 0 => [(0, 0), (-1, 0), (-1, -1), (6, -1), (6, 0), (8, 0)]
  | 0, 1, 1 => [(0, 0), (0, 1), (-2, 1), (-2, -6), (-1, -6), (-1, -7), (0, -7), (0, -8)]
  | 0, 1, 2 => [(0, 0), (1, 0), (1, 2), (0, 2), (0, 8)]
  | 0, 3, 0 => [(0, 0), (-1, 0), (-1, 3), (0, 3), (0, 8)]
  | 0, 3, 1 => [(0, 0), (0, 1), (5, 1), (5, 0), (8, 0)]
  | 0, 3, 2 => [(0, 0), (1, 0), (1, -1), (0, -1), (0, -8)]
  | 0, 2, 0 => [(0, 0), (-1, 0), (-1, -7), (0, -7), (0, -8)]
  | 0, 2, 1 => [(0, 0), (0, 8)]
  | 0, 2, 2 => [(0, 0), (8, 0)]
  | 2, 1, 0 => [(0, 0), (-1, 0), (-1, -1), (2, -1), (2, 0), (8, 0)]
  | 2, 1, 1 => [(0, 0), (0, 1), (-5, 1), (-5, 0), (-8, 0)]
  | 2, 1, 2 => [(0, 0), (1, 0), (1, 7), (0, 7), (0, 8)]
  | 2, 3, 0 => [(0, 0), (-1, 0), (-1, 6), (0, 6), (0, 8)]
  | 2, 3, 1 => [(0, 0), (0, 1), (7, 1), (7, 0), (8, 0)]
  | 2, 3, 2 => [(0, 0), (1, 0), (1, -1), (-7, -1), (-7, 0), (-8, 0)]
  | 2, 0, 0 => [(0, 0), (-8, 0)]
  | 2, 0, 1 => [(0, 0), (0, 8)]
  | 2, 0, 2 => [(0, 0), (2, 0), (2, 1), (7, 1), (7, 0), (8, 0)]
  | _, _, _ => []

private theorem template_spec {omitted selected : Fin 4} (h : selected ≠ omitted) (i : Fin 3) :
    (template omitted selected i).head? = some 0 ∧
    (template omitted selected i).getLast? =
      some (8 • PairedPorts.neighbor (sideFor omitted selected i)) ∧
    direction 0 ((template omitted selected i).tail.headD 0) = Layout.portStep i ∧
    IsOrthogonal (template omitted selected i) ∧
    ∀ p ∈ template omitted selected i, -8 ≤ p.1 ∧ p.1 ≤ 8 ∧ -8 ≤ p.2 ∧ p.2 ≤ 8 := by
  revert h
  fin_cases omitted <;> fin_cases selected <;> fin_cases i <;> decide +kernel

private theorem template_simple {omitted selected : Fin 4} (h : selected ≠ omitted) (i : Fin 3) :
    IsSimple (template omitted selected i) := by
  apply isSimple_of_segmentContactCheck
  · revert h
    fin_cases omitted <;> fin_cases selected <;> fin_cases i <;> decide +kernel
  · revert h
    fin_cases omitted <;> fin_cases selected <;> fin_cases i <;> decide +kernel

private theorem template_pair_check {omitted selected : Fin 4} (h : selected ≠ omitted)
    {i j : Fin 3} (hij : i ≠ j) :
    routeContactCheck [0] (template omitted selected i) (template omitted selected j) = true := by
  revert h hij
  fin_cases omitted <;> fin_cases selected <;> fin_cases i <;> fin_cases j <;> decide +kernel

private theorem template_perimeter_check {omitted selected : Fin 4} (h : selected ≠ omitted)
    (i : Fin 3) :
    routeContactCheck [8 • PairedPorts.neighbor (sideFor omitted selected i)]
      (template omitted selected i) fanPerimeter = true := by
  revert h
  fin_cases omitted <;> fin_cases selected <;> fin_cases i <;> decide +kernel

/-- Build the isolated fan with the chosen old side fed by the westward route. -/
def normalize {omitted selected : Fin 4} (h : selected ≠ omitted) :
    DegreeThreeFan omitted selected where
  side := sideFor omitted selected
  route := template omitted selected
  sides_injective := by
    intro i j hij
    revert h hij
    fin_cases omitted <;> fin_cases selected <;> fin_cases i <;> fin_cases j <;> decide +kernel
  side_ne_omitted := by
    intro i
    revert h
    fin_cases omitted <;> fin_cases selected <;> fin_cases i <;> decide +kernel
  west_side := by
    revert h
    fin_cases omitted <;> fin_cases selected <;> decide +kernel
  endpoints i := ⟨(template_spec h i).1, (template_spec h i).2.1⟩
  direction_eq i := (template_spec h i).2.2.1
  orthogonal i := (template_spec h i).2.2.2.1
  simple := template_simple h
  in_box i p hp := by
    obtain ⟨_, _, _, _, hbounds⟩ := template_spec h i
    simpa [inPointBox] using support_bounds_of_points hbounds hp
  pair_contacts i j hij p hi hj := by
    obtain ⟨q, hq, rfl⟩ := routeContactCheck_sound (template_pair_check h hij) hi hj
    exact congrArg realPoint (List.mem_singleton.mp hq)
  perimeter_contact i p hi hp := by
    obtain ⟨q, hq, rfl⟩ := routeContactCheck_sound (template_perimeter_check h i) hi hp
    exact congrArg realPoint (List.mem_singleton.mp hq)

private example : Nonempty (DegreeThreeFan 3 1) :=
  ⟨normalize (by decide)⟩

end DegreeThreeFan

end Cslib.Orthogonal
