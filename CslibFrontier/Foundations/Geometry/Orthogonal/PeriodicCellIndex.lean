/-
Copyright (c) 2026 lean-trominoes contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean-trominoes contributors, Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Geometry.Orthogonal.PeriodicDrawing
import Mathlib.Tactic.FinCases

/-!
# Integer representatives in half-open period cells

Euclidean division gives a canonical period cell for each grid point, including points on
seams and points with negative coordinates. The residual position is unchanged by any period
shift. When only the horizontal direction is periodic, the vertical coordinate is retained.

Adapted from the cell decomposition in the lean-trominoes raw bend subdivision, revision
96661a4d0aec857da619478f5f6ac0e3b4011f9c, module
LeanTrominoes.Graphs.Drawings.Refinement.Polygonal.PeriodicGridDrawingRawBendSubdivision.
-/

public section

namespace Cslib.Orthogonal.PeriodicDrawing

variable {V : Type*} {d : ℕ} {G : PeriodicGraph V d}

/-- The period indices of an integer point, formed by Euclidean division in periodic axes. -/
@[expose] def cellIndex (D : PeriodicDrawing G) (p : Point) (i : Fin d) : ℤ :=
  if i.val = 0 then p.1 / D.gridSize else if i.val = 1 then p.2 / D.gridSize else 0

/-- The grid point remaining after subtracting its canonical period offset. -/
@[expose] def cellRepresentative (D : PeriodicDrawing G) (p : Point) : Point :=
  p - D.cellOffset (D.cellIndex p)

/-- A representative and its period offset reconstruct the original integer point. -/
theorem cellRepresentative_add_offset (D : PeriodicDrawing G) (p : Point) :
    D.cellRepresentative p + D.cellOffset (D.cellIndex p) = p :=
  sub_add_cancel _ _

/-- The representative reduces periodic coordinates modulo the period and retains other axes. -/
theorem cellRepresentative_eq (D : PeriodicDrawing G) (p : Point) :
    D.cellRepresentative p =
      (if 0 < d then p.1 % D.gridSize else p.1, if 1 < d then p.2 % D.gridSize else p.2) := by
  rw [cellRepresentative, cellOffset_eq_cellCoordinates, cellCoordinates_eq]
  apply Prod.ext
  · by_cases h : 0 < d <;>
      simp [h, cellIndex, Int.emod_def]
  · by_cases h : 1 < d <;>
      simp [h, cellIndex, Int.emod_def]

/-- Each periodic coordinate of the representative is in its half-open base interval. -/
theorem cellRepresentative_mem_halfOpen (D : PeriodicDrawing G)
    (hgrid : 0 < D.gridSize) (p : Point) :
    (0 < d → (D.cellRepresentative p).1 ∈ Set.Ico 0 (D.gridSize : ℤ)) ∧
      (1 < d → (D.cellRepresentative p).2 ∈ Set.Ico 0 (D.gridSize : ℤ)) := by
  have hk : (0 : ℤ) < D.gridSize := by exact_mod_cast hgrid
  have hmod (i : ℤ) : i % (D.gridSize : ℤ) ∈ Set.Ico 0 (D.gridSize : ℤ) :=
    ⟨Int.emod_nonneg _ hk.ne', Int.emod_lt_of_pos _ hk⟩
  rw [cellRepresentative_eq]
  exact ⟨fun h => by simpa only [ite_eq_left h] using hmod p.1,
    fun h => by simpa only [ite_eq_left h] using hmod p.2⟩

/-- Translating by a period increments the canonical cell index by the same period vector. -/
theorem cellIndex_add_offset (D : PeriodicDrawing G) (hd : d ≤ 2)
    (hgrid : D.gridSize ≠ 0) (p : Point) (z : Fin d → ℤ) :
    D.cellIndex (p + D.cellOffset z) = D.cellIndex p + z := by
  have hk : (D.gridSize : ℤ) ≠ 0 := by exact_mod_cast hgrid
  have hd' : d = 0 ∨ d = 1 ∨ d = 2 := by omega
  rcases hd' with rfl | rfl | rfl
  · exact Subsingleton.elim _ _
  · funext i
    fin_cases i
    simp only [cellIndex, cellOffset_one, ↓reduceIte, Pi.add_apply, Prod.fst_add]
    exact Int.add_mul_ediv_left _ _ hk
  · funext i
    fin_cases i
    · simp only [cellIndex, cellOffset_two, ↓reduceIte, Pi.add_apply, Prod.fst_add]
      exact Int.add_mul_ediv_left _ _ hk
    · simp only [cellIndex, cellOffset_two, one_ne_zero, ↓reduceIte, Pi.add_apply,
        Prod.snd_add]
      exact Int.add_mul_ediv_left _ _ hk

/-- Translating by a period preserves the canonical integer representative. -/
theorem cellRepresentative_add_period (D : PeriodicDrawing G) (p : Point) (z : Fin d → ℤ) :
    D.cellRepresentative (p + D.cellOffset z) = D.cellRepresentative p := by
  rw [cellRepresentative_eq, cellRepresentative_eq, cellOffset_eq_cellCoordinates,
    cellCoordinates_eq]
  apply Prod.ext
  · by_cases h : 0 < d <;>
      simp [h, Int.add_mul_emod_self_left]
  · by_cases h : 1 < d <;>
      simp [h, Int.add_mul_emod_self_left]

end Cslib.Orthogonal.PeriodicDrawing
