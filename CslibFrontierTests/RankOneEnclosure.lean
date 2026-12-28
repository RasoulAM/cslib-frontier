/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Algorithms.LinearAlgebra.RankOneEnclosure
import Mathlib.Tactic.FinCases

/-!
# Tests for `Cslib.LinearAlgebra.RankOneCert`

Every acceptance and rejection below is closed by `decide +kernel`, so the kernel evaluates the
checker. The cases: a source behind a resistance with a load, both within 1 %, with the caller's
form of the result; a bound that holds but lies inside the slack of the enclosure; three
conductances in nodal form, where the vectors `a_k`, `b_k` are not unit vectors; a box without
parameters; and malformed or wrong data (a vector of the wrong length, a negative radius, a short
`v`, a wrong inverse, a singular centre, radii too large for a contraction).
-/

public section

namespace Cslib.LinearAlgebra.RankOneEnclosureTests

open Matrix Mathlib.Tactic.Matrix Cslib.LinearAlgebra

/-! ### A source behind a resistance, with a load -/

/-- A source of `10` behind a resistance `R`, loaded with a conductance `g`. The unknowns are the
voltage `u` of the load and the current `i`: `-g u + i = 0` and `u + R i = 10`. Both `g` and `R`
are within 1 % of `1`; they move the entries `(0, 0)` and `(1, 1)`. -/
def divider : RankOneBox :=
  ⟨[[-1, 1], [1, 1]], [[1, 0], [0, 1]], [[1, 0], [0, 1]], [1/100, 1/100]⟩

/-- The inverse of the centre, `v = (1, 1)` and `t = (51/10, 51/10)`. -/
def dividerCert : RankOneCert := ⟨[[-1/2, 1/2], [1/2, 1/2]], [1, 1], [51/10, 51/10]⟩

/-- The box alone: every matrix of the box is invertible. -/
theorem divider_box : dividerCert.checkBox 2 2 divider = true := by decide +kernel

/-- The structure `IsRankOneContraction` has an instance. -/
example : IsRankOneContraction (realOfRows 2 2 divider.center) (realOfRows 2 2 dividerCert.inv)
    (fun k : Fin 2 => divider.aVec 2 k) (fun k : Fin 2 => divider.bVec 2 k)
    (realOfList 2 divider.radius) (realOfList 2 dividerCert.v) :=
  dividerCert.isRankOneContraction_of_checkBox divider_box

/-- The voltage is `5` at the centre, and the spread is `51/1000`. -/
theorem divider_ok : dividerCert.check 2 2 divider [0, 10] [1, 0] (494/100) (506/100) = true := by
  decide +kernel

/-- The caller's form: for every load and resistance within 1 % the equations have one solution,
and its voltage is between `4.94` and `5.06`. -/
theorem divider_voltage {g R : ℝ} (hg : |g - 1| ≤ 1 / 100) (hR : |R - 1| ≤ 1 / 100) :
    (∃! z : Fin 2 → ℝ, !![-g, 1; 1, R] *ᵥ z = ![0, 10]) ∧
      ∀ z : Fin 2 → ℝ, !![-g, 1; 1, R] *ᵥ z = ![0, 10] →
        494 / 100 ≤ z 0 ∧ z 0 ≤ 506 / 100 := by
  have hM : divider.matrix 2 ![1 - g, R - 1] = !![-g, 1; 1, R] := by
    ext i j
    rw [RankOneBox.matrix_apply]
    fin_cases i <;> fin_cases j
    · simp [divider, rowsEntry, Fin.sum_univ_two]
      ring
    · simp [divider, rowsEntry, Fin.sum_univ_two]
    · simp [divider, rowsEntry, Fin.sum_univ_two]
    · simp [divider, rowsEntry, Fin.sum_univ_two]
  have hr : realOfList 2 [0, 10] = ![0, 10] := by
    ext i
    fin_cases i <;> simp [realOfList, ofList_apply]
  have hh (z : Fin 2 → ℝ) : realOfList 2 [1, 0] ⬝ᵥ z = z 0 := by
    simp [realOfList, ofList_apply, dotProduct, Fin.sum_univ_two]
  have h := dividerCert.sound divider_ok (δ := ![1 - g, R - 1]) fun k => by
    fin_cases k
    · simpa [divider, realOfList, ofList_apply, abs_sub_comm] using hg
    · simpa [divider, realOfList, ofList_apply] using hR
  simp only [hM, hr, hh] at h
  exact ⟨h.1, fun z hz => by simpa using h.2 z hz⟩

/-- A bound inside the slack is rejected. The voltage `10 / (1 + g R)` is at least
`10 / 2.0201 > 4.9495`, but the enclosure only reaches `5 - 5.051/100 < 4.9495`, even with the
least admissible `t`. -/
example : (⟨[[-1/2, 1/2], [1/2, 1/2]], [1, 1], [5051/1000, 5051/1000]⟩ : RankOneCert).check 2 2
    divider [0, 10] [1, 0] (49495/10000) (506/100) = false := by decide +kernel

/-- A `t` that is too small for the right-hand side is rejected. -/
example : (⟨[[-1/2, 1/2], [1/2, 1/2]], [1, 1], [5, 5]⟩ : RankOneCert).check 2 2
    divider [0, 10] [1, 0] (494/100) (506/100) = false := by decide +kernel

/-! ### Three conductances in nodal form -/

/-- A current `3` into node 1; conductances `g₁` from node 1 to ground, `g₂` between the nodes and
`g₃` from node 2 to ground, each within 5 % of `1`. The equations are
`(g₁ + g₂) u₁ - g₂ u₂ = 3` and `-g₂ u₁ + (g₂ + g₃) u₂ = 0`, so `g₂` moves the matrix along
`(1, -1) (1, -1)ᵀ`. -/
def ladder : RankOneBox :=
  ⟨[[2, -1], [-1, 2]], [[1, 0], [1, -1], [0, 1]], [[1, 0], [1, -1], [0, 1]],
    [1/20, 1/20, 1/20]⟩

def ladderCert : RankOneCert := ⟨[[2/3, 1/3], [1/3, 2/3]], [1, 1, 1], [11/5, 6/5, 6/5]⟩

/-- The voltage of node 2 is `1` at the centre and stays between `0.9` and `1.1`. -/
example : ladderCert.check 2 3 ladder [3, 0] [0, 1] (9/10) (11/10) = true := by decide +kernel

/-- The spread is `29/300`, so `0.91` is not reached. -/
example : ladderCert.check 2 3 ladder [3, 0] [0, 1] (91/100) (11/10) = false := by decide +kernel

/-! ### No parameters -/

/-- Without parameters the check is `Y F_c = 1` and the reading at the centre. -/
example : (⟨[[-1/2, 1/2], [1/2, 1/2]], [], []⟩ : RankOneCert).check 2 0
    ⟨[[-1, 1], [1, 1]], [], [], []⟩ [0, 10] [1, 0] 5 5 = true := by decide +kernel

/-! ### Malformed and wrong data -/

/-- A vector `a_k` of the wrong length. -/
example : dividerCert.checkBox 2 2
    ⟨[[-1, 1], [1, 1]], [[1], [0, 1]], [[1, 0], [0, 1]], [1/100, 1/100]⟩ = false := by
  decide +kernel

/-- More vectors than radii. -/
example : dividerCert.checkBox 2 2
    ⟨[[-1, 1], [1, 1]], [[1, 0], [0, 1], [1, 1]], [[1, 0], [0, 1], [1, 1]],
      [1/100, 1/100]⟩ = false := by
  decide +kernel

/-- A negative radius: the box would be empty. -/
example : dividerCert.checkBox 2 2
    ⟨[[-1, 1], [1, 1]], [[1, 0], [0, 1]], [[1, 0], [0, 1]], [1/100, -1/100]⟩ = false := by
  decide +kernel

/-- A vector `v` with a missing entry. -/
example : (⟨[[-1/2, 1/2], [1/2, 1/2]], [1], [51/10, 51/10]⟩ : RankOneCert).checkBox 2 2 divider =
    false := by decide +kernel

/-- A wrong inverse. -/
example : (⟨[[-1/2, 1/2], [1/2, 1/3]], [1, 1], [51/10, 51/10]⟩ : RankOneCert).checkBox 2 2 divider =
    false := by decide +kernel

/-- A singular centre has no inverse; the same vectors are rejected. -/
example : dividerCert.checkBox 2 2
    ⟨[[1, 1], [1, 1]], [[1, 0], [0, 1]], [[1, 0], [0, 1]], [1/100, 1/100]⟩ = false := by
  decide +kernel

/-- Radii too large: `g = 0`, `R = -1` is in the box and makes the matrix singular, and `v` is
not mapped below itself. -/
example : dividerCert.checkBox 2 2
    ⟨[[-1, 1], [1, 1]], [[1, 0], [0, 1]], [[1, 0], [0, 1]], [2, 2]⟩ = false := by
  decide +kernel

end Cslib.LinearAlgebra.RankOneEnclosureTests
