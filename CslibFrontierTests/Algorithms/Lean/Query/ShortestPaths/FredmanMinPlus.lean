/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Algorithms.Lean.Query.ShortestPaths.FredmanMinPlus
meta import CslibFrontier.Algorithms.Lean.Query.ShortestPaths.FredmanMinPlus
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Concrete boundary and witness checks for `FredmanMinPlus`

Exercises `fredmanMinPlus` and `fredmanAPSP` on concrete `3 × 3` matrices with negative weights,
tied minima, and `⊤` (missing edge) entries, plus a boundary check at `n = 0` and a concrete
subcubic parameter check (`n = 65536`, where `12 * n ^ (5 / 2) * √(⌈log₂ (2 n)⌉ + 1) < n ^ 3`).
-/

public section

namespace CslibFrontierTests.Algorithms.Lean.Query.ShortestPaths.FredmanMinPlus

open MinTropical Cslib.Algorithms.ShortestPaths Cslib.Query

def leOracle : {ι : Type} → LEQuery (WithTop ℤ) ι → ι
  | _, .le a b => decide (a ≤ b)

private lemma leOracle_spec (a b : WithTop ℤ) : leOracle (.le a b) = decide (a ≤ b) := rfl

private def w (x : ℤ) : MinTropical (WithTop ℤ) := trop (x : WithTop ℤ)

/-- `3 × 3` matrix with negative weights, ties, and `⊤` entries (`0 : MinTropical (WithTop ℤ)`). -/
private def A₃ : Matrix (Fin 3) (Fin 3) (MinTropical (WithTop ℤ)) :=
  Matrix.of ![![w 2, 0, w (-1)], ![w 0, w 3, w 3], ![0, 0, 0]]

private def B₃ : Matrix (Fin 3) (Fin 3) (MinTropical (WithTop ℤ)) :=
  Matrix.of ![![w 1, w 5, 0], ![w (-2), w 0, w 4], ![w 4, w 2, 0]]

-- Concrete `(min, +)` product output check (exercising `⊤`, ties `0 + 5 = 3 + 2 = 5`, negative
-- weights `(-1) + 2 = 1` and `3 + (-2) = 1`, and an all-`⊤` row `2`).
example :
    (fredmanMinPlus 3 A₃ B₃).eval leOracle =
      Matrix.of ![![w 3, w 1, 0], ![w 1, w 3, w 7], ![0, 0, 0]] := by
  rw [eval_fredmanMinPlus leOracle leOracle_spec]
  decide

/-- `3`-vertex directed acyclic graph with a negative edge `1 → 2` of weight `-2`, zero diagonal,
and missing reverse edges (`0 : MinTropical (WithTop ℤ)` = `⊤`). -/
private def G₃ : Matrix (Fin 3) (Fin 3) (MinTropical (WithTop ℤ)) :=
  Matrix.of ![![w 0, w 4, w 5], ![0, w 0, w (-2)], ![0, 0, w 0]]

-- Concrete `fredmanAPSP` witness on a graph with a negative edge (`0 → 1 → 2` of length `2 < 5`)
-- and unreachable vertices (`2 → 0` has distance `⊤`), checking `NoNegCycle G₃` explicitly.
example :
    IsShortestDistances G₃ ((fredmanAPSP G₃).eval leOracle) ∧
      (fredmanAPSP G₃).eval leOracle =
        Matrix.of ![![w 0, w 4, w 2], ![0, w 0, w (-2)], ![0, 0, w 0]] := by
  have hnc : NoNegCycle G₃ := by
    intro i l hl
    have hstep : ∀ (a : Fin 3) (xs : List (Fin 3)),
        (a.val < (xs.getLastD a).val) ∨
        (a = xs.getLastD a ∧ 1 ≤ walkWeight G₃ a xs) ∨
        walkWeight G₃ a xs = 0 := by
      intro a xs
      induction xs generalizing a with
      | nil => exact Or.inr (Or.inl ⟨rfl, le_rfl⟩)
      | cons b rest ih =>
        have hlast : (b :: rest).getLastD a = rest.getLastD b := by
          cases rest <;> rfl
        rw [hlast, walkWeight]
        by_cases hab : a.val < b.val
        · rcases ih b with hlt | ⟨heq', _⟩ | h0
          · exact Or.inl (hab.trans hlt)
          · exact Or.inl (heq' ▸ hab)
          · exact Or.inr (Or.inr (by rw [h0, mul_zero]))
        · by_cases heq : a = b
          · subst heq
            have hdiag : G₃ a a = 1 := by fin_cases a <;> rfl
            rw [hdiag, one_mul]
            exact ih a
          · have hgt : b.val < a.val := by
              have hne : a.val ≠ b.val := fun h => heq (Fin.ext h)
              omega
            have hzero : G₃ a b = 0 := by
              fin_cases a <;> fin_cases b <;> dsimp only at hgt ⊢ <;> first | omega | rfl
            exact Or.inr (Or.inr (by rw [hzero, zero_mul]))
    rcases hstep i l with hlt | ⟨_, h1⟩ | h0
    · exact absurd (hl ▸ hlt) (lt_irrefl _)
    · exact h1
    · rw [h0]; exact le_top
  have hsd := isShortestDistances_fredmanAPSP leOracle leOracle_spec hnc
  refine ⟨hsd, ?_⟩
  have hpow := isShortestDistances_withOneDiag_pow hnc (k := 2) (by decide)
  rw [hsd.unique hpow]
  decide

-- Boundary check at `n = 0`: both `fredmanMinPlus` and `fredmanAPSP` make zero comparisons.
theorem countQueries_zero_boundary (W₀ : Matrix (Fin 0) (Fin 0) (MinTropical (WithTop ℤ))) :
    (fredmanMinPlus 0 W₀ W₀).countQueries leOracle = 0 ∧
      (fredmanAPSP W₀).countQueries leOracle = 0 := by
  have h1 := countQueries_fredmanMinPlus_le leOracle 0 W₀ W₀
  have h2 := countQueries_fredmanAPSP_le leOracle W₀
  simp only [Nat.cast_zero, Real.zero_rpow (by norm_num : (5 : ℝ) / 2 ≠ 0), mul_zero,
    zero_mul] at h1 h2
  exact ⟨Nat.eq_zero_of_le_zero (by exact_mod_cast h1),
    Nat.eq_zero_of_le_zero (by exact_mod_cast h2)⟩

-- Concrete quantitative subcubic witness (`n = 65536 = 256 ^ 2`): the `fredmanMinPlus` comparison
-- upper bound is strictly below `n ^ 3`.
theorem countQueries_subcubic_65536
    (A B : Matrix (Fin 65536) (Fin 65536) (MinTropical (WithTop ℤ))) :
    (((fredmanMinPlus 65536 A B).countQueries leOracle : ℕ) : ℝ) < (65536 : ℝ) ^ 3 := by
  refine (countQueries_fredmanMinPlus_le leOracle 65536 A B).trans_lt ?_
  have hclog : Nat.clog 2 (2 * 65536) = 17 := by decide
  rw [hclog]
  have hpow : ((65536 : ℕ) : ℝ) ^ ((5 : ℝ) / 2) = (256 : ℝ) ^ 5 := by
    rw [show ((65536 : ℕ) : ℝ) = (256 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
    norm_num
  have hsqrt : √((17 + 1 : ℕ) : ℝ) < 5 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  rw [hpow]
  nlinarith

-- Compiled runtime `#guard` checks executing `minVecQImpl` and `fredmanMinPlusImpl` against
-- explicit expected values and query counts under `leOracle` and a non-honest `revOracle`
-- exercising both `true` and `false` outcomes on `WithTop ℤ`.
private def revOracle : {ι : Type} → LEQuery (WithTop ℤ) ι → ι
  | _, .le (a : ℤ) (b : ℤ) => decide (b ≤ a)
  | _, .le _ ⊤ => true
  | _, .le ⊤ (_ : ℤ) => false

private def v₅ : Fin 5 → MinTropical (WithTop ℤ) :=
  ![w 3, 0, w (-2), w 4, w (-2)]

private def W₀ : Matrix (Fin 0) (Fin 0) (MinTropical (WithTop ℤ)) :=
  Matrix.of fun i _ => i.elim0

private def A₁ : Matrix (Fin 1) (Fin 1) (MinTropical (WithTop ℤ)) := Matrix.of ![![w (-3)]]
private def B₁ : Matrix (Fin 1) (Fin 1) (MinTropical (WithTop ℤ)) := Matrix.of ![![w 5]]

private def A₂₈ : Matrix (Fin 28) (Fin 28) (MinTropical (WithTop ℤ)) :=
  Matrix.of fun i k =>
    if k.val = 0 then w (i.val : ℤ) else if k.val = 1 then w (27 - (i.val : ℤ)) else 0

private def B₂₈ : Matrix (Fin 28) (Fin 28) (MinTropical (WithTop ℤ)) :=
  Matrix.of fun k j =>
    if k.val = 0 then w (j.val : ℤ) else if k.val = 1 then w (27 - (j.val : ℤ)) else 0

section
set_option linter.hashCommand false

#guard (minVecQImpl v₅).eval leOracle = w (-2)
#guard (minVecQImpl v₅).countQueries leOracle = 5
#guard (minVecQImpl v₅).eval revOracle = w 4
#guard (minVecQImpl v₅).countQueries revOracle = 5
#guard (minVecQImpl (Fin.elim0 : Fin 0 → MinTropical (WithTop ℤ))).eval leOracle = 0
#guard (minVecQImpl (Fin.elim0 : Fin 0 → MinTropical (WithTop ℤ))).countQueries leOracle = 0

#guard (fredmanMinPlusImpl 3 A₃ B₃).eval leOracle =
  Matrix.of ![![w 3, w 1, 0], ![w 1, w 3, w 7], ![0, 0, 0]]
#guard (fredmanMinPlusImpl 3 A₃ B₃).eval leOracle = A₃ * B₃
#guard (fredmanMinPlusImpl 3 A₃ B₃).countQueries leOracle = 45
#guard (fredmanMinPlusImpl 3 A₃ B₃).eval revOracle =
  Matrix.of ![![w 3, w 7, 0], ![w 7, w 5, w 7], ![0, 0, 0]]
#guard (fredmanMinPlusImpl 3 A₃ B₃).countQueries revOracle = 45

#guard (fredmanMinPlusImpl 0 W₀ W₀).eval leOracle = W₀ * W₀
#guard (fredmanMinPlusImpl 0 W₀ W₀).countQueries leOracle = 0

#guard (fredmanMinPlusImpl 1 A₁ B₁).eval leOracle = Matrix.of ![![w 2]]
#guard (fredmanMinPlusImpl 1 A₁ B₁).countQueries leOracle = 3

#guard fredmanBlockSize 28 = 2
#guard (fredmanMinPlusImpl 28 A₂₈ B₂₈).eval leOracle =
  Matrix.of fun i j => w (min ((i.val : ℤ) + j.val) (54 - i.val - j.val))
#guard (fredmanMinPlusImpl 28 A₂₈ B₂₈).countQueries leOracle = 12735
#guard (fredmanMinPlusImpl 28 A₂₈ B₂₈).eval revOracle =
  Matrix.of fun i j => w (max ((i.val : ℤ) + j.val) (54 - i.val - j.val))
#guard (fredmanMinPlusImpl 28 A₂₈ B₂₈).countQueries revOracle = 12735

end

/--
info: 'Cslib.Query.minVecQ_eq_minVecQImpl' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Cslib.Query.minVecQ_eq_minVecQImpl

/--
info: 'Cslib.Query.fredmanMinPlus_eq_fredmanMinPlusImpl' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Cslib.Query.fredmanMinPlus_eq_fredmanMinPlusImpl

end CslibFrontierTests.Algorithms.Lean.Query.ShortestPaths.FredmanMinPlus
