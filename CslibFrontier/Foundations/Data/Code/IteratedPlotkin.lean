/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.Code.Linear
import CslibFrontier.Foundations.Data.Code.GeneratorMatrix
import CslibFrontier.Foundations.Data.Code.PlotkinConstruction
public import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.Choose.Sum

/-!
# Iterated Plotkin codes

Exercise 2.19(4) of [GuruswamiRudraSudan2025] omits the order-one step and prints
length `m` at the boundary. We use length `2^m` throughout and include order one.
The diagonal full-space case follows from the dimension formula.
-/

public section

namespace Cslib.Code

open Matrix Finset Module

private noncomputable def splitPower (m : ℕ) :
    Fin (2 ^ (m + 1)) ≃ Fin (2 ^ m) ⊕ Fin (2 ^ m) :=
  Fintype.equivOfCardEq (by simp [pow_succ, mul_two])

/-- Order `r` at depth `m`, obtained by doubling two constituent codes. Order zero
is repetition. Orders above the depth saturate at the full space. -/
noncomputable def iteratedPlotkin : (m : ℕ) → ℕ → Submodule (ZMod 2) (Fin (2 ^ m) → ZMod 2)
  | 0, _ => LinearMap.range (replicateRow (Fin 1) 1).vecMulLinear
  | _ + 1, 0 => LinearMap.range (replicateRow (Fin 1) 1).vecMulLinear
  | m + 1, r + 1 =>
    (LinearMap.range (plotkinMap (iteratedPlotkin m (r + 1)) (iteratedPlotkin m r))).map
      (LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) (splitPower m)).toLinearMap

theorem finrank_iteratedPlotkin (m r : ℕ) :
    finrank (ZMod 2) (iteratedPlotkin m r) = ∑ i ∈ range (r + 1), m.choose i := by
  induction m generalizing r with
  | zero =>
    rw [iteratedPlotkin, finrank_range_replicateRow_one, sum_range_succ']
    simp
  | succ m ih =>
    cases r with
    | zero => rw [iteratedPlotkin, finrank_range_replicateRow_one]; simp
    | succ r =>
      rw [iteratedPlotkin, LinearEquiv.finrank_map_eq, finrank_range_plotkinMap, ih, ih,
        sum_range_succ' (Nat.choose (m + 1)), sum_range_succ' (Nat.choose m) (r + 1)]
      simp only [Nat.choose_succ_succ, sum_add_distrib, Nat.choose_zero_right]
      ac_rfl

theorem iteratedPlotkin_diagonal (m : ℕ) : iteratedPlotkin m m = ⊤ := by
  apply Submodule.eq_top_of_finrank_eq
  rw [finrank_iteratedPlotkin, Nat.sum_range_choose, finrank_pi, Fintype.card_fin]

theorem minDist_iteratedPlotkin (m r : ℕ) :
    minDist (iteratedPlotkin m r : Set (Fin (2 ^ m) → ZMod 2)) = 2 ^ (m - r) := by
  induction m generalizing r with
  | zero => simp [iteratedPlotkin, minDist_range_replicateRow_one]
  | succ m ih =>
    cases r with
    | zero => simp [iteratedPlotkin, minDist_range_replicateRow_one]
    | succ r =>
      rw [iteratedPlotkin, minDist_map_funCongrLeft, minDist_range_plotkinMap, ih, ih,
        Nat.succ_sub_succ_eq_sub, ← pow_succ']
      exact min_eq_right (pow_le_pow_right₀ (by decide) (by omega))

end Cslib.Code
