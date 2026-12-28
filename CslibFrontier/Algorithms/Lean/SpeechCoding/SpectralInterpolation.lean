/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Analysis.Convex.Combination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Interpolation of spectral amplitudes

The multiband excitation vocoders of Project 25 predict the logarithms of the spectral amplitudes of
a frame from those of the previous frame. If the number of harmonics changes, they interpolate
between two neighboring harmonics, and they subtract the mean over the harmonics.

## Main definitions

* `Cslib.interpolate`: linear interpolation of a sequence.
* `Cslib.extendByZero`: the values of a frame as a sequence, with harmonics numbered from one.

## Main results

* `Cslib.interpolate_mem_Icc`, `Cslib.mean_mem_Icc`: interpolated values, at `k ≥ 0`, and
  means over at least one harmonic stay in an interval that contains the values.
-/

public section

namespace Cslib

open Finset

/-- The linear interpolation of the sequence `x` at the real number `k`. -/
@[expose] noncomputable def interpolate (x : ℕ → ℝ) (k : ℝ) : ℝ :=
  (1 - (k - ⌊k⌋₊)) * x ⌊k⌋₊ + (k - ⌊k⌋₊) * x (⌊k⌋₊ + 1)

/-- Interpolation preserves differences. -/
theorem interpolate_sub (x y : ℕ → ℝ) (k : ℝ) :
    interpolate (x - y) k = interpolate x k - interpolate y k := by
  simp only [interpolate, Pi.sub_apply]
  ring

/-- For `k ≥ 0`, the interpolated value lies in each interval that contains the values. -/
theorem interpolate_mem_Icc {x : ℕ → ℝ} {a b k : ℝ} (hk : 0 ≤ k) (h : ∀ n, x n ∈ Set.Icc a b) :
    interpolate x k ∈ Set.Icc a b :=
  convex_Icc a b (h _) (h _) (sub_nonneg.2 (sub_left_le_of_le_add (Nat.lt_floor_add_one k).le))
    (sub_nonneg.2 (Nat.floor_le hk)) (sub_add_cancel _ _)

/-- The mean over at least one harmonic lies in each interval that contains the values. -/
theorem mean_mem_Icc {L : ℕ} (hL : 1 ≤ L) {y : ℕ → ℝ} {a b : ℝ}
    (h : ∀ l ∈ Icc 1 L, y l ∈ Set.Icc a b) : (∑ l ∈ Icc 1 L, y l) / L ∈ Set.Icc a b := by
  have hL₀ : (L : ℝ) ≠ 0 := by exact_mod_cast (Nat.one_le_iff_ne_zero.1 hL)
  have := (convex_Icc a b).sum_mem (t := Icc 1 L) (w := fun _ => (L : ℝ)⁻¹) (z := y)
    (fun _ _ => by positivity) (by simp [hL₀]) h
  rwa [← smul_sum, smul_eq_mul, mul_comm, ← div_eq_mul_inv] at this

/-- The values of a frame with `L` harmonics, numbered from one, and zero elsewhere. -/
@[expose] def extendByZero {L : ℕ} (T : Fin L → ℝ) (l : ℕ) : ℝ :=
  if h : l - 1 < L ∧ l ≠ 0 then T ⟨l - 1, h.1⟩ else 0

/-- The value at the harmonic `l + 1` is the entry number `l`. -/
@[simp]
theorem extendByZero_succ {L : ℕ} (T : Fin L → ℝ) (l : Fin L) : extendByZero T (l + 1) = T l := by
  simp [extendByZero]

end Cslib
