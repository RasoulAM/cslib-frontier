/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Tactic.Linarith

/-!
# Rounding in a left-to-right dot product

[GolubVanLoan2013], §2.7.6, pp. 98–99. The relative-error model supplies a
perturbation for each product and addition. No independence or sign condition
is needed. The model does not certify the range of any particular format.
-/

public section

namespace Cslib.LinearAlgebra

open Finset

variable {n : ℕ} {u : ℝ}

/-- Lemma 2.7.1. Accumulating bounded relative errors costs at most 1.01 times
the sum of their uniform budgets when that sum is at most 0.01. -/
theorem relativeError_prod_le (δ : Fin n → ℝ)
    (hδ : ∀ i, |δ i| ≤ u) (hn : n * u ≤ 0.01) :
    |(∏ i, (1 + δ i)) - 1| ≤ 1.01 * (n * u) := by
  have hp := univ.norm_prod_one_add_sub_one_le δ
  simp only [Real.norm_eq_abs] at hp
  have hs : ∑ i, |δ i| ≤ n * u := by
    simpa using sum_le_sum (s := univ) (fun i _ => hδ i)
  have hnu : 0 ≤ n * u := (sum_nonneg fun i _ => abs_nonneg (δ i)).trans hs
  have he := Real.abs_exp_sub_one_sub_id_le (x := n * u)
    (by rw [abs_of_nonneg hnu]; linarith)
  exact hp.trans (by linarith [Real.exp_le_exp.mpr hs,
    (abs_le.mp he).2, mul_le_mul_of_nonneg_right hn hnu])

/-- Recurrence (2.7.9). The first product is stored directly, so the
addition perturbation at index zero is ignored. -/
noncomputable def roundedDot : {m : ℕ} → (Fin m → ℝ) → (Fin m → ℝ) →
    (Fin m → ℝ) → (Fin m → ℝ) → ℝ
  | 0, _, _, _, _ => 0
  | m + 1, x, y, δ, ε =>
    let i := Fin.last m
    (roundedDot (x ∘ Fin.castSucc) (y ∘ Fin.castSucc) (δ ∘ Fin.castSucc)
      (ε ∘ Fin.castSucc) + x i * y i * (1 + δ i)) * (1 + if m = 0 then 0 else ε i)

/-- Empty accumulation has no local operations. -/
theorem roundedDot_empty (x y δ ε : Fin 0 → ℝ) : roundedDot x y δ ε = 0 := by rw [roundedDot]

/-- Append a rounded product, skipping addition rounding on the first step. -/
theorem roundedDot_succ (x y δ ε : Fin (n + 1) → ℝ) :
    roundedDot x y δ ε =
      (roundedDot (x ∘ Fin.castSucc) (y ∘ Fin.castSucc) (δ ∘ Fin.castSucc)
        (ε ∘ Fin.castSucc) + x (Fin.last n) * y (Fin.last n) * (1 + δ (Fin.last n))) *
        (1 + if n = 0 then 0 else ε (Fin.last n)) := by
  rw [roundedDot]

private def err (δ ε : Fin n → ℝ) (i j : Fin n) : ℝ :=
  if j.val = 0 then δ i else if i ≤ j then ε j else 0

private theorem expandDot (x y δ ε : Fin n → ℝ) :
    roundedDot x y δ ε = ∑ i, x i * y i * ∏ j, (1 + err δ ε i j) := by
  induction n with
  | zero => simp [roundedDot]
  | succ n ih =>
    rw [roundedDot, ih, Fin.sum_univ_castSucc (n := n) (f := fun i =>
      x i * y i * ∏ j, (1 + err δ ε i j)), add_mul, sum_mul]
    congr 1
    · refine sum_congr rfl fun i _ => ?_
      rw [Fin.prod_univ_castSucc (n := n) (f := fun j => 1 + err δ ε i.castSucc j)]
      simp only [err, Function.comp_apply, Fin.val_castSucc, Fin.castSucc_le_castSucc_iff,
        Fin.val_last, Fin.le_last, ite_true, ite_false, mul_assoc,
        Nat.ne_of_gt (Fin.pos i)]
    · cases n with
      | zero => simp [err]
      | succ n =>
        rw [Fin.prod_univ_castSucc, Fin.prod_univ_succ]
        simp [err, Fin.le_def, mul_assoc, show ∀ i : Fin n, ¬n ≤ i.val from
          fun i => Nat.not_le.mpr i.isLt]

/-- Equation (2.7.11). The absolute error depends on the sum of magnitudes
even when cancellation makes the exact dot product zero. -/
theorem roundedDot_error_le (x y δ ε : Fin n → ℝ)
    (hδ : ∀ i, |δ i| ≤ u) (hε : ∀ i, i.val ≠ 0 → |ε i| ≤ u) (hn : n * u ≤ 0.01) :
    |roundedDot x y δ ε - ∑ i, x i * y i| ≤
      1.01 * (n * u) * ∑ i, |x i| * |y i| := by
  rw [expandDot, ← sum_sub_distrib, Finset.mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  have hb : ∀ j, |err δ ε i j| ≤ u := by
    intro j
    unfold err
    split_ifs
    · exact hδ i
    · exact hε j (by assumption)
    · rw [abs_zero]
      exact (abs_nonneg _).trans (hδ i)
  rw [← mul_sub_one, abs_mul, abs_mul, mul_comm (|x i| * |y i|)]
  exact mul_le_mul_of_nonneg_right (relativeError_prod_le _ hb hn) (by positivity)

private example : roundedDot ![1, 1] ![1, -1] ![1/1000, 0] ![42, 0] = 1/1000 := by
  norm_num [roundedDot, Fin.last, Fin.castSucc, Matrix.cons_val]

end Cslib.LinearAlgebra
