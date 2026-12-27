/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.Code.BCHCode
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.Algebra.Polynomial.Basic
import CslibFrontier.Foundations.Data.Code.AlternantCode
import Mathlib.Tactic.LinearCombination

/-!
# Worked BCH code parameters

The length-85 binary BCH code uses a root of order 85 in the degree-eight extension.
The length-21 example uses a root of order 21 in the degree-six extension.
-/

public section

namespace Cslib.Code

/-- The narrow-sense binary BCH construction in [Roth2006], Example 5.8, gives
length 85, dimension at least 61, and minimum distance at least seven. -/
theorem exists_bchCode_binary_length_eighty_five :
    ∃ α : GaloisField 2 8, orderOf α = 85 ∧
      61 ≤ Module.finrank (ZMod 2) (bchCode (ZMod 2) 85 α 1 7) ∧
      7 ≤ minDist (bchCode (ZMod 2) 85 α 1 7 : Set (Fin 85 → ZMod 2)) := by
  let E := GaloisField 2 8
  obtain ⟨u, hu⟩ := isCyclic_iff_exists_orderOf_eq_natCard.mp (inferInstance : IsCyclic Eˣ)
  have hOrder : orderOf (u : E) = 255 := by
    rw [orderOf_units, hu, Nat.card_units, GaloisField.card 2 8 (by decide)]
    rfl
  let α : E := (u : E) ^ 3
  have hα : orderOf α = 85 := by
    rw [show α = (u : E) ^ 3 from rfl, orderOf_pow' _ (by decide), hOrder]
    decide
  refine ⟨α, hα, ?_, le_minDist_bchCode (ZMod 2) hα 1 7⟩
  have hRed := redundancy_bchCode_binary_narrow (ZMod 2) (by decide) 85 α 3
  rw [GaloisField.finrank 2 (by decide : (8 : ℕ) ≠ 0)] at hRed
  change 85 - Module.finrank (ZMod 2) (bchCode (ZMod 2) 85 α 1 7) ≤ 24 at hRed
  omega

/-- A root of order nine exists in the field of 64 elements [Roth2006], Problem 5.14. -/
theorem exists_orderOf_nine_galoisField : ∃ α : GaloisField 2 6, orderOf α = 9 := by
  let E := GaloisField 2 6
  obtain ⟨u, hu⟩ := isCyclic_iff_exists_orderOf_eq_natCard.mp (inferInstance : IsCyclic Eˣ)
  have hOrder : orderOf (u : E) = 63 := by
    rw [orderOf_units, hu, Nat.card_units, GaloisField.card 2 6 (by decide)]
    rfl
  refine ⟨(u : E) ^ 7, ?_⟩
  rw [orderOf_pow' _ (by decide), hOrder]
  decide

/-- In the normalized length-nine Reed–Solomon code the consecutive roots are
`1, α, α²`, as recorded by the three linear factors [Roth2006], Problem 5.14(1). -/
theorem rootGenerator_normalized_length_nine {F : Type*} [Field F] {α : F}
    (hα : orderOf α = 9) :
    rootGenerator F (bchRoots α 0 4) =
      (Polynomial.X - 1) * (Polynomial.X - Polynomial.C α) *
        (Polynomial.X - Polynomial.C (α ^ 2)) := by
  rw [rootGenerator_bchRoots_self_eq_prod hα 0 (by decide)]
  simp only [Finset.prod_range_succ, Nat.reduceSub, Finset.prod_range_zero, one_mul,
    Nat.reduceAdd, pow_zero, Polynomial.C_1, pow_one]

/-- The normalized RS length-nine word in [Roth2006], Problem 5.14(4). -/
theorem mem_normalized_length_nine_roth_word {F : Type*} [Field F] {α : F}
    (hα : orderOf α = 9) :
    ![1, α ^ 3, (α ^ 3)⁻¹, 1, α ^ 3, (α ^ 3)⁻¹, 1, α ^ 3, (α ^ 3)⁻¹] ∈
      bchCode F 9 α 0 4 := by
  have h9 : α ^ 9 = 1 := hα ▸ pow_orderOf_eq_one α
  have h3 : α ^ 3 ≠ 1 := pow_ne_one_of_lt_orderOf (by decide) (hα.symm ▸ (by decide : 3 < 9))
  have hInv : (α ^ 3)⁻¹ = α ^ 6 := by
    apply inv_eq_of_mul_eq_one_right
    rwa [← pow_add]
  have hZ : 1 + α ^ 3 + α ^ 6 = 0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr h3)
    linear_combination h9
  have hZ' : 1 + α ^ 6 + α ^ 12 = 0 := by
    linear_combination α ^ 3 * h9 + hZ
  rw [bchCode_eq_parityCheckCode_grsParityCheck, mem_parityCheckCode_grsParityCheck]
  intro j hj
  have hj' : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  rcases hj' with rfl | rfl | rfl
  · simp only [Pi.mul_apply, pow_zero, mul_one, hInv, Fin.sum_univ_succ,
      Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ, add_zero]
    linear_combination 3 * hZ
  · simp only [Pi.mul_apply, pow_zero, mul_one, pow_one, hInv, Fin.sum_univ_succ,
      Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ,
      Fin.val_zero, Fin.val_succ, add_zero]
    linear_combination (1 + α ^ 4 + α ^ 8) * hZ
  · simp only [Pi.mul_apply, pow_zero, mul_one, hInv, Fin.sum_univ_succ,
      Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ,
      Fin.val_zero, Fin.val_succ, add_zero]
    linear_combination (1 + α ^ 5 + α ^ 10) * hZ'

/-- A length-17 normalized Reed–Solomon code has generator `(X-1)(X-C α)`,
where `α` has multiplicative order 17 [Roth2006], Problem 5.15(2). -/
theorem rootGenerator_normalized_length_seventeen {F : Type*} [Field F] {α : F}
    (hα : orderOf α = 17) :
    rootGenerator F (bchRoots α 0 3) =
      (Polynomial.X - 1) * (Polynomial.X - Polynomial.C α) := by
  rw [rootGenerator_bchRoots_self_eq_prod hα 0 (by decide)]
  simp only [Finset.prod_range_succ, Nat.reduceSub, Finset.prod_range_zero, one_mul,
    Nat.reduceAdd, pow_zero, Polynomial.C_1, pow_one]

/-- The normalized length-21 Reed–Solomon code with four checks gives a binary
subfield subcode of dimension at least eight and distance at least six
[Roth2006], Problem 5.30. Its first four root conditions imply the fifth. -/
theorem exists_bchCode_binary_length_twenty_one :
    ∃ α : GaloisField 2 6, orderOf α = 21 ∧
      8 ≤ Module.finrank (ZMod 2) (bchCode (ZMod 2) 21 α 0 5) ∧
      6 ≤ minDist (bchCode (ZMod 2) 21 α 0 5 : Set (Fin 21 → ZMod 2)) := by
  let E := GaloisField 2 6
  obtain ⟨u, hu⟩ := isCyclic_iff_exists_orderOf_eq_natCard.mp (inferInstance : IsCyclic Eˣ)
  have hOrder : orderOf (u : E) = 63 := by
    rw [orderOf_units, hu, Nat.card_units, GaloisField.card 2 6 (by decide)]
    rfl
  let α : E := (u : E) ^ 3
  have hα : orderOf α = 21 := by
    rw [show α = (u : E) ^ 3 from rfl, orderOf_pow' _ (by decide), hOrder]
    decide
  refine ⟨α, hα, ?_⟩
  rw [bchCode_binary_normalized_five_eq_six (ZMod 2) (by decide)]
  refine ⟨?_, le_minDist_bchCode (ZMod 2) hα 0 6⟩
  have hRed := redundancy_bchCode_binary_normalized (ZMod 2) (by decide) 21 α 3
  rw [GaloisField.finrank 2 (by decide : (6 : ℕ) ≠ 0)] at hRed
  change 21 - Module.finrank (ZMod 2) (bchCode (ZMod 2) 21 α 0 6) ≤ 13 at hRed
  omega

end Cslib.Code
