/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.Code.Basic
public import CslibFrontier.Init
public import Mathlib.Algebra.Order.Floor.Div
import CslibFrontier.Foundations.Combinatorics.BalancedIntegerSquares
import CslibFrontier.Foundations.Data.Code.Plotkin
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith

/-!
# The integer refinement of the Plotkin bound

A column of a code has the fewest agreeing pairs when its symbol multiplicities
are as equal as possible. Counting agreeing pairs using this integer constraint
gives the refinement in Roth (2006), Problem 4.29.
-/

public section

namespace Cslib.Code

open Finset

private theorem le_add_sum_sq_of_ceilDiv {α : Type*} [Fintype α] [Nonempty α]
    (f : α → ℕ) {M : ℕ} (hM : 0 < M) (hs : ∑ a, f a = M) :
    let q := Fintype.card α
    let r := M ⌈/⌉ q
    M ^ 2 ≤ 2 * ((M - r + 1).choose 2 + (q - 1) * r.choose 2) + ∑ a, f a ^ 2 := by
  classical
  dsimp
  let q := Fintype.card α
  let r := M ⌈/⌉ q
  let t := q * r - M
  change M ^ 2 ≤ 2 * ((M - r + 1).choose 2 + (q - 1) * r.choose 2) + ∑ a, f a ^ 2
  have hq : 0 < q := Fintype.card_pos
  have hMul : M ≤ q * r := (ceilDiv_le_iff_le_mul hq).mp le_rfl
  have hr : r ≤ M := (ceilDiv_le_iff_le_mul hq).mpr (Nat.le_mul_of_pos_left _ hq)
  have hr₀ : 1 ≤ r := by
    by_contra! h
    have : r = 0 := by omega
    rw [this, mul_zero] at hMul
    omega
  have ht : t ≤ q := by
    have hlt : q * (r - 1) < M := by
      by_contra! h
      have hle := (ceilDiv_le_iff_le_mul hq).mpr h
      omega
    rw [Nat.mul_sub_one] at hlt
    dsimp [t]
    omega
  let e := (Fintype.equivFin α).symm
  let z (i : Fin q) : ℤ := f (e i)
  have hz : ∑ i, z i = (q : ℤ) * (r : ℤ) - (t : ℤ) := by
    dsimp [z, t]
    rw [← Nat.cast_sum, e.sum_comp, hs, Nat.cast_sub hMul, Nat.cast_mul]
    ring
  have hb := (ForMathlib.isLeast_sum_sq_sub_of_sum_eq ht (r : ℤ) 0).2
    (show (∑ i, ((z i : ℤ) : ℝ) ^ 2) ∈
      ForMathlib.integerSquareCosts q ((q : ℤ) * (r : ℤ) - (t : ℤ)) 0 from
      by
        rw [ForMathlib.integerSquareCosts]
        exact ⟨z, hz, by simp⟩)
  simp only [sub_zero, zero_sub, Int.cast_natCast, z, t, Nat.cast_sub hMul, Nat.cast_mul] at hb
  rw [e.sum_comp (fun a => ((f a : ℕ) : ℝ) ^ 2)] at hb
  rw [mul_add, Nat.two_mul_choose_two, mul_left_comm, Nat.two_mul_choose_two]
  apply (Nat.cast_le (α := ℝ)).mp
  push_cast [Nat.cast_sub hr, Nat.cast_sub hr₀, Nat.cast_sub hq]
  nlinarith only [hb]

/-- Roth's finite-alphabet refinement of the Plotkin bound, Problem 4.29, p. 131.
The inequality is stated with the pair count and blocklength multiplied through. -/
theorem refined_plotkin_bound {ι α : Type*} [Fintype ι] [Fintype α] [DecidableEq α]
    {C : Finset (ι → α)} {d : ℕ}
    (hd : (d : ℕ∞) ≤ minDist (C : Set (ι → α))) :
    let r := C.card ⌈/⌉ Fintype.card α
    d * C.card.choose 2 ≤ Fintype.card ι *
      ((C.card - r + 1).choose 2 + (Fintype.card α - 1) * r.choose 2) := by
  classical
  dsimp
  rcases le_or_gt C.card 1 with h | hC
  · simp [Nat.choose_eq_zero_of_lt (show C.card < 2 by omega)]
  let M := C.card
  let q := Fintype.card α
  let r := M ⌈/⌉ q
  let B := (M - r + 1).choose 2 + (q - 1) * r.choose 2
  change d * M.choose 2 ≤ Fintype.card ι * B
  obtain ⟨x, _⟩ := card_pos.mp (zero_lt_one.trans hC)
  have hcol (i : ι) : M ^ 2 ≤ 2 * B + ∑ a : α, #{x ∈ C | x i = a} ^ 2 := by
    let : Nonempty α := ⟨x i⟩
    exact le_add_sum_sq_of_ceilDiv _ (by omega) (by
      symm
      exact card_eq_sum_card_fiberwise (f := fun x : ι → α => x i) (fun _ _ => mem_univ _))
  have hcols := sum_le_sum fun i (_ : i ∈ (univ : Finset ι)) => hcol i
  rw [sum_const, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, nsmul_eq_mul] at hcols
  have hcount := sum_dist_add_sum_column_card_sq (C := C) (T := (univ : Finset ι))
    (fun _ _ _ _ i hi => False.elim (hi (mem_univ i)))
  rw [card_univ] at hcount
  have hlo := card_mul_card_sub_one_mul_le_sum_sum_hammingDist hd
  change M * (M - 1) * d ≤ _ at hlo
  change (∑ x ∈ C, ∑ y ∈ C, hammingDist x y) + _ = Fintype.card ι * M ^ 2 at hcount
  rw [← Nat.two_mul_choose_two M, mul_assoc, mul_comm (M.choose 2) d] at hlo
  change Fintype.card ι * M ^ 2 ≤ Fintype.card ι * (2 * B) + _ at hcols
  rw [mul_left_comm (Fintype.card ι) 2 B] at hcols
  omega

end Cslib.Code
