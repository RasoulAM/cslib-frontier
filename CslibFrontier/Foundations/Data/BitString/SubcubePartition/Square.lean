/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Nat.Log
public import Mathlib.Order.Lattice.Nat
import CslibFrontier.Foundations.Data.Nat.DigitSum
import Mathlib.Data.Nat.Choose.Factorization

/-!
# A factorial bound from the binary expansion of a square

Let `X = 2^r` and remove two copies of each power below `X^r`. When the remainder
is squared, cancellation leaves a product of two geometric sums with nonnegative
coefficients. Grouping equal exponents bounds the digit sum even after a small subtraction.

## Main results

* `Cslib.BitString.SubcubePartition.exists_deficiency_square` bounds the resulting deficiency.
* `Cslib.BitString.SubcubePartition.factorial_le_of_square` bounds the least factorial
  divisible by a given power of two along the resulting family of deficiencies.
-/

namespace Cslib.BitString.SubcubePartition

open Finset

variable {r s k : ℕ}

/-- A block of at most `n` binary digits, allowing also the single bit at position `n`. -/
private theorem digits_le {x n : ℕ} (hn : 0 < n) (hx : x ≤ 2 ^ n) :
    (Nat.digits 2 x).sum ≤ n := by
  rcases hx.eq_or_lt with rfl | hlt
  · rw [Nat.sum_digits_pow (by decide : 0 < 2) n]
    omega
  have hlen := (Nat.digits_length_le_iff (by decide : 1 < 2) x).mpr hlt
  have hs := List.sum_le_length_nsmul (Nat.digits 2 x) 1
    (fun _ hd => Nat.le_of_lt_succ (Nat.digits_lt_base (by decide : 1 < 2) hd))
  rw [smul_eq_mul, mul_one] at hs
  exact hs.trans hlen

/-- A product of geometric sums, with any terms deleted, has fewer than `2r` blocks.
For each exponent the first index determines the second, so its coefficient is at most `r`. -/
private theorem digits_product_le (hr : 3 ≤ r) {P : Finset (ℕ × ℕ)}
    (hP : P ⊆ range r ×ˢ range (r - 1)) :
    (Nat.digits 2 (∑ q ∈ P, (2 ^ r) ^ (q.1 + q.2))).sum ≤
      (2 * r - 2) * Nat.clog 2 (4 * r + 1) := by
  let g (q : ℕ × ℕ) := q.1 + q.2
  have hg : ∀ q ∈ P, g q ∈ range (2 * r - 2) := by
    intro q hq
    obtain ⟨ha, hb⟩ := mem_product.mp (hP hq)
    simp only [mem_range, g] at ha hb ⊢
    omega
  have hcard (i : ℕ) : (P.filter fun q => g q = i).card ≤ r := by
    refine le_trans (card_le_card_of_injOn Prod.fst ?_ ?_) (card_range r).le
    · exact fun q hq => (mem_product.mp (hP (mem_filter.mp hq).1)).1
    · rintro ⟨a, b⟩ h ⟨c, d⟩ h' he
      have h₁ : a + b = i := (mem_filter.mp h).2
      have h₂ : c + d = i := (mem_filter.mp h').2
      change a = c at he
      exact Prod.ext he (show b = d by omega)
  rw [← sum_fiberwise_of_maps_to' hg (fun i => (2 ^ r) ^ i)]
  refine (Nat.sum_digits_sum_le 2 _ _).trans ?_
  calc
    _ ≤ ∑ _i ∈ range (2 * r - 2), Nat.clog 2 (4 * r + 1) := by
      refine sum_le_sum fun i _ => ?_
      rw [sum_const, smul_eq_mul, ← pow_mul, Nat.sum_digits_mul_pow (by decide : 0 < 2)]
      exact digits_le (Nat.clog_pos (by decide) (by omega))
        ((hcard i).trans ((show r ≤ 4 * r + 1 by omega).trans (Nat.le_pow_clog (by decide) _)))
    _ = _ := by simp

private theorem geom_bound {X c : ℕ} (hc : c < X) (r : ℕ) :
    c * (∑ i ∈ range r, X ^ i) ≤ X ^ r := by
  rw [mul_comm]
  refine (Nat.mul_le_mul_left _ (show c ≤ X - 1 by omega)).trans ?_
  rw [geom_sum_mul_of_one_le (by omega : 1 ≤ X)]
  exact Nat.sub_le _ _

private theorem block_size_eq (r : ℕ) :
    2 ^ (r ^ 2) - ∑ i ∈ range r, 2 ^ (r * i + 1) =
      (2 ^ r) ^ r - 2 * ∑ i ∈ range r, (2 ^ r) ^ i := by
  rw [sq r]
  simp only [pow_mul, pow_succ', mul_sum]

/-- Write `S = U + V = 1 + X V` where `U` is the highest power in `S`.
Then `S² = S V + U + X^r V`, so the negative terms cancel in one step. -/
private theorem square_eq {X : ℕ} (hr : 1 ≤ r) (hX : 4 ≤ X) :
    (X ^ r - 2 * ∑ i ∈ range r, X ^ i) ^ 2 =
    (X - 4) * (X ^ r * X ^ (r - 1)) + 4 * X ^ (r - 1) +
      4 * ((∑ i ∈ range r, X ^ i) * ∑ i ∈ range (r - 1), X ^ i) := by
  let S := ∑ i ∈ range r, X ^ i
  let V := ∑ i ∈ range (r - 1), X ^ i
  let U := X ^ (r - 1)
  let T := X ^ r
  have hS : S = V + U := by
    simpa [S, V, U, Nat.sub_add_cancel hr] using sum_range_succ (fun i => X ^ i) (r - 1)
  have hS' : S = X * V + 1 := by
    simpa [S, V, Nat.sub_add_cancel hr, pow_succ', mul_sum] using
      sum_range_succ' (fun i => X ^ i) (r - 1)
  have hT : T = X * U := by
    rw [show U = X ^ (r - 1) from rfl, ← pow_succ', Nat.sub_add_cancel hr]
  have hA : T - 2 * S + 2 * S = T :=
    Nat.sub_add_cancel (geom_bound (by omega : 2 < X) r)
  have hsplit : S ^ 2 = S * V + U + T * V := by
    have hu : S * U = U + T * V := by
      rw [hS', hT]
      ring
    rw [sq, add_assoc, ← hu, ← mul_add, ← hS]
  change (T - 2 * S) ^ 2 = (X - 4) * (T * U) + 4 * U + 4 * (S * V)
  apply Nat.add_right_cancel (m := 4 * (T * S))
  calc
    _ = T ^ 2 + 4 * S ^ 2 := by
      generalize T - 2 * S = A at hA ⊢
      rw [← hA]
      ring
    _ = (X - 4 + 4) * (T * U) + 4 * (S * V + U + T * V) := by
      rw [hsplit, Nat.sub_add_cancel hX, hT]
      ring
    _ = _ := by
      rw [show T * S = T * V + T * U by rw [hS, mul_add]]
      ring

/-- The product of the two geometric sums has constant term one. -/
private theorem product_eq {X : ℕ} (hr : 3 ≤ r) :
    (∑ i ∈ range r, X ^ i) * (∑ i ∈ range (r - 1), X ^ i) =
    (∑ q ∈ (range r ×ˢ range (r - 1)).erase (0, 0), X ^ (q.1 + q.2)) + 1 := by
  have hm : (0, 0) ∈ range r ×ˢ range (r - 1) := by
    simp only [mem_product, mem_range]
    omega
  have he := sum_erase_add _ (fun q : ℕ × ℕ => X ^ (q.1 + q.2)) hm
  rw [sum_product] at he
  simpa [pow_add, sum_mul_sum] using he.symm

/-- The binary digit sum of the nonconstant part of the square. -/
private theorem digits_body_le (hr : 3 ≤ r) (w : ℕ)
    (hw : (Nat.digits 2 w).sum ≤ (2 * r - 2) * Nat.clog 2 (4 * r + 1)) (a b : ℕ) :
    (Nat.digits 2 ((2 ^ r - 4) * 2 ^ a + 2 ^ b + 4 * w)).sum ≤
      r + 1 + (2 * r - 2) * Nat.clog 2 (4 * r + 1) := by
  refine (ForMathlib.Nat.sum_digits_add_le 2 _ _).trans (Nat.add_le_add ?_ ?_)
  · refine (ForMathlib.Nat.sum_digits_add_le 2 _ _).trans (Nat.add_le_add ?_ ?_)
    · rw [Nat.sum_digits_mul_pow (by decide : 0 < 2)]
      exact digits_le (by omega) (Nat.sub_le _ _)
    · exact (Nat.sum_digits_pow (by decide : 0 < 2) b).le
  · rw [mul_comm 4 w, show 4 = 2 ^ 2 by decide, Nat.sum_digits_mul_pow (by decide : 0 < 2)]
    exact hw

/-- Subtracting at most `2^s` from the shifted square leaves its binary digit sum small.
The constant term absorbs the subtraction. -/
private theorem sum_digits_square_sub_le {j : ℕ} (hr : 3 ≤ r) (hj : j ≤ 2 ^ s) :
    (Nat.digits 2 ((2 ^ (r ^ 2) - ∑ i ∈ range r, 2 ^ (r * i + 1)) ^ 2 * 2 ^ s - j)).sum ≤
      r + 2 * r * Nat.clog 2 (4 * r + 1) + s := by
  let X := 2 ^ r
  let P := (range r ×ˢ range (r - 1)).erase (0, 0)
  let w := ∑ q ∈ P, X ^ (q.1 + q.2)
  let a := r * (r + (r - 1))
  let b := 2 + r * (r - 1)
  let M := (X - 4) * 2 ^ a + 2 ^ b + 4 * w
  have hx : 4 ≤ X := Nat.pow_le_pow_right (by decide : 0 < 2) (show 2 ≤ r by omega)
  have hsquare : (X ^ r - 2 * ∑ i ∈ range r, X ^ i) ^ 2 = M + 4 := by
    have ha : X ^ r * X ^ (r - 1) = 2 ^ a := by rw [← pow_add, pow_mul]
    have hb : 4 * X ^ (r - 1) = 2 ^ b := by
      rw [pow_add, pow_mul, show (2 : ℕ) ^ 2 = 4 by decide]
    rw [square_eq (by omega : 1 ≤ r) hx, product_eq hr, ha, hb]
    dsimp only [M, w]
    ring
  rw [block_size_eq, hsquare, add_mul, Nat.add_sub_assoc (by omega : j ≤ 4 * 2 ^ s)]
  refine (ForMathlib.Nat.sum_digits_add_le 2 _ _).trans ?_
  rw [Nat.sum_digits_mul_pow (by decide : 0 < 2)]
  have hbody : (Nat.digits 2 M).sum ≤ r + 1 + (2 * r - 2) * Nat.clog 2 (4 * r + 1) :=
    digits_body_le hr w (digits_product_le hr (erase_subset _ _)) a b
  have htail := digits_le (x := 4 * 2 ^ s - j) (by omega : 0 < 2 + s)
    (by
      rw [pow_add]
      omega)
  have hclog : 2 ≤ Nat.clog 2 (4 * r + 1) :=
    (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mpr (by omega : 2 ^ 1 < 4 * r + 1)
  have he : (2 * r - 2) * Nat.clog 2 (4 * r + 1) + 2 * Nat.clog 2 (4 * r + 1) =
      2 * r * Nat.clog 2 (4 * r + 1) := by
    rw [← add_mul, Nat.sub_add_cancel (by omega)]
  omega

/-- The two-block construction has positive deficiency, at least exponential in the
length of one block and at most the number of inputs. The extra `s` bits are arbitrary. -/
public theorem exists_deficiency_square (hr : 2 ≤ r) (s : ℕ) :
    ∃ k : ℕ, k + (2 * r ^ 2 + s) =
      (2 ^ (r ^ 2) - ∑ i ∈ range r, 2 ^ (r * i + 1)) ^ 2 * 2 ^ s + 2 * r ∧
      2 ^ (r ^ 2) ≤ k ∧ k ≤ 2 ^ (2 * r ^ 2 + s) := by
  rcases hr.eq_or_lt with rfl | hr
  · have hA : 2 ^ (2 ^ 2) - ∑ i ∈ range 2, 2 ^ (2 * i + 1) = 6 := by decide
    have hs : s + 1 ≤ 2 ^ s := Nat.lt_two_pow_self
    have hpow : 2 ^ (2 * 2 ^ 2 + s) = 256 * 2 ^ s := by
      rw [pow_add]
      rfl
    refine ⟨36 * 2 ^ s + 4 - (8 + s), ?_, by omega, by omega⟩
    rw [hA]
    omega
  let Y := 2 ^ (r ^ 2)
  let A := 2 ^ (r ^ 2) - ∑ i ∈ range r, 2 ^ (r * i + 1)
  have hsquare : 9 ≤ r ^ 2 := Nat.pow_le_pow_left hr 2
  have hY : 16 ≤ Y := Nat.pow_le_pow_right (by decide : 0 < 2) (show 4 ≤ r ^ 2 by omega)
  have hn : 2 * r ^ 2 ≤ Y := by
    have he : Y = 2 * 2 ^ (r ^ 2 - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel (by omega)]
    have : r ^ 2 - 1 < 2 ^ (r ^ 2 - 1) := Nat.lt_two_pow_self
    omega
  have hhalf : Y ≤ 2 * A := by
    have hx : 8 ≤ 2 ^ r := Nat.pow_le_pow_right (by decide : 0 < 2) hr
    have := geom_bound (by omega : 4 < 2 ^ r) r
    have he : Y = (2 ^ r) ^ r := by rw [← pow_mul, ← sq]
    have ha : A = _ := block_size_eq r
    omega
  have hlarge : 3 * Y ≤ A ^ 2 := by
    have := Nat.mul_le_mul_right A (show 6 ≤ A by omega)
    rw [sq]
    omega
  have hl : A ^ 2 + s ≤ A ^ 2 * 2 ^ s := by
    have hx := Nat.mul_le_mul_left (A ^ 2) (show s + 1 ≤ 2 ^ s from Nat.lt_two_pow_self)
    rw [Nat.mul_succ] at hx
    have := Nat.le_mul_of_pos_left s (by omega : 0 < A ^ 2)
    omega
  have hu : A ^ 2 * 2 ^ s ≤ 2 ^ (2 * r ^ 2 + s) := by
    rw [pow_add, mul_comm 2 (r ^ 2), pow_mul]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.sub_le _ _) _)
  have := Nat.le_self_pow (by decide : 2 ≠ 0) r
  exact ⟨A ^ 2 * 2 ^ s + 2 * r - (2 * r ^ 2 + s),
    Nat.sub_add_cancel (by omega), by omega, by omega⟩

/-- For two equal blocks with `s` extra coordinates, the deficiency equation fixes
`k`. If the digit bound fits below the point count, Legendre's formula gives the
corresponding upper bound on the maximum point count in an exact partition. -/
public theorem factorial_le_of_square (hr : 0 < r) (hs : 2 * r ^ 2 < 2 ^ s)
    (hk : k + (2 * r ^ 2 + s) =
      (2 ^ (r ^ 2) - ∑ i ∈ range r, 2 ^ (r * i + 1)) ^ 2 * 2 ^ s + 2 * r)
    (hL : r + 2 * r * Nat.clog 2 (4 * r + 1) + 2 * r ≤ 2 * r ^ 2) :
    sInf {u : ℕ | 2 ^ k ∣ u.factorial} ≤ k + (r + 2 * r * Nat.clog 2 (4 * r + 1) + s) := by
  have hc : 3 ≤ Nat.clog 2 (4 * r + 1) :=
    (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mpr (by omega : 2 ^ 2 < 4 * r + 1)
  have hr3 : 3 ≤ r := by
    rcases (by omega : r = 1 ∨ r = 2 ∨ 3 ≤ r) with rfl | rfl | h <;> first | exact h | omega
  let L := r + 2 * r * Nat.clog 2 (4 * r + 1) + s
  let f := (2 ^ (r ^ 2) - ∑ i ∈ range r, 2 ^ (r * i + 1)) ^ 2 * 2 ^ s
  have hj : f - (k + L) ≤ 2 ^ s := by omega
  have hd : (Nat.digits 2 (f - (f - (k + L)))).sum ≤ L := sum_digits_square_sub_le hr3 hj
  rw [Nat.sub_sub_self (by omega : k + L ≤ f)] at hd
  apply Nat.sInf_le
  change 2 ^ k ∣ (k + L).factorial
  rw [Nat.prime_two.pow_dvd_iff_le_factorization (Nat.factorial_ne_zero _)]
  have := Nat.sub_one_mul_factorization_factorial (n := k + L) Nat.prime_two
  omega

end Cslib.BitString.SubcubePartition
