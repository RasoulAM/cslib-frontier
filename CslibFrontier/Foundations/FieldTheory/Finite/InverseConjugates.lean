/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.FieldTheory.Minpoly.IsConjRoot
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.LinearAlgebra.Dimension.Finrank
import CslibFrontier.Foundations.Data.ZMod.PowerOrder
import CslibFrontier.Foundations.FieldTheory.Finite.ConjugateRoots
import CslibFrontier.Foundations.FieldTheory.Finite.ElementOrder
import CslibFrontier.Foundations.FieldTheory.Finite.FrobeniusRoots
import CslibFrontier.Foundations.FieldTheory.Finite.RootOrderDegree
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.RootsOfUnity.Minpoly
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith

/-!
# Elements conjugate to their inverses

Over a finite field with `q` elements, an element of finite order `e` is conjugate to its inverse
exactly when `e` divides some `q ^ i + 1`. For positive `k` an element of order `q ^ k + 1` has
degree `2 k` and is conjugate to its inverse. An element `α` of order `3 (4 ^ m + 1)` over the field
with two elements is not, although `α ^ 3` is. Both have degree `4 m`.

## Main results

* `Cslib.isConjRoot_inv_iff`: the criterion for `x` to be conjugate to `x⁻¹`.
* `Cslib.three_mul_four_pow_add_one_dvd_iff`: `3 (4 ^ m + 1) ∣ 2 ^ l - 1` iff `4 m ∣ l`.
* `Cslib.exists_orderOf_eq_three_mul_iff`, `Cslib.conjugates_of_orderOf_eq_three_mul`: elements of
  order `3 (4 ^ m + 1)` over the field with two elements.

## References

* [R. M. Roth, *Introduction to Coding Theory*][Roth2006], Problem 7.10, pp. 235–236.
-/

public section

namespace Cslib

open Polynomial Module

/-- The number `q ^ k + 1` divides `q ^ l - 1` exactly when `2 k` divides `l`. -/
private theorem pow_add_one_dvd_pow_sub_one_iff {q k l : ℕ} (hq : 1 < q) (hk : 0 < k) :
    q ^ k + 1 ∣ q ^ l - 1 ↔ 2 * k ∣ l := by
  have hd (i : ℕ) := ForMathlib.ZMod.dvd_pow_sub_one_iff (N := q ^ k + 1) (l := i)
    (by omega : 0 < q)
  have h1 : orderOf (q : ZMod (q ^ k + 1)) ∣ 2 * k := by
    rw [← hd, mul_comm, pow_mul, ← one_pow 2, Nat.sq_sub_sq, one_pow]
    exact dvd_mul_right _ _
  suffices h : orderOf (q : ZMod (q ^ k + 1)) = 2 * k by rw [hd, h]
  obtain ⟨c, hc⟩ := h1
  set d := orderOf (q : ZMod (q ^ k + 1))
  have hd0 : 0 < d := Nat.pos_of_ne_zero (by rintro h; simp [h] at hc; omega)
  have hlt : k < d := by
    refine (Nat.pow_lt_pow_iff_right hq).mp ?_
    have h2 := Nat.one_lt_pow hd0.ne' hq
    have := Nat.le_of_dvd (by omega) ((hd d).mpr dvd_rfl)
    omega
  obtain rfl : c = 1 := by
    have : c < 2 := by
      by_contra hc2
      have := Nat.mul_le_mul_left d (not_lt.mp hc2)
      omega
    interval_cases c <;> omega
  omega

/-- [Roth2006], Problem 7.10(1)–(2), p. 235. The least positive `l` with `3 (4 ^ m + 1)` dividing
`2 ^ l - 1` is `4 m`. -/
theorem three_mul_four_pow_add_one_dvd_iff {m l : ℕ} :
    3 * (4 ^ m + 1) ∣ 2 ^ l - 1 ↔ 4 * m ∣ l := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rcases Nat.eq_zero_or_pos l with rfl | hl
    · simp
    have : 2 ∣ 2 ^ l := dvd_pow_self 2 hl.ne'
    have := Nat.one_lt_two_pow hl.ne'
    omega
  have key : 4 ^ m + 1 ∣ 2 ^ l - 1 ↔ 4 * m ∣ l := by
    rw [show 4 ^ m = 2 ^ (2 * m) by rw [pow_mul]; norm_num,
      pow_add_one_dvd_pow_sub_one_iff one_lt_two (by omega), show 2 * (2 * m) = 4 * m by ring]
  have h3 : Nat.Coprime 3 (4 ^ m + 1) := by
    rw [Nat.Prime.coprime_iff_not_dvd Nat.prime_three]
    have : 4 ^ m % 3 = 1 := by simp [Nat.pow_mod]
    omega
  rw [← key]
  refine ⟨fun h => (dvd_mul_left _ _).trans h, fun h => h3.mul_dvd_of_dvd_of_dvd ?_ h⟩
  exact (by norm_num : 3 ∣ 2 ^ 2 - 1).trans
    (Nat.pow_sub_one_dvd_pow_sub_one 2 ((Dvd.intro (2 * m) (by ring)).trans (key.mp h)))

variable {F E : Type*} [Field F] [Fintype F] [Field E] [Algebra F E] {x : E}

/-- **An element is conjugate to its inverse iff its order divides some `q ^ i + 1`.** This is the
step in the hint to [Roth2006], Problem 7.10(9), p. 236. -/
theorem isConjRoot_inv_iff (hx : IsOfFinOrder x) :
    IsConjRoot F x x⁻¹ ↔ ∃ i, orderOf x ∣ Fintype.card F ^ i + 1 := by
  have hint : IsIntegral F x := (IsPrimitiveRoot.orderOf x).isIntegral hx.orderOf_pos
  have h (i : ℕ) : orderOf x ∣ Fintype.card F ^ i + 1 ↔ x ^ Fintype.card F ^ i = x⁻¹ := by
    rw [orderOf_dvd_iff_pow_eq_one, pow_succ, mul_eq_one_iff_eq_inv₀ hx.isUnit.ne_zero]
  simp only [h]
  refine ⟨fun hc => ?_, fun ⟨i, hi⟩ => ?_⟩
  · obtain ⟨i, -, hi⟩ := (isConjRoot_iff_exists_pow_card_pow hint).mp hc
    exact ⟨i, hi⟩
  · rw [← hi]
    exact isConjRoot_of_aeval_eq_zero hint
      (eval₂_pow_card_pow_eq_zero (algebraMap F E) (minpoly.aeval F x) i)

/-- Elements of order `q ^ k + 1` have degree `2 k` and are conjugate to their inverses. -/
private theorem isConjRoot_inv_of_orderOf_eq {k : ℕ} (hk : 0 < k)
    (hx : orderOf x = Fintype.card F ^ k + 1) :
    (minpoly F x).natDegree = 2 * k ∧ IsConjRoot F x x⁻¹ := by
  have hf : IsOfFinOrder x := orderOf_pos_iff.mp (hx ▸ Nat.succ_pos _)
  refine ⟨Nat.dvd_right_iff_eq.mp fun l => ?_, (isConjRoot_inv_iff hf).mpr ⟨k, hx.dvd⟩⟩
  rw [natDegree_minpoly_dvd_iff_orderOf_dvd hf, hx,
    pow_add_one_dvd_pow_sub_one_iff Fintype.one_lt_card hk]

/-- [Roth2006], Problem 7.10(3), p. 235. A finite extension of the field with two elements has
an element of order `3 (4 ^ m + 1)` exactly when `4 m` divides its degree. Such an
extension has at least `2 ^ (4 m)` elements. -/
theorem exists_orderOf_eq_three_mul_iff [Finite E] (hF : Fintype.card F = 2) {m : ℕ} :
    (∃ α : E, orderOf α = 3 * (4 ^ m + 1)) ↔ 4 * m ∣ finrank F E := by
  have hE : Nat.card E = 2 ^ finrank F E := by
    rw [Module.natCard_eq_pow_finrank (K := F), Nat.card_eq_fintype_card, hF]
  rw [← three_mul_four_pow_add_one_dvd_iff, ← hE]
  refine ⟨fun ⟨α, hα⟩ => ?_, exists_orderOf_eq_of_dvd_natCard_sub_one⟩
  have h0 : α ≠ 0 := by
    rintro rfl
    simp at hα
  rw [← hα]
  have := Fintype.ofFinite E
  rw [Nat.card_eq_fintype_card]
  exact orderOf_dvd_of_pow_eq_one (FiniteField.pow_card_sub_one_eq_one α h0)

/-- **Elements of order `3 (4 ^ m + 1)` in characteristic two** [Roth2006], Problem 7.10(4)–(9),
pp. 235–236. The degrees are the sizes of the conjugacy classes. No element has order 6, so `m` is
positive. -/
theorem conjugates_of_orderOf_eq_three_mul (hF : Fintype.card F = 2) {m : ℕ}
    (hx : orderOf x = 3 * (4 ^ m + 1)) :
    (minpoly F x).natDegree = 4 * m ∧ orderOf (x ^ 3) = 4 ^ m + 1 ∧
      (minpoly F (x ^ 3)).natDegree = 4 * m ∧ ¬ IsConjRoot F x (x ^ 3) ∧
      IsConjRoot F (x ^ 3) (x ^ 3)⁻¹ ∧ ¬ IsConjRoot F x x⁻¹ := by
  have hf : IsOfFinOrder x := orderOf_pos_iff.mp (hx ▸ by positivity)
  have hd : (minpoly F x).natDegree = 4 * m := Nat.dvd_right_iff_eq.mp fun l => by
    rw [natDegree_minpoly_dvd_iff_orderOf_dvd hf, hx, hF, three_mul_four_pow_add_one_dvd_iff]
  have hi : IsIntegral F x := (IsPrimitiveRoot.orderOf x).isIntegral hf.orderOf_pos
  have hm : 0 < m := by
    have := minpoly.natDegree_pos hi
    omega
  have h4 : 4 ^ m = Fintype.card F ^ (2 * m) := by rw [hF, pow_mul]; norm_num
  have h3 : orderOf (x ^ 3) = 4 ^ m + 1 := by
    rw [orderOf_pow_of_dvd three_ne_zero (hx ▸ dvd_mul_right _ _), hx,
      Nat.mul_div_cancel_left _ three_pos]
  obtain ⟨hd3, hc3⟩ := isConjRoot_inv_of_orderOf_eq (F := F) (x := x ^ 3)
    (Nat.mul_pos two_pos hm) (h3.trans (by rw [h4]))
  refine ⟨hd, h3, by omega, fun hc => ?_, hc3, ?_⟩
  · have := (orderOf_eq_orderOf_root (minpoly.irreducible hi) (minpoly.aeval F x)).trans
      (orderOf_eq_orderOf_root (minpoly.irreducible hi) hc.aeval_eq_zero).symm
    rw [hx, h3] at this
    omega
  · rw [isConjRoot_inv_iff hf, hF, hx]
    rintro ⟨i, hi⟩
    have h2 : 3 * (4 ^ m + 1) ∣ 2 ^ (2 * i) - 1 := by
      rw [mul_comm 2, pow_mul, ← one_pow 2, Nat.sq_sub_sq]
      exact hi.mul_right _
    obtain ⟨k, hk⟩ := three_mul_four_pow_add_one_dvd_iff.mp h2
    obtain rfl : i = 2 * (m * k) := by linarith
    have h5 : 3 ∣ 2 ^ (2 * (m * k)) + 1 := (dvd_mul_right _ _).trans hi
    have h6 : 2 ^ (2 * (m * k)) % 3 = 1 := by simp [pow_mul, Nat.pow_mod]
    omega

end Cslib
