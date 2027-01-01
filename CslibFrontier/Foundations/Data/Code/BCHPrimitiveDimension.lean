/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.Code.BCHCode
public import CslibFrontier.Init
import CslibFrontier.Foundations.FieldTheory.Finite.ConjugateRoots
import CslibFrontier.Foundations.FieldTheory.Finite.CyclotomicCosets
import CslibFrontier.Foundations.FieldTheory.Finite.PrimitiveElementPowers
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.RingTheory.RootsOfUnity.Minpoly

/-!
# The dimension of primitive BCH codes with small designed distance

Let `α` be a primitive element of the extension of degree `m` of the field with `q` elements. The
powers `α ^ i` with `0 < i ≤ q ^ ⌈m / 2⌉` have degree `m`, and two of them with exponents that `q`
does not divide are not conjugate. So the BCH code with the roots `α, …, α ^ s` has redundancy `m`
times the number of exponents up to `s` that `q` does not divide.

## Main results

* `Cslib.Code.finrank_bchCode_primitive_narrow`: the roots `α, …, α ^ s`.
* `Cslib.Code.finrank_bchCode_primitive_normalized`: the roots `1, α, …, α ^ s`.

## References

* [R. M. Roth, *Introduction to Coding Theory*, 2006, Problem 8.12, p. 260][Roth2006]
-/

public section

namespace Cslib.Code
open Polynomial Finset BerlekampMasseyBCHForney
variable (F : Type*) [Field F] [Fintype F] {E : Type*} [Field E] [Algebra F E] {α : E} {m s : ℕ}

private theorem eq_of_mul_pow_modEq_of_le {q m k i j t : ℕ} (hq : 1 < q) (hkm : t + k ≤ m)
    (hi : i < q ^ k) (hi0 : 0 < i) (hj0 : 0 < j) (hj : j < q ^ m) (hqj : ¬ q ∣ j)
    (h : i * q ^ t ≡ j [MOD q ^ m - 1]) : i = j := by
  have h1 : i * q ^ t < q ^ m := calc
    i * q ^ t < q ^ k * q ^ t := Nat.mul_lt_mul_of_pos_right hi (by positivity)
    _ = q ^ (t + k) := by rw [← pow_add, add_comm]
    _ ≤ q ^ m := Nat.pow_le_pow_right (by omega) hkm
  have h0 : 0 < i * q ^ t := by positivity
  have h2 : i * q ^ t = j := by
    have h3 : i * q ^ t - 1 + 1 ≡ j - 1 + 1 [MOD q ^ m - 1] := by
      rwa [Nat.sub_add_cancel h0, Nat.sub_add_cancel hj0]
    have := (Nat.ModEq.add_right_cancel' 1 h3).eq_of_lt_of_lt (by omega) (by omega)
    omega
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · simpa using h2
  · exact absurd (h2 ▸ (dvd_pow_self q ht.ne').mul_left i) hqj

private theorem eq_of_mul_pow_modEq {q m i j t : ℕ} (hq : 1 < q) (hm : 0 < m) (ht : t < m)
    (hi : i ≤ q ^ ((m + 1) / 2)) (hj : j ≤ q ^ ((m + 1) / 2)) (hqi : ¬ q ∣ i) (hqj : ¬ q ∣ j)
    (h : i * q ^ t ≡ j [MOD q ^ m - 1]) : i = j := by
  have hk : q ∣ q ^ ((m + 1) / 2) := dvd_pow_self q (by omega)
  have hi' := lt_of_le_of_ne hi (by rintro rfl; exact hqi hk)
  have hj' := lt_of_le_of_ne hj (by rintro rfl; exact hqj hk)
  have hle : q ^ ((m + 1) / 2) ≤ q ^ m := Nat.pow_le_pow_right (by omega) (by omega)
  have hi0 : 0 < i := Nat.pos_of_ne_zero (by rintro rfl; exact hqi (dvd_zero q))
  have hj0 : 0 < j := Nat.pos_of_ne_zero (by rintro rfl; exact hqj (dvd_zero q))
  by_cases hc : t + (m + 1) / 2 ≤ m
  · exact eq_of_mul_pow_modEq_of_le hq hc hi' hi0 hj0 (hj'.trans_le hle) hqj h
  · refine (eq_of_mul_pow_modEq_of_le (t := m - t) hq (by omega) hj' hj0 hi0
      (hi'.trans_le hle) hqi ?_).symm
    have h1 := h.symm.mul_right (q ^ (m - t))
    rw [mul_assoc, ← pow_add, Nat.add_sub_cancel' ht.le] at h1
    have h2 : q ^ m ≡ 1 [MOD q ^ m - 1] :=
      ((Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (by omega))).mpr dvd_rfl).symm
    simpa using h1.trans (h2.mul_left i)

/-- The minimal polynomials of `α, …, α ^ s` have total degree `m` times the number of exponents
that `q` does not divide. -/
private theorem sum_natDegree [DecidableEq F] (hm : 0 < m) (hα : orderOf α = Fintype.card F ^ m - 1)
    (hs : s ≤ Fintype.card F ^ ((m + 1) / 2)) :
    ∑ p ∈ (Ioc 0 s).image (fun i => minpoly F (α ^ i)), p.natDegree =
      (s - s / Fintype.card F) * m := by
  have hq : 1 < Fintype.card F := Fintype.one_lt_card
  have hf := isOfFinOrder_of_orderOf_eq_card_pow_sub_one hm hα
  have hint := (IsPrimitiveRoot.orderOf α).isIntegral (A := F) hf.orderOf_pos
  have himg : (Ioc 0 s).image (fun i => minpoly F (α ^ i)) =
      ((Ioc 0 s).filter fun i => ¬ Fintype.card F ∣ i).image fun i => minpoly F (α ^ i) := by
    refine Subset.antisymm (fun p hp => ?_) (image_subset_image (filter_subset _ _))
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hp
    rw [mem_Ioc] at hi
    obtain ⟨a, r, hr, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hi.1.ne' _ hq.ne'
    have hr0 : 0 < r := Nat.pos_of_mul_pos_left hi.1
    refine mem_image.mpr ⟨r, mem_filter.mpr ⟨mem_Ioc.mpr ⟨hr0,
      (Nat.le_mul_of_pos_left r (by positivity)).trans hi.2⟩, hr⟩, ?_⟩
    apply isConjRoot_of_aeval_eq_zero (hint.pow r)
    rw [mul_comm, pow_mul]
    exact eval₂_pow_card_pow_eq_zero (algebraMap F E) (minpoly.aeval F _) a
  rw [himg, sum_image]
  · rw [sum_congr rfl fun i hi => natDegree_minpoly_pow_of_le hm hα
      (mem_Ioc.mp (mem_filter.mp hi).1).1 ((mem_Ioc.mp (mem_filter.mp hi).1).2.trans hs),
      sum_const, smul_eq_mul]
    congr 1
    have h1 := card_filter_add_card_filter_not (s := Ioc 0 s) (fun i => Fintype.card F ∣ i)
    rw [Nat.Ioc_filter_dvd_card_eq_div, Nat.card_Ioc] at h1
    omega
  · intro i hi j hj h
    simp only [coe_filter, mem_Ioc, Set.mem_ofPred_eq] at hi hj
    obtain ⟨t, ht, h1⟩ := (isConjRoot_pow_iff_modEq hf).mp h
    rw [natDegree_minpoly_pow_of_le hm hα hi.1.1 (hi.1.2.trans hs)] at ht
    rw [hα] at h1
    exact eq_of_mul_pow_modEq hq hm ht (hi.1.2.trans hs) (hj.1.2.trans hs) hi.2 hj.2 h1

omit [Fintype F] in
/-- The redundancy of a BCH code is the total degree of the distinct minimal polynomials. -/
private theorem finrank_add [DecidableEq F] (hf : IsOfFinOrder α) {n : ℕ}
    (hα : orderOf α = n) (b δ : ℕ) :
    Module.finrank F (bchCode F n α b δ) +
      ∑ p ∈ (range (δ - 1)).image (fun j => minpoly F (α ^ (b + j))), p.natDegree = n := by
  classical
  have h := finrank_cyclicCodeOfGen_add_natDegree (hα ▸ hf.orderOf_pos)
    (rootGenerator_image_pow_dvd_X_pow_sub_one F (hα ▸ pow_orderOf_eq_one α) (range (δ - 1))
      (b + ·))
  rw [natDegree_rootGenerator F _ (forall_mem_image.mpr fun j _ =>
    ((IsPrimitiveRoot.orderOf α).isIntegral hf.orderOf_pos).pow _), image_image] at h
  exact h

/-- **The dimension of a narrow-sense primitive BCH code** ([Roth2006], Problem 8.12(1), p. 260).
The designed distance is `s + 1`, and `s - s / q` is the book's `⌈(q - 1) * s / q⌉`. -/
theorem finrank_bchCode_primitive_narrow (hα : orderOf α = Fintype.card F ^ m - 1)
    (hs : s ≤ Fintype.card F ^ ((m + 1) / 2)) :
    Module.finrank F (bchCode F (Fintype.card F ^ m - 1) α 1 (s + 1)) +
      (s - s / Fintype.card F) * m = Fintype.card F ^ m - 1 := by
  classical
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have := Submodule.finrank_le (bchCode F (Fintype.card F ^ 0 - 1) α 1 (s + 1))
    rw [Module.finrank_fin_fun] at this
    simpa using this
  rw [← sum_natDegree F hm hα hs]
  convert finrank_add F (isOfFinOrder_of_orderOf_eq_card_pow_sub_one hm hα) hα 1 (s + 1) using 3
  ext p
  simp only [mem_image, mem_Ioc, mem_range]
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact ⟨i - 1, by omega, by rw [Nat.add_sub_cancel' hi.1]⟩
  · rintro ⟨j, hj, rfl⟩
    exact ⟨1 + j, by omega, rfl⟩

/-- **The dimension of a normalized primitive BCH code** ([Roth2006], Problem 8.12(2), p. 260).
The designed distance is `s + 2`. The book's formula fails for the designed distance `1`, where the
code has no prescribed roots. The assumption `hsn` follows from the book's condition that the
designed distance is at most the length. -/
theorem finrank_bchCode_primitive_normalized
    (hα : orderOf α = Fintype.card F ^ m - 1) (hs : s ≤ Fintype.card F ^ ((m + 1) / 2))
    (hsn : s < Fintype.card F ^ m - 1) :
    Module.finrank F (bchCode F (Fintype.card F ^ m - 1) α 0 (s + 2)) +
      (1 + (s - s / Fintype.card F) * m) = Fintype.card F ^ m - 1 := by
  classical
  have hm : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; simp at hsn)
  have hf := isOfFinOrder_of_orderOf_eq_card_pow_sub_one hm hα
  rw [← sum_natDegree F hm hα hs]
  convert finrank_add F hf hα 0 (s + 2) using 2
  have hins : (range (s + 2 - 1)).image (fun j => minpoly F (α ^ (0 + j))) =
      insert (minpoly F (α ^ 0)) ((Ioc 0 s).image fun i => minpoly F (α ^ i)) := by
    rw [← image_insert (f := fun i => minpoly F (α ^ i))]
    congr 1
    · ext i; simp
    · ext i; simp only [mem_range, mem_insert, mem_Ioc]; omega
  rw [hins, sum_insert]
  · rw [pow_zero, minpoly.one]
    congr 1
    simpa using (natDegree_X_sub_C (1 : F)).symm
  · intro h
    obtain ⟨i, hi, h⟩ := mem_image.mp h
    rw [mem_Ioc] at hi
    obtain ⟨t, -, h1⟩ := (isConjRoot_pow_iff_modEq (F := F) hf (s := 0) (t := i)).mp h.symm
    rw [zero_mul, hα] at h1
    have := Nat.le_of_dvd hi.1 ((Nat.modEq_zero_iff_dvd).mp h1.symm)
    omega
end Cslib.Code
