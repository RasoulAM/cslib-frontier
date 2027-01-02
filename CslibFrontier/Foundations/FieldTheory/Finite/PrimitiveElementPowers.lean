/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.FieldTheory.Finite.PrimitivePolynomialCount
import CslibFrontier.Foundations.FieldTheory.Finite.CyclotomicCosets
import CslibFrontier.Foundations.FieldTheory.Finite.ElementOrder
import CslibFrontier.Foundations.FieldTheory.Finite.RootOrderDegree
import Mathlib.FieldTheory.Finite.Extension
import Mathlib.RingTheory.RootsOfUnity.Minpoly
import Mathlib.Tactic.IntervalCases

/-!
# Degrees of small powers of a primitive element

Let `α` have order `q ^ n - 1` over a finite field with `q` elements, for example a primitive
element of the field with `q ^ n` elements. Multiplying an exponent `s ≤ q ^ ⌈n / 2⌉` by a smaller
power of `q` does not return to `s` modulo `q ^ n - 1`, so `α ^ s` still has degree `n`. For even
`n` the next exponent `q ^ (n / 2) + 1` gives an element of the subfield of degree `n / 2`.

Over the field with two elements this decides when irreducibility implies primitivity: every
irreducible polynomial of degree `m` is primitive exactly when `2 ^ m - 1` is prime.

## Main results

* `Cslib.natDegree_minpoly_pow_of_le`: `α ^ s` has degree `n` when `0 < s ≤ q ^ ⌈n / 2⌉`.
* `Cslib.natDegree_minpoly_pow_card_pow_add_one`: `α ^ (q ^ k + 1)` has degree `k` when `n = 2 k`.
* `Cslib.forall_isPrimitivePolynomial_iff_prime`: irreducible polynomials of degree `m` over a
  field with two elements are all primitive iff `2 ^ m - 1` is prime.

## References

* [R. M. Roth, *Introduction to Coding Theory*][Roth2006], Problems 7.1 and 7.9, pp. 232 and 235.
-/

public section

namespace Cslib

open Polynomial

section Powers

variable {F E : Type*} [Field F] [Fintype F] [CommRing E] [IsDomain E] [Algebra F E] {α : E}
  {n s : ℕ}

omit [IsDomain E] [Algebra F E] in
/-- An element of order `q ^ n - 1` has finite order if `n` is positive. -/
theorem isOfFinOrder_of_orderOf_eq_card_pow_sub_one (hn : 0 < n)
    (hα : orderOf α = Fintype.card F ^ n - 1) : IsOfFinOrder α := by
  rw [← orderOf_pos_iff, hα]
  exact Nat.sub_pos_of_lt (Nat.one_lt_pow hn.ne' Fintype.one_lt_card)

/-- The degree of `α ^ s` is a return time of `s`, so it cannot be too small. -/
private theorem le_mul_of_orderOf_eq (hn : 0 < n) (hα : orderOf α = Fintype.card F ^ n - 1)
    (hs : 0 < s) : (minpoly F (α ^ s)).natDegree ∣ n ∧
      Fintype.card F ^ n - 1 ≤ s * (Fintype.card F ^ (minpoly F (α ^ s)).natDegree - 1) := by
  have hq : 1 < Fintype.card F := Fintype.one_lt_card
  have hf := isOfFinOrder_of_orderOf_eq_card_pow_sub_one hn hα
  have hret (i : ℕ) := (natDegree_minpoly_pow_dvd_iff_modEq (F := F) hf (s := s) (i := i)).trans
    ((Nat.ModEq.comm).trans (Nat.modEq_iff_dvd' (Nat.le_mul_of_pos_right s (by positivity))))
  simp only [← Nat.mul_sub_one, hα] at hret
  have h0 : 0 < (minpoly F (α ^ s)).natDegree :=
    minpoly.natDegree_pos (((IsPrimitiveRoot.orderOf α).isIntegral hf.orderOf_pos).pow s)
  exact ⟨(hret n).mpr (dvd_mul_left _ _), Nat.le_of_dvd
    (Nat.mul_pos hs (Nat.sub_pos_of_lt (Nat.one_lt_pow h0.ne' hq))) ((hret _).mp dvd_rfl)⟩

/-- **Small powers of a primitive element have full degree** [Roth2006], Problem 7.1(1), p. 232.
The exponent `(n + 1) / 2` of the bound is `n / 2` rounded up. -/
theorem natDegree_minpoly_pow_of_le (hn : 0 < n) (hα : orderOf α = Fintype.card F ^ n - 1)
    (hs : 0 < s) (hs' : s ≤ Fintype.card F ^ ((n + 1) / 2)) :
    (minpoly F (α ^ s)).natDegree = n := by
  have hq : 1 < Fintype.card F := Fintype.one_lt_card
  obtain ⟨hdvd, h⟩ := le_mul_of_orderOf_eq hn hα hs
  set d := (minpoly F (α ^ s)).natDegree
  by_contra hne
  have h2 : d ≤ n / 2 := by
    obtain ⟨k, hk⟩ := hdvd
    have : 2 ≤ k := by
      by_contra hk2
      interval_cases k <;> omega
    rw [Nat.le_div_iff_mul_le two_pos, hk]
    exact Nat.mul_le_mul_left _ this
  have h3 : s * (Fintype.card F ^ d - 1) ≤
      Fintype.card F ^ ((n + 1) / 2) * (Fintype.card F ^ (n / 2) - 1) :=
    Nat.mul_le_mul hs' (Nat.sub_le_sub_right (Nat.pow_le_pow_right (by omega) h2) 1)
  rw [Nat.mul_sub_one (Fintype.card F ^ ((n + 1) / 2)), ← pow_add,
    show (n + 1) / 2 + n / 2 = n by omega] at h3
  have h4 : 1 < Fintype.card F ^ ((n + 1) / 2) := Nat.one_lt_pow (by omega) hq
  have h5 : 1 < Fintype.card F ^ n := Nat.one_lt_pow hn.ne' hq
  omega

/-- **The first power of smaller degree** [Roth2006], Problem 7.1(2), p. 232. -/
theorem natDegree_minpoly_pow_card_pow_add_one {k : ℕ} (hk : 0 < k)
    (hα : orderOf α = Fintype.card F ^ (2 * k) - 1) :
    (minpoly F (α ^ (Fintype.card F ^ k + 1))).natDegree = k := by
  have hq : 1 < Fintype.card F := Fintype.one_lt_card
  have hfac : (Fintype.card F ^ k + 1) * (Fintype.card F ^ k - 1) =
      Fintype.card F ^ (2 * k) - 1 := by
    rw [mul_comm 2, pow_mul, ← Nat.sq_sub_sq, one_pow]
  have hf := isOfFinOrder_of_orderOf_eq_card_pow_sub_one (by omega) hα
  have hdvd : (minpoly F (α ^ (Fintype.card F ^ k + 1))).natDegree ∣ k := by
    rw [natDegree_minpoly_pow_dvd_iff_modEq hf, hα, ← hfac]
    refine ((Nat.modEq_iff_dvd' (Nat.le_mul_of_pos_right _ (by positivity))).mpr ?_).symm
    rw [← Nat.mul_sub_one]
  obtain ⟨-, h⟩ := le_mul_of_orderOf_eq (by omega) hα (s := Fintype.card F ^ k + 1)
    (Nat.succ_pos _)
  rw [← hfac] at h
  have h1 := Nat.le_of_mul_le_mul_left h (Nat.succ_pos _)
  refine (Nat.le_of_dvd hk hdvd).antisymm ((Nat.pow_le_pow_iff_right hq).mp ?_)
  have := Nat.one_lt_pow hk.ne' hq
  omega

end Powers

/-- **Irreducible binary polynomials of degree `m` are all primitive iff `2 ^ m - 1` is prime**
[Roth2006], Problem 7.9, p. 235. For `m = 1` the polynomial `X` is irreducible and not
primitive. -/
theorem forall_isPrimitivePolynomial_iff_prime {F : Type*} [Field F] [Fintype F]
    (hF : Fintype.card F = 2) {m : ℕ} (hm : 0 < m) :
    (∀ p : F[X], Irreducible p → p.natDegree = m → IsPrimitivePolynomial p) ↔
      (2 ^ m - 1).Prime := by
  refine ⟨fun h => ?_, fun h p hi hd => ?_⟩
  · have hm1 : m ≠ 1 := by
      rintro rfl
      have h1 := (h X irreducible_X natDegree_X).orderOf_root_add_one
      have := Fact.mk (irreducible_X (R := F))
      rw [show AdjoinRoot.root (X : F[X]) = 0 from AdjoinRoot.mk_self, orderOf_zero,
        Nat.card_eq_fintype_card, hF, natDegree_X] at h1
      omega
    by_contra hp
    have : Fact (ringChar F).Prime := ⟨CharP.char_is_prime F _⟩
    have : NeZero m := ⟨hm.ne'⟩
    obtain ⟨α, hα⟩ := exists_orderOf_eq_of_dvd_natCard_sub_one
      (E := FiniteField.Extension F (ringChar F) m) dvd_rfl
    rw [FiniteField.natCard_extension, Nat.card_eq_fintype_card, hF] at hα
    have h4 : 2 ^ 2 ≤ 2 ^ m := Nat.pow_le_pow_right two_pos (by omega)
    set s := (2 ^ m - 1).minFac
    have hs1 : s.Prime := Nat.minFac_prime (by omega)
    have hs2 : s ≤ 2 ^ ((m + 1) / 2) := (Nat.pow_le_pow_iff_left two_ne_zero).mp <|
      (Nat.minFac_sq_le_self (by omega) hp).trans <| (Nat.sub_le _ _).trans <| by
        rw [← pow_mul]
        exact Nat.pow_le_pow_right two_pos (by omega)
    have hd := natDegree_minpoly_pow_of_le (F := F) hm (by rw [hα, hF]) hs1.pos (by rwa [hF])
    have hint : IsIntegral F (α ^ s) := .of_finite F _
    have h5 := ((isPrimitivePolynomial_iff_orderOf_eq (minpoly.aeval F (α ^ s))).mp
      (h _ (minpoly.irreducible hint) hd)).2.2
    rw [hd, Nat.card_eq_fintype_card, hF, orderOf_pow_of_dvd hs1.ne_zero
      (hα ▸ Nat.minFac_dvd _), hα] at h5
    exact (Nat.div_lt_self (by omega) hs1.one_lt).ne h5
  · have hp : p.Monic := by
      have := FiniteField.pow_card_sub_one_eq_one _ (leadingCoeff_ne_zero.mpr hi.ne_zero)
      rwa [hF, pow_one] at this
    have := Fact.mk hi
    have hx : aeval (AdjoinRoot.root p) p = 0 := by simp [AdjoinRoot.aeval_eq]
    have hm2 : m ≠ 1 := by
      rintro rfl
      exact Nat.not_prime_one h
    have hx0 : AdjoinRoot.root p ≠ 0 := fun h0 => hm2 <| by
      rw [h0, aeval_def, eval₂_at_zero, map_eq_zero] at hx
      rw [← hd]
      exact natDegree_eq_of_degree_eq_some (degree_eq_one_of_irreducible_of_root hi
        (x := 0) (by rwa [IsRoot, ← coeff_zero_eq_eval_zero]))
    have h1 (l : ℕ) := natDegree_dvd_iff_orderOf_dvd hi hx hx0 (m := l)
    simp only [hF, hd] at h1
    refine (isPrimitivePolynomial_iff_orderOf_eq hx).mpr ⟨hp, hi, ?_⟩
    rw [Nat.card_eq_fintype_card, hF, hd]
    refine (h.eq_one_or_self_of_dvd _ ((h1 m).mp dvd_rfl)).resolve_left fun h2 => hm2 ?_
    exact Nat.dvd_one.mp ((h1 1).mpr (by rw [h2]; exact one_dvd _))

end Cslib
