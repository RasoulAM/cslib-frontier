/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.OrderOfElement
import CslibFrontier.Foundations.Algebra.BigOperators.GeomSum
import Mathlib.RingTheory.Polynomial.Cyclotomic.Expand
import Mathlib.RingTheory.Polynomial.Cyclotomic.Factorization

/-!
# Irreducibility of `1 + X + ⋯ + X ^ (n - 1)`

The polynomial `∑ j < n, X ^ j` factors over every semiring when `n` is composite. For prime `n`
it is the cyclotomic polynomial. It is then irreducible over the rational field, and over a
finite field with `q` elements exactly when `q` generates the units modulo `n`, or `n = 2`.

## Main results

* `Cslib.prime_of_irreducible_geom_sum`: irreducibility over a semiring forces `n` to be prime.
* `Cslib.irreducible_geom_sum_rat_iff`: over the rational field this is an equivalence.
* `Cslib.irreducible_geom_sum_iff`: the criterion over a finite field.

## Differences from the source

Roth states the finite-field criterion for every prime `n`. It fails for `n = 2` and even `q`,
where `1 + X` is irreducible and `q` is zero modulo `n`. That case is stated separately.

## References

* [R. M. Roth, *Introduction to Coding Theory*][Roth2006], Problems 7.8 and 7.15, pp. 234–235
  and 239.
-/

public section

namespace Cslib

open Polynomial Finset

private theorem not_isUnit_geom_sum {R : Type*} [Semiring R] [Nontrivial R] {r t : ℕ} (hr : 0 < r)
    (ht : 1 < t) : ¬ IsUnit (∑ j ∈ range t, ((X : R[X]) ^ r) ^ j) := by
  have hc (i : ℕ) : (∑ j ∈ range t, ((X : R[X]) ^ r) ^ j).coeff (r * i) =
      if i < t then 1 else 0 := by
    simp_rw [finsetSum_coeff, ← pow_mul, coeff_X_pow, Nat.mul_right_inj hr.ne', sum_ite_eq,
      mem_range]
  have hdeg : (∑ j ∈ range t, ((X : R[X]) ^ r) ^ j).natDegree ≤ r * (t - 1) :=
    natDegree_sum_le_of_forall_le _ _ fun j hj => by
      rw [← pow_mul]
      exact (natDegree_X_pow_le _).trans (Nat.mul_le_mul_left r (by have := mem_range.mp hj; omega))
  have hm : (∑ j ∈ range t, ((X : R[X]) ^ r) ^ j).Monic :=
    monic_of_natDegree_le_of_coeff_eq_one _ hdeg (by rw [hc, ite_eq_left (by omega)])
  intro hu
  have h1 := hc 1
  rw [hm.eq_one_of_isUnit hu, ite_eq_left ht, mul_one, coeff_one, ite_eq_right hr.ne'] at h1
  exact zero_ne_one h1

/-- **Reducibility for composite length** [Roth2006], Problems 7.8(1) and 7.15(1), pp. 234 and
239. The lengths zero and one give the polynomials `0` and `1`. -/
theorem prime_of_irreducible_geom_sum {R : Type*} [Semiring R] {n : ℕ}
    (h : Irreducible (∑ j ∈ range n, (X : R[X]) ^ j)) : n.Prime := by
  have : Nontrivial R := by
    by_contra hR
    rw [not_nontrivial_iff_subsingleton] at hR
    exact h.not_isUnit (isUnit_of_subsingleton _)
  by_contra hn
  rcases Nat.lt_or_ge n 2 with h2 | h2
  · interval_cases n
    all_goals simp at h
  obtain ⟨r, t, hr, ht, rfl⟩ := (Nat.not_prime_iff_exists_mul_eq h2).mp hn
  rw [ForMathlib.Finset.sum_range_mul_pow] at h
  have hr0 : 1 < r := by
    by_contra hle
    interval_cases r <;> omega
  have ht0 : 1 < t := by
    by_contra hle
    interval_cases t <;> omega
  exact (h.isUnit_or_isUnit rfl).elim
    (by simpa using not_isUnit_geom_sum (R := R) one_pos hr0) (not_isUnit_geom_sum (by omega) ht0)

/-- **Irreducibility over the rational field** [Roth2006], Problem 7.8, pp. 234–235. -/
theorem irreducible_geom_sum_rat_iff {n : ℕ} :
    Irreducible (∑ j ∈ range n, (X : ℚ[X]) ^ j) ↔ n.Prime := by
  refine ⟨prime_of_irreducible_geom_sum, fun hn => ?_⟩
  have := Fact.mk hn
  rw [← cyclotomic_prime]
  exact cyclotomic.irreducible_rat hn.pos

/-- **Irreducibility over a finite field** [Roth2006], Problem 7.15(2), p. 239: the
polynomial `1 + X + ⋯ + X ^ (n - 1)` is irreducible iff `n` is prime and either `n = 2` or the
field size has order `n - 1` modulo `n`. The book omits the case `n = 2`, which matters in
characteristic two. -/
theorem irreducible_geom_sum_iff {K : Type*} [Field K] [Fintype K] {n : ℕ} :
    Irreducible (∑ j ∈ range n, (X : K[X]) ^ j) ↔
      n.Prime ∧ (n = 2 ∨ orderOf (Fintype.card K : ZMod n) = n - 1) := by
  rw [← and_iff_right_of_imp (prime_of_irreducible_geom_sum (R := K) (n := n))]
  refine and_congr_right fun hn => ?_
  have := Fact.mk hn
  rcases eq_or_ne n 2 with rfl | hn2
  · simpa [sum_range_succ, add_comm] using
      (monic_X_add_C (1 : K)).irreducible_of_degree_eq_one (degree_X_add_C 1)
  rw [← cyclotomic_prime, or_iff_right hn2]
  obtain ⟨p, hc, f, hp, hK⟩ := FiniteField.card' K
  have := Fact.mk hp
  have hdeg : (cyclotomic n K).natDegree = n - 1 := by
    rw [natDegree_cyclotomic, Nat.totient_prime hn]
  have h2 := hn.two_le
  by_cases hpn : p = n
  · subst hpn
    have h1 : cyclotomic p K = (X - 1) ^ (p - 1) := by
      simpa using cyclotomic_mul_prime_eq_pow_of_not_dvd K (p := p) (n := 1) hn.not_dvd_one
    have h0 : (Fintype.card K : ZMod p) = 0 := by simp [hK]
    rw [h0, orderOf_zero, h1]
    exact iff_of_false (not_irreducible_pow (by omega)) (by omega)
  · have hcop : p.Coprime n := (Nat.coprime_primes hp hn).mpr hpn
    have hu : orderOf (ZMod.unitOfCoprime _ (hcop.pow_left f)) =
        orderOf (Fintype.card K : ZMod n) := by
      rw [← orderOf_units, ZMod.coe_unitOfCoprime, hK]
    rw [← hu, ← hdeg]
    refine ⟨fun h => (natDegree_of_dvd_cyclotomic_of_irreducible hK hcop dvd_rfl h).symm,
      fun h => irreducible_of_dvd_cyclotomic_of_natDegree hK hcop dvd_rfl h.symm⟩

end Cslib
