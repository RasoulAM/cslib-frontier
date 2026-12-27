/-
Copyright (c) 2026 Samuel Schlesinger, Mayank Rathee, Anton Kovsharov, Karn Seth.
All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Mayank Rathee, Anton Kovsharov, Brandon Weeks, Karn Seth
-/

module
-- upstream: candidate (Mathlib, polynomial coefficients and degree bounds)

public import CslibFrontier.Init
public import Mathlib.RingTheory.Polynomial.Basic
import CslibFrontier.Foundations.Algebra.Polynomial.Degree
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Eval.Degree

/-!
# Polynomial coefficients and degree bounds for monomial sums

These identities read coefficients from finite, prefix, and subset-indexed
sums of monomials, and bound their degree from the supplied exponents. They
serve the BCH syndrome decoder and Reed–Solomon list-decoding proofs. The binomial
coefficient formula also serves the Krawtchouk and MacWilliams calculations.

## Main results

* `Cslib.ForMathlib.Polynomial.coeff_mul_eq_sum_range`: a product coefficient over a finite range.
* `Cslib.ForMathlib.Polynomial.coeff_sum_monomial`: extract the coefficients of a sum.
* `Cslib.ForMathlib.Polynomial.degree_sum_monomial_lt`: bound the degree from the exponents.
* `Cslib.ForMathlib.Polynomial.coeff_sum_finset_C_mul_X_pow`: read a coefficient in a
  polynomial indexed by a finite set of natural numbers.
-/

public section

namespace Cslib.ForMathlib.Polynomial

open Finset _root_.Polynomial

/-- Coefficient formula for a product of polynomials written as a `Finset.range` sum. -/
theorem coeff_mul_eq_sum_range {R : Type*} [Semiring R]
    (p q : R[X]) (m : ℕ) :
    (p * q).coeff m = ∑ j ∈ Finset.range (m + 1), p.coeff j * q.coeff (m - j) := by
  rw [Polynomial.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => p.coeff i * q.coeff j)]

/-- The coefficient of a finite monomial sum is the sum of the contributions
whose exponents equal the requested index. -/
theorem coeff_sum_monomial {R ι : Type*} [Semiring R]
    (s : Finset ι) (e : ι → ℕ) (f : ι → R) (j : ℕ) :
    (∑ i ∈ s, monomial (e i) (f i)).coeff j =
      ∑ i ∈ s, if e i = j then f i else 0 := by
  simp only [finsetSum_coeff, coeff_monomial_apply, eq_comm]

/-- A monomial sum has degree below any strict upper bound for its exponents,
including the empty sum. -/
theorem degree_sum_monomial_lt {R ι : Type*} [Semiring R] {k : ℕ}
    (s : Finset ι) (e : ι → ℕ) (f : ι → R) (h : ∀ i ∈ s, e i < k) :
    (∑ i ∈ s, monomial (e i) (f i)).degree < k := by
  refine (degree_lt_iff_coeff_zero _ _).mpr fun j hj => ?_
  rw [coeff_sum_monomial]
  exact sum_eq_zero fun i hi => ite_eq_right (ne_of_lt ((h i hi).trans_le hj))

/-- The coefficient at index `j` in a sum of distinct powers indexed by a
finite set of natural numbers. -/
theorem coeff_sum_finset_C_mul_X_pow {R : Type*} [Semiring R]
    (s : Finset ℕ) (f : ℕ → R) (j : ℕ) :
    (∑ i ∈ s, C (f i) * X ^ i).coeff j = if j ∈ s then f j else 0 := by
  simp only [C_mul_X_pow_eq_monomial, coeff_sum_monomial, sum_ite_eq']

/-- `natDegree` bound for a finite `Fin m`-indexed polynomial `∑ i, C (c i) * X ^ i`. -/
theorem natDegree_sum_fin_C_mul_X_pow_le {R : Type*} [Semiring R] {m : ℕ} (c : Fin m → R) :
    (∑ i : Fin m, C (c i) * X ^ (i : ℕ)).natDegree ≤ m - 1 :=
  natDegree_le_pred_of_degree_lt <| by
    simp only [C_mul_X_pow_eq_monomial]
    exact degree_sum_monomial_lt univ Fin.val c fun i _ => i.isLt

/-- Membership in `degreeLT K k` for any sum of `C (c i) * X ^ (idx i)`. -/
theorem mem_degreeLT_sum_C_mul_X_pow {K ι : Type*} [Semiring K] {k : ℕ}
    (s : Finset ι) (idx : ι → Fin k) (c : ι → K) :
    (∑ i ∈ s, C (c i) * X ^ (idx i : ℕ)) ∈ degreeLT K k := by
  rw [mem_degreeLT]
  simp only [C_mul_X_pow_eq_monomial]
  exact degree_sum_monomial_lt s (Fin.val ∘ idx) c fun i _ => (idx i).isLt

/-- Coefficient extraction for a `Fin m`-indexed sum of monomials. -/
theorem coeff_sum_monomial_fin {R : Type*} [Semiring R] {m : ℕ} (c : Fin m → R) (n : ℕ) :
    (∑ i : Fin m, monomial (i : ℕ) (c i)).coeff n =
      if h : n < m then c ⟨n, h⟩ else 0 := by
  rw [coeff_sum_monomial]
  split_ifs with hn
  · rw [sum_eq_single (⟨n, hn⟩ : Fin m) (fun _ _ hne => by simp [Fin.val_ne_of_ne hne]) (by simp)]
    simp
  · exact sum_eq_zero fun i _ => ite_eq_right (by omega)

/-- Coefficient extraction in power-basis notation for a `Fin`-indexed sum. -/
theorem coeff_sum_fin_C_mul_X_pow {R : Type*} [Semiring R] {m : ℕ} (c : Fin m → R) (n : ℕ) :
    (∑ i : Fin m, C (c i) * X ^ (i : ℕ)).coeff n =
      if h : n < m then c ⟨n, h⟩ else 0 := by
  simpa only [C_mul_X_pow_eq_monomial] using coeff_sum_monomial_fin c n

/-- Coefficient extraction for a prefix of monomials. -/
theorem coeff_sum_range_monomial {R : Type*} [Semiring R] (m : ℕ) (c : ℕ → R) (n : ℕ) :
    (∑ i ∈ range m, monomial i (c i)).coeff n = if n < m then c n else 0 := by
  simp only [coeff_sum_monomial, sum_ite_eq', mem_range]

/-- Coefficient extraction in power-basis notation for a prefix of monomials. -/
theorem coeff_sum_range_C_mul_X_pow {R : Type*} [Semiring R] (M : ℕ) (c : ℕ → R) (n : ℕ) :
    (∑ i ∈ range M, C (c i) * X ^ i).coeff n = if n < M then c n else 0 := by
  simpa only [C_mul_X_pow_eq_monomial] using coeff_sum_range_monomial M c n

/-- Coefficient extraction for `∑ j : I, C (y j) * X ^ j` over a subset `I : Finset (Fin k)`. -/
theorem coeff_sum_subtype_C_mul_X_pow {R : Type*} [Semiring R] {k : ℕ}
    (I : Finset (Fin k)) (y : I → R) (u : Fin k) :
    (∑ j : I, Polynomial.C (y j) * Polynomial.X ^ (j.val : ℕ)).coeff (u : ℕ) =
      if h : u ∈ I then y ⟨u, h⟩ else 0 := by
  simp only [C_mul_X_pow_eq_monomial, coeff_sum_monomial]
  split_ifs with hu
  · rw [sum_eq_single (⟨u, hu⟩ : I) (fun j _ hne => by
      simp [show (j.val : ℕ) ≠ (u : ℕ) from fun h => hne (Subtype.ext (Fin.ext h))]) (by simp)]
    simp
  · exact sum_eq_zero fun j _ => by
      simp [show (j.val : ℕ) ≠ (u : ℕ) from fun h => hu (Fin.ext h ▸ j.property)]

/-- The coefficient of a power of a linear polynomial with constant term one. -/
theorem coeff_one_add_C_mul_X_pow {R : Type*} [CommSemiring R] (c : R) (m n : ℕ) :
    ((1 + C c * X) ^ m).coeff n = c ^ n * (m.choose n : R) := by
  rw [show (1 + C c * X : R[X]) ^ m = ((1 + X : R[X]) ^ m).comp (C c * X) by
        rw [pow_comp, add_comp, one_comp, X_comp],
    comp_C_mul_X_coeff, _root_.Polynomial.coeff_one_add_X_pow, mul_comm]

end Cslib.ForMathlib.Polynomial
