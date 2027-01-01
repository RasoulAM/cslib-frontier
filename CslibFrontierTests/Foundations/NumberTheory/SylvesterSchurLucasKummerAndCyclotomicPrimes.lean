/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Foundations.NumberTheory.SylvesterSchurLucasKummerAndCyclotomicPrimes
import Mathlib.Tactic.NormNum.Prime

/-!
# Witness and Non-Vacuity Tests for `SylvesterSchurLucasKummerAndCyclotomicPrimes`

Ordinary-`import` `module`-client tests (strictly zero-`Real` and zero-`Complex` via
`assert_not_exists Real` and `assert_not_exists Complex`) exercising every public definition and
theorem of `Cslib.NumberTheory.SylvesterSchurAndKummer` on concrete binder-free witnesses.
-/

assert_not_exists Real
assert_not_exists Complex

namespace CslibFrontierTests.Foundations.NumberTheory.SylvesterSchurLucasKummerAndCyclotomicPrimes

open Cslib.NumberTheory.SylvesterSchurAndKummer

/-! ### 1. Kummer carries, multinomial, Glaisher, Stickelberger–Anton, and Jacobsthal -/

example :
    kummerCarryAux 2 5 3 1 0 = 2 ∧
      kummerCarryCount 2 3 1 = 2 ∧
      kummerCarryCount 5 12 13 = 2 := by
  decide

example :
    multiplicity 2 ((3 + 1).choose 3) = kummerCarryCount 2 3 1 ∧
      (2 - 1) * multiplicity 2 ((3 + 1).choose 3) + (Nat.digits 2 (3 + 1)).sum =
        (Nat.digits 2 3).sum + (Nat.digits 2 1).sum ∧
      kummerCarryCount 2 3 1 =
        ((Finset.Icc 1 (3 + 1)).filter (fun j => 2 ^ j ≤ 3 % 2 ^ j + 1 % 2 ^ j)).card :=
  kummer_choose_padicVal_eq_carries Nat.prime_two 3 1

example :
    (3 - 1) * multiplicity 3 (Nat.multinomial ({0, 1, 2} : Finset ℕ) (fun i => i + 1)) +
        (Nat.digits 3 (∑ i ∈ ({0, 1, 2} : Finset ℕ), (i + 1))).sum =
      ∑ i ∈ ({0, 1, 2} : Finset ℕ), (Nat.digits 3 (i + 1)).sum :=
  kummer_multinomial_padicVal Nat.prime_three {0, 1, 2} (fun i => i + 1)

example :
    (Odd ((5 : ℕ).choose 1) ↔ 1 &&& (5 - 1) = 0) ∧
      ((Finset.range 6).filter (fun k => Odd ((5 : ℕ).choose k))).card =
        2 ^ (Nat.digits 2 5).sum :=
  ⟨(odd_choose_iff_and_glaisher_count 5).left 1 (by decide),
    (odd_choose_iff_and_glaisher_count 5).right⟩

example :
    (((7 : ℕ).factorial / 5 ^ multiplicity 5 (7 : ℕ).factorial : ℕ) : ℤ) ≡
      (-1 : ℤ) ^ multiplicity 5 (7 : ℕ).factorial *
        (∏ j ∈ Finset.range 2, (((7 / 5 ^ j) % 5).factorial : ℤ)) [ZMOD (5 : ℤ)] ∧
      ¬ 5 ∣ (3 + 4).choose 3 / 5 ^ kummerCarryCount 5 3 4 ∧
      (((3 + 4).choose 3 / 5 ^ kummerCarryCount 5 3 4 : ℕ) : ℤ) *
          (∏ j ∈ Finset.range 2,
            (((3 / 5 ^ j) % 5).factorial * ((4 / 5 ^ j) % 5).factorial : ℤ)) ≡
        (-1 : ℤ) ^ kummerCarryCount 5 3 4 *
          (∏ j ∈ Finset.range 2, ((((3 + 4) / 5 ^ j) % 5).factorial : ℤ)) [ZMOD (5 : ℤ)] :=
  ⟨(stickelberger_and_anton_unit_modEq (p := 5) (by norm_num)).left 7 2 (by decide),
    (stickelberger_and_anton_unit_modEq (p := 5) (by norm_num)).right 3 4 2 (by decide)⟩

example :
    5 ^ (3 + multiplicity 5 5 + multiplicity 5 1 + multiplicity 5 (5 - 1) +
        multiplicity 5 ((5 : ℕ).choose 1)) ∣
      (5 * 5).choose (5 * 1) - (5 : ℕ).choose 1 ∧
      3 ^ (2 + multiplicity 3 3 + multiplicity 3 1 + multiplicity 3 (3 - 1) +
          multiplicity 3 ((3 : ℕ).choose 1)) ∣
        (3 * 3).choose (3 * 1) - (3 : ℕ).choose 1 ∧
      ¬ 3 ^ 3 ∣ (3 * 2).choose (3 * 1) - (2 : ℕ).choose 1 :=
  ⟨jacobsthal_kazandzidis_choose_dvd.left 5 5 1 (by norm_num) (by decide) (by decide) (by decide),
    jacobsthal_kazandzidis_choose_dvd.right.left 3 1 (by decide) (by decide),
    jacobsthal_kazandzidis_choose_dvd.right.right⟩

/-! ### 2. Three-term primorial, Bertrand–Chebyshev, Ramanujan `iff`, and Sylvester–Schur -/

example : primorial 10 ^ 5 < 432 ^ 10 ∧ primorial 10 < 4 ^ 10 :=
  primorial_pow_five_lt_and_lt_four_pow (by decide)

example : ∃ p : ℕ, p.Prime ∧ 25 < p ∧ p ≤ 2 * 25 :=
  bertrand_chebyshev_exists_prime (by decide)

example :
    (∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ 4 < p₁ ∧ p₁ < p₂ ∧ p₂ ≤ 8) ∧
      ¬ (∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ 5 < p₁ ∧ p₁ < p₂ ∧ p₂ ≤ 10) ∧
      (∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ 6 < p₁ ∧ p₁ < p₂ ∧ p₂ ≤ 12) :=
  ⟨(ramanujan_two_primes_Ioc_iff 4).mpr (Or.inl rfl),
    fun h => by
      rcases (ramanujan_two_primes_Ioc_iff 5).mp h with h4 | h6 <;> omega,
    (ramanujan_two_primes_Ioc_iff 6).mpr (Or.inr le_rfl)⟩

example :
    (∃ p : ℕ, p.Prime ∧ 3 < p ∧ p ∣ ∏ j ∈ Finset.Icc 1 3, (7 + j)) ∧
      (∃ p : ℕ, p.Prime ∧ 3 < p ∧ p ∣ (7 + 3).choose 3) :=
  sylvester_schur_theorem (k := 3) (n := 7) (by decide) (by decide)

/-! ### 3. Elementary quadratic and small-moduli Dirichlet progressions -/

example :
    (∃ p : ℕ, p.Prime ∧ 10 < p ∧ p ≡ 3 [MOD 4]) ∧
      (∃ p : ℕ, p.Prime ∧ 10 < p ∧ p ≡ 2 [MOD 3]) ∧
      (∃ p : ℕ, p.Prime ∧ 10 < p ∧ p ≡ 5 [MOD 6]) ∧
      (∃ p : ℕ, p.Prime ∧ 10 < p ∧ p ≡ 3 [MOD 8]) ∧
      (∃ p : ℕ, p.Prime ∧ 10 < p ∧ p ≡ 5 [MOD 8]) ∧
      (∃ p : ℕ, p.Prime ∧ 10 < p ∧ p ≡ 7 [MOD 8]) :=
  exists_prime_gt_quadratic_progressions 10

example :
    (∃ p : ℕ, p.Prime ∧ 100 < p ∧ p ≡ 0 [MOD 1]) ∧
      (∃ p : ℕ, p.Prime ∧ 100 < p ∧ p ≡ 5 [MOD 12]) ∧
      (∃ p : ℕ, p.Prime ∧ 100 < p ∧ p ≡ 7 [MOD 12]) ∧
      (∃ p : ℕ, p.Prime ∧ 100 < p ∧ p ≡ 11 [MOD 12]) :=
  ⟨dirichlet_small_moduli (by simp) (by decide) 100,
    dirichlet_small_moduli (by simp) (by decide) 100,
    dirichlet_small_moduli (by simp) (by decide) 100,
    dirichlet_small_moduli (by simp) (by decide) 100⟩

end CslibFrontierTests.Foundations.NumberTheory.SylvesterSchurLucasKummerAndCyclotomicPrimes
