/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.FieldTheory.OreStickelbergerRabin.GaussRabin
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.Polynomial.Content
import Mathlib.FieldTheory.Finite.Extension
import Mathlib.Tactic.Ring

/-!
# Testing and sampling irreducible polynomials over finite fields

In [GuruswamiRudraSudan2025, Algorithm 5.1.1, p. 98], the loop omits the divisor one.
Already in degree two the polynomial `X ^ 2 - X` over the binary field passes the printed
test. We include one among the proper divisors and use a remainder for the initial
divisibility test, so the corrected test still uses only `τ(n) - 1` gcds.

## Main results

* `irreducible_iff_properDivisorGcds`: the corrected divisor test and its gcd count.
* `irreducible_iff_primeFactorGcds`: Rabin's smaller list of gcds and its count.
* `irreducible_quadratic_iff`: classification of binary irreducible quadratics.

## References

* [V. Guruswami, A. Rudra and M. Sudan, *Essential Coding Theory*, §5.1.2 and
  Exercises 5.4–5.5, pp. 97–98, 102–103][GuruswamiRudraSudan2025].
-/

public section

namespace Cslib.FieldTheory.OreStickelberger

open Polynomial Cslib.NumberTheory

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- One normalized polynomial gcd for each requested Frobenius exponent. -/
@[expose] noncomputable def frobeniusGcds (f : F[X]) (exponents : List ℕ) : List F[X] :=
  exponents.map fun d => gcd f (X ^ (Fintype.card F ^ d) - X)

private theorem frobeniusGcds_iff (f : F[X]) (exponents : List ℕ) :
    (∀ g ∈ frobeniusGcds f exponents, g = 1) ↔
      ∀ d ∈ exponents, IsCoprime f (X ^ (Fintype.card F ^ d) - X) := by
  have h (g : F[X]) : gcd f g = 1 ↔ IsCoprime f g := by
    rw [← isRelPrime_iff_isCoprime, ← gcd_isUnit_iff_isRelPrime, ← normalize_eq_one,
      normalize_gcd]
  simp only [frobeniusGcds, List.forall_mem_map, h]

/-- Exercise 5.5(1). The degree-`n` divisibility check costs one remainder and no gcd.
The list contains one gcd per proper divisor, including one when `n > 1`. -/
theorem irreducible_iff_properDivisorGcds {f : F[X]} (hn : 0 < f.natDegree) :
    let checks := frobeniusGcds f f.natDegree.properDivisors.toList
    checks.length = f.natDegree.divisors.card - 1 ∧
      (Irreducible f ↔ (X ^ (Fintype.card F ^ f.natDegree) - X) % f = 0 ∧
        ∀ g ∈ checks, g = 1) := by
  refine ⟨?_, ?_⟩
  · rw [frobeniusGcds, List.length_map, Finset.length_toList,
      ← Nat.insert_self_properDivisors hn.ne', Finset.card_insert_of_notMem
        Nat.self_notMem_properDivisors, Nat.add_sub_cancel]
  · rw [irreducible_iff_dvd_X_pow_card_pow_sub_X_and_isCoprime, Nat.card_eq_fintype_card,
      and_iff_right hn, EuclideanDomain.mod_eq_zero, frobeniusGcds_iff]
    refine and_congr_right fun _ => ?_
    simp only [Finset.mem_toList, Nat.mem_properDivisors, and_imp]
    exact ⟨fun h d hd hlt => h d hd hlt.ne, fun h d hd hne =>
      h d hd (lt_of_le_of_ne (Nat.le_of_dvd hn hd) hne)⟩

/-- Exercise 5.5(2–3). For a monic input the leading gcd must equal the input.
The remaining gcds, one per distinct prime divisor, must all be one. -/
theorem irreducible_iff_primeFactorGcds {f : F[X]} (hf : f.Monic) (hn : 0 < f.natDegree) :
    let checks := frobeniusGcds f (f.natDegree.primeFactors.toList.map (f.natDegree / ·))
    1 + checks.length = 1 + f.natDegree.primeFactors.card ∧
      (Irreducible f ↔ gcd f (X ^ (Fintype.card F ^ f.natDegree) - X) = f ∧
        ∀ g ∈ checks, g = 1) := by
  refine ⟨?_, ?_⟩
  · rw [frobeniusGcds, List.length_map, List.length_map, Finset.length_toList]
  · rw [rabin_irreducible_iff F, and_iff_right (show 1 ≤ f.natDegree from hn),
      gcd_eq_left_iff _ _ hf.normalize_eq_self,
      frobeniusGcds_iff]
    simp only [List.forall_mem_map, Finset.mem_toList]

/-- Exercise 5.5(3). Each subset of the distinct prime factors yields a different divisor.
This compares the sizes of the two gcd lists as the number of distinct primes grows. -/
theorem two_pow_card_primeFactors_le_card_divisors {n : ℕ} (hn : 0 < n) :
    2 ^ n.primeFactors.card ≤ n.divisors.card := by
  rw [← Finset.card_powerset]
  refine Finset.card_le_card_of_surjOn Nat.primeFactors fun s hs => ?_
  have hsub := Finset.mem_powerset.mp hs
  exact ⟨∏ p ∈ s, p, Nat.mem_divisors.mpr
    ⟨dvd_trans (Finset.prod_dvd_prod_of_subset _ _ _ hsub) (Nat.prod_primeFactors_dvd n), hn.ne'⟩,
    Nat.primeFactors_prod fun _ hp => Nat.prime_of_mem_primeFactors (hsub hp)⟩

/-- Exercise 5.4. Every binary quadratic is monic, and avoiding both roots forces its
two lower coefficients. The counting bound supplies existence. -/
theorem irreducible_quadratic_iff {f : (ZMod 2)[X]} (hf : f.natDegree = 2) :
    Irreducible f ↔ f = X ^ 2 + X + 1 := by
  have unique (g : (ZMod 2)[X]) (hg : g.natDegree = 2) (hi : Irreducible g) :
      g = X ^ 2 + X + 1 := by
    have one : ∀ a : ZMod 2, a ≠ 0 → a = 1 := by decide
    have hm : g.Monic := one _ (leadingCoeff_ne_zero.mpr hi.ne_zero)
    have h0 := one (g.eval 0) (hi.not_isRoot_of_natDegree_ne_one (by omega))
    have h1 := one (g.eval 1) (hi.not_isRoot_of_natDegree_ne_one (by omega))
    have he := eq_monicOfTuple_of_monic_deg hm hg
    rw [he] at h0 h1 ⊢
    simp only [monicOfTuple, Fin.sum_univ_two, Fin.val_zero, Fin.val_one, pow_zero, pow_one,
      mul_one, eval_add, eval_pow, eval_X, eval_C, eval_mul, mul_zero, zero_pow (by decide : 2 ≠ 0),
      add_zero, zero_add, one_pow] at h0 h1 ⊢
    rw [h0] at h1
    have hcoef : g.coeff 1 = 1 := by
      exact (show ∀ a : ZMod 2, 1 + (1 + a) = 1 → a = 1 by decide) _ h1
    rw [h0, hcoef]
    simp only [map_one, one_mul]
    ring
  refine ⟨unique f hf, fun he => ?_⟩
  obtain ⟨g, hg⟩ := Finset.card_pos.mp
    (mul_card_monicIrredOfDeg_eq_sum_moebius (ZMod 2) (n := 2) (by decide)).2
  obtain ⟨_, hd, hi⟩ := (mem_monicIrredOfDeg_iff _ _ _).mp hg
  rwa [he, ← unique g hd hi]

-- Leaving out degree one makes the loop empty in degree two.
private example :
    let f : (ZMod 2)[X] := X ^ 2 - X
    f.Monic ∧ f.natDegree = 2 ∧ gcd f (X ^ (2 ^ 2) - X) = f ∧
      (∀ d ∈ (2 : ℕ).properDivisors.erase 1, gcd f (X ^ (2 ^ d) - X) = 1) ∧
      ¬ Irreducible f := by
  intro f
  have hm : f.Monic := (monic_X_pow 2).sub_of_left (by rw [degree_X_pow, degree_X]; decide)
  have hd : f.natDegree = 2 := natDegree_X_pow_sub_X (by decide)
  refine ⟨hm, hd, (gcd_eq_left_iff _ _ hm.normalize_eq_self).mpr ?_, ?_, fun hi => ?_⟩
  · exact dvd_pow_pow_sub_self_of_dvd (p := 2) (one_dvd 2)
  · simp [Nat.prime_two.properDivisors]
  · exact hi.not_isRoot_of_natDegree_ne_one (by omega) (x := 0) (by simp [IsRoot, f])

end Cslib.FieldTheory.OreStickelberger
