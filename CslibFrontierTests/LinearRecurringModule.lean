/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module

public import CslibFrontier.Foundations.Algebra.Polynomial.LinearRecurringFraction
public import CslibFrontier.Foundations.Algebra.Polynomial.LinearRecurringModule
public import CslibFrontier.Foundations.FieldTheory.Finite.LinearComplexity
public import CslibFrontier.Foundations.FieldTheory.Finite.BinaryPolynomial

/-!
# Tests for the polynomial descriptions of linear recurring sequences

The primitive polynomial `f = X ^ 4 + X + 1` over `𝔽₂` (code `19`):

* its impulse response `000100110101111…` has period word `31432`, and a minimal-polynomial
  certificate shows that `f` generates it; it is the output of the Galois register from the
  state `1`;
* its generating function is `X ^ 3 / (1 + X ^ 3 + X ^ 4)`, with the reciprocal polynomial
  `f* = 1 + X ^ 3 + X ^ 4` (code `25`);
* `X` has order `15` modulo `f` (the remainders of `X ^ 3`, `X ^ 5` and `X ^ 15` modulo `f` are
  computed by `Cslib.modBits` in the kernel), so the impulse response has least period `15`;
* the denominator of the generating fraction has exponent `15`, and the fraction `1 / 1` has no
  period.

The period word and the Hankel inverse were computed by an untrusted script.
-/

public section

namespace CslibFrontierTests.LinearRecurringModule

open Polynomial Cslib Cslib.LinearRecurringSeq AdjoinRoot
open scoped PowerSeries

/-- `f = X ^ 4 + X + 1`, with code `19 = 0b10011`. -/
noncomputable abbrev f : (ZMod 2)[X] := polyOfCode 19

/-- The coefficient list of `f`. -/
theorem bits_nineteen : Nat.bits 19 = [true, true, false, false] ++ [true] := by decide +kernel

/-- `f` as a coefficient list with top coefficient `1`, the form `modBits` takes. -/
theorem f_eq_polyOfBits : f = polyOfBits ([true, true, false, false] ++ [true]) := by
  rw [← bits_nineteen, polyOfBits_bits]

/-- `f` has degree `4`. -/
theorem natDegree_f : f.natDegree = 4 := by
  rw [f_eq_polyOfBits, natDegree_polyOfBits_append_true]
  rfl

/-- `f` is monic. -/
theorem monic_f : f.Monic := f_eq_polyOfBits ▸ monic_polyOfBits_append_true _

/-! ### The impulse response -/

/-- The impulse response of `f`, by its period word (`15` terms, least significant first). -/
def cert : PeriodicMinpolyCert := ⟨15, 31432, 19, [9, 4, 2, 1]⟩

/-- The certificate passes its kernel check. -/
theorem cert_check : cert.check = true := by decide +kernel

/-- `f` annihilates the certified sequence. -/
theorem aeval_f_seq : aeval shift f cert.seq = 0 := by
  have h := aeval_minpoly cert.seq
  rwa [PeriodicMinpolyCert.minpoly_eq cert_check] at h

/-- The Galois register from the state `1` outputs the certified impulse response. -/
theorem galoisSeq_one_eq : galoisSeq monic_f 1 = cert.seq := by
  refine ((recurrence f).eq_iff_eqOn_range_order _ _
    ((mem_solSpace_recurrence monic_f).2 (aeval_shift_galoisSeq monic_f 1))
    ((mem_solSpace_recurrence monic_f).2 aeval_f_seq)).2 fun n hn => ?_
  rw [Finset.coe_range, Set.mem_Iio] at hn
  change n < f.natDegree at hn
  rw [galoisSeq_one_apply_of_lt monic_f hn, natDegree_f]
  rw [natDegree_f] at hn
  interval_cases n <;> decide +kernel

/-- The Fibonacci register state of the Galois state `1` ends in `1`: it is the window
`(0, 0, 0, 1)`. -/
example (i : Fin f.natDegree) (hi : (i : ℕ) = 3) : galoisToFibonacci monic_f 1 i = 1 := by
  rw [galoisToFibonacci_apply, galoisSeq_one_apply_of_lt monic_f i.isLt, hi, natDegree_f]
  rfl

/-! ### The generating function -/

/-- The reciprocal polynomial `f* = 1 + X ^ 3 + X ^ 4`, with code `25 = 0b11001`. -/
theorem reverse_f : f.reverse = polyOfCode 25 := by
  ext n
  rw [coeff_reverse, natDegree_f, coeff_polyOfCode, coeff_polyOfCode]
  rcases le_or_gt n 4 with h | h
  · rw [revAt_le h]
    interval_cases n <;> rfl
  · rw [revAt_eq_self_of_lt h, Nat.testBit_lt_two_pow (lt_of_lt_of_le (by norm_num)
      (Nat.pow_le_pow_right two_pos h)), Nat.testBit_lt_two_pow (lt_of_lt_of_le (by norm_num)
      (Nat.pow_le_pow_right two_pos h))]

/-- **The generating fraction** of the impulse response: `f* · ∑ uₙ Xⁿ = X ^ 3`. -/
theorem genFun_seq :
    (polyOfCode 25 : (ZMod 2)⟦X⟧) * PowerSeries.mk cert.seq = PowerSeries.X ^ 3 := by
  rw [← reverse_f, ← galoisSeq_one_eq,
    reverse_mul_mk_galoisSeq_one monic_f (by rw [natDegree_f]; norm_num), natDegree_f]

/-! ### The Galois orbit and the period -/

/-- `X ^ (k + 1) - 1` vanishes modulo `f` exactly when the remainder `modBits` of
`1 + X ^ (k + 1)` does. -/
theorem root_pow_eq_one_iff (k : ℕ) :
    root f ^ (k + 1) = 1 ↔ ∀ b ∈ modBits ([true, true, false, false] ++ [true])
      (true :: (List.replicate k false ++ [true])), b = false := by
  rw [modBits_all_false_iff, ← f_eq_polyOfBits, polyOfBits_cons, polyOfBits_replicate_append_true,
    BitString.bitEquiv_symm_true, map_one, ← mk_X, ← map_pow, ← map_one (mk f), mk_eq_mk,
    CharTwo.sub_eq_add, add_comm, pow_succ']

/-- `X` has order `15` modulo `f`. -/
theorem orderOf_root_f : orderOf (root f) = 15 := by
  have h3 : root f ^ (2 + 1) ≠ 1 := fun h =>
    absurd ((root_pow_eq_one_iff 2).1 h) (by decide +kernel)
  have h5 : root f ^ (4 + 1) ≠ 1 := fun h =>
    absurd ((root_pow_eq_one_iff 4).1 h) (by decide +kernel)
  refine orderOf_eq_of_pow_and_pow_div_prime
    ((root_pow_eq_one_iff 14).2 (by decide +kernel)) fun p hp hdvd => ?_
  rcases hp.dvd_mul.1 (show p ∣ 3 * 5 from hdvd) with h | h
  · rw [(Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).1 h]
    exact h5
  · rw [(Nat.prime_dvd_prime_iff_eq hp Nat.prime_five).1 h]
    exact h3

/-- **The impulse response of `X ^ 4 + X + 1` has least period `15`.** -/
theorem minimalPeriod_seq : Function.minimalPeriod shift cert.seq = 15 := by
  rw [← galoisSeq_one_eq, minimalPeriod_shift_galoisSeq_one, orderOf_root_f]

/-- The denominator of the generating fraction has exponent `15`, read off from the period. -/
example : orderOf (root (polyOfCode 25)) = 15 := by
  have hc : IsCoprime (polyOfCode 25) (X ^ 3) :=
    (irreducible_X.coprime_iff_not_dvd.mpr fun h =>
      absurd (X_dvd_iff.mp h) (by rw [coeff_polyOfCode]; decide)).symm.pow_right
  have hd : (X ^ 3 : (ZMod 2)[X]).degree < (polyOfCode 25).degree := by
    rw [degree_X_pow]
    exact lt_of_lt_of_le (by norm_num) (le_degree_of_ne_zero (n := 4)
      (by rw [coeff_polyOfCode]; decide))
  rw [← minimalPeriod_seq, minimalPeriod_shift_eq_orderOf_of_mul_eq hc
    (by simpa using genFun_seq) hd]

/-- The sequence `1, 0, 0, …` is the fraction `1 / 1`. The degrees are equal, so it has no
period. -/
example : Function.minimalPeriod shift (fun n => if n = 0 then (1 : ZMod 2) else 0) = 0 := by
  refine Nat.eq_zero_of_not_pos fun h => ?_
  rw [minimalPeriod_shift_pos_iff_degree_lt (t := 1) (r := 1) one_ne_zero] at h
  · exact lt_irrefl _ h
  · ext n
    simp [PowerSeries.coeff_one]

section Regression14498

example {K : Type*} [Field K] (u : ℕ → K) (hu : minpoly u = 0) :
    linearComplexity (u + 0) = 0 := by
  have h1 : minpoly (0 : ℕ → K) = 1 := minpoly_eq_one_iff.2 rfl
  rw [linearComplexity_add_of_isCoprime (h1 ▸ isCoprime_one_right)]
  simp [linearComplexity, hu, h1]

example {K : Type*} [Field K] (u : ℕ → K) (hu : minpoly u = 0) :
    linearComplexity (∑ i : Fin 2, if i = 0 then u else 0) = 0 := by
  have h1 : minpoly (0 : ℕ → K) = 1 := minpoly_eq_one_iff.2 rfl
  have hpair : (Set.univ : Set (Fin 2)).Pairwise fun i j =>
      IsCoprime (minpoly (if i = 0 then u else 0))
        (minpoly (if j = 0 then u else 0)) := by
    intro i _ j _ hij
    rcases i with ⟨i, hi⟩
    rcases j with ⟨j, hj⟩
    have hi01 : i = 0 ∨ i = 1 := by omega
    have hj01 : j = 0 ∨ j = 1 := by omega
    rcases hi01 with rfl | rfl <;> rcases hj01 with rfl | rfl
    · exact absurd rfl hij
    · simpa [h1] using isCoprime_one_right
    · simpa [h1] using isCoprime_one_left
    · exact absurd rfl hij
  rw [linearComplexity_sum_of_pairwise_isCoprime Finset.univ
    (fun i => if i = 0 then u else 0) (by simpa using hpair)]
  simp [linearComplexity, hu, h1]

end Regression14498

end CslibFrontierTests.LinearRecurringModule
