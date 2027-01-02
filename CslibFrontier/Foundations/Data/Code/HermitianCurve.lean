/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.FieldTheory.Finiteness
public import Mathlib.Algebra.Polynomial.Basic
import Mathlib.FieldTheory.Finite.Trace
import Mathlib.RingTheory.Polynomial.Eisenstein.Criterion

/-!
# Evaluation points of the Hermitian code

Over a quadratic extension the equation on each vertical line is a trace fiber over a norm.
The same equation, viewed as a polynomial in the first variable, is Eisenstein at the second.
-/

public section

namespace Cslib.Code

open Polynomial Finset Module

/-- The Hermitian curve over a quadratic extension has exactly `q ^ 3` affine points,
where `q` is the base field size [GuruswamiRudraSudan2025, Exercise 5.23(1)]. -/
theorem natCard_hermitianCurve (K L : Type*) [Field K] [Field L] [Finite K]
    [Algebra K L] (h : finrank K L = 2) :
    Nat.card {z : L × L // z.2 ^ Nat.card K + z.2 = z.1 ^ (Nat.card K + 1)} =
      Nat.card K ^ 3 := by
  have : Module.Finite K L := Module.finite_of_finrank_pos (by omega : 0 < finrank K L)
  have : Finite L := Module.finite_of_finite K
  let := Fintype.ofFinite L
  have he (x y : L) : y ^ Nat.card K + y = x ^ (Nat.card K + 1) ↔
      Algebra.trace K L y = Algebra.norm K x := by
    rw [← (algebraMap K L).injective.eq_iff, FiniteField.algebraMap_trace_eq_sum_pow,
      FiniteField.algebraMap_norm_eq_prod_pow, h]
    simp [sum_range_succ, prod_range_succ, pow_succ, add_comm, mul_comm]
  have hs := Algebra.trace_surjective K L
  have hr := (Algebra.trace K L).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hs, finrank_top, finrank_self, h] at hr
  have hf (x : L) : Nat.card {y : L // y ^ Nat.card K + y = x ^ (Nat.card K + 1)} =
      Nat.card K := by
    have e : {y : L // Algebra.trace K L y = Algebra.norm K x} ≃
        LinearMap.ker (Algebra.trace K L) :=
      AddMonoidHom.fiberEquivKerOfSurjective (f := (Algebra.trace K L).toAddMonoidHom)
        hs (Algebra.norm K x)
    simp only [he, Nat.card_congr e, Module.natCard_eq_pow_finrank (K := K) (V :=
      LinearMap.ker (Algebra.trace K L)), show finrank K (LinearMap.ker (Algebra.trace K L)) =
        1 by omega, pow_one]
  rw [Nat.card_congr (Equiv.subtypeProdEquivSigmaSubtype
    (fun x y : L => y ^ Nat.card K + y = x ^ (Nat.card K + 1))), Nat.card_sigma]
  simp only [hf, sum_const, card_univ, smul_eq_mul]
  rw [← Nat.card_eq_fintype_card, Module.natCard_eq_pow_finrank (K := K) (V := L), h, pow_succ _ 2]

/-- The monic orientation of the Hermitian equation is irreducible by Eisenstein
at `Y` [GuruswamiRudraSudan2025, Exercises 5.22 and 5.23(2)]. -/
theorem irreducible_hermitianCurve (F : Type*) [Field F] {q : ℕ} (hq : 1 < q) :
    Irreducible (X ^ (q + 1) - C (X ^ q + X : F[X])) := by
  have hm := monic_X_pow_sub_C (X ^ q + X : F[X]) (Nat.succ_ne_zero q)
  have hd := degree_X_pow_sub_C (R := F[X]) (Nat.succ_pos q) (X ^ q + X)
  refine irreducible_of_eisenstein_criterion
    ((Ideal.span_singleton_prime (X_ne_zero (R := F))).2 prime_X) ?_ ?_ ?_ ?_ hm.isPrimitive
  · rw [hm.leadingCoeff, Ideal.mem_span_singleton, X_dvd_iff]
    simp
  · intro i hi
    rw [hd] at hi
    have hne : q + 1 ≠ i := (show i < q + 1 by exact_mod_cast hi).ne'
    rw [Ideal.mem_span_singleton, coeff_sub, coeff_X_pow, ite_eq_right hne.symm, coeff_C]
    split
    · simp [X_dvd_iff, coeff_X_pow, show 0 ≠ q by omega]
    · simp
  · rw [hd]
    exact_mod_cast Nat.succ_pos q
  · rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton, X_pow_dvd_iff]
    intro h
    have hh := h 1 (by decide)
    rw [coeff_sub, coeff_X_pow, coeff_C_zero] at hh
    simp [coeff_X_pow, show 1 ≠ q by omega] at hh

end Cslib.Code
