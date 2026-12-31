/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.RingTheory.Trace.Defs
import CslibFrontier.Foundations.FieldTheory.Finite.ArtinSchreierCount
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.FieldTheory.Finite.Trace

/-!
# Quadratic polynomials over finite fields of characteristic two

Over a finite extension `K` of `GF(2)`, the trace of `b / a ^ 2` decides whether
`x ^ 2 + a * x + b` with `a ≠ 0` has two roots or none. With `a = 0` there is one root,
because squaring is bijective (`bijective_frobenius`).

## Main results

* `Cslib.natCard_sq_add_mul_add_eq_zero`: the number of roots for `a ≠ 0`.
* `Cslib.irreducible_X_sq_add_C_mul_X_add_C_iff_trace`: the irreducibility criterion.

## References

* [R. M. Roth, *Introduction to Coding Theory*, Problem 3.42][Roth2006]
-/

public section

namespace Cslib

open Polynomial

variable {K : Type*} [Field K] [Finite K] [Algebra (ZMod 2) K]

/-- For `a ≠ 0`, the polynomial `x ^ 2 + a * x + b` has two roots if `b / a ^ 2` has trace zero
and none otherwise [Roth2006], Problem 3.42. -/
theorem natCard_sq_add_mul_add_eq_zero {a : K} (ha : a ≠ 0) (b : K) :
    Nat.card {x : K // x ^ 2 + a * x + b = 0} =
      if Algebra.trace (ZMod 2) K (b / a ^ 2) = 0 then 2 else 0 := by
  classical
  have := Fintype.ofFinite K
  have : CharP K 2 := charP_of_injective_algebraMap (algebraMap (ZMod 2) K).injective 2
  have hc : Fintype.card K = 2 ^ Module.finrank (ZMod 2) K := by
    rw [Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card]
  have ht (v : K) : frobeniusSum (Module.finrank (ZMod 2) K) v =
      algebraMap (ZMod 2) K (Algebra.trace (ZMod 2) K v) := by
    rw [FiniteField.algebraMap_trace_eq_sum_pow, Nat.card_eq_fintype_card, ZMod.card]
    rfl
  have h := natCard_sq_add_mul_eq ha hc b
  simp only [ht, map_eq_zero, inv_pow, inv_mul_eq_div] at h
  simpa only [CharTwo.add_eq_zero] using h

/-- The polynomial `x ^ 2 + a * x + b` is irreducible exactly when `b / a ^ 2` has trace one
[Roth2006], Problem 3.42(5). For `a = 0` it is a square, and the quotient is zero by convention. -/
theorem irreducible_X_sq_add_C_mul_X_add_C_iff_trace (a b : K) :
    Irreducible (X ^ 2 + C a * X + C b : K[X]) ↔ Algebra.trace (ZMod 2) K (b / a ^ 2) = 1 := by
  have hd : (X ^ 2 + C a * X + C b : K[X]).natDegree = 2 := by compute_degree!
  have h0 : (X ^ 2 + C a * X + C b : K[X]) ≠ 0 := ne_zero_of_natDegree_gt (hd ▸ two_pos)
  have hr : (X ^ 2 + C a * X + C b : K[X]).roots = 0 ↔
      Nat.card {x : K // x ^ 2 + a * x + b = 0} = 0 := by
    rw [Multiset.eq_zero_iff_forall_notMem, Finite.card_eq_zero_iff, isEmpty_subtype]
    simp [mem_roots h0]
  rw [irreducible_iff_roots_eq_zero_of_degree_le_three hd.ge (by omega), hr]
  rcases eq_or_ne a 0 with rfl | ha
  · have : CharP K 2 := charP_of_injective_algebraMap (algebraMap (ZMod 2) K).injective 2
    obtain ⟨x, hx⟩ := (bijective_frobenius K 2).surjective b
    have : Nonempty {x : K // x ^ 2 + 0 * x + b = 0} :=
      ⟨x, by simpa [CharTwo.add_eq_zero, frobenius_def] using hx⟩
    simpa [Finite.card_eq_zero_iff] using this
  · rw [natCard_sq_add_mul_add_eq_zero ha]
    generalize Algebra.trace (ZMod 2) K (b / a ^ 2) = t
    revert t
    decide

end Cslib
