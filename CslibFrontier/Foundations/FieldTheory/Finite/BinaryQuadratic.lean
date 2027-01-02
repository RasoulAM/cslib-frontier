/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.RingTheory.AdjoinRoot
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
* `Cslib.reciprocal_root_trace`: the root and inverse-root traces for a reciprocal quadratic.

## References

* [R. M. Roth, *Introduction to Coding Theory*, Problem 3.42][Roth2006]
-/

public section

namespace Cslib

open Polynomial

/-- In characteristic two, the root of an irreducible `X² + aX + 1` is nonzero.
The sum of the root and its inverse is `a`, and each has relative trace `a`. -/
theorem reciprocal_root_trace {K : Type*} [Field K] [CharP K 2] (a : K)
    [Fact (Irreducible (X ^ 2 + C a * X + C 1 : K[X]))] :
    let g : K[X] := X ^ 2 + C a * X + C 1
    let b := AdjoinRoot.root g
    b ≠ 0 ∧ b + b⁻¹ = algebraMap K (AdjoinRoot g) a ∧
      Algebra.trace K (AdjoinRoot g) b = a ∧ Algebra.trace K (AdjoinRoot g) b⁻¹ = a := by
  let g : K[X] := X ^ 2 + C a * X + C 1
  let E := AdjoinRoot g
  let b := AdjoinRoot.root g
  have : CharP E 2 := charP_of_injective_algebraMap (algebraMap K E).injective 2
  have hg : Irreducible g := Fact.out
  have hm : g.Monic := by dsimp only [g]; monicity!
  have hd : g.natDegree = 2 := by dsimp only [g]; compute_degree!
  have hbg : aeval b g = 0 := by rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
  have heq : b ^ 2 + algebraMap K E a * b + 1 = 0 := by
    simpa only [g, map_add, map_mul, map_pow, aeval_X, aeval_C, map_one] using hbg
  have hb : b ≠ 0 := by
    intro hz
    simp only [hz, zero_pow (by decide : 2 ≠ 0), mul_zero, zero_add, one_ne_zero] at heq
  have hsum : b + b⁻¹ = algebraMap K E a := by
    have h := congrArg (· * b⁻¹) heq
    change (b ^ 2 + algebraMap K E a * b + 1) * b⁻¹ = 0 * b⁻¹ at h
    rw [add_mul, add_mul, pow_two, mul_assoc b, mul_assoc (algebraMap K E a),
      mul_inv_cancel₀ hb, mul_one, mul_one, one_mul, zero_mul, add_right_comm,
      CharTwo.add_eq_zero] at h
    exact h
  have hdim : Module.finrank K E = 2 := finrank_quotient_span_eq_natDegree.trans hd
  have hmin : minpoly K b = g := (minpoly.eq_of_irreducible_of_monic hg hbg hm).symm
  have ht : Algebra.trace K E b = a := by
    have h := (AdjoinRoot.powerBasis hm.ne_zero).trace_gen_eq_nextCoeff_minpoly
    change Algebra.trace K E b = -(minpoly K b).nextCoeff at h
    rw [h, hmin, nextCoeff_of_natDegree_pos (hd ▸ two_pos), hd]
    rw [show g = X ^ 2 + C a * X + C 1 from rfl, coeff_add, coeff_add,
      coeff_X_pow, coeff_C_mul, coeff_X_one, coeff_C]
    simp [CharTwo.neg_eq]
  have hti : Algebra.trace K E b⁻¹ = a := by
    have h := congrArg (Algebra.trace K E) hsum
    rw [map_add, Algebra.trace_algebraMap, hdim, two_nsmul, CharTwo.add_self_eq_zero, ht] at h
    exact (CharTwo.add_eq_zero.mp h).symm
  exact ⟨hb, hsum, ht, hti⟩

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
