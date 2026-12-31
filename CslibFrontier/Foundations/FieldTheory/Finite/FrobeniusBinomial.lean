/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.GroupTheory.OrderOfElement
import CslibFrontier.Foundations.FieldTheory.Finite.ElementOrder
import CslibFrontier.Foundations.FieldTheory.Finite.FrobeniusRoots
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# The factorization of `X ^ q - a X`

Let `a` be a nonzero element of a finite field with `q` elements and let `n` be its order. The
roots of `X ^ q - a X` in an extension are the elements that Frobenius multiplies by `a`. The
nonzero ones have degree `n`, and `X ^ q - a X` is the product of `X` and the `(q - 1) / n`
irreducible binomials `X ^ n - b` with `b ^ ((q - 1) / n) = a`.

## Main results

* `Cslib.pow_card_pow_eq_of_pow_card_eq`: iterating Frobenius on such a root.
* `Cslib.card_nthRootsFinset_orderOf`: the number of the constants `b`.
* `Cslib.irreducible_X_pow_orderOf_sub_C`: each binomial is irreducible.
* `Cslib.X_pow_card_sub_C_mul_X_eq_prod`: the factorization.

## References

* [R. M. Roth, *Introduction to Coding Theory*][Roth2006], Problem 7.4, p. 233.
-/

public section

namespace Cslib

open Polynomial

variable {F : Type*} [Field F] [Fintype F] {a b : F}

/-- [Roth2006], Problem 7.4(2), p. 233. If Frobenius multiplies `x` by `a`, then its `r`-th
iterate multiplies `x` by `a ^ r`. -/
theorem pow_card_pow_eq_of_pow_card_eq {E : Type*} [Semiring E] [Algebra F E] {x : E}
    (hx : x ^ Fintype.card F = algebraMap F E a * x) (r : ℕ) :
    x ^ Fintype.card F ^ r = algebraMap F E (a ^ r) * x := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ, pow_mul, ih, (Algebra.commute_algebraMap_left _ x).mul_pow, hx, ← map_pow,
      FiniteField.pow_card, pow_succ, map_mul, mul_assoc]

private theorem orderOf_dvd_card_sub_one (ha : a ≠ 0) : orderOf a ∣ Fintype.card F - 1 :=
  orderOf_dvd_of_pow_eq_one (FiniteField.pow_card_sub_one_eq_one a ha)

private theorem div_orderOf_pos (ha : a ≠ 0) : 0 < (Fintype.card F - 1) / orderOf a := by
  have h : 0 < Fintype.card F - 1 := Nat.sub_pos_of_lt Fintype.one_lt_card
  exact Nat.div_pos (Nat.le_of_dvd h (orderOf_dvd_card_sub_one ha))
    (Nat.pos_of_dvd_of_pos (orderOf_dvd_card_sub_one ha) h)

private theorem nthRoots_orderOf (ha : a ≠ 0) :
    (nthRoots ((Fintype.card F - 1) / orderOf a) a).Nodup ∧
      (nthRoots ((Fintype.card F - 1) / orderOf a) a).card = (Fintype.card F - 1) / orderOf a := by
  obtain ⟨k, hk⟩ := orderOf_dvd_card_sub_one ha
  have hq : 0 < Fintype.card F - 1 := Nat.sub_pos_of_lt Fintype.one_lt_card
  have hn : 0 < orderOf a := Nat.pos_of_dvd_of_pos ⟨k, hk⟩ hq
  obtain ⟨g, hg⟩ := exists_orderOf_eq_of_dvd_natCard_sub_one (E := F) dvd_rfl
  rw [Nat.card_eq_fintype_card] at hg
  have hgp : IsPrimitiveRoot g (Fintype.card F - 1) := hg ▸ IsPrimitiveRoot.orderOf g
  have hζ : IsPrimitiveRoot (g ^ orderOf a) k := hgp.pow hq hk
  rw [hk, Nat.mul_div_cancel_left _ hn]
  refine ⟨hζ.nthRoots_nodup ha, ?_⟩
  rw [hζ.card_nthRoots, ite_eq_left]
  have : NeZero (Fintype.card F - 1) := ⟨hq.ne'⟩
  obtain ⟨j, -, hj⟩ := hgp.eq_pow_of_pow_eq_one (FiniteField.pow_card_sub_one_eq_one a ha)
  have h1 : g ^ (j * orderOf a) = 1 := by rw [pow_mul, hj, pow_orderOf_eq_one]
  rw [hgp.pow_eq_one_iff_dvd, hk, mul_comm j] at h1
  obtain ⟨c, rfl⟩ := Nat.dvd_of_mul_dvd_mul_left hn h1
  exact ⟨g ^ c, by rw [← pow_mul, mul_comm, hj]⟩

/-- [Roth2006], Problem 7.4(4), p. 233. For `a` of order `n`, the equation
`b ^ ((q - 1) / n) = a` has `(q - 1) / n` solutions. -/
theorem card_nthRootsFinset_orderOf (a : F) :
    (nthRootsFinset ((Fintype.card F - 1) / orderOf a) a).card =
      (Fintype.card F - 1) / orderOf a := by
  classical
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  rw [nthRootsFinset, Multiset.toFinset_card_of_nodup (nthRoots_orderOf ha).1,
    (nthRoots_orderOf ha).2]

/-- [Roth2006], Problem 7.4(6), p. 233. If `a` has order `n` and `b ^ ((q - 1) / n) = a`, then
`X ^ n - b` is irreducible. -/
theorem irreducible_X_pow_orderOf_sub_C (hb : b ^ ((Fintype.card F - 1) / orderOf a) = a) :
    Irreducible (X ^ orderOf a - C b) := by
  have ha : a ≠ 0 := by
    rintro rfl
    simp at hb
  have hdvd := orderOf_dvd_card_sub_one ha
  have hq : 1 < Fintype.card F := Fintype.one_lt_card
  have hn : 0 < orderOf a := Nat.pos_of_dvd_of_pos hdvd (by omega)
  have hdeg : (X ^ orderOf a - C b).natDegree = orderOf a := natDegree_X_pow_sub_C b
  obtain ⟨P, hP, hd⟩ := exists_irreducible_of_natDegree_pos (hdeg ▸ hn)
  have := Fact.mk hP
  have hx : AdjoinRoot.root P ^ orderOf a = algebraMap F _ b := by
    have h := eval₂_eq_zero_of_dvd_of_eval₂_eq_zero (AdjoinRoot.of P) _ hd (AdjoinRoot.eval₂_root P)
    simpa [sub_eq_zero] using h
  set x := AdjoinRoot.root P
  have hq' : x ^ Fintype.card F = algebraMap F _ a * x := by
    rw [← Nat.sub_add_cancel hq.le, pow_succ, ← Nat.mul_div_cancel' hdvd, pow_mul, hx, ← map_pow,
      hb]
  have hx0 : x ≠ 0 := by
    intro h
    rw [h, zero_pow hn.ne', eq_comm, map_eq_zero] at hx
    rw [hx, zero_pow (div_orderOf_pos ha).ne'] at hb
    exact ha hb.symm
  have hPd : orderOf a ∣ P.natDegree := by
    have h := (pow_card_pow_eq_self_iff hP (x := x) (by simp [x, AdjoinRoot.aeval_eq])).mpr dvd_rfl
    rw [pow_card_pow_eq_of_pow_card_eq hq', mul_eq_right₀ hx0, ← map_one (algebraMap F _),
      (algebraMap F _).injective.eq_iff] at h
    exact orderOf_dvd_of_pow_eq_one h
  exact (associated_of_dvd_of_natDegree_le hd (X_pow_sub_C_ne_zero hn b)
    (by rw [hdeg]; exact Nat.le_of_dvd hP.natDegree_pos hPd)).irreducible hP

/-- **The factorization of `X ^ q - a X`** [Roth2006], Problem 7.4(3), (5) and (6), p. 233. With
`Cslib.irreducible_X_pow_orderOf_sub_C` the factors are irreducible: one is `X`, and the other
`(q - 1) / n` have degree `n`. -/
theorem X_pow_card_sub_C_mul_X_eq_prod (ha : a ≠ 0) :
    X ^ Fintype.card F - C a * X =
      X * ∏ b ∈ nthRootsFinset ((Fintype.card F - 1) / orderOf a) a, (X ^ orderOf a - C b) := by
  classical
  have h := prod_multiset_X_sub_C_of_monic_of_roots_card_eq
    (monic_X_pow_sub_C a (div_orderOf_pos ha).ne')
    (by rw [natDegree_X_pow_sub_C]; exact (nthRoots_orderOf ha).2)
  have h2 := congrArg (fun p => p.comp (X ^ orderOf a)) h
  simp only [multiset_prod_comp, Multiset.map_map, Function.comp_def, sub_comp, X_comp, C_comp,
    pow_comp, ← pow_mul, Nat.mul_div_cancel' (orderOf_dvd_card_sub_one ha)] at h2
  rw [nthRootsFinset, Finset.prod, Multiset.toFinset_val, (nthRoots_orderOf ha).1.dedup, nthRoots,
    h2, mul_sub, ← pow_succ', Nat.sub_add_cancel Fintype.card_pos, mul_comm X (C a)]

end Cslib
