/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.FieldTheory.IntermediateField.Basic
public import Mathlib.FieldTheory.SplittingField.IsSplittingField
import Mathlib.FieldTheory.Finite.GaloisField

/-!
# The extension formed by the roots of `X ^ q ^ n - X`

Let `F` be a field with `q` elements. The roots of `X ^ q ^ n - X` in an extension of `F` are the
fixed points of a power of the Frobenius map, so they form an intermediate field. If the
polynomial splits in the extension, this field has degree `n` over `F`.

## Main results

* `Cslib.exists_intermediateField_mem_iff_pow_card_pow_eq`: the roots form an extension field of
  degree `n`.

## References

* [R. M. Roth, *Introduction to Coding Theory*, Proposition 3.16][Roth2006]
-/

public section

namespace Cslib

open Polynomial

/-- **Roots of `X ^ q ^ n - X`** [Roth2006], Proposition 3.16. For `n ≠ 0`, if this polynomial
splits in an extension of the field `F` with `q` elements, then its roots form an extension field
of `F` with degree `n`. -/
theorem exists_intermediateField_mem_iff_pow_card_pow_eq {F L : Type*} [Field F] [Finite F]
    [Field L] [Algebra F L] {n : ℕ} (hn : n ≠ 0)
    (h : ((X ^ Nat.card F ^ n - X : F[X]).map (algebraMap F L)).Splits) :
    ∃ K : IntermediateField F L, (∀ x : L, x ∈ K ↔ x ^ Nat.card F ^ n = x) ∧
      Module.finrank F K = n := by
  classical
  have := Fintype.ofFinite F
  have hq : 1 < Nat.card F := Finite.one_lt_card
  have hqn : 1 < Nat.card F ^ n := Nat.one_lt_pow hn hq
  let K := (FiniteField.frobeniusAlgHom F L ^ n).fieldEqualizer (AlgHom.id F L)
  have hK (x : L) : x ∈ K ↔ x ^ Nat.card F ^ n = x := by
    simp [K, AlgHom.mem_fieldEqualizer, AlgHom.coe_pow, FiniteField.coe_frobeniusAlgHom,
      pow_iterate, Nat.card_eq_fintype_card]
  refine ⟨K, hK, ?_⟩
  have hsep : (X ^ Nat.card F ^ n - X : F[X]).Separable := by
    obtain ⟨p, hp⟩ := CharP.exists F
    refine galois_poly_separable p _ (dvd_pow ?_ hn)
    exact (CharP.cast_eq_zero_iff F p _).mp (by simp [Nat.card_eq_fintype_card])
  have hc := card_rootSet_eq_natDegree (K := L) hsep h
  rw [natDegree_X_pow_sub_X hqn, ← Nat.card_eq_fintype_card] at hc
  have hcard : Nat.card K = Nat.card F ^ n := by
    rw [← hc]
    refine Nat.card_congr (Equiv.subtypeEquivRight fun x => ?_)
    rw [hK, mem_rootSet_of_ne (X_pow_sub_X_ne_zero hqn)]
    simp [sub_eq_zero]
  have : Finite K := Nat.finite_of_card_ne_zero (by omega)
  exact Nat.pow_right_injective hq (Module.natCard_eq_pow_finrank.symm.trans hcard)

end Cslib
