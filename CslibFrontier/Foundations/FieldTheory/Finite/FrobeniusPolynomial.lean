/-
Copyright (c) 2026 Karn Seth, Edward Lockhart, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Jiahao Zhang, Edward Lockhart, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.FieldTheory.Separable
import Mathlib.FieldTheory.Finite.GaloisField

/-!
# The polynomial vanishing on a finite field

## Main results

* `Cslib.ForMathlib.FiniteField.X_pow_card_sub_X_eq_prod`: the polynomial `X^q - X`
  factors into one linear factor for each element of a field of order `q`.
* `Cslib.ForMathlib.FiniteField.separable_X_pow_card_sub_X`: the polynomial `X^q - X`
  is separable over a finite field of order `q`.
* `Cslib.ForMathlib.FiniteField.natDegree_eq_card_roots_toFinset_of_dvd`: any divisor
  of `X^q - X` over a finite field of order `q` has as many distinct roots as its degree.
-/

public section

namespace Cslib.ForMathlib.FiniteField

open Polynomial

variable {F : Type*} [Field F] [Fintype F]

/-- `X ^ q - X = ∏ c, (X - C c)` over `F`. -/
theorem X_pow_card_sub_X_eq_prod :
    (X ^ Fintype.card F - X : F[X]) = ∏ c : F, (X - C c) := by
  have h1 : 1 < Fintype.card F := Fintype.one_lt_card
  have hroots := _root_.FiniteField.roots_X_pow_card_sub_X F
  have hprod := prod_multiset_X_sub_C_of_monic_of_roots_card_eq
    (monic_X_pow_sub (R := F) <| by
      rw [degree_X]
      exact_mod_cast h1)
    (by rw [hroots, natDegree_X_pow_sub_X h1, Finset.card_val, Finset.card_univ])
  rw [← hprod, hroots]
  rfl

/-- `X ^ q - X` is separable over a finite field `F` of order `q`. -/
theorem separable_X_pow_card_sub_X :
    (X ^ Fintype.card F - X : F[X]).Separable := by
  obtain ⟨c, _⟩ := CharP.exists F
  exact galois_poly_separable c _
    ((CharP.cast_eq_zero_iff F c _).mp (Nat.cast_card_eq_zero F))

/-- Over a finite field with `q` elements, a divisor of `X ^ q - X` has as many distinct roots as
its degree. -/
theorem natDegree_eq_card_roots_toFinset_of_dvd [DecidableEq F] {G : F[X]}
    (hG : G ∣ X ^ Fintype.card F - X) : G.natDegree = G.roots.toFinset.card := by
  have hne : (X ^ Fintype.card F - X : F[X]) ≠ 0 := X_pow_sub_X_ne_zero Fintype.one_lt_card
  have hsplit : (X ^ Fintype.card F - X : F[X]).Splits := by
    rw [splits_iff_card_roots, _root_.FiniteField.roots_X_pow_card_sub_X,
      natDegree_X_pow_sub_X Fintype.one_lt_card]
    rfl
  rw [(hsplit.of_dvd hne hG).natDegree_eq_card_roots,
    Multiset.toFinset_card_of_nodup (nodup_roots (separable_X_pow_card_sub_X.of_dvd hG))]

end Cslib.ForMathlib.FiniteField
