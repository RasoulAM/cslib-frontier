/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Jiahao Zhang
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.Polynomial.Basic
import Mathlib.FieldTheory.Finite.Basic

/-!
# The polynomial vanishing on a finite field

## Main results

* `Cslib.ForMathlib.FiniteField.X_pow_card_sub_X_eq_prod`: the polynomial `X^q - X`
  factors into one linear factor for each element of a field of order `q`.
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

end Cslib.ForMathlib.FiniteField
