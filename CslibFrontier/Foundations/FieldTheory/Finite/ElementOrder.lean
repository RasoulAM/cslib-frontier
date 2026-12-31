/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.Field.Defs
public import Mathlib.GroupTheory.OrderOfElement
import Mathlib.RingTheory.IntegralDomain

/-!
# Elements of a given order in a finite field

The nonzero elements of a finite field with `q` elements form a cyclic group of order `q - 1`, so
every divisor of `q - 1` is the order of some element.

## Main results

* `Cslib.exists_orderOf_eq_of_dvd_natCard_sub_one`: an element of each order dividing `q - 1`.
-/

public section

namespace Cslib

/-- A finite field with `q` elements has an element of every order dividing `q - 1`. -/
theorem exists_orderOf_eq_of_dvd_natCard_sub_one {E : Type*} [Field E] [Finite E] {d : ℕ}
    (hd : d ∣ Nat.card E - 1) : ∃ α : E, orderOf α = d := by
  obtain ⟨u, hu⟩ := isCyclic_iff_exists_orderOf_eq_natCard.mp (inferInstance : IsCyclic Eˣ)
  obtain ⟨k, hk⟩ := hd
  have hOrder : orderOf (u : E) = d * k := by rw [orderOf_units, hu, Nat.card_units, hk]
  have hk0 : 0 < k := by
    refine Nat.pos_of_ne_zero fun h => ?_
    have := Finite.one_lt_card (α := E)
    rw [h] at hk
    omega
  exact ⟨(u : E) ^ k, by
    rw [orderOf_pow_of_dvd hk0.ne' (hOrder ▸ dvd_mul_left k d), hOrder, Nat.mul_div_cancel _ hk0]⟩

end Cslib
