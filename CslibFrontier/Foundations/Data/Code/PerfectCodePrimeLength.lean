/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.Code.TietavainenPerfectCodesAndGolay.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.Multiplicity

/-!
# Perfect codes of prime length

At prime length, a Hamming ball of radius smaller than the length has
volume one modulo the length. Perfect packing therefore places a
multiplicative order constraint on the size of the code.
-/

public section

namespace Cslib.Code.TietavainenGolay

open Finset

/-- The prime-length perfection constraint in [Roth2006], Chapter 4, Problem 4.7(1),
p. 120, stated for any perfect code of size `q ^ k` and radius smaller than its
prime length `n`. The multiplicative order of the alphabet size modulo `n` divides `n - k`. -/
theorem orderOf_dvd_sub_of_isPerfectCode_prime_length {A : Type*} [Fintype A] [DecidableEq A]
    {n k r : ℕ} (hn : Nat.Prime n) (hr : r < n)
    (hq : ¬ n ∣ Fintype.card A) {C : Finset (Fin n → A)}
    (hcard : C.card = Fintype.card A ^ k) (hC : IsPerfectCode r C) :
    orderOf (Fintype.card A : ZMod n) ∣ n - k := by
  have hq1 : Fintype.card A ≠ 0 := fun h => hq (h ▸ dvd_zero n)
  rcases (Nat.one_le_iff_ne_zero.mpr hq1).eq_or_lt with h1 | h1
  · rw [← h1, Nat.cast_one, orderOf_one]
    exact one_dvd _
  have hk : k ≤ n := (Nat.pow_le_pow_iff_right h1).mp (by
    rw [← hcard]
    simpa using C.card_le_univ)
  let : Fact (Nat.Prime n) := ⟨hn⟩
  have hq0 : (Fintype.card A : ZMod n) ≠ 0 :=
    fun h => hq ((ZMod.natCast_eq_zero_iff _ _).mp h)
  have hvol : (↑(∑ j ∈ range (r + 1),
      n.choose j * (Fintype.card A - 1) ^ j : ℕ) : ZMod n) = 1 := by
    rw [Nat.cast_sum, sum_eq_single 0]
    · simp
    · intro j hj hne
      have hjn : j < n := (Nat.lt_succ_iff.mp (mem_range.mp hj)).trans_lt hr
      have hdvd : n ∣ n.choose j := by
        simpa only [pow_one] using hn.dvd_choose_pow (n := 1) hne
          (by simpa only [pow_one] using hjn.ne)
      rw [Nat.cast_mul, (ZMod.natCast_eq_zero_iff _ _).mpr hdvd, zero_mul]
    · simp
  have hpack := card_mul_sphereVol_eq_of_isPerfectCode hC
  rw [hcard] at hpack
  have hpow := congrArg (fun z : ℕ => (z : ZMod n)) hpack
  simp only [Nat.cast_mul, Nat.cast_pow, hvol, mul_one] at hpow
  apply orderOf_dvd_of_pow_eq_one
  apply mul_left_cancel₀ (pow_ne_zero k hq0)
  rw [mul_one, ← pow_add, Nat.add_sub_of_le hk, hpow]

/-- The binary length-23 divisibility condition in [Roth2006], Problem 4.7(2a). -/
theorem orderOf_two_zmod_twenty_three : orderOf (2 : ZMod 23) = 11 := by
  let : Fact (Nat.Prime 11) := ⟨by decide⟩
  exact orderOf_eq_prime (by decide) (by decide)

/-- The ternary length-11 divisibility condition in [Roth2006], Problem 4.7(2b). -/
theorem orderOf_three_zmod_eleven : orderOf (3 : ZMod 11) = 5 := by
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  exact orderOf_eq_prime (by decide) (by decide)

/-- The dimensions that satisfy the necessary order condition at binary length 23. -/
theorem orderOf_two_zmod_twenty_three_dvd_sub_iff {k : ℕ} (hk : k ≤ 23) :
    orderOf (2 : ZMod 23) ∣ 23 - k ↔ k = 1 ∨ k = 12 ∨ k = 23 := by
  rw [orderOf_two_zmod_twenty_three]
  omega

/-- The dimensions that satisfy the necessary order condition at ternary length 11. -/
theorem orderOf_three_zmod_eleven_dvd_sub_iff {k : ℕ} (hk : k ≤ 11) :
    orderOf (3 : ZMod 11) ∣ 11 - k ↔ k = 1 ∨ k = 6 ∨ k = 11 := by
  rw [orderOf_three_zmod_eleven]
  omega

end Cslib.Code.TietavainenGolay
