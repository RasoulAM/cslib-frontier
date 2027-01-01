/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.Code.BCHCode
public import CslibFrontier.Foundations.Data.Code.MacWilliamsGleasonAndMDS.MDS
public import CslibFrontier.Init
import CslibFrontier.Foundations.Data.Code.Singleton
import CslibFrontier.Foundations.FieldTheory.Finite.ElementOrder
import CslibFrontier.Foundations.FieldTheory.Finite.FrobeniusRoots
import Mathlib.FieldTheory.Finite.Extension
import Mathlib.RingTheory.RootsOfUnity.Minpoly

/-!
# Cyclic MDS codes of length `q + 1`

Let `α` have order `q + 1` in an extension of the field with `q` elements. The conjugate of `α ^ i`
is its inverse, so a run of exponents that is symmetric under negation gives a BCH code without
further roots. This code meets the Singleton bound.

## Main results

* `Cslib.Code.finrank_bchCode_card_add_one`, `Cslib.Code.isMDSCode_bchCode_card_add_one`: the
  dimension and the MDS property for a symmetric run.
* `Cslib.Code.exists_isCyclicSubmodule_isMDSCode_card_add_one`: existence for each dimension.

## References

* [R. M. Roth, *Introduction to Coding Theory*, 2006, Problem 8.15, p. 262][Roth2006]
-/

public section

namespace Cslib.Code
open Polynomial Finset BerlekampMasseyBCHForney Cslib.Code.MacWilliamsGleason
variable (F : Type*) [Field F] [Fintype F] {E : Type*} [Field E] [Algebra F E] {α : E} {b s : ℕ}

private theorem pow_card_pow_eq {x : E} {q : ℕ} (hx : x ^ (q + 1) = 1) (i : ℕ) :
    x ^ q ^ i = x ∨ x ^ q ^ i = x⁻¹ := by
  have h1 : x ^ q = x⁻¹ := eq_inv_of_mul_eq_one_left (by rw [← pow_succ, hx])
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ, pow_mul]
    rcases ih with h | h
    · exact .inr (by rw [h, h1])
    · exact .inl (by rw [h, inv_pow, h1, inv_inv])

/-- Let `α` have order `q + 1` and let `2 * b + s ≡ 1` modulo `q + 1`. The run of root exponents
`b, …, b + s - 1` is then closed under negation, so the BCH code has no further roots
([Roth2006], Problem 8.15(3), p. 262). -/
theorem finrank_bchCode_card_add_one (hα : orderOf α = Fintype.card F + 1)
    (hb : 2 * b + s ≡ 1 [MOD Fintype.card F + 1]) :
    Module.finrank F (bchCode F (Fintype.card F + 1) α b (s + 1)) = Fintype.card F + 1 - s := by
  classical
  set q := Fintype.card F with hq
  have h1 : α ^ (q + 1) = 1 := hα ▸ pow_orderOf_eq_one α
  have hα0 : α ≠ 0 := by rintro rfl; simp at h1
  have hpow (k : ℕ) : (α ^ k) ^ (q + 1) = 1 := by rw [pow_right_comm, h1, one_pow]
  have hi := (IsPrimitiveRoot.orderOf α).isIntegral (A := F) (hα ▸ Nat.succ_pos q : 0 < orderOf α)
  have hint : ∀ x ∈ bchRoots α b (s + 1), IsIntegral F x := forall_mem_image.mpr fun _ _ => hi.pow _
  have hem : (((rootGenerator F (bchRoots α b (s + 1))).rootSet E).toFinset \
      bchRoots α b (s + 1)) = ∅ := by
    rw [sdiff_eq_empty_iff_subset]
    intro y hy
    have hy := (mem_rootSet.mp (Set.mem_toFinset.mp hy)).2
    obtain ⟨x, hx, hc⟩ := (aeval_rootGenerator_eq_zero_iff F _ hint y).mp hy
    obtain ⟨i, -, rfl⟩ := (isConjRoot_iff_exists_pow_card_pow (hint x hx)).mp hc
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hx
    have hj : j < s := by simpa using hj
    rcases pow_card_pow_eq (hpow (b + j)) i with h | h
    · rw [← hq, h]; exact hx
    · rw [← hq, h]
      refine mem_image.mpr ⟨s - 1 - j, by simp; omega, ?_⟩
      apply eq_inv_of_mul_eq_one_left
      rw [← pow_add, ← orderOf_dvd_iff_pow_eq_one, hα]
      have h2 : (2 * b + s - 1) + 1 ≡ 0 + 1 [MOD q + 1] := by
        rwa [Nat.sub_add_cancel (by omega), zero_add]
      have h3 := (Nat.modEq_zero_iff_dvd.mp (Nat.ModEq.add_right_cancel' 1 h2))
      convert h3 using 1
      omega
  have h0 := card_excessRoots F (n := q + 1) (Nat.succ_pos q) hα b (s + 1)
  simp only [hem, card_empty, Nat.add_sub_cancel] at h0
  refine le_antisymm ?_ (by omega)
  by_cases hC : bchCode F (q + 1) α b (s + 1) = ⊥
  · rw [hC, finrank_bot]; exact Nat.zero_le _
  · have := finrank_add_le_card_add_one hC (le_minDist_bchCode F hα b (s + 1))
    rw [Fintype.card_fin] at this
    omega

/-- The BCH codes of `finrank_bchCode_card_add_one` are MDS ([Roth2006], Problem 8.15, p. 262). -/
theorem isMDSCode_bchCode_card_add_one [DecidableEq F] (hα : orderOf α = Fintype.card F + 1)
    (hb : 2 * b + s ≡ 1 [MOD Fintype.card F + 1]) :
    IsMDSCode (bchCode F (Fintype.card F + 1) α b (s + 1)) := by
  intro c hc hne
  have h1 := le_minDist_iff.mp (le_minDist_bchCode F hα b (s + 1)) c hc 0 (zero_mem _) hne
  rw [hammingDist_zero_right] at h1
  have h2 : s + 1 ≤ hammingNorm c := by exact_mod_cast h1
  rw [finrank_bchCode_card_add_one F hα hb]
  have h3 : vecHammingWeight c = hammingNorm c := rfl
  omega

/-- **Cyclic MDS codes of length `q + 1`** ([Roth2006], Problem 8.15(3)–(4), p. 262). They exist for
every dimension if `q` is even, and for every odd dimension if `q` is odd. Dimension zero is
included for even `q`. -/
theorem exists_isCyclicSubmodule_isMDSCode_card_add_one [DecidableEq F] {k : ℕ}
    (hk : k ≤ Fintype.card F + 1) (h : Even (Fintype.card F) ∨ Odd k) :
    ∃ C : Submodule F (Fin (Fintype.card F + 1) → F),
      IsCyclicSubmodule C ∧ Module.finrank F C = k ∧ IsMDSCode C := by
  set q := Fintype.card F with hq
  have := Fact.mk (CharP.char_is_prime F (ringChar F))
  obtain ⟨α, hα⟩ : ∃ α : FiniteField.Extension F (ringChar F) 2, orderOf α = q + 1 := by
    have hc := FiniteField.natCard_extension F (ringChar F) 2
    rw [Nat.card_eq_fintype_card (α := F), ← hq] at hc
    have : Finite (FiniteField.Extension F (ringChar F) 2) :=
      Nat.finite_of_card_ne_zero (by rw [hc]; positivity)
    exact exists_orderOf_eq_of_dvd_natCard_sub_one
      (by rw [hc]; exact ⟨q - 1, by simpa using Nat.sq_sub_sq q 1⟩)
  obtain ⟨b, hb⟩ : ∃ b, 2 * b + (q + 1 - k) ≡ 1 [MOD q + 1] := by
    rcases Nat.even_or_odd k with he | ho
    · obtain ⟨t, ht⟩ := h.resolve_right (Nat.not_odd_iff_even.mpr he)
      obtain ⟨u, hu⟩ := he
      exact ⟨t + u + 1 + (q + 1), by
        have : 2 * (t + u + 1 + (q + 1)) + (q + 1 - k) = 1 + (q + 1) * 4 := by omega
        rw [this]; simp [Nat.ModEq]⟩
    · obtain ⟨u, hu⟩ := ho
      exact ⟨u + 1, by
        have : 2 * (u + 1) + (q + 1 - k) = 1 + (q + 1) * 1 := by omega
        rw [this]; simp [Nat.ModEq]⟩
  have h1 : α ^ (q + 1) = 1 := hα ▸ pow_orderOf_eq_one α
  exact ⟨_, isCyclicSubmodule_bchCode F h1 b (q + 1 - k + 1),
    (finrank_bchCode_card_add_one F hα hb).trans (by omega),
    isMDSCode_bchCode_card_add_one F hα hb⟩
end Cslib.Code
