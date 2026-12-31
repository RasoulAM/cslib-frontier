/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.Code.GeneralizedReedSolomon
public import Mathlib.RingTheory.PowerSeries.Basic
import CslibFrontier.Foundations.Algebra.Polynomial.MonomialSums
import Mathlib.Tactic.LinearCombination

/-!
# The key equation as a power series and as a linear system

The syndrome entries of an error word continue to an infinite sequence. Its power series is the
evaluator divided by the locator, stated as a product. The key equation is the truncation of this
identity.

The Peterson–Gorenstein–Zierler decoder finds the locator from linear equations in its coefficients.
For a correctable error the solutions of these equations are the multiples of the locator.

## Main results

* `Cslib.Code.grsErrorPair_powerSeries`: the infinite syndrome times the locator is the
  evaluator.
* `Cslib.Code.grs_locator_dvd_iff`: the solutions of the linear system.

## References

* [R. M. Roth, *Introduction to Coding Theory*][Roth2006], §§6.3.1–6.3.2, pp. 187–191.
-/

public section

namespace Cslib.Code

open Polynomial Finset BerlekampMasseyBCHForney

variable {F : Type*} [Field F] [DecidableEq F] {n r : ℕ} {loc v c e : Fin n → F}

/-- [Roth2006], (6.12)–(6.13), p. 190. The locator times the power series of the infinite
syndrome of an error word is the evaluator. -/
theorem grsErrorPair_powerSeries (loc : Fin n → F) (hv : ∀ i, e i ≠ 0 → v i ≠ 0) :
    ((grsErrorPair loc v e).σ : PowerSeries F) *
      PowerSeries.mk (fun j => ∑ i, (e * v) i * loc i ^ j) = (grsErrorPair loc v e).ω := by
  ext j
  have h := bch_key_equation_dvd_on loc 0 (j + 1) (c := 0) (e := e * v) (by simp)
    (univ.filter fun i => e i ≠ 0) fun i hi => mem_filter.mpr ⟨mem_univ i, left_ne_zero_of_mul hi⟩
  rw [← grsErrorPair_ω hv] at h
  have h := X_pow_dvd_iff.mp h j j.lt_succ_self
  rw [coeff_sub, sub_eq_zero, zero_add, coeff_mul] at h
  rw [PowerSeries.coeff_mul, coeff_coe]
  refine (sum_congr rfl fun p hp => ?_).trans h
  have hp := mem_antidiagonal.mp hp
  rw [coeff_coe, PowerSeries.coeff_mk, bchSyndromePrefix_coeff _ _ _ _ (by omega), zero_add]
  rfl

/-- [Roth2006], §6.3.1, pp. 187–189. The last rows of the linear system (6.7) contain only the
locator coefficients. For a correctable error their solutions are the multiples of the true locator
within the degree bound. An error at a zero locator would break this, since it lowers the degree of
the locator. -/
theorem grs_locator_dvd_iff (hn : ∀ i, e i ≠ 0 → loc i ≠ 0) (hi : Set.InjOn loc {i | e i ≠ 0})
    (hv : ∀ i, e i ≠ 0 → v i ≠ 0) (hc : c ∈ parityCheckCode (grsParityCheck loc v r))
    (he : 2 * cyclicWordWeight e ≤ r) {lam : F[X]} (hl : lam.natDegree ≤ r / 2) :
    (∀ j, r / 2 ≤ j → j < r →
      ∑ m ∈ range (r / 2 + 1), lam.coeff m * ∑ i, ((c + e) * v) i * loc i ^ (j - m) = 0) ↔
      (grsErrorPair loc v e).σ ∣ lam := by
  let S := bchSyndromePrefix loc 0 r ((c + e) * v)
  have hsum (j : ℕ) (hj : r / 2 ≤ j) (hjr : j < r) :
      ∑ m ∈ range (r / 2 + 1), lam.coeff m * ∑ i, ((c + e) * v) i * loc i ^ (j - m) =
        (lam * S).coeff j := by
    rw [Cslib.ForMathlib.Polynomial.coeff_mul_eq_sum_range]
    refine (sum_congr rfl fun m _ => ?_).trans
      (sum_subset (range_mono (by omega : r / 2 + 1 ≤ j + 1)) fun m _ hm => ?_)
    · rw [bchSyndromePrefix_coeff _ _ _ _ (by omega), zero_add]
    · rw [coeff_eq_zero_of_natDegree_lt (by have := mem_range.not.mp hm; omega), zero_mul]
  have key {omg : F[X]} (hg : omg.degree < ↑((r + 1) / 2)) :=
    (grs_key_solutions hn hi hv hc he hl hg).1
  constructor
  · intro h
    have hm := monic_X_pow (R := F) r
    have hd : X ^ r ∣ lam * S - (lam * S) %ₘ X ^ r :=
      ⟨lam * S /ₘ X ^ r, by linear_combination -modByMonic_add_div (lam * S) (X ^ r : F[X])⟩
    have hg : ((lam * S) %ₘ X ^ r).degree < ↑((r + 1) / 2) := by
      refine (degree_lt_iff_coeff_zero _ _).mpr fun j hj => ?_
      by_cases hjr : j < r
      · have := X_pow_dvd_iff.mp hd j hjr
        rw [coeff_sub, sub_eq_zero] at this
        rw [← this, ← hsum j (by omega) hjr, h j (by omega) hjr]
      · exact coeff_eq_zero_of_degree_lt ((degree_modByMonic_lt _ hm).trans_le (by
          rw [degree_X_pow]; exact_mod_cast not_lt.mp hjr))
    obtain ⟨q, hq, -⟩ := (key hg).mp hd
    exact ⟨q, hq⟩
  · rintro ⟨q, rfl⟩ j hj hjr
    obtain ⟨-, hL, hO, -⟩ := grs_key_equation hi hv hc
    replace hL := hL hn
    by_cases h0 : (grsErrorPair loc v e).σ * q = 0
    · simp [h0]
    have hw : ((grsErrorPair loc v e).ω * q).degree < ↑(r / 2) := by
      rw [natDegree_mul (left_ne_zero_of_mul h0) (right_ne_zero_of_mul h0)] at hl
      change (grsErrorPair loc v e).σ.natDegree = _ at hL
      have hq := degree_eq_natDegree (right_ne_zero_of_mul h0)
      rw [degree_mul, hq]
      calc _ < ((cyclicWordWeight e : ℕ) : WithBot ℕ) + (q.natDegree : WithBot ℕ) :=
            WithBot.add_lt_add_right (by simp) hO
        _ ≤ _ := by exact_mod_cast (by omega)
    have := X_pow_dvd_iff.mp ((key (hw.trans_le (by exact_mod_cast (by omega)))).mpr
      ⟨q, rfl, rfl⟩) j hjr
    rw [coeff_sub, sub_eq_zero] at this
    rw [hsum j hj hjr, this]
    exact coeff_eq_zero_of_degree_lt (hw.trans_le (by exact_mod_cast hj))

end Cslib.Code
