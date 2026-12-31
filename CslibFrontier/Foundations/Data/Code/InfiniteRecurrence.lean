/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.Code.PolynomialRecurrence
public import Mathlib.RingTheory.PowerSeries.Trunc
import CslibFrontier.Foundations.RingTheory.PowerSeries.PolynomialFraction

/-!
# The minimal recurrence of an infinite sequence

A pair is a recurrence of every prefix of a power series exactly when the power series is the
fraction of the pair. Every fraction of polynomials that is a power series has one reduced pair of
this kind. On prefixes of at least twice its order, this pair has least order, by
`Cslib.Code.BerlekampMasseyBCHForney.RecurrencePair.IsRecurrence.isMinimal`.

## Main results

* `Cslib.Code.BerlekampMasseyBCHForney.RecurrencePair.forall_isRecurrence_trunc_iff`: recurrences
  of all prefixes are fractions.
* `Cslib.Code.BerlekampMasseyBCHForney.RecurrencePair.existsUnique_isCoprime_isRecurrence`: the
  reduced pair.

## References

* [R. M. Roth, *Introduction to Coding Theory*][Roth2006], Problem 6.16, pp. 214–215.
-/

public section

namespace Cslib.Code.BerlekampMasseyBCHForney.RecurrencePair

open Polynomial
open scoped PowerSeries

variable {F : Type*} [Field F] {P : RecurrencePair F} {a : F⟦X⟧}

/-- The remark closing [Roth2006], Problem 6.14(1), p. 214, with its converse. A pair is a
recurrence of every prefix of `a` exactly when it is normalized and `a` is the fraction of the
pair. -/
theorem forall_isRecurrence_trunc_iff :
    (∀ N, P.IsRecurrence (a.trunc N) N) ↔ P.σ.coeff 0 = 1 ∧ (P.σ : F⟦X⟧) * a = P.ω := by
  have key (N : ℕ) : X ^ N ∣ P.σ * a.trunc N - P.ω ↔
      ∀ m < N, PowerSeries.coeff m ((P.σ : F⟦X⟧) * a) = P.ω.coeff m := by
    rw [X_pow_dvd_iff]
    refine forall₂_congr fun m hm => ?_
    rw [coeff_sub, sub_eq_zero, ← Polynomial.coeff_coe (P.σ * _), Polynomial.coe_mul,
      PowerSeries.coeff_mul_eq_coeff_trunc_mul_trunc₂ _ _ hm hm, PowerSeries.trunc_trunc,
      ← PowerSeries.coeff_mul_eq_coeff_trunc_mul_trunc₂ _ _ hm hm]
  constructor
  · refine fun h => ⟨(h 0).1, PowerSeries.ext fun m => ?_⟩
    rw [(key (m + 1)).mp (h _).2 m m.lt_succ_self, Polynomial.coeff_coe]
  · exact fun h N => ⟨h.1, (key N).mpr fun m _ => by rw [h.2, Polynomial.coeff_coe]⟩

/-- [Roth2006], Problem 6.16(1), p. 214. A power series that is a fraction of polynomials has one
reduced pair that is a recurrence of every prefix. The printed condition `gcd(σ, x) = 1` is
weakened to `σ ≠ 0`. -/
theorem existsUnique_isCoprime_isRecurrence {σ ω : F[X]} (hσ : σ ≠ 0) (h : (σ : F⟦X⟧) * a = ω) :
    ∃! P : RecurrencePair F, IsCoprime P.σ P.ω ∧ ∀ N, P.IsRecurrence (a.trunc N) N := by
  obtain ⟨-, t, r, -, -, hc, hta⟩ := ForMathlib.PowerSeries.exists_isCoprime_coe_mul_eq hσ h
  have ht0 := (ForMathlib.PowerSeries.isUnit_coeff_zero_of_coe_mul_eq hc hta).ne_zero
  let P : RecurrencePair F := ⟨C (t.coeff 0)⁻¹ * t, C (t.coeff 0)⁻¹ * r⟩
  have hP : IsCoprime P.σ P.ω :=
    (isCoprime_mul_unit_left (isUnit_C.mpr (inv_ne_zero ht0).isUnit) _ _).mpr hc
  have hPa : ∀ N, P.IsRecurrence (a.trunc N) N := forall_isRecurrence_trunc_iff.mpr
    ⟨by rw [coeff_C_mul, inv_mul_cancel₀ ht0], by rw [coe_mul, coe_mul, mul_assoc, hta]⟩
  exact ⟨P, ⟨hP, hPa⟩, fun Q hQ => (hQ.2 _).eq_of_order_add_le (hPa _) hQ.1 hP le_rfl⟩

end Cslib.Code.BerlekampMasseyBCHForney.RecurrencePair
