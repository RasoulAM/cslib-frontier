/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate (Mathlib, next to `Mathlib/RingTheory/PowerSeries/Trunc.lean`)

public import CslibFrontier.Init
public import Mathlib.RingTheory.Coprime.Basic
public import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import Mathlib.RingTheory.PowerSeries.Trunc

/-!
# Power series that are polynomials or fractions of polynomials

A fraction `r / t` of polynomials is stated as a product `t * a = r` with a power series `a`.

## Main results

* `Cslib.ForMathlib.PowerSeries.exists_degree_lt_and_eq_coe_iff`: polynomials of bounded degree.
* `Cslib.ForMathlib.PowerSeries.exists_isCoprime_coe_mul_eq`: reducing a fraction.
-/

public section

namespace Cslib.ForMathlib.PowerSeries

open Polynomial
open scoped _root_.PowerSeries

/-- A power series whose coefficients vanish from `L` on is a polynomial of degree less than `L`. -/
theorem exists_degree_lt_and_eq_coe_iff {R : Type*} [Semiring R] {p : R⟦X⟧} {L : ℕ} :
    (∃ g : R[X], g.degree < L ∧ p = g) ↔ ∀ n, L ≤ n → _root_.PowerSeries.coeff n p = 0 := by
  constructor
  · rintro ⟨g, hg, rfl⟩ n hn
    rw [Polynomial.coeff_coe, coeff_eq_zero_of_degree_lt (hg.trans_le (Nat.cast_le.mpr hn))]
  · refine fun h => ⟨_root_.PowerSeries.trunc L p, _root_.PowerSeries.degree_trunc_lt _ _,
      _root_.PowerSeries.ext fun n => ?_⟩
    rw [Polynomial.coeff_coe, _root_.PowerSeries.coeff_trunc]
    split_ifs with hn
    · rfl
    · exact h n (not_lt.mp hn)

/-- The denominator of a reduced fraction that is a power series has an invertible constant
coefficient. -/
theorem isUnit_coeff_zero_of_coe_mul_eq {R : Type*} [CommSemiring R] {t r : R[X]} {a : R⟦X⟧}
    (hc : IsCoprime t r) (h : (t : R⟦X⟧) * a = r) : IsUnit (t.coeff 0) := by
  simpa using ((hc.map Polynomial.coeToPowerSeries.ringHom).isUnit_of_dvd' dvd_rfl
    ⟨a, h.symm⟩).map (_root_.PowerSeries.constantCoeff (R := R))

/-- A fraction of polynomials that is a power series can be reduced. -/
theorem exists_isCoprime_coe_mul_eq {K : Type*} [Field K] {σ ω : K[X]} {a : K⟦X⟧} (hσ : σ ≠ 0)
    (h : (σ : K⟦X⟧) * a = ω) :
    ∃ g t r : K[X], σ = g * t ∧ ω = g * r ∧ IsCoprime t r ∧ (t : K⟦X⟧) * a = r := by
  classical
  let := EuclideanDomain.gcdMonoid K[X]
  obtain ⟨t, r, ht, hr, hu⟩ := extract_gcd σ ω
  refine ⟨_, t, r, ht, hr, (gcd_isUnit_iff _ _).mp hu, ?_⟩
  refine mul_left_cancel₀
    (fun h0 => gcd_ne_zero_of_left (b := ω) hσ (Polynomial.coe_eq_zero_iff.mp h0)) ?_
  rw [← mul_assoc, ← coe_mul, ← ht, ← coe_mul, ← hr, h]

end Cslib.ForMathlib.PowerSeries
