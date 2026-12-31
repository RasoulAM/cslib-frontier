/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Algebra.Polynomial.LinearRecurringSequence
public import Mathlib.RingTheory.PowerSeries.Basic
import CslibFrontier.Foundations.FieldTheory.Finite.PolynomialExponent
import CslibFrontier.Foundations.RingTheory.PowerSeries.PolynomialFraction

/-!
# Recurring sequences as fractions of polynomials

A sequence is identified with its power series. Periodic sequences are the fractions with
denominator `X ^ e - 1`, and the solutions of a linear recurrence are the fractions whose
denominator is the connection polynomial. A reduced fraction `r / t` is periodic exactly when `t`
has a finite exponent and `deg r < deg t`, and its period is then the exponent of `t`.

The connection polynomial has constant coefficient one. It is the reciprocal of the characteristic
polynomial used in `Cslib.LinearRecurringSeq.bijOn_genFun`. Fractions are stated as products, so
that no inverse of a power series occurs.

## Main results

* `Cslib.LinearRecurringSeq.periodic_iff_X_pow_sub_one_mul`: periodic sequences as fractions.
* `Cslib.LinearRecurringSeq.recurrence_iff_mul_eq`, `Cslib.LinearRecurringSeq.card_recurrence`:
  the solutions of a recurrence as fractions, and their number.
* `Cslib.LinearRecurringSeq.periodic_iff_of_mul_eq`,
  `Cslib.LinearRecurringSeq.minimalPeriod_shift_eq_orderOf_of_mul_eq`: the periods of a reduced
  fraction.
* `Cslib.LinearRecurringSeq.minimalPeriod_shift_pos_iff_of_mul_eq`,
  `Cslib.LinearRecurringSeq.minimalPeriod_shift_pos_iff_degree_lt`: when a fraction is periodic.

## References

* [R. M. Roth, *Introduction to Coding Theory*][Roth2006], Problems 6.8, 6.9, 6.14 and 6.16,
  pp. 206 and 214–215.
-/

public section

namespace Cslib.LinearRecurringSeq

open Polynomial ForMathlib.PowerSeries
open scoped PowerSeries

section Ring

/-- [Roth2006], Problem 6.8(2), p. 206. A sequence has period `e` exactly when its power series is a
fraction with denominator `X ^ e - 1` and a numerator of degree less than `e`. -/
theorem periodic_iff_X_pow_sub_one_mul {R : Type*} [Ring R] {u : ℕ → R} {e : ℕ} :
    Function.Periodic u e ↔
      ∃ c : R[X], c.degree < e ∧ (PowerSeries.X ^ e - 1 : R⟦X⟧) * PowerSeries.mk u = c := by
  have key (n : ℕ) :
      PowerSeries.coeff (n + e) ((PowerSeries.X ^ e - 1 : R⟦X⟧) * PowerSeries.mk u) =
        u n - u (n + e) := by
    simp [sub_mul, PowerSeries.coeff_X_pow_mul]
  rw [exists_degree_lt_and_eq_coe_iff]
  refine ⟨fun h n hn => ?_, fun h n => ?_⟩
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    rw [key, h m, sub_self]
  · exact (sub_eq_zero.mp ((key n).symm.trans (h _ (Nat.le_add_left _ _)))).symm

/-- [Roth2006], Problem 6.14(1)–(2), p. 214. The solutions of the linear recurrence with connection
polynomial `σ` are the fractions `ω / σ` with `deg ω < L`. -/
theorem recurrence_iff_mul_eq {R : Type*} [Ring R] {σ : R[X]} {L : ℕ} (h0 : σ.coeff 0 = 1)
    (hσ : σ.natDegree ≤ L) {u : ℕ → R} :
    (∀ i, L ≤ i → u i = -∑ m ∈ Finset.Icc 1 L, σ.coeff m * u (i - m)) ↔
      ∃! ω : R[X], ω.degree < L ∧ (σ : R⟦X⟧) * PowerSeries.mk u = ω := by
  have key (i : ℕ) (hi : L ≤ i) : PowerSeries.coeff i ((σ : R⟦X⟧) * PowerSeries.mk u) =
      u i + ∑ m ∈ Finset.Icc 1 L, σ.coeff m * u (i - m) := by
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp only [Polynomial.coeff_coe, PowerSeries.coeff_mk]
    rw [← Finset.sum_subset (Finset.range_subset_range.2 (by omega : L + 1 ≤ i + 1))
      fun m _ hm => by
        rw [coeff_eq_zero_of_natDegree_lt (by simp at hm; omega), zero_mul],
      Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega), h0, one_mul, Nat.sub_zero]
    rfl
  have hu : (∃! ω : R[X], ω.degree < L ∧ (σ : R⟦X⟧) * PowerSeries.mk u = ω) ↔
      ∃ ω : R[X], ω.degree < L ∧ (σ : R⟦X⟧) * PowerSeries.mk u = ω :=
    ⟨ExistsUnique.exists, fun ⟨ω, hω⟩ =>
      ⟨ω, hω, fun _ h => Polynomial.coe_injective R (h.2.symm.trans hω.2)⟩⟩
  rw [hu, exists_degree_lt_and_eq_coe_iff]
  exact forall₂_congr fun i hi => by rw [key i hi, eq_neg_iff_add_eq_zero]

/-- [Roth2006], Problem 6.14(3), p. 214. A linear recurrence of order `L` has `|R| ^ L` solutions,
one for each choice of the first `L` terms. For infinite `R` and positive `L` both sides
are zero. -/
theorem card_recurrence {R : Type*} [CommRing R] (σ : R[X]) (L : ℕ) :
    Nat.card {u : ℕ → R // ∀ i, L ≤ i → u i = -∑ m ∈ Finset.Icc 1 L, σ.coeff m * u (i - m)} =
      Nat.card R ^ L := by
  let E : LinearRecurrence R := ⟨L, fun i => -σ.coeff (L - i)⟩
  have hs (u : ℕ → R) (n : ℕ) : ∑ i : Fin L, E.coeffs i * u (n + i) =
      -∑ m ∈ Finset.Icc 1 L, σ.coeff m * u (n + L - m) := by
    rw [Fin.sum_univ_eq_sum_range (fun i => -σ.coeff (L - i) * u (n + i)),
      ← Finset.sum_neg_distrib]
    refine Finset.sum_nbij' (fun i => L - i) (fun m => L - m) ?_ ?_ ?_ ?_ fun i hi => ?_
    any_goals simp only [Finset.mem_range, Finset.mem_Icc]; omega
    have := Finset.mem_range.mp hi
    rw [neg_mul, show n + L - (L - i) = n + i by omega]
  have h (u : ℕ → R) : (∀ i, L ≤ i → u i = -∑ m ∈ Finset.Icc 1 L, σ.coeff m * u (i - m)) ↔
      u ∈ E.solSpace := by
    refine ⟨fun h n => (h (n + L) (Nat.le_add_left _ _)).trans (hs u n).symm, fun h i hi => ?_⟩
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hi
    exact (h n).trans (hs u n)
  rw [Nat.card_congr ((Equiv.subtypeEquivRight h).trans E.toInit.toEquiv), Nat.card_fun,
    Nat.card_fin]

/-- [Roth2006], Problem 6.16(3), p. 215, for each `e`. A reduced fraction
`r / t` has period `e` exactly when `t` divides `X ^ e - 1` and `deg r < deg t`. -/
theorem periodic_iff_of_mul_eq {R : Type*} [CommRing R] [IsDomain R] {t r : R[X]} {u : ℕ → R}
    (hc : IsCoprime t r) (h : (t : R⟦X⟧) * PowerSeries.mk u = r) {e : ℕ} (he : 0 < e) :
    Function.Periodic u e ↔ t ∣ X ^ e - 1 ∧ r.degree < t.degree := by
  have hd : (X ^ e - 1 : R[X]).degree = e := by simpa using degree_X_pow_sub_C he (1 : R)
  have hne : (X ^ e - 1 : R[X]) ≠ 0 := fun h0 => by simp [h0] at hd
  have hX : (PowerSeries.X ^ e - 1 : R⟦X⟧) = (X ^ e - 1 : R[X]) := by simp
  rw [periodic_iff_X_pow_sub_one_mul, hX]
  constructor
  · rintro ⟨c, hcd, hce⟩
    have hm : (X ^ e - 1) * r = c * t := Polynomial.coe_injective R (by
      rw [coe_mul, coe_mul, ← h, ← hce]; ring)
    have hdvd := hc.dvd_of_dvd_mul_right (Dvd.intro_left c hm.symm)
    refine ⟨hdvd, ?_⟩
    have hdeg := congrArg degree hm
    rw [degree_mul, degree_mul, hd] at hdeg
    by_contra! hle
    exact absurd (hdeg ▸ WithBot.add_lt_add_right
      (degree_ne_bot.mpr (ne_zero_of_dvd_ne_zero hne hdvd)) hcd) (not_lt.mpr (by gcongr))
  · rintro ⟨⟨g, hg⟩, hlt⟩
    refine ⟨g * r, ?_, by rw [hg, coe_mul, coe_mul, ← h]; ring⟩
    rw [← hd, hg, degree_mul, degree_mul, add_comm]
    exact WithBot.add_lt_add_right (degree_ne_bot.mpr (right_ne_zero_of_mul (hg ▸ hne))) hlt

end Ring

variable {K : Type*} [Field K] {t r : K[X]} {u : ℕ → K}

/-- [Roth2006], Problems 6.9(2) and 6.16(3), pp. 206 and 215. The period of a reduced fraction
`r / t` with `deg r < deg t` is the exponent of `t`. Both are zero when there is no period. -/
theorem minimalPeriod_shift_eq_orderOf_of_mul_eq (hc : IsCoprime t r)
    (h : (t : K⟦X⟧) * PowerSeries.mk u = r) (hd : r.degree < t.degree) :
    Function.minimalPeriod shift u = orderOf (AdjoinRoot.root t) := by
  refine Nat.dvd_right_iff_eq.mp fun e => ?_
  rw [← Function.isPeriodicPt_iff_minimalPeriod_dvd, isPeriodicPt_shift_iff,
    ← dvd_X_pow_sub_one_iff_orderOf_root_dvd]
  rcases Nat.eq_zero_or_pos e with rfl | he
  · simp [Function.Periodic]
  · rw [periodic_iff_of_mul_eq hc h he, and_iff_left hd]

/-- [Roth2006], Problem 6.16(3), p. 215. A reduced fraction `r / t` is periodic exactly when the
exponent of `t` is finite and `deg r < deg t`. -/
theorem minimalPeriod_shift_pos_iff_of_mul_eq (hc : IsCoprime t r)
    (h : (t : K⟦X⟧) * PowerSeries.mk u = r) :
    0 < Function.minimalPeriod shift u ↔
      0 < orderOf (AdjoinRoot.root t) ∧ r.degree < t.degree := by
  refine ⟨fun hp => ?_, fun ⟨ho, hd⟩ => minimalPeriod_shift_eq_orderOf_of_mul_eq hc h hd ▸ ho⟩
  have hd := ((periodic_iff_of_mul_eq hc h hp).mp
    (isPeriodicPt_shift_iff.mp (Function.isPeriodicPt_minimalPeriod _ _))).2
  exact ⟨minimalPeriod_shift_eq_orderOf_of_mul_eq hc h hd ▸ hp, hd⟩

/-- [Roth2006], Problems 6.9(2) and 6.16(4), pp. 206 and 215. Over a finite field a fraction `r / t`
is periodic exactly when `deg r < deg t`. It need not be reduced. -/
theorem minimalPeriod_shift_pos_iff_degree_lt [Finite K] (ht : t ≠ 0)
    (h : (t : K⟦X⟧) * PowerSeries.mk u = r) :
    0 < Function.minimalPeriod shift u ↔ r.degree < t.degree := by
  obtain ⟨g, t, r, rfl, rfl, hc, h⟩ := exists_isCoprime_coe_mul_eq ht h
  have hX : IsCoprime t X := (irreducible_X.coprime_iff_not_dvd.mpr fun hd =>
    (isUnit_coeff_zero_of_coe_mul_eq hc h).ne_zero (X_dvd_iff.mp hd)).symm
  rw [minimalPeriod_shift_pos_iff_of_mul_eq hc h, orderOf_root_pos_iff, and_iff_right hX,
    degree_mul, degree_mul,
    WithBot.add_lt_add_iff_left (degree_ne_bot.mpr (left_ne_zero_of_mul ht))]

end Cslib.LinearRecurringSeq
