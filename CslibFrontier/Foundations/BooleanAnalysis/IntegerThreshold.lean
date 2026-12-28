/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.BooleanAnalysis.PolynomialThreshold
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Fintype.Lattice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Integer coefficients for polynomial threshold representations

Scale a strict representative until its minimum signed value exceeds the number of allowed
monomials. Rounding down each coefficient changes the value at any input by at most that
number, since each character takes values in {−1, 1}. This preserves the degree bound,
and in degree one yields integer affine weights.

## Main results

* `IsPTFOn.exists_int_coefficients` preserves the allowed family of monomials.
* `IsPTF.exists_int_affine_weights` gives integer weights and bias in degree one.

## References

* [R. O'Donnell, *Analysis of Boolean Functions*, Exercise 5.1][ODonnell2014]
-/

public section

namespace Cslib.BitString

open Finset
open scoped BigOperators

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {f : (ι → Bool) → Bool}

/-- Every strict threshold over a family of monomials has an integer representation over
that same family. Taking all sets of size at most `d` gives the degree-`d` PTF case
[O'Donnell, Exercise 5.1(b)][ODonnell2014]. -/
theorem IsPTFOn.exists_int_coefficients {T : Finset (Finset ι)} (hf : IsPTFOn T f) :
    ∃ w : Finset ι → ℤ, ∀ x, 0 < signVal (f x) * ∑ S ∈ T, (w S : ℝ) * chi ℝ S x := by
  obtain ⟨p, hs, hp⟩ := hf
  obtain ⟨y, hy⟩ := Finite.exists_min fun x => signVal (f x) * p x
  let r := ((#T : ℝ) + 1) / (signVal (f y) * p y)
  have hr : 0 < r := div_pos (by positivity) (hp y)
  let c (S : Finset ι) := r * fourierCoeff p S
  refine ⟨fun S => ⌊c S⌋, fun x => ?_⟩
  have hlarge : (#T : ℝ) < signVal (f x) * (r * p x) := by
    rw [mul_left_comm]
    refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left (hy x) hr.le)
    unfold r
    rw [div_mul_cancel₀ _ (hp y).ne']
    exact lt_add_one _
  have hexp : ∑ S ∈ T, c S * chi ℝ S x = r * p x := by
    simp only [c, mul_assoc, ← mul_sum]
    rw [sum_subset (subset_univ T) fun S _ hS => by rw [hs S hS, zero_mul],
      sum_fourierCoeff_mul_chi]
  have he : |r * p x - ∑ S ∈ T, (⌊c S⌋ : ℝ) * chi ℝ S x| ≤ (#T : ℝ) := by
    rw [← hexp, ← sum_sub_distrib]
    simp_rw [← sub_mul]
    refine (abs_sum_mul_chi_le T (fun S => c S - (⌊c S⌋ : ℝ)) x).trans ?_
    calc
      _ ≤ ∑ _S ∈ T, (1 : ℝ) := by
        refine sum_le_sum fun S _ => ?_
        rw [abs_of_nonneg (sub_nonneg.mpr (Int.floor_le _))]
        linarith [Int.lt_floor_add_one (c S)]
      _ = _ := by simp
  have hle := (signVal_mul_le_abs (f x) _).trans he
  rw [mul_sub] at hle
  linarith

/-- A linear threshold admits integer weights, including the constant term
[O'Donnell, Exercise 5.1(a)][ODonnell2014]. -/
theorem IsPTF.exists_int_affine_weights (hf : IsPTF 1 f) :
    ∃ (b : ℤ) (a : ι → ℤ), ∀ x,
      0 < signVal (f x) * ((b : ℝ) + ∑ i, (a i : ℝ) * signVal (x i)) := by
  obtain ⟨w, hw⟩ := IsPTFOn.exists_int_coefficients hf
  refine ⟨w ∅, fun i => w {i}, fun x => ?_⟩
  have hs : ({S : Finset ι | #S ≤ 1} : Finset (Finset ι)) =
      insert ∅ (univ.image fun i : ι => ({i} : Finset ι)) := by
    ext S
    simp [Nat.le_one_iff_eq_zero_or_eq_one, card_eq_one, eq_comm]
  have hx := hw x
  rw [hs, sum_insert (by simp), sum_image fun _ _ _ _ h => singleton_injective h] at hx
  simpa only [chi_singleton, chi_empty, mul_one] using hx

end Cslib.BitString
