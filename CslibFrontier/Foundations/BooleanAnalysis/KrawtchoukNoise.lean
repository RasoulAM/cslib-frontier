/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.BooleanAnalysis.Noise
public import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.Ring

/-!
# Kravchuk character sums and the Boolean noise operator

Relates the level-`j` character sums `𝒦_j(x) = ∑_{|S| = j} χ_S(x)` (identified with the binary
Krawtchouk polynomial `Cslib.Code.krawtchouk |ι| j` of degree `j` by
`Cslib.Code.krawtchouk_eval_weight_eq_sum_powersetCard` and `Cslib.Code.natDegree_krawtchouk`) to
the Boolean noise operator `noiseOp` and derives the generating-function coefficient identity
[O'Donnell, Exercise 5.28][ODonnell2014]:

* **Part (b)**: `sum_sum_powersetCard_chi` evaluates `∑_{j = 0}^n 𝒦_j(x) = 2 ^ n · 1_{0}(x)`.
* **Part (c)**: `sum_sum_powersetCard_chi_mul_pow` evaluates
  `∑_{j = 0}^n 𝒦_j(x) ρ ^ j = 2 ^ n · T_ρ(1_{0})(x)` for all `ρ : ℝ` (in particular `ρ ∈ [-1, 1]`,
  where `T_ρ(1_{0})(x) = Pr[N_ρ(x) = 0]`), and `two_pow_mul_noiseOp_ite_zero` evaluates the
  right-hand side explicitly as `(1 - ρ) ^ weight x * (1 + ρ) ^ (|ι| - weight x)`.
* **Part (d)**: `coeff_one_sub_pow_mul_one_add_pow_eq_sum_powersetCard_chi` deduces
  `𝒦_j(x) = [ρ ^ j]((1 - ρ) ^ z (1 + ρ) ^ (n - z))` directly from Part (c) via polynomial
  extensionality (`Polynomial.funext`).

## Main results

* `Cslib.BitString.sum_sum_powersetCard_chi`: Exercise 5.28(b).
* `Cslib.BitString.sum_sum_powersetCard_chi_mul_pow`,
  `Cslib.BitString.two_pow_mul_noiseOp_ite_zero`: Exercise 5.28(c).
* `Cslib.BitString.coeff_one_sub_pow_mul_one_add_pow_eq_sum_powersetCard_chi`: Exercise 5.28(d).

## References

* [R. O'Donnell, *Analysis of Boolean Functions*][ODonnell2014], §5.6, Exercise 5.28, p. 137.
-/

public section

namespace Cslib.BitString

open Finset
open scoped BigOperators

variable {ι : Type*} [Fintype ι]

/-- **Kravchuk noise-operator identity** [O'Donnell, Exercise 5.28(c)][ODonnell2014]: for every
`ρ : ℝ` (in particular `ρ ∈ [-1, 1]`) and `x : ι → Bool`,
`∑_{j = 0}^n 𝒦_j(x) ρ ^ j = 2 ^ n · T_ρ(1_{0})(x)`. -/
theorem sum_sum_powersetCard_chi_mul_pow [DecidableEq ι] (ρ : ℝ) (x : ι → Bool) :
    ∑ j ∈ range (Fintype.card ι + 1),
        (∑ S ∈ (univ : Finset ι).powersetCard j, chi ℝ S x) * ρ ^ j =
      (2 : ℝ) ^ Fintype.card ι * noiseOp ρ (fun y => if y = 0 then 1 else 0) x := by
  rw [noiseOp_eq_sum, mul_sum]
  have hterm (S : Finset ι) :
      (2 : ℝ) ^ Fintype.card ι *
        (ρ ^ #S * fourierCoeff (fun y => if y = 0 then (1 : ℝ) else 0) S * chi ℝ S x) =
      chi ℝ S x * ρ ^ #S := by
    rw [fourierCoeff_ite_eq, chi_zero]
    have hne : (2 : ℝ) ^ Fintype.card ι ≠ 0 := pow_ne_zero _ two_ne_zero
    field_simp
  rw [sum_congr rfl fun S _ => hterm S,
    ← sum_fiberwise_of_maps_to (s := (univ : Finset (Finset ι)))
      (t := range (Fintype.card ι + 1)) (g := Finset.card)
      (fun S _ => mem_range.mpr (Nat.lt_succ_of_le (card_le_univ S)))]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_mul, powersetCard_eq_filter, powerset_univ]
  exact sum_congr rfl fun S hS => by rw [(mem_filter.mp hS).2]

/-- **Sum of all Kravchuk character sums** [O'Donnell, Exercise 5.28(b)][ODonnell2014]:
`∑_{j = 0}^n 𝒦_j(x) = 2 ^ n · 1_{0}(x)`. -/
theorem sum_sum_powersetCard_chi (x : ι → Bool) :
    ∑ j ∈ range (Fintype.card ι + 1), ∑ S ∈ (univ : Finset ι).powersetCard j, chi ℝ S x =
      if x = 0 then (2 : ℝ) ^ Fintype.card ι else 0 := by
  classical
  have h := sum_sum_powersetCard_chi_mul_pow (ρ := 1) x
  simp only [one_pow, mul_one, noiseOp_one, mul_ite, mul_one, mul_zero] at h
  exact h

/-- **Noise probability of hitting the all-`false` (`+1`) string**
[O'Donnell, Exercise 5.28(c)–(d)][ODonnell2014]: for every `ρ : ℝ` and `x : ι → Bool`,
`2 ^ |ι| · T_ρ(1_{0})(x) = (1 - ρ) ^ weight x * (1 + ρ) ^ (|ι| - weight x)`. -/
theorem two_pow_mul_noiseOp_ite_zero [DecidableEq ι] (ρ : ℝ) (x : ι → Bool) :
    (2 : ℝ) ^ Fintype.card ι * noiseOp ρ (fun y => if y = 0 then 1 else 0) x =
      (1 - ρ) ^ weight x * (1 + ρ) ^ (Fintype.card ι - weight x) := by
  have hnoise : noiseOp ρ (fun y => if y = 0 then (1 : ℝ) else 0) x =
      bernoulliWeight ((1 - ρ) / 2) x := by
    rw [noiseOp, bernoulliAverage, sum_eq_single x]
    · have hxx : x + x = 0 := funext fun i => BooleanRing.add_self (x i)
      simp [hxx]
    · intro P _ hPx
      have hne : x + P ≠ 0 := fun h0 => hPx <| funext fun i => by
        rw [← zero_add (P i), ← BooleanRing.add_self (x i), add_assoc, ← Pi.add_apply, h0,
          Pi.zero_apply, add_zero]
      simp [hne]
    · exact fun h => (h (mem_univ x)).elim
  rw [hnoise, bernoulliWeight_eq_pow_mul_pow,
    show (1 : ℝ) - (1 - ρ) / 2 = (1 + ρ) / 2 by ring, div_pow, div_pow,
    ← mul_div_mul_comm, ← pow_add, Nat.add_sub_of_le (weight_le x)]
  have hne : (2 : ℝ) ^ Fintype.card ι ≠ 0 := pow_ne_zero _ two_ne_zero
  field_simp

/-- **Generating function coefficient identity for Kravchuk polynomials**
[O'Donnell, Exercise 5.28(d)][ODonnell2014]: `𝒦_j(x) = [ρ ^ j]((1 - ρ) ^ z (1 + ρ) ^ (n - z))`
where `z = weight x` is the number of `-1` coordinates of `x`. -/
theorem coeff_one_sub_pow_mul_one_add_pow_eq_sum_powersetCard_chi (j : ℕ) (x : ι → Bool) :
    (((1 - Polynomial.X) ^ weight x *
      (1 + Polynomial.X) ^ (Fintype.card ι - weight x) : Polynomial ℝ).coeff j) =
      ∑ S ∈ (univ : Finset ι).powersetCard j, chi ℝ S x := by
  classical
  have hpoly : ((1 - Polynomial.X) ^ weight x *
      (1 + Polynomial.X) ^ (Fintype.card ι - weight x) : Polynomial ℝ) =
      ∑ k ∈ range (Fintype.card ι + 1),
        Polynomial.C (∑ S ∈ (univ : Finset ι).powersetCard k, chi ℝ S x) * Polynomial.X ^ k := by
    refine Polynomial.funext fun ρ => ?_
    change Polynomial.evalRingHom ρ _ = Polynomial.evalRingHom ρ _
    simp only [map_sum, map_mul, map_pow, map_sub, map_add, map_one,
      Polynomial.coe_evalRingHom, Polynomial.eval_C, Polynomial.eval_X]
    rw [← two_pow_mul_noiseOp_ite_zero ρ x, ← sum_sum_powersetCard_chi_mul_pow ρ x]
  rw [hpoly, Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_C_mul_X_pow]
  rw [sum_ite_eq]
  by_cases hj : j ∈ range (Fintype.card ι + 1)
  · rw [ite_eq_left hj]
  · rw [ite_eq_right hj,
      powersetCard_eq_empty.mpr (by rw [card_univ]; rw [mem_range] at hj; omega), sum_empty]

end Cslib.BitString
