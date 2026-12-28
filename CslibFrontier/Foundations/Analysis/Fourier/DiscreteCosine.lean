/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import CslibFrontier.Foundations.Analysis.SpecialFunctions.Trigonometric.MidpointSum
import Mathlib.Algebra.BigOperators.Field
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# The discrete cosine transform

The discrete cosine transform writes a real signal on `n` points as a sum of `n` cosines. It is used
in the compression of speech, sound and images, because the energy of a signal is often concentrated
in the first coefficients.

## Main definitions

* `Cslib.DiscreteTime.dct`, `Cslib.DiscreteTime.idct`: the transform and its inverse.

## Main results

* `Cslib.DiscreteTime.idct_dct`, `Cslib.DiscreteTime.dct_idct`: each undoes the other.
* `Cslib.DiscreteTime.sum_sq_eq_dct`, `Cslib.DiscreteTime.sum_sq_idct`: Parseval's identity, from a
  signal and from its coefficients.
* `Cslib.DiscreteTime.sum_dctCos_mul_dctCos`: the cosines are orthogonal.
* `Cslib.DiscreteTime.abs_idct_le`, `Cslib.DiscreteTime.abs_idct_le_add`: bounds on the signal from
  its coefficients.

## References

* [A. V. Oppenheim and R. W. Schafer, *Discrete-Time Signal Processing*, third
  edition][OppenheimSchafer2026], the DCT-2, equations (8.155) to (8.157) (pp. 675-676). The
  coefficients there are `2 * n` times those of `dct`, and the weights are half of `dctWeight`.
  Parseval's theorem (8.177) (p. 679) is printed with the factor `1 / N`, but with these definitions
  the factor is `1 / (2 * N)`: for `N = 1` the only coefficient is `2 * x 0` and its weight is
  `1 / 2`. `sum_sq_eq_dct` is the corrected identity.
-/

public section
open Finset Real
namespace Cslib.DiscreteTime
variable {n : ℕ}

/-- The cosine with number `k` at time `j`, on `n` points. -/
@[expose] noncomputable def dctCos (k j : Fin n) : ℝ := cos (π * k * (j + 1 / 2) / n)

/-- The weight of the coefficient `k` in the inverse transform. -/
@[expose] def dctWeight (k : Fin n) : ℝ := if (k : ℕ) = 0 then 1 else 2

/-- The **discrete cosine transform** (DCT-2) on `n` points: the mean of the signal times each
cosine. -/
@[expose] noncomputable def dct (x : Fin n → ℝ) (k : Fin n) : ℝ := (∑ j, x j * dctCos k j) / n

/-- The inverse of `dct`. -/
@[expose] noncomputable def idct (c : Fin n → ℝ) (j : Fin n) : ℝ :=
  ∑ k, dctWeight k * c k * dctCos k j

/-- The inverse transform is additive. -/
theorem idct_add (a b : Fin n → ℝ) : idct (a + b) = idct a + idct b := by
  ext j
  simp [idct, mul_add, add_mul, sum_add_distrib]

/-- The inverse transform commutes with scaling. -/
theorem idct_smul (r : ℝ) (a : Fin n → ℝ) : idct (r • a) = r • idct a := by
  ext j
  simp only [idct, mul_sum, Pi.smul_apply, smul_eq_mul]
  exact sum_congr rfl fun k _ => by ring

/-- The inverse transform preserves differences. -/
theorem idct_sub (a b : Fin n → ℝ) : idct (a - b) = idct a - idct b := by
  rw [sub_eq_add_neg, ← neg_one_smul ℝ b, idct_add, idct_smul, neg_one_smul, ← sub_eq_add_neg]

/-- The inverse transform of a single coefficient at the index zero is constant. -/
theorem idct_single_zero {hn : 0 < n} (r : ℝ) (j : Fin n) : idct (Pi.single ⟨0, hn⟩ r) j = r := by
  rw [idct, sum_eq_single ⟨0, hn⟩ (fun k _ hk => by simp [hk]) (by simp)]
  simp [dctWeight, dctCos]

/-- **Orthogonality of the cosines.** -/
theorem sum_dctCos_mul_dctCos (k l : Fin n) :
    ∑ j, dctCos k j * dctCos l j = if k = l then n / dctWeight k else 0 := by
  have hk := k.isLt
  have hl := l.isLt
  have key (j : Fin n) : dctCos k j * dctCos l j =
      (cos ((2 * j + 1) * ((k - l : ℤ) * π / (2 * n))) +
        cos ((2 * j + 1) * ((k + l : ℤ) * π / (2 * n)))) / 2 := by
    have := two_mul_cos_mul_cos (π * k * (j + 1 / 2) / n) (π * l * (j + 1 / 2) / n)
    rw [dctCos, dctCos, eq_div_iff two_ne_zero, mul_comm, ← mul_assoc, this]
    push_cast; congr 2 <;> ring
  have zero {m : ℤ} (hm : m ≠ 0) (hlt : |m| < 2 * n) :
      ∑ j : Fin n, cos ((2 * j + 1) * (m * π / (2 * n))) = 0 := by
    rw [Fin.sum_univ_eq_sum_range (fun j => cos ((2 * j + 1) * (m * π / (2 * n))))]
    exact ForMathlib.Real.sum_cos_midpoint_eq_zero fun h => hm (Int.eq_zero_of_abs_lt_dvd h hlt)
  simp_rw [key, ← sum_div, sum_add_distrib]
  split_ifs with h
  · subst h
    by_cases h0 : (k : ℕ) = 0
    · simp [h0, dctWeight]
    · rw [zero (m := k + k) (by omega) (by rw [abs_lt]; omega)]
      simp [h0, dctWeight]
  · have : (k : ℕ) ≠ l := fun e => h (Fin.ext e)
    rw [zero (by omega) (by rw [abs_lt]; omega), zero (by omega) (by rw [abs_lt]; omega)]
    simp

/-- The weights are positive. -/
theorem dctWeight_pos (k : Fin n) : 0 < dctWeight k := by
  unfold dctWeight; split <;> norm_num

/-- The inverse transform is at most the weighted sum of the absolute values of the coefficients. -/
theorem abs_idct_le (c : Fin n → ℝ) (j : Fin n) : |idct c j| ≤ ∑ k, dctWeight k * |c k| := by
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ => ?_)
  rw [abs_mul, abs_mul, abs_of_pos (dctWeight_pos k)]
  exact mul_le_of_le_one_right (by have := dctWeight_pos k; positivity) (abs_cos_le_one _)

/-- The inverse transform is at most the first coefficient plus twice the sum of the others, in
absolute value. -/
theorem abs_idct_le_add (c : Fin n → ℝ) (j : Fin n) :
    |idct c j| ≤ |c ⟨0, j.pos⟩| + 2 * ∑ k ∈ univ.filter fun k : Fin n => (k : ℕ) ≠ 0, |c k| := by
  refine (abs_idct_le c j).trans ?_
  rw [← sum_filter_add_sum_filter_not univ (fun k : Fin n => (k : ℕ) = 0), mul_sum]
  refine add_le_add (le_of_eq ?_) (sum_le_sum fun k hk => ?_)
  · have : (univ.filter fun k : Fin n => (k : ℕ) = 0) = {⟨0, j.pos⟩} := by
      ext k
      simp [Fin.ext_iff]
    simp [this, dctWeight]
  · simp [dctWeight, (mem_filter.1 hk).2]

/-- The transform undoes its inverse. -/
theorem dct_idct (c : Fin n → ℝ) : dct (idct c) = c := by
  ext k
  have hn : (n : ℝ) ≠ 0 := by have := k.isLt; exact_mod_cast (by omega : n ≠ 0)
  simp_rw [dct, idct, sum_mul]
  rw [sum_comm, div_eq_iff hn]
  simp_rw [mul_assoc, ← mul_sum, sum_dctCos_mul_dctCos]
  simp only [mul_ite, mul_zero, sum_ite_eq', mem_univ, ite_true]
  field_simp [(dctWeight_pos k).ne']

/-- **Inversion**: the inverse transform recovers the signal from its coefficients. -/
theorem idct_dct (x : Fin n → ℝ) : idct (dct x) = x := by
  let F : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
    { toFun := idct
      map_add' := idct_add
      map_smul' := idct_smul }
  have hinj : Function.Injective F := Function.LeftInverse.injective (g := dct) dct_idct
  obtain ⟨c, rfl⟩ := LinearMap.injective_iff_surjective.1 hinj x
  exact congrArg idct (dct_idct c)

/-- **Parseval's identity** for the discrete cosine transform: the energy of the signal is `n` times
the energy of the coefficients, weighted by `dctWeight`. -/
theorem sum_sq_eq_dct (x : Fin n → ℝ) : ∑ j, x j ^ 2 = n * ∑ k, dctWeight k * dct x k ^ 2 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hn' : (n : ℝ) ≠ 0 := by positivity
  have h (k : Fin n) : ∑ j, x j * dctCos k j = n * dct x k := by rw [dct]; field_simp
  calc ∑ j, x j ^ 2 = ∑ j, x j * idct (dct x) j := by rw [idct_dct]; simp [sq]
    _ = ∑ k, dctWeight k * dct x k * ∑ j, x j * dctCos k j := by
      simp_rw [idct, mul_sum]; rw [sum_comm]; congr! 2; ring
    _ = _ := by simp_rw [h, mul_sum]; congr! 1; ring

/-- The energy of an inverse transform, from its coefficients. -/
theorem sum_sq_idct (c : Fin n → ℝ) :
    ∑ j, idct c j ^ 2 = n * ∑ k, dctWeight k * c k ^ 2 := by
  rw [sum_sq_eq_dct, dct_idct]

end Cslib.DiscreteTime
