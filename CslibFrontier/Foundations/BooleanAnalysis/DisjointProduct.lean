/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.BooleanAnalysis.Fourier
import CslibFrontier.Foundations.BooleanAnalysis.RestrictionDegree
import CslibFrontier.Foundations.BooleanAnalysis.SpectralNorm
import CslibFrontier.Foundations.Data.Finset.SymmDiff

/-!
# Spectral norms on disjoint variables

For a product of functions on disjoint variables the convolution formula has
at most one nonzero summand at each frequency. Hence the spectral norm is
multiplicative. The separate affine formula isolates the constant coefficient
when passing between indicator and sign functions.

## Main results

* `Cslib.BitString.fourierCoeff_mul_of_disjoint`
  factors a product coefficient.
* `Cslib.BitString.sum_abs_fourierCoeff_mul_of_disjoint`
  factors the spectral norm.
* `Cslib.BitString.sum_abs_fourierCoeff_add_const_mul`
  computes the norm after a shift and scaling.

## References

* [R. O'Donnell, *Analysis of Boolean Functions*][ODonnell2014], Exercise 4.8, p. 108.
-/

public section

namespace Cslib.BitString

open Finset Function
open scoped symmDiff

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {f g : (ι → Bool) → ℝ} {A : Finset ι}
  (hf : ∀ i ∉ A, ∀ x b, f (update x i b) = f x)
  (hg : ∀ i ∈ A, ∀ x b, g (update x i b) = g x)

include hf hg in
private theorem mul_fourierCoeff_eq_zero_of_ne_inter (S T : Finset ι) (hT : T ≠ S ∩ A) :
    fourierCoeff f T * fourierCoeff g (T ∆ S) = 0 := by
  by_cases h : T ⊆ A
  · by_cases h' : Disjoint A (T ∆ S)
    · have he := h'.symm.eq_bot
      rw [inf_symmDiff_distrib_right, inf_eq_left.mpr (show T ≤ A from h), symmDiff_eq_bot] at he
      exact (hT he).elim
    obtain ⟨i, hi, hi'⟩ := not_disjoint_iff.mp h'
    rw [fourierCoeff_eq_zero_of_update_eq (hg i hi) hi', mul_zero]
  obtain ⟨i, hi, hi'⟩ := not_subset.mp h
  rw [fourierCoeff_eq_zero_of_update_eq (hf i hi') hi, zero_mul]

include hf hg in
/-- If `f` only reads `A` and `g` ignores `A`, their coefficient at `S` factors
according to the partition of `S` induced by `A`. -/
theorem fourierCoeff_mul_of_disjoint (S : Finset ι) :
    fourierCoeff (fun x => f x * g x) S =
      fourierCoeff f (S ∩ A) * fourierCoeff g (S \ A) := by
  rw [fourierCoeff_mul, sum_eq_single_of_mem (S ∩ A) (mem_univ _)
    (fun T _ hT => mul_fourierCoeff_eq_zero_of_ne_inter hf hg S T hT)]
  rw [symmDiff_of_le (show S ∩ A ≤ S from inter_subset_left), sdiff_inter_self_left]

include hf hg in
/-- On disjoint variables the spectral norm of a product is the product of the norms. -/
theorem sum_abs_fourierCoeff_mul_of_disjoint :
    ∑ S, |fourierCoeff (fun x => f x * g x) S| =
      (∑ S, |fourierCoeff f S|) * ∑ S, |fourierCoeff g S| := by
  calc
    _ = ∑ S, ∑ T, |fourierCoeff f T| * |fourierCoeff g (T ∆ S)| := by
      refine sum_congr rfl fun S _ => ?_
      have h := mul_fourierCoeff_eq_zero_of_ne_inter hf hg S
      rw [fourierCoeff_mul, sum_eq_single_of_mem (S ∩ A) (mem_univ _) (fun T _ => h T),
        sum_eq_single_of_mem (S ∩ A) (mem_univ _) (fun T _ ht => by
          rw [← abs_mul, h T ht, abs_zero]), abs_mul]
    _ = _ := by
      rw [sum_comm, sum_mul]
      refine sum_congr rfl fun T _ => ?_
      rw [← mul_sum, Fintype.sum_symmDiff T fun S => |fourierCoeff g S|]

/-- Shifting a multiple of `f` alters only its constant coefficient. -/
theorem sum_abs_fourierCoeff_add_const_mul (a b : ℝ) (f : (ι → Bool) → ℝ) :
    ∑ S, |fourierCoeff (fun x => a + b * f x) S| =
      |a + b * fourierCoeff f ∅| +
        |b| * ((∑ S, |fourierCoeff f S|) - |fourierCoeff f ∅|) := by
  rw [← add_sum_erase _ _ (mem_univ ∅), ← add_sum_erase univ (fun S => |fourierCoeff f S|)
    (mem_univ ∅), add_sub_cancel_left, mul_sum, fourierCoeff_add, fourierCoeff_const,
    fourierCoeff_const_mul, ite_eq_left rfl]
  refine congrArg (_ + ·) (sum_congr rfl fun S hS => ?_)
  rw [fourierCoeff_add, fourierCoeff_const, ite_eq_right (mem_erase.mp hS).1,
    fourierCoeff_const_mul, zero_add, abs_mul]

end Cslib.BitString
