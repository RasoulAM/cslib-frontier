/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.BooleanAnalysis.LevelWeight
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import CslibFrontier.Foundations.BooleanAnalysis.LevelK
import Mathlib.Tactic.Linarith

/-!
# The centroid of a subset of the sign cube

The singleton Fourier coefficients of a set indicator are the coordinates of its centroid
multiplied by its density. The sharp Level-1 Inequality therefore controls the Euclidean
distance from the centroid to the origin [O'Donnell, Exercise 5.42][ODonnell2014].
-/

public section

namespace Cslib.BitString

open Finset Real
open scoped BigOperators

variable {ι : Type*} [Fintype ι]

/-- The center of mass of `A` in sign coordinates, with the empty average taken to be zero. -/
@[expose] noncomputable def signCentroid (A : Finset (ι → Bool)) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 fun i => 𝔼 x ∈ A, signVal (x i)

/-- A set of density `α` and centroid `μ` has degree-one weight `α² ‖μ‖²`. -/
theorem levelWeight_one_indicator_eq_dens_sq_mul_norm_signCentroid_sq
    [DecidableEq ι] (A : Finset (ι → Bool)) :
    levelWeight 1 (Set.indicator (↑A : Set (ι → Bool)) 1) =
      (A.dens : ℝ) ^ 2 * ‖signCentroid A‖ ^ 2 := by
  rw [levelWeight_one, EuclideanSpace.norm_sq_eq, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  have hc : fourierCoeff (Set.indicator (↑A : Set (ι → Bool)) 1) {i} =
      (A.dens : ℝ) * (𝔼 x ∈ A, signVal (x i)) := by
    simp only [fourierCoeff, chi_singleton, Set.indicator, mem_coe, Pi.one_apply, ite_mul,
      one_mul, zero_mul, Fintype.expect_ite_mem, NNRat.smul_def]
  rw [hc, mul_pow, Real.norm_eq_abs, sq_abs]
  rfl

/-- **The centroid of a small set** [O'Donnell, Exercise 5.42][ODonnell2014].
For every density `α` the Euclidean norm of the centroid is at most `√(2 ln(1/α))`.
At zero density the empty average and the totalized logarithm both vanish. -/
theorem norm_signCentroid_le [DecidableEq ι] (A : Finset (ι → Bool)) :
    ‖signCentroid A‖ ≤ √(2 * log (A.dens : ℝ)⁻¹) := by
  rcases A.eq_empty_or_nonempty with rfl | hA
  · have h0 : signCentroid (∅ : Finset (ι → Bool)) = 0 := by
      ext i
      simp [signCentroid]
    simp [h0]
  have h := levelWeight_one_indicator_le (↑A : Set (ι → Bool))
  rw [levelWeight_one_indicator_eq_dens_sq_mul_norm_signCentroid_sq, expect_indicator_one] at h
  have hα : 0 < (A.dens : ℝ) := NNRat.cast_pos.mpr (dens_pos.mpr hA)
  apply le_sqrt_of_sq_le
  apply le_of_mul_le_mul_left _ (pow_pos hα 2)
  linarith

end Cslib.BitString
