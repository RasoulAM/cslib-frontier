/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.BooleanAnalysis.Noise

/-!
# Affine changes of scale for noise stability

The quadratic form on an affine recoding depends on the original stability and
the mean. This handles conversion between indicators and signs in both directions.

## Main results

* `noiseStability_affine` expresses the stability of an affine recoding in terms of
  the original stability and mean.

## References

* For the application, see [R. O'Donnell, *Analysis of Boolean Functions*,
  Theorem 5.17, p. 121][ODonnell2014].
-/

public section

open Finset
open scoped BigOperators

namespace Cslib.BitString

/-- Affine recoding of the values of a function under the noise-stability quadratic form. -/
theorem noiseStability_affine {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ρ c d : ℝ) (f : (ι → Bool) → ℝ) :
    noiseStability ρ (fun x => c + d * f x) =
      c ^ 2 + 2 * c * d * (𝔼 x, f x) + d ^ 2 * noiseStability ρ f := by
  have he (x : ι → Bool) : (c + d * f x) * (c + d * noiseOp ρ f x) =
      c ^ 2 + c * d * f x + c * d * noiseOp ρ f x + d ^ 2 * (f x * noiseOp ρ f x) := by ring
  simp only [noiseStability, noiseOp_add, noiseOp_const, noiseOp_const_mul, he,
    expect_add_distrib, expect_const univ_nonempty, ← mul_expect, expect_noiseOp]
  ring

end Cslib.BitString
