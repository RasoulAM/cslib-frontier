/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Foundations.BooleanAnalysis.RegularLevelOne
import CslibFrontier.Foundations.BooleanAnalysis.SignedLevelOne

/-!
# Collected results: the 2/π theorem and optimal mass-dependent bounds
-/

register_result "odonnell-two-over-pi" where
  title := "Regular functions have degree-one weight at most 2/π + O(ε), with stability"
  topic := "analysis of Boolean functions"
  sources := [
    { paper := ODonnell2014, theorem := "The 2/π Theorem",
      locator := "arXiv:2105.10386v1, §5.4, printed pp. 127–129, (5.16) and stability" }
  ]
  theorems := [
    Cslib.BitString.levelWeight_one_le_two_div_pi_add,
    Cslib.BitString.hammingDist_signRound_levelPart_one_div_le
  ]
  scope := "On the uniform cube, assume each singleton Fourier coefficient has magnitude at most \
    ε ≥ 0. Every function with values in [-1,1] has degree-one weight at most 2/π + 8ε. \
    If a Boolean function has degree-one weight at least 2/π − ε, its disagreement probability \
    with the sign of its degree-one part is at most 23√ε. The sign of zero is +1."

register_result "odonnell-asymmetric-gaussian-level-one" where
  title := "Gaussian level-one bound for regular functions with asymmetric range"
  topic := "analysis of Boolean functions"
  original := true
  sources := [
    { paper := ODonnell2014, theorem := "Exercise 5.44 (background, corrected variant)",
      locator := "arXiv:2105.10386v1, §5.6, printed p. 139" }
  ]
  theorems := [Cslib.BitString.levelWeight_one_le_gaussianIsoperimetric_sq_add]
  scope := "For b ≥ 0 and 0 < α ≤ 1/2, a function on the uniform n-cube valued in [−b,1] \
    with E|f| ≤ (1+b)α and singleton coefficients of magnitude at most ε ≥ 0 has \
    W¹[f] ≤ ((1+b)U(α))² + (1+b)(4+60Φ⁻¹(1−α))ε. At a fixed mass bound m in (0,1/2), \
    b = 0 gives the printed leading term U(m)² for nonnegative functions. For signed \
    functions b = 1 gives 4U(m/2)². The printed signed bound is false."

register_result "odonnell-optimal-gaussian-level-one" where
  title := "Optimal leading term for regular functions with asymmetric range"
  topic := "analysis of Boolean functions"
  original := true
  sources := [
    { paper := ODonnell2014, theorem := "Exercise 5.44 (background, signed claim is false)",
      locator := "arXiv:2105.10386v1, §5.6, printed p. 139" }
  ]
  theorems := [
    Cslib.BitString.eventually_exists_levelWeight_one_gt,
    Cslib.BitString.isLeast_levelWeight_one_le_add_mul
  ]
  scope := "For b ≥ 0 and 0 < α ≤ 1/2, the least B allowing a uniform bound W¹ ≤ B+Cε \
    on [−b,1]-valued cube functions with E|f| ≤ (1+b)α and singleton magnitudes at most \
    ε ≥ 0 is ((1+b)U(α))². Each smaller B is exceeded for any fixed ε > 0 in all \
    sufficiently large dimensions."

register_result "odonnell-level-one-range-correction" where
  title := "Exact range correction to the Gaussian level-one bound"
  topic := "analysis of Boolean functions"
  sources := [
    { paper := ODonnell2014, theorem := "Exercise 5.44 (corrected range and counterexamples)",
      locator := "arXiv:2105.10386v1, §5.6, printed p. 139" }
  ]
  theorems := [
    Cslib.BitString.exists_levelWeight_one_le_gaussianIsoperimetric_sq_add_iff,
    Cslib.BitString.eventually_exists_signed_levelWeight_one_gt_gaussianIsoperimetric_sq_add
  ]
  scope := "The printed range [−1,1] makes the exercise false for every 0 < α < 1/2. \
    For b ≥ 0 and 0 < α ≤ 1, a constant C gives W¹[f] ≤ U(α)²+Cε in every dimension \
    for all [−b,1]-valued functions on the uniform cube with E|f| ≤ α and singleton \
    magnitudes at most ε ≥ 0 exactly when b = 0 and α ≤ 1/2. Thus [0,1] is the \
    corrected range in the exercise. For b = 1 and every real C, all sufficiently \
    small positive ε admit counterexamples in all sufficiently large dimensions. \
    The characterization and extended parameter range are proved here."
