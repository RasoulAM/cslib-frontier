/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Foundations.BooleanAnalysis.CubeCentroid
import CslibFrontier.Foundations.BooleanAnalysis.HammingBallBoundary
import CslibFrontier.Foundations.BooleanAnalysis.LevelOneBounds
import CslibFrontier.Foundations.BooleanAnalysis.LowDegreeTailAndLevelOne
import CslibFrontier.Probability.BitString.Rademacher.Tail

/-!
# Collected results: tails of linear forms and level-one inequalities
-/

register_result "odonnell-level-one-signed-bounds" where
  title := "Finite bounds for the signed Level-1 Inequality"
  topic := "analysis of Boolean functions"
  original := true
  sources := [
    { paper := ODonnell2014, theorem := "Remark 5.28 (background on the signed extension)",
      locator := "arXiv:2105.10386v1, §5.4, printed pp. 126, 128" }
  ]
  theorems := [
    Cslib.BitString.levelWeight_one_le_of_mem_Icc,
    Cslib.BitString.levelWeight_one_le_two_mul_sq_mul_log_two_div,
    Cslib.BitString.exists_abs_le_one_levelWeight_one_gt_two_mul_sq_mul_log_inv_fin3
  ]
  scope := "With α = 𝔼|f|, the sharp indicator bound 2α² ln(1/α) holds on [0, 1]. \
    For [−1, 1] the bound 2α² ln(2/α) holds, and a three-bit example refutes a literal \
    extension of the indicator formula. These finite bounds and the counterexample clarify \
    the signed asymptotic in the proof on p. 128."

register_result "odonnell-level-one-signed-asymptotic" where
  title := "Signed Level-1 Inequality with asymptotic constant two"
  topic := "analysis of Boolean functions"
  sources := [
    { paper := ODonnell2014, theorem := "Remark 5.28 (signed asymptotic)",
      locator := "arXiv:2105.10386v1, §5.4, printed p. 126 and proof on p. 128" }
  ]
  theorems := [Cslib.BitString.levelWeight_one_le_of_expect_abs_le_exp]
  scope := "For every ε > 0 and every f valued in [−1, 1] with α = 𝔼|f| ≤ exp(−2 ln(2)/ε), \
    W¹[f] ≤ (2 + ε)α² ln(1/α). The cutoff is uniform in dimension."

register_result "hamming-ball-prescribed-volume" where
  title := "Hamming balls with a partially filled boundary at a prescribed density"
  topic := "analysis of Boolean functions"
  original := true
  sources := [
    { paper := ODonnell2014, theorem := "Remark 5.28 (background on asymptotic attainment)",
      locator := "arXiv:2105.10386v1, §5.4, printed p. 126" }
  ]
  theorems := [
    Cslib.BitString.tendsto_levelWeight_one_of_hamming_order,
    Cslib.BitString.eventually_exists_levelWeight_one_gt_of_dyadic
  ]
  scope := "Take the points with largest coordinate sums in sign coordinates, breaking ties \
    arbitrarily. When the densities tend to α in [0,1], the degree-one weights tend to \
    U(α)². For every ε > 0, every sufficiently small positive dyadic α and all sufficiently \
    large dimensions, such a set has density exactly α and weight greater than \
    (1−ε)2α² ln(1/α). The dimension cutoff may depend on α and ε."

register_result "odonnell-linear-form-tail" where
  title := "First moment on the tail of a normalized linear form"
  topic := "analysis of Boolean functions"
  sources := [
    { paper := ODonnell2014, theorem := "Lemma 5.31",
      locator := "arXiv:2105.10386v1, §5.4, printed p. 128" }
  ]
  theorems := [Cslib.BitString.expect_abs_sum_mul_signVal_tail_le]
  scope := "For a homogeneous linear form ℓ on uniform signs with squared coefficient norm \
    one and any s ≥ 1, 𝔼[|ℓ| 1{|ℓ| > s}] ≤ 2s exp(−s²/2). This strengthens the printed \
    prefactor 2s + 2."

register_result "odonnell-level-one-near-constant" where
  title := "Degree-one weight of a nearly constant Boolean function"
  topic := "analysis of Boolean functions"
  sources := [
    { paper := ODonnell2014, theorem := "Corollary 5.32",
      locator := "arXiv:2105.10386v1, §5.4, printed p. 129" }
  ]
  theorems := [
    Cslib.BitString.levelWeight_one_le_of_one_sub_le_abs_expect,
    Cslib.BitString.levelWeight_one_signVal_le_of_one_sub_le_abs_expect
  ]
  scope := "If |𝔼 f| ≥ 1 − δ ≥ 0, then W¹[f] ≤ 4δ² log₂(2/δ) for Boolean signs. The \
    stronger bound 2δ² ln(2/δ) holds for [−1, 1]-valued functions. At δ = 0 both sides \
    vanish with the totalized division and logarithm."

register_result "odonnell-cube-centroid" where
  title := "Euclidean distance from the center of mass of a cube subset to the origin"
  topic := "analysis of Boolean functions"
  sources := [
    { paper := ODonnell2014, theorem := "Exercise 5.42",
      locator := "arXiv:2105.10386v1, §5.6, printed p. 139" }
  ]
  theorems := [
    Cslib.BitString.levelWeight_one_indicator_eq_dens_sq_mul_norm_signCentroid_sq,
    Cslib.BitString.norm_signCentroid_le
  ]
  scope := "For a set of density α, the Euclidean norm of its centroid in sign coordinates \
    is at most √(2 ln(1/α)). This applies to all densities, including α > 1/2. For the empty \
    set the centroid is the zero vector and the totalized bound vanishes."
