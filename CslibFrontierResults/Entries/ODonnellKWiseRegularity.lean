/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Foundations.BooleanAnalysis.Regularity
import CslibFrontier.Probability.SmallBias.Regularity

/-!
# Collected results: `(ε, k)`-regularity and its characterizations
-/

register_result "odonnell-kwise-regularity-restrictions" where
  title := "Characterizing (ε, k)-regularity via restricted means and their variance"
  topic := "analysis of Boolean functions"
  sources := [
    { paper := ODonnell2014,
      theorem := "Definition 6.11, Proposition 6.12, and Exercise 6.6",
      locator := "arXiv:2105.10386v1, §6.1 and §6.6, printed pp. 146–147 and 164" }
  ]
  theorems := [
    Cslib.BitString.isKWiseFourierRegular_card_iff,
    Cslib.BitString.expect_expect_piecewise_sub_expect_sq,
    Cslib.BitString.abs_expect_piecewise_sub_expect_le_of_isKWiseFourierRegular,
    Cslib.BitString.exists_lt_abs_expect_piecewise_sub_expect_of_not_isKWiseFourierRegular
  ]
  scope := "Real functions f : (ι → Bool) → ℝ over a finite coordinate type, with \
    IsKWiseFourierRegular ε k f meaning |f̂(S)| ≤ ε for all nonempty S with #S ≤ k. \
    At k = Fintype.card ι this coincides with IsFourierRegular ε f. For any set J of fixed \
    coordinates, the variance over uniform x of the restricted mean 𝔼 z, f (J.piecewise x z) \
    equals ∑_{∅ ≠ S ⊆ J} f̂(S)² (Exercise 6.6(a)). For 0 ≤ ε, (ε, k)-regularity implies every \
    restriction of at most k coordinates moves the mean by at most 2^k · ε (Proposition 6.12(1)); \
    conversely, for every real ε, failure of (ε, k)-regularity yields a restriction of at most k \
    coordinates moving the mean by strictly more than ε (Proposition 6.12(2) and Exercise 6.6(b))."

register_result "odonnell-kwise-regularity-covariance" where
  title := "Characterizing (ε, k)-regularity via covariance with low-degree functions and k-juntas"
  topic := "analysis of Boolean functions"
  sources := [
    { paper := ODonnell2014,
      theorem := "Proposition 6.13",
      locator := "arXiv:2105.10386v1, §6.1, printed pp. 146–147" }
  ]
  theorems := [
    Cslib.BitString.abs_expect_sub_expect_mul_sub_expect_le_of_isKWiseFourierRegular,
    Cslib.BitString.abs_expect_sub_expect_mul_sub_expect_signVal_le_of_isKWiseFourierRegular,
    Cslib.BitString.exists_lt_expect_sub_expect_mul_sub_expect_of_not_isKWiseFourierRegular
  ]
  scope := "Real functions f : (ι → Bool) → ℝ over a finite coordinate type. For 0 ≤ ε, if f is \
    (ε, k)-regular, then |Cov[f, h]| ≤ ‖ĥ‖₁ · ε for every h ∈ lowDegree ℝ ι k, and \
    |Cov[f, signVal ∘ h]| ≤ √(2^k) · ε for every Boolean function h depending on at most k \
    coordinates (DependsOn h (J : Set ι) with #J ≤ k). Conversely, for every real ε, if f is not \
    (ε, k)-regular, then Cov[f, signVal ∘ h] > ε for some signed parity h on at most k coordinates."

register_result "odonnell-zero-kwise-regularity" where
  title := "Three-way equivalence for (0, k)-regular real functions on the cube"
  topic := "analysis of Boolean functions"
  sources := [
    { paper := ODonnell2014,
      theorem := "Corollary 6.14",
      locator := "arXiv:2105.10386v1, §6.1, printed p. 147" }
  ]
  theorems := [
    Cslib.BitString.isKWiseFourierRegular_zero_tfae
  ]
  scope := "Real functions f : (ι → Bool) → ℝ over a finite coordinate type. A real function is \
    (0, k)-regular iff every restriction of at most k coordinates preserves its mean iff it has \
    zero covariance with every Boolean k-junta."

register_result "odonnell-density-kwise-regularity" where
  title := "Regularity of probability densities, unique 0-bias, and k-wise independence"
  topic := "analysis of Boolean functions"
  sources := [
    { paper := ODonnell2014,
      theorem := "Definitions 6.5 and 6.11 (density bridge), Example 6.6 (0-bias uniqueness), \
        and Corollary 6.14 (probability densities)",
      locator := "arXiv:2105.10386v1, §6.1, printed pp. 144 and 146–147" }
  ]
  theorems := [
    Cslib.BitString.isSmallBias_iff_isFourierRegular_density,
    Cslib.BitString.isKWiseSmallBias_iff_isKWiseFourierRegular_density,
    Cslib.BitString.isSmallBias_zero_iff,
    Cslib.BitString.isKWiseIndependent_tfae
  ]
  scope := "Probability distributions X : PMF (ι → Bool) over a finite coordinate type with \
    density X y = 2^n · (X y).toReal. IsSmallBias ε X and IsKWiseSmallBias k ε X coincide with \
    IsFourierRegular ε (density X) and IsKWiseFourierRegular ε k (density X); the uniform \
    distribution is the unique 0-biased distribution; and IsKWiseIndependent k X holds iff every \
    restriction of density X to at most k coordinates has mean 1 iff X matches the uniform \
    expectation of every Boolean k-junta."
