/-
Copyright (c) 2027 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Probability.DifferentialEntropy.Maximum
import CslibFrontier.Probability.DifferentialEntropy.MultivariateGaussian
import CslibFrontier.Probability.Divergence.ComplexGaussian
import CslibFrontier.Probability.Divergence.ComplexVector
import CslibFrontier.Probability.Divergence.MultivariateGaussian
import CslibFrontier.Probability.MutualInformation.GaussianChannel
import CslibFrontier.Probability.MutualInformation.MultivariateGaussian

/-!
# Gaussian divergence, entropy and mutual information
-/

register_result "complex-gaussian-divergence" where
  title := "Divergence of circular complex Gaussians"
  topic := "probability"
  original := true
  sources := [
    { paper := PolyanskiyWu2025, theorem := "Example 2.3, corrected (2.9)",
      locator := "CUP prepublication 2024-08-16, pp. 23–24 (PDF pp. 48–49)" }
  ]
  theorems := [
    Cslib.Probability.gaussianComplex_eq_withDensity,
    Cslib.Probability.klDiv_gaussianComplex
  ]
  review := .agentReviewed
  reviewNote := "Independent AI agent codex-pw-source2 checked commit \
    b2769467803377034719b29edba7eb4017139a73 \
    (https://github.com/cslib-community/cslib-frontier/pull/25871#independent-source-check)."
  scope := "For positive variances the mean term has coefficient one, correcting (2.9)."

register_result "complex-gaussian-vector-divergence" where
  title := "Divergence of circular complex Gaussian vectors"
  topic := "probability"
  sources := [
    { paper := PolyanskiyWu2025, theorem := "Example 2.3, vector formula",
      locator := "CUP prepublication 2024-08-16, p. 24 (PDF p. 49)" }
  ]
  theorems := [
    Cslib.Probability.klDiv_multivariateGaussianComplex
  ]
  review := .agentReviewed
  reviewNote := "Independent AI agent codex-pw-source2 checked commit \
    b2769467803377034719b29edba7eb4017139a73 \
    (https://github.com/cslib-community/cslib-frontier/pull/25871#independent-source-check)."
  scope := "Positive definite reference covariance. Singular data covariance gives infinite KL."

register_result "real-gaussian-vector-divergence" where
  title := "Divergence of real Gaussian vectors"
  topic := "probability"
  sources := [
    { paper := PolyanskiyWu2025, theorem := "Example 2.2, vector case",
      locator := "CUP prepublication 2024-08-16, p. 23 (PDF p. 48), (2.8)" }
  ]
  theorems := [
    Cslib.Probability.klDiv_multivariateGaussian
  ]
  review := .agentReviewed
  reviewNote := "Independent AI agent codex-pw-source2 checked commit \
    52f8fbfc9f25dd1a48cf0a61bd8baf9405f8bcfe \
    (https://github.com/cslib-community/cslib-frontier/pull/25689#independent-source-check)."
  scope := "Positive definite reference covariance. Singular input gives infinity."

register_result "gaussian-vector-differential-entropy" where
  title := "Differential entropy of Gaussian vectors"
  topic := "probability"
  sources := [
    { paper := PolyanskiyWu2025, theorem := "Example 2.4, vector case",
      locator := "CUP prepublication 2024-08-16, p. 27 (PDF p. 52), (2.18)" }
  ]
  theorems := [
    Cslib.Probability.diffEntropy_multivariateGaussian,
    Cslib.Probability.extendedDiffEntropy_multivariateGaussian_of_det_zero
  ]
  review := .agentReviewed
  reviewNote := "Independent AI agent codex-pw-source2 checked commit \
    52f8fbfc9f25dd1a48cf0a61bd8baf9405f8bcfe \
    (https://github.com/cslib-community/cslib-frontier/pull/25689#independent-source-check)."
  scope := "Includes negative infinite entropy for singular covariance."

register_result "gaussian-maximum-entropy" where
  title := "Gaussian maximum entropy under covariance and energy constraints"
  topic := "probability"
  sources := [
    { paper := PolyanskiyWu2025, theorem := "Theorem 2.8",
      locator := "CUP prepublication 2024-08-16, p. 28 (PDF p. 53), (2.19)–(2.20)" }
  ]
  theorems := [
    Cslib.Probability.gaussian_max_entropy_covariance,
    Cslib.Probability.gaussian_max_entropy_second_moment
  ]
  review := .agentReviewed
  reviewNote := "Independent AI agent codex-pw-source2 checked commit \
    52f8fbfc9f25dd1a48cf0a61bd8baf9405f8bcfe \
    (https://github.com/cslib-community/cslib-frontier/pull/25689#independent-source-check)."
  scope := "Finite second moment. Positive dimension and budget in (2.20)."

register_result "gaussian-vector-information" where
  title := "Mutual information of Gaussian vectors"
  topic := "probability"
  sources := [
    { paper := PolyanskiyWu2025, theorem := "Example 3.5",
      locator := "CUP prepublication 2024-08-16, p. 49 (PDF p. 74)" }
  ]
  theorems := [
    Cslib.Probability.measureMutualInfo_multivariateGaussian,
    Cslib.Probability.measureMutualInfo_add_multivariateGaussian
  ]
  review := .agentReviewed
  reviewNote := "Independent AI agent codex-pw-source2 checked commit \
    52f8fbfc9f25dd1a48cf0a61bd8baf9405f8bcfe \
    (https://github.com/cslib-community/cslib-frontier/pull/25689#independent-source-check)."
  scope := "Positive definite marginal blocks or, for additive noise, output covariance."

register_result "gaussian-information-vanishing-noise" where
  title := "Gaussian information with singular marginals"
  topic := "probability"
  original := true
  sources := [
    { paper := PolyanskiyWu2025, theorem := "Example 3.5, correction",
      locator := "CUP prepublication 2024-08-16, p. 49 (PDF p. 74)" }
  ]
  theorems := [
    Cslib.Probability.tendsto_log_det_measureMutualInfo_multivariateGaussian,
    Cslib.Probability.tendsto_log_det_measureMutualInfo_add_multivariateGaussian
  ]
  review := .agentReviewed
  reviewNote := "Independent AI agent codex-pw-source2 checked commit \
    c4ba7f1c097984446d08c654c82d72ec89b2a33a \
    (https://github.com/cslib-community/cslib-frontier/pull/25727#independent-source-check)."
  scope := "Original correction for arbitrary positive semidefinite covariances. Positive \
    variances approach zero along any sequence. The joint formula perturbs both blocks. The \
    additive formula perturbs only the noise."

register_result "gaussian-pair-information" where
  title := "Mutual information of a Gaussian pair and of an additive Gaussian channel"
  topic := "probability"
  sources := [
    { paper := PolyanskiyWu2025, theorem := "Examples 3.2–3.3",
      locator := "CUP prepublication 2024-08-16, pp. 47–48 (PDF pp. 72–73), (3.8)" }
  ]
  theorems := [
    Cslib.Probability.measureMutualInfo_gaussianNoise,
    Cslib.Probability.measureMutualInfo_jointlyGaussian
  ]
  review := .agentReviewed
  reviewNote := "Independent AI agent codex-pw-source2 checked commit \
    40d0087410d22e56cb389564153253e5315bc230 \
    (https://github.com/cslib-community/cslib-frontier/pull/25827#independent-source-check)."
  scope := "Positive marginal variances for correlation. Positive noise in the channel."
