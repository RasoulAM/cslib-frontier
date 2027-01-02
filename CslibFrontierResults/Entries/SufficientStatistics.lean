/-
Copyright (c) 2027 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Probability.BitString.ProbabilityLimit
import CslibFrontier.Probability.SufficientStatistic
import CslibFrontier.Probability.SufficientStatistic.Information
import CslibFrontier.Probability.SufficientStatistic.Prior
import CslibFrontier.Probability.SufficientStatistic.RandomAxis
import CslibFrontier.Probability.SufficientStatistic.Sample
import CslibFrontier.Probability.SufficientStatistic.Testing

/-!
# Sufficient statistics
-/

register_result "sufficient-statistics-factorization" where
  title := "Sufficiency and the factorization criterion"
  topic := "probability"
  sources := [
    { paper := PolyanskiyWu2025, theorem := "Definition 3.8 and Theorem 3.10",
      locator := "CUP prepublication 2024-08-16, p. 54 (PDF p. 79)" }
  ]
  theorems := [
    Cslib.Probability.IsSufficientStatistic.exists_comp_eq,
    Cslib.Probability.isSufficientStatistic_of_embedding,
    Cslib.Probability.isSufficientStatistic_iff_factorization,
    Cslib.Probability.exists_factorization_not_sufficient
  ]
  review := .agentReviewed
  reviewNote := "Independent AI agent codex-pw-source2 checked commit \
    7b7f1e369ea9704982af3b1b898265be3ff54f82 \
    (https://github.com/cslib-community/cslib-frontier/pull/25769#independent-source-check)."
  scope := "Probability laws and a Markov forward kernel. Factorization uses a deterministic \
    statistic and s-finite domination with densities. Under unrestricted domination a \
    family can factor and have a sufficient Borel version for each prior, but no common \
    reverse. The original family is not jointly Borel."

register_result "sufficient-sample-statistics" where
  title := "Gaussian means, Bernoulli counts and uniform maxima are sufficient"
  topic := "probability"
  sources := [
    { paper := PolyanskiyWu2025, theorem := "Example 3.8",
      locator := "CUP prepublication 2024-08-16, p. 55 (PDF p. 80)" }
  ]
  theorems := [
    Cslib.Probability.isSufficientStatistic_gaussianMean,
    Cslib.Probability.isSufficientStatistic_coinCount,
    Cslib.Probability.isSufficientStatistic_uniformMax
  ]
  review := .agentReviewed
  reviewNote := "Independent AI agent codex-pw-source2 checked commit \
    cd7d3d297019196cab9c3c0f8891fec5d18a8311 \
    (https://github.com/cslib-community/cslib-frontier/pull/25618#independent-source-check)."
  scope := "Independent samples. Nonempty for means and maxima."

register_result "sufficient-binary-testing" where
  title := "Sufficiency and divergence in binary testing"
  topic := "probability"
  sources := [
    { paper := PolyanskiyWu2025, theorem := "Example 3.9",
      locator := "CUP prepublication 2024-08-16, p. 55 (PDF p. 80)" }
  ]
  theorems := [
    Cslib.Probability.isSufficientStatistic_iff_posterior_klDiv,
    Cslib.Probability.klDiv_comp_eq_iff_sufficient
  ]
  review := .agentReviewed
  reviewNote := "Independent AI agent codex-pw-source2 checked commit \
    cd7d3d297019196cab9c3c0f8891fec5d18a8311 \
    (https://github.com/cslib-community/cslib-frontier/pull/25673#independent-source-check)."
  scope := "Posterior comparison assumes absolute continuity of output laws. Infinite \
    output divergence also implies KL equality."

register_result "sufficiency-all-priors" where
  title := "Sufficiency via all priors under dominated output laws"
  topic := "probability"
  sources := [
    { paper := PolyanskiyWu2025, theorem := "Theorem 3.9, corrected",
      locator := "CUP prepublication 2024-08-16, p. 54 (PDF p. 79)" }
  ]
  theorems := [
    Cslib.Probability.condIndepFun_iff_information_binary,
    Cslib.Probability.isSufficientStatistic_tfae
  ]
  corollaries := [
    Cslib.Probability.exists_information_eq_not_sufficient
  ]
  review := .agentReviewed
  reviewNote := "Independent AI agent codex-pw-source2 checked commit \
    ac242e4bfc6f9eebde646e19e2bd1fe59d053f21 \
    (https://github.com/cslib-community/cslib-frontier/pull/25695#independent-source-check)."
  scope := "All priors under common s-finite domination of statistic laws. The example \
    refutes the unrestricted converse from information equality. At a fixed prior, testing \
    every binary question characterizes reverse independence without domination."

register_result "prior-dependent-reversals" where
  title := "Reverse conditional independence for every prior without sufficiency"
  topic := "probability"
  original := true
  sources := [
    { paper := PolyanskiyWu2025, theorem := "Theorem 3.9(b) to (a), counterexample",
      locator := "CUP prepublication 2024-08-16, pp. 53–54 (PDF pp. 78–79)" },
    { paper := Kriz2011, theorem := "Definition 2 and nonexistence of Borel SPLIFs",
      locator := "WDS 2011, Part I, pp. 44–45" }
  ]
  theorems := [
    Cslib.Probability.exists_condIndepFun_not_sufficient
  ]
  corollaries := [
    Cslib.BitString.exists_probabilityLimit_ne
  ]
  review := .agentReviewed
  reviewNote := "Independent AI agent codex-pw-source2 checked commit \
    af64d0d3aed7e78aa508b87ebc9e7fa31d7b9a81 \
    (https://github.com/cslib-community/cslib-frontier/pull/25720#independent-source-check)."
  scope := "One Borel experiment with a deterministic statistic. Every prior admits a decoder. \
    No common randomized reverse exists. Continuous simulations defeat each Borel decoder."
