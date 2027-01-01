/-
Copyright (c) 2027 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Probability.SufficientStatistic
import CslibFrontier.Probability.SufficientStatistic.Sample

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
    cd7d3d297019196cab9c3c0f8891fec5d18a8311 \
    (https://github.com/cslib-community/cslib-frontier/pull/25618#independent-source-check)."
  scope := "Probability laws and a Markov forward kernel. Factorization uses a deterministic \
    statistic and s-finite domination with densities. A counterexample refutes unrestricted \
    domination."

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
