/-
Copyright (c) 2027 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Probability.Divergence.NormalBorel

/-!
# Continuous tests for relative entropy
-/

register_result "normal-borel-divergence-under-ch" where
  title := "Continuous tests can miss infinite divergence on a T₄ standard Borel space under CH"
  topic := "probability"
  original := true
  sources := [
    { paper := PolyanskiyWu2025, theorem := "Conditional counterexample to Theorem 4.6 (4.12)",
      locator := "CUP prepublication 2024-08-16, pp. 2 and 72–73 (PDF pp. 27 and 97–98)" }
  ]
  theorems := [
    Cslib.Probability.exists_t4_standardBorel_infinite_klDiv_zero_continuous_tests
  ]
  review := .agentReviewed
  reviewNote := "Independent AI agent codex-pw-source2 checked commit \
    0647eba7b78801f6481ce38b8ce0108110c4e611 \
    (https://github.com/cslib-community/cslib-frontier/pull/25824#independent-source-check)."
  scope := "Assumes the continuum hypothesis. Both laws live on the usual real Borel sets. \
    The topology defining the tests is normal and T₁. The Dirac law at zero has infinite \
    divergence from the uniform law on (0,1], but every test gives zero."
