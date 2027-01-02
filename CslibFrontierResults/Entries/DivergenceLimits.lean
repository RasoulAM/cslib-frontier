/-
Copyright (c) 2027 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Probability.Divergence.AlgebraDense

/-!
# Divergence under limits of observations
-/

register_result "relative-entropy-on-algebras" where
  title := "Divergence along growing algebras and finite observation prefixes"
  topic := "probability"
  sources := [
    { paper := PolyanskiyWu2025, theorem := "Definition 4.10 and Theorem 4.11",
      locator := "CUP prepublication 2024-08-16, pp. 79–80 (PDF pp. 104–105)" }
  ]
  theorems := [
    Cslib.Probability.algebraKL_eq_of_dense,
    Cslib.Probability.exists_dense_algebraKL_top_zero,
    Cslib.Probability.tendsto_algebraKL_of_generateFrom,
    Cslib.Probability.algebraKL_comap,
    Cslib.Probability.tendsto_klDiv_map_of_iSup,
    Cslib.Probability.tendsto_klDiv_prefix
  ]
  corollaries := [
    Cslib.Probability.algebraKL_mono,
    Cslib.Probability.algebraKL_eq_iSup_map,
    Cslib.Probability.algebraKL_measurableSet,
    Cslib.Probability.tendsto_algebraKL_iUnion
  ]
  review := .agentReviewed
  reviewNote := "Independent AI agent codex-pw-source2 checked commit \
    0e42ba8a585c58a201c7f77e10fc041826f3d776 \
    (https://github.com/cslib-community/cslib-frontier/pull/25863#independent-source-check)."
  scope := "Finite-valued contents. Equality assumes inclusion. Footnote 4 alone is insufficient."
