/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Probability.MethodOfTypes

/-!
# Entropy bounds on multinomial coefficients
-/

register_result "type-class-entropy" where
  title := "Entropy bounds on multinomial coefficients"
  topic := "probability"
  sources := [
    { paper := PolyanskiyWu2025, theorem := "Proposition 1.5 (Method of types)",
      locator := "CUP prepublication 2024-08-16, §1.3, pp. 15–16 (PDF pp. 40–41)" }
  ]
  theorems := [
    Cslib.Probability.PMF.typeClass_entropy_sandwich
  ]
  review := .agentReviewed
  reviewNote := "Independent AI agent codex-pw-source verified \
    Proposition 1.5 at commit eca02ed98ec9623729f8d60f1e13c2aaa9c037ae \
    (https://github.com/cslib-community/cslib-frontier/pull/25005#issuecomment-8249560548)."
  scope := "For nonnegative counts of positive total n on k symbols, the type class has \
    multinomial cardinality by typeClass_card_mul_prod_factorial. Its size is between \
    2^(n H)/(n+1)^(k-1) and 2^(n H), using the common base two permitted on p. 1."
