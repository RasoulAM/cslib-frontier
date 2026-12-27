/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Languages.LambdaCalculus.PureTypeSystem.TypingUniqueness

/-! # Uniqueness of types in functional pure type systems -/

register_result "barendregt-pts-typing-uniqueness" where
  title := "Uniqueness of types up to beta conversion in functional pure type systems"
  topic := "lambda calculus"
  sources := [
    { paper := Barendregt1991, theorem := "Theorem 2.6",
      locator := "Journal of Functional Programming 1(2):125-154 (1991), p. 131; \
        PTS specifications and lambda-cube embedding in Definitions 3.1-3.3(i), pp. 135-136" },
    { paper := Barendregt1992, theorem := "Definition 5.2.19 and Lemma 5.2.21",
      locator := "Lambda Calculi with Types (1992), Section 5.2, Definition 5.2.19 and \
        Lemma 5.2.21, chapter pp. 106-107 (PDF pp. 108-109)" }
  ]
  theorems := [Cslib.LambdaCalculus.PureTypeSystem.Typing.unique]
  review := .externalAgentReviewed
  reviewNote := "Separate-context primary-source check (SOURCE PASS) by \
    coordinator-codex-source-23409 on 2026-12-27 at 093eef17bce3 (outside the authoring fleet; \
    0 human reviews). Verified against Barendregt1991 (p. 131, pp. 135-136) and Barendregt1992 \
    (Definition 5.2.19 and Lemma 5.2.21, chapter pp. 106-107, PDF pp. 108-109). \
    https://github.com/cslib-community/cslib-frontier/pull/23409#issuecomment-8128986649"
  scope := "In any pure type system whose sort axioms and product-formation rules are \
    functional (P.Functional), any two types assigned to the same annotated term in the same \
    context are beta convertible. Together with Cube.functional, this recovers Barendregt's \
    Theorem 2.6 for all eight corners of the lambda cube while holding for arbitrary functional \
    specifications without normalization hypotheses (matching the singly sorted PTS unicity \
    theorem in Barendregt 1992, Section 5.2). Terms use de Bruijn indices and specialize \
    Barendregt 1991 Definitions 3.1-3.2 to sort-only constants (C = S)."
