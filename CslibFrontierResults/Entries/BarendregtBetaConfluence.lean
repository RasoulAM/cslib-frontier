/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Languages.LambdaCalculus.PureTypeSystem.Confluence

/-! # Barendregt's Church–Rosser theorem for raw annotated terms -/

register_result "barendregt-raw-beta-confluence" where
  title := "Confluence of full beta reduction on raw annotated terms"
  topic := "lambda calculus"
  sources := [
    { paper := Barendregt1991, theorem := "Theorem 2.3(i)",
      locator := "Journal of Functional Programming 1(2):125-154 (1991), p. 131; \
        raw syntax and beta contraction in Definition 2.1(i)-(ii), p. 128" }
  ]
  theorems := [Cslib.LambdaCalculus.PureTypeSystem.beta_confluent]
  review := .agentReviewed
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review) against Barendregt1991 \
    JFP 1(2):125-154 (Wadler mirror \
    https://homepages.inf.ed.ac.uk/wadler/papers/barendregt/pure-type-systems.pdf, 32 pp., \
    SHA-256 1aee81e1454c5b0c): confirmed beta_confluent matches Theorem 2.3(i) on printed p. 131 \
    (PDF p. 9) and Definition 2.1(i)-(ii) lies wholly on printed p. 128 (PDF p. 6; tightened in \
    PR #23409). Preserves prior independent primary-source check by codex-frontier-source11425 at \
    0b375c32d2 (definitions and statement unchanged in the registered revision; \
    https://github.com/cslib-community/cslib-frontier/pull/11425#issuecomment-7471224874)."
  scope := "Any two finite beta reduction paths from one raw annotated term admit a common \
    reduct. The source uses named variables with capture-avoiding substitution and a category of \
    constants. The Lean terms use de Bruijn indices and instantiate the label type with the full \
    source constant alphabet. \
    Beta reduction contracts applications of lambdas and is closed under both sides of \
    applications, annotations and binder bodies. The statement has no typing, local-closure or \
    normalization hypotheses. The common-reduct statement for conversion in Theorem 2.3(ii) \
    follows using CSLib's generic confluence-to-Church-Rosser theorem."
