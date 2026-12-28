/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Computability.Circuit.Boolean.CompleteQuadratic

/-!
# Collected results: linear-size De Morgan circuits
-/

register_result "odonnell-linear-de-morgan-circuits" where
  title := "Linear-size De Morgan circuits for AND, parity and the complete quadratic function"
  topic := "Boolean circuits"
  sources := [
    { paper := ODonnell2014, theorem := "Exercise 4.13(a–c)",
      locator := "arXiv:2105.10386v1, §4.6, printed pp. 108–109, with Exercise 1.1(p), p. 34" }
  ]
  theorems := [Cslib.Circuits.Boolean.exists_computes_and_parity_completeQuadratic]
  review := .agentReviewed
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review) against O'Donnell \
    (arXiv:2105.10386v1, §4.6, Exercise 4.13(a-c), printed pp. 108-109, and Exercise 1.1(p), \
    printed p. 34): verified circuit basis, node-count size definition, exclusion of constants via \
    nonconstantCost = size, and exact encodings of AND, parity, and completeQuadratic in \
    CompleteQuadratic.lean. Pinned source: https://arxiv.org/pdf/2105.10386v1.pdf \
    (arXiv:2105.10386v1, 2021; SHA-256 624b33577351086b)."
  scope := "For each n > 0 and each of AND, parity and CQ on n bits, a single-output circuit \
    with at most 10 n - 7 nodes including inputs. Equality of nonconstant cost and gate count \
    excludes constants, leaving binary AND and OR and unary NOT. CQ is the parity of pairs of \
    true bits, with true representing the negative sign."
