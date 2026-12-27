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
  scope := "For each n > 0 and each of AND, parity and CQ on n bits, a single-output circuit \
    with at most 10 n - 7 nodes including inputs. Equality of nonconstant cost and gate count \
    excludes constants, leaving binary AND and OR and unary NOT. CQ is the parity of pairs of \
    true bits, with true representing the negative sign."
