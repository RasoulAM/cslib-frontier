/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontier.Algorithms.LinearAlgebra.DotProductError
import CslibFrontierResults.Registry

/-!
# Error analysis of the standard dot product
-/

register_result "gvl-dot-product-roundoff" where
  title := "Accumulated relative errors and the dot product"
  topic := "matrix analysis"
  sources := [
    { paper := GolubVanLoan2013, theorem := "Lemma 2.7.1 and equation (2.7.11)",
      locator := "Fourth edition, §2.7.6, pp. 98–99, recurrence (2.7.9)" }]
  theorems := [
    Cslib.LinearAlgebra.relativeError_prod_le,
    Cslib.LinearAlgebra.roundedDot_error_le]
  review := .agentReviewed
  reviewNote := "Independent non-author Codex source check at bc8dfdee1f, PR #25320, \
    issuecomment-8268553788. Fourth edition §2.7.6 pp. 98–99. Verified (2.7.9), \
    active errors, Lemma 2.7.1 and (2.7.11) including constants and the empty extension."
  scope := "For active local relative errors bounded by u and n u ≤ 0.01, the \
    left-to-right recurrence incurs absolute error at most 1.01 n u times the sum \
    of absolute products. No concrete format or range guarantee."
