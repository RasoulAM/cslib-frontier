/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontier.Algorithms.LinearAlgebra.PackedLU
import CslibFrontierResults.Registry

/-!
# Unpivoted outer product LU
-/

register_result "gvl-packed-outer-product-lu" where
  title := "Packed LU with a possibly singular last pivot"
  topic := "matrix analysis"
  sources := [
    { paper := GolubVanLoan2013, theorem := "Theorem 3.2.1 and Algorithm 3.2.1",
      locator := "Fourth edition, §3.2.5, p. 114 and §3.2.8, p. 116" }]
  theorems := [
    Cslib.LinearAlgebra.packedLU_isSome_iff,
    Cslib.LinearAlgebra.packedLU_spec,
    Cslib.LinearAlgebra.packedLU_pivot_ne_zero,
    Cslib.LinearAlgebra.packedLU_factorization]
  review := .agentReviewed
  reviewNote := "Independent non-author Codex source check at 26338e3afd, issue #25307, \
    Fourth edition pp. 114 and 116. Verified proper leading \
    minors, packed layout, reconstruction, determinant and uniqueness at a zero last pivot."
  scope := "The exact field algorithm succeeds precisely for nonzero proper leading minors. \
    The packed matrix yields unit lower and upper factors, unique even at a zero last pivot. \
    The determinant formula also covers singular inputs. Physical storage, cost and \
    rounding remain open."
