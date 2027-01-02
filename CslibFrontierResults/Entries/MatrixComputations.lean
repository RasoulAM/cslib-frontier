/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontier.Algorithms.LinearAlgebra.ForwardSubstitution
import CslibFrontierResults.Registry

/-!
# Results from Matrix Computations, fourth edition
-/

register_result "gvl-row-oriented-forward-substitution" where
  title := "Row-oriented forward substitution"
  topic := "matrix analysis"
  sources := [
    { paper := GolubVanLoan2013, theorem := "Algorithm 3.1.1",
      locator := "Fourth edition, §3.1.1, p. 106" }]
  theorems := [
    Cslib.LinearAlgebra.forwardSubstituteRows_spec,
    Cslib.LinearAlgebra.forwardSubstitute_spec,
    Cslib.LinearAlgebra.forwardSubstituteArray_eq,
    Cslib.LinearAlgebra.forwardSubstituteCounted_eq,
    Cslib.LinearAlgebra.forwardSubstituteCounted_cost,
    Cslib.LinearAlgebra.forwardSubstituteArray_cost,
    Cslib.LinearAlgebra.forwardSubstituteCounted_flops]
  review := .recorded
  scope := "For lower triangular matrices over an exact field with decidable equality, \
    each successful prefix solves its rows and preserves the remaining right-hand side. \
    The full loop returns the unique solution on nonsingular inputs and rejects singular \
    inputs at a zero pivot. The left-associated FreeM program issues n² arithmetic queries \
    on success. The array loop preserves the result and counts. Physical buffer reuse and \
    the rounding bound in equation (3.1.1) remain open."
