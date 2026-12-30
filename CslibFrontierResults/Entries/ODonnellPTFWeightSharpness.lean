/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Foundations.BooleanAnalysis.PolynomialThresholdWeight

/-!
# Collected results: sharpness of Gotsman–Linial low-degree PTF weight
-/

register_result "odonnell-ptf-weight-sharpness" where
  title := "Degree-k PTF with low-degree Fourier weight below 2^(1-k)"
  topic := "analysis of Boolean functions"
  sources := [
    { paper := ODonnell2014,
      theorem := "Exercise 5.11",
      locator := "arXiv:2105.10386v1, §5.6, printed p. 135" }
  ]
  theorems := [
    Cslib.BitString.exists_isPTF_sum_fourierCoeff_sq_lt
  ]
  scope := "Formalizes O'Donnell Exercise 5.11: for every k and finite coordinate type ι with \
    k < |ι|, constructs a degree-k polynomial threshold function f : (ι → Bool) → Bool (obtained \
    by flipping parity on a codimension-(k+1) subcube) satisfying W^{≤k}[f] < 2^(1-k)."
