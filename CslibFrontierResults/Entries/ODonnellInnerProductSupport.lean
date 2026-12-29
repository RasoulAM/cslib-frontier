/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Probability.SmallBias.InnerProductSupport

/-!
# Collected results: exact small-bias threshold of `supp(IP_n)`
-/

register_result "odonnell-inner-product-support-bias" where
  title := "Exact small-bias threshold of the uniform distribution on supp(IP_n)"
  topic := "analysis of Boolean functions"
  sources := [
    { paper := ODonnell2014, theorem := "Exercise 6.7",
      locator := "arXiv:2105.10386v1, §6.6, printed p. 164" }
  ]
  theorems := [
    Cslib.BitString.abs_bias_uniformInnerProductSupport,
    Cslib.BitString.isSmallBias_uniformInnerProductSupport_iff
  ]
  scope := "For every positive m (dimension n = 2m), the uniform PMF on the nonempty support \
    {z : BitString (m + m) | fstBits z ⬝ᵥ sndBits z = true} of IP_{2m} has exact bias magnitude \
    2^(-m) / (1 - 2^(-m)) at every nonempty subset S, and hence is ε-biased if and only if \
    2^(-m) / (1 - 2^(-m)) ≤ ε."
