/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Foundations.BooleanAnalysis.PTFCounting

/-!
# Collected results: counting polynomial threshold functions
-/

register_result "odonnell-ptf-counting" where
  title := "Chow-parameter counting upper bound for LTFs and degree-k PTFs"
  topic := "analysis of Boolean functions"
  sources := [
    { paper := ODonnell2014,
      theorem := "Exercise 5.4",
      locator := "arXiv:2105.10386v1, §5.6, printed p. 134" }
  ]
  theorems := [
    Cslib.BitString.card_isPTFOn_le,
    Cslib.BitString.card_isPTF_le_pow_sum_choose,
    Cslib.BitString.card_isPTF_le
  ]
  scope := "Formalizes O'Donnell Exercise 5.4(a)–(b) via Chow's theorem: proves that at most \
    (2^n + 1)^#T Boolean functions are PTFs supported on T, at most (2^n + 1)^(∑_{j ≤ k} C(n, j)) \
    are degree-k PTFs, and explicitly at most 2^(n^(k+1) + n + 2) are degree-k PTFs on any finite \
    cube (giving 2^(n^2 + O(n)) for LTFs at k = 1 and 2^(n^(k+1) + O(n)) for degree-k PTFs)."
