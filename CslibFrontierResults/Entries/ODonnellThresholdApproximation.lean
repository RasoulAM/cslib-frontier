/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.QueryComplexity.ApproximateDegree.ThresholdApproximation
import CslibFrontier.Foundations.BooleanAnalysis.ParityPTF

/-!
# Collected results: polynomial threshold approximation by Fourier truncation
-/

register_result "odonnell-ptf-approximation" where
  title := "Low-degree polynomial threshold approximation from noise sensitivity"
  topic := "analysis of Boolean functions"
  sources := [
    { paper := ODonnell2014, theorem := "Proposition 5.6",
      locator := "arXiv:2105.10386v1, §5.1, printed p. 115" }
  ]
  theorems := [
    Cslib.BitString.exists_isPTF_hammingDist_div_le_sum,
    Cslib.BitString.exists_isPTF_hammingDist_div_le_noiseSensitivity
  ]
  scope := "For every Boolean function on a finite cube and 0 < δ ≤ 1/2, there is a PTF of \
    degree at most ⌊1/δ⌋ whose relative Hamming distance from the function is at most \
    three times its noise sensitivity at rate δ. For any natural cutoff k the error is \
    bounded by the Fourier weight above k."

register_result "odonnell-ptf-omit-parity" where
  title := "Only parity and its negation require full polynomial threshold degree"
  topic := "analysis of Boolean functions"
  sources := [
    { paper := ODonnell2014, theorem := "Exercise 5.10(b)",
      locator := "arXiv:2105.10386v1, §5.6, printed p. 135" }
  ]
  theorems := [
    Cslib.BitString.isPTFOn_compl_singleton_of_ne_parityOn,
    Cslib.BitString.isPTF_card_sub_one_of_ne_parity
  ]
  scope := "For any character χ_S, a Boolean function different from both χ_S and −χ_S \
    admits a strict threshold representation omitting the monomial S. In particular, \
    every n-bit function other than parity and its negation has PTF degree at most n−1."
