/-
Copyright (c) 2026 Sam McGuire, Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire, Brandon Weeks
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Probability.Coding.Bhattacharyya
import CslibFrontier.Probability.Coding.MaximumLikelihood
import CslibFrontier.Probability.Coding.Viterbi

/-!
# Bound pairwise likelihood and verify maximum likelihood Viterbi decoding
-/

register_result "memoryless-pairwise-likelihood" where
  title := "Pairwise likelihood bound for a memoryless channel"
  topic := "coding theory"
  sources := [
    { paper := Roth2006,
      theorem := "Lemma 14.4 and symmetric channel specialization",
      locator := "Ch. 14, §14.7.2, pp. 493–494, (14.42)" }
  ]
  theorems := [
    Cslib.Code.memoryless_likelihood_le_bhattacharyya,
    Cslib.Code.bhattacharyya_qarySymmetric,
    Cslib.Code.qarySymmetric_likelihood_le
  ]
  review := .agentReviewed
  reviewNote := "Independent agent pair14_source checked Roth (2006) on 2026-12-21 \
    (0 human reviews). \
    https://github.com/cslib-community/cslib-frontier/commit/fec9e3b6147b92cc2e475f48166f657db633278d"
  scope := "For finite channel outputs, the probability that a rival word ties or beats \
    the transmitted word is bounded by the product of affinities over \
    disagreements. For a q-ary symmetric channel on a finite nontrivial \
    additive group this is a power of one coefficient. The enumerator bound \
    (14.43) is `convolutional-code-error-bound`."

register_result "trellis-maximum-likelihood" where
  title := "Maximum-likelihood decoding on a trellis"
  topic := "coding theory"
  sources := [
    { paper := Roth2006,
      theorem := "Maximum-likelihood decoding by the Viterbi algorithm",
      locator := "Ch. 14, §14.3, pp. 466–469, (14.11)–(14.12) and Figure 14.10" }
  ]
  theorems := [
    Cslib.Code.Trellis.Encoder.exists_viterbi_maximum_likelihood
  ]
  review := .agentReviewed
  reviewNote := "Independent agent pair14_source checked Roth (2006) on 2026-12-21 \
    (0 human reviews). \
    https://github.com/cslib-community/cslib-frontier/commit/fec9e3b6147b92cc2e475f48166f657db633278d"
  scope := "For a memoryless channel with finite output, complete lists of states and tags \
    and a nonempty code, Viterbi maximizes likelihood among paths to accepted states. \
    Reverse order on products covers zeros and ties. No running time claim."

register_result "maximum-likelihood-union-bhattacharyya" where
  title := "Union Bhattacharyya bound for maximum-likelihood decoding"
  topic := "coding theory"
  sources := [
    { paper := Roth2006,
      theorem := "Problem 1.9, parts 1–3 and 5–7",
      locator := "Ch. 1, Problems, pp. 20–21" }
  ]
  theorems := [
    Cslib.Code.memorylessError_eq_sum_region,
    Cslib.Code.memorylessError_le_sum_region_sqrt,
    Cslib.Code.memorylessError_le_sum_bhattacharyya,
    Cslib.Code.memorylessError_le_sum_pow_hammingDist,
    Cslib.Code.memorylessError_le_card_sub_one_mul_pow
  ]
  review := .agentReviewed
  reviewNote := "An independent Claude agent compared the statements with \
    Roth (2006), pp. 20–21, \
    on 2026-12-29 (0 human reviews). \
    https://github.com/cslib-community/cslib-frontier/pull/24415#issuecomment-8201938438"
  scope := "Any finite code on a memoryless channel with finite output, for every message and \
    every tie-breaking rule. Part 2 is stated by decoding region and part 3 as a product over \
    the coordinates that differ. The distance forms take an upper bound on the affinity of \
    distinct input symbols, which includes binary-input and q-ary symmetric channels."

register_result "maximum-likelihood-decoding-criteria" where
  title := "Maximum likelihood as nearest-codeword and log-likelihood decoding"
  topic := "coding theory"
  sources := [
    { paper := Roth2006,
      theorem := "Example 1.6 and Problems 1.7 and 1.8",
      locator := "Ch. 1, pp. 8–9 and 19–20" }
  ]
  theorems := [
    Cslib.BitString.IsNearestDecoder.isMaximumLikelihoodDecoder,
    Cslib.Code.isMaximumLikelihoodDecoder_qarySymmetric_iff,
    Cslib.Code.isMaximumLikelihoodDecoder_iff_logLikelihoodRatio
  ]
  review := .agentReviewed
  reviewNote := "An independent Claude agent compared the statements with \
    Roth (2006), pp. 8–9 and 19–20, \
    on 2026-12-29 (0 human reviews). \
    https://github.com/cslib-community/cslib-frontier/pull/24415#issuecomment-8201938438"
  scope := "The equivalence on the q-ary symmetric channel needs 0 < p < 1 - 1/q. Example 1.6 \
    prints p < 1/2, which fails at p = 0. The log-likelihood criterion needs positive \
    transition probabilities and a finite output alphabet."
