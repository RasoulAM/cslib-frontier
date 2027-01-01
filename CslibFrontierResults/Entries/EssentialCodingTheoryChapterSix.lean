/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontier.Computability.PolyTime.Code.ExplicitGenerator
import CslibFrontier.Foundations.Combinatorics.SimpleGraph.CliqueCoverCapacity
import CslibFrontier.Foundations.Combinatorics.SimpleGraph.Pentagon
import CslibFrontier.Probability.BitString.BernoulliCompression
import CslibFrontier.Probability.BitString.BinarySymmetricChannel.Achievability
import CslibFrontier.Probability.BitString.BinarySymmetricChannel.StrongConverse
import CslibFrontier.Probability.BitString.BinarySymmetricChannel.Distance
import CslibFrontier.Probability.Coding.EliasProduct
import CslibFrontier.Probability.Coding.ErasureReliability
import CslibFrontier.Probability.Coding.PrefixRate
import CslibFrontier.Probability.Coding.QuadraticExponent
import CslibFrontier.Probability.Coding.SixCycleSource
import CslibFrontier.Probability.Coding.SymmetricChannelCapacity
import CslibFrontier.Probability.Coding.SyndromeCompression
import CslibFrontier.Probability.Coding.ZChannel
import CslibFrontier.Probability.Coding.ZeroError
import CslibFrontierResults.Registry

/-!
# Essential Coding Theory, Chapter 6

See `results/guruswami-rudra-sudan-2025.md` for the existing channel coding results,
endpoint corrections and remaining exercises.
-/

register_result "grs-explicit-generators" where
  title := "Polynomial-time generator access for prime-length Reed–Solomon codes"
  topic := "coding theory"
  sources := [
    { paper := GuruswamiRudraSudan2025,
      theorem := "Definitions 6.3.4–5 and Exercise 6.9",
      locator := "Chapter 6, pp. 127, 130" }]
  theorems := [
    Cslib.Code.IsStronglyExplicitGenerator.explicit,
    Cslib.Code.stronglyExplicitGenerator_powMod,
    Cslib.Code.powMod_eq_reedSolomonEncode_single]
  review := .agentReviewed
  reviewNote := "Independent Codex reviewer sixsource checked the August 26, 2025 draft. \
    See https://github.com/cslib-community/cslib-frontier/pull/25489#issuecomment-8273719261."
  scope := "Generator descriptions with natural-number entries. Binary access uses the length \
    and two indices. Full enumeration requires unary-computable dimension. The example \
    uses all residues of a prime field in order."

register_result "grs-stochastic-distance" where
  title := "Worst-case correction and necessary distance on the binary channel"
  topic := "coding theory"
  sources := [
    { paper := GuruswamiRudraSudan2025,
      theorem := "Proposition 6.4.1 and Exercise 6.5",
      locator := "Chapter 6, pp. 128–129" }]
  theorems := [
    Cslib.BitString.decodingError_le_exp_of_corrects,
    Cslib.BitString.pow_odds_le_add_decodingError,
    Cslib.BitString.eventually_hammingDist_lower_of_decodingError]
  review := .agentReviewed
  reviewNote := "Independent Codex reviewer sixsource checked the August 26, 2025 draft. \
    See https://github.com/cslib-community/cslib-frontier/pull/25489#issuecomment-8273719261."
  scope := "Per-message error bound for all lengths and nonnegative slack. The reverse \
    implication requires positive crossover below one half. The exponent uses natural \
    logarithms."

register_result "grs-symmetric-postprocessing" where
  title := "High crossover and information capacity of symmetric channels"
  topic := "coding theory"
  sources := [
    { paper := GuruswamiRudraSudan2025,
      theorem := "Exercises 6.2 and 6.6",
      locator := "Chapter 6, pp. 129" }]
  theorems := [
    Cslib.Code.exists_qarySymmetric_postprocess,
    Cslib.Code.infoCapacity_qarySymmetric]
  review := .agentReviewed
  reviewNote := "Independent Codex reviewer sixsource checked the August 26, 2025 draft. \
    See https://github.com/cslib-community/cslib-frontier/pull/25489#issuecomment-8273719261."
  scope := "Following §6.2, we correct Exercise 6.2’s printed p′ > 1 − 1/2 to p′ > 1 − 1/q. \
    Replacement yields 1 − p/(q − 1), below uniform iff p is above uniform. \
    Single-use information capacity in bits for finite nontrivial additive groups. No \
    sampler runtime or general operational coding theorem."

register_result "grs-quadratic-exponent" where
  title := "Quadratic reliability exponent for linear codes"
  topic := "coding theory"
  sources := [
    { paper := GuruswamiRudraSudan2025,
      theorem := "Exercises 6.3–4",
      locator := "Chapter 6, pp. 129" }]
  theorems := [
    Cslib.Code.exists_pos_sq_le_qaryInnerExponent,
    Cslib.Code.exists_linear_qarySymmetric_error_le_quadratic]
  review := .agentReviewed
  reviewNote := "Independent Codex reviewer sixsource checked the August 26, 2025 draft. \
    See https://github.com/cslib-community/cslib-frontier/pull/25489#issuecomment-8273719261."
  scope := "Every positive rate gap gives an error upper bound with exponent proportional to \
    its square. The constant depends only on the field size and crossover below the \
    uniform threshold. The binary case uses the field of two elements."

register_result "grs-erasure-reliability" where
  title := "Linear codes with small maximal erasure error"
  topic := "coding theory"
  sources := [
    { paper := GuruswamiRudraSudan2025,
      theorem := "Exercise 6.7(4)",
      locator := "Chapter 6, pp. 129–130" }]
  theorems := [
    Cslib.Code.exists_linear_erasure_error_le_exp]
  review := .agentReviewed
  reviewNote := "Independent Codex reviewer sixsource checked the August 26, 2025 draft. \
    See https://github.com/cslib-community/cslib-frontier/pull/25489#issuecomment-8273719261."
  scope := "Uniform exponential error bound for all lengths and rates bounded away \
    from retention, including full retention. Uses a fixed- \
    dimension subspace ensemble."

register_result "grs-z-channel" where
  title := "Information capacity of the half-flip Z-channel"
  topic := "coding theory"
  sources := [
    { paper := GuruswamiRudraSudan2025,
      theorem := "Exercise 6.8",
      locator := "Chapter 6, pp. 130" }]
  theorems := [
    Cslib.Probability.PMF.mutualInfo_halfZChannel,
    Cslib.Probability.PMF.infoCapacity_halfZChannel]
  review := .agentReviewed
  reviewNote := "Independent Codex reviewer sixsource checked the August 26, 2025 draft. \
    See https://github.com/cslib-community/cslib-frontier/pull/25489#issuecomment-8273719261."
  scope := "Single-use mutual information is maximized at input bias two fifths, giving log \
    base two of five fourths. A block coding theorem for this asymmetric channel \
    remains open."

register_result "grs-bernoulli-compression" where
  title := "Lossless Bernoulli compression"
  topic := "coding theory"
  sources := [
    { paper := GuruswamiRudraSudan2025,
      theorem := "Exercise 6.10",
      locator := "Chapter 6, pp. 130–131" }]
  theorems := [
    Cslib.BitString.exists_lossless_bernoulli_lt,
    Cslib.BitString.eventually_exists_lossless_bernoulli]
  review := .agentReviewed
  reviewNote := "Independent Codex reviewer sixsource checked the August 26, 2025 draft. \
    See https://github.com/cslib-community/cslib-frontier/pull/25489#issuecomment-8273719261."
  scope := "All-input recovery with expected length below block entropy plus one bit and every \
    rate above entropy."

register_result "grs-six-cycle" where
  title := "Entropy rate of the six-cycle source"
  topic := "coding theory"
  sources := [
    { paper := GuruswamiRudraSudan2025,
      theorem := "Exercise 6.12",
      locator := "Chapter 6, pp. 131" }]
  theorems := [
    Cslib.Probability.PMF.SixCycle.neighbor_spec,
    Cslib.Probability.PMF.SixCycle.walk_succ,
    Cslib.Probability.PMF.SixCycle.tendsto_entropy_walk]
  review := .agentReviewed
  reviewNote := "Independent Codex reviewer sixsource checked the August 26, 2025 draft. \
    See https://github.com/cslib-community/cslib-frontier/pull/25489#issuecomment-8273719261."
  scope := "From a fixed start the first label is known. Entropy per subsequent symbol tends \
    to two thirds."

register_result "grs-elias-products" where
  title := "Hamming product parameters and the two-row error bound"
  topic := "coding theory"
  sources := [
    { paper := GuruswamiRudraSudan2025,
      theorem := "Exercise 6.13",
      locator := "Chapter 6, pp. 131" }]
  theorems := [
    Cslib.Code.hamming_rate_product_lower,
    Cslib.Code.tendsto_hamming_distance_product,
    Cslib.Code.two_bad_rows_le,
    Cslib.Code.tendsto_elias_error]
  review := .agentReviewed
  reviewNote := "Independent Codex reviewer sixsource checked the August 26, 2025 draft. \
    See https://github.com/cslib-community/cslib-frontier/pull/25489#issuecomment-8273719261."
  scope := "Numerical parameter products, independent row failure bound and convergence under \
    the indicated recurrence. Instantiating these with the recursive tensor encoder \
    and decoder remains open."

register_result "grs-zero-error" where
  title := "Zero-error block codes and strong graph powers"
  topic := "coding theory"
  sources := [
    { paper := GuruswamiRudraSudan2025,
      theorem := "Exercise 6.14(1)",
      locator := "Chapter 6, pp. 131–132" }]
  theorems := [
    Cslib.Code.confusionGraph_pi,
    Cslib.Code.exists_zero_error_iff_isIndepSet,
    Cslib.Code.isGreatest_zero_error_card,
    Cslib.Code.tendsto_zero_error_rate]
  review := .agentReviewed
  reviewNote := "Independent Codex reviewer sixsource checked the August 26, 2025 draft. \
    See https://github.com/cslib-community/cslib-frontier/pull/25489#issuecomment-8273719261."
  scope := "Exact maximum cardinality and its limiting normalized logarithm for a finite \
    channel."

register_result "grs-syndrome-compression" where
  title := "Linear syndrome compression"
  topic := "coding theory"
  sources := [
    { paper := GuruswamiRudraSudan2025,
      theorem := "Exercise 6.11",
      locator := "Chapter 6, pp. 130–131" }]
  theorems := [
    Cslib.Code.exists_syndrome_compression]
  review := .agentReviewed
  reviewNote := "Independent Codex reviewer sixsource checked the August 26, 2025 draft. \
    See https://github.com/cslib-community/cslib-frontier/pull/25489#issuecomment-8273719261."
  scope := "A deterministic compressor and decompressor preserve the maximal-error upper bound \
    of an injective linear code for additive noise. Runtime remains open."

register_result "grs-six-cycle-prefix" where
  title := "Optimal prefix rate of the six-cycle source"
  topic := "coding theory"
  sources := [
    { paper := GuruswamiRudraSudan2025,
      theorem := "Exercise 6.12",
      locator := "Chapter 6, pp. 131" }]
  theorems := [
    Cslib.Probability.Coding.optimalPrefixLength_bounds,
    Cslib.Probability.Coding.tendsto_optimalPrefixLength_sixCycle]
  review := .agentReviewed
  reviewNote := "Independent Codex reviewer sixsource checked the August 26, 2025 draft. \
    See https://github.com/cslib-community/cslib-frontier/pull/25489#issuecomment-8273719261."
  scope := "The optimal expected length per subsequent symbol tends to two thirds for binary \
    prefix-free coding on the support."

register_result "grs-clique-cover-capacity" where
  title := "Clique partitions and four-cycle capacity"
  topic := "coding theory"
  sources := [
    { paper := GuruswamiRudraSudan2025,
      theorem := "Exercise 6.14(2–3)",
      locator := "Chapter 6, pp. 131–132" }]
  theorems := [
    Cslib.ForMathlib.SimpleGraph.indepNum_strongPow_le_of_colorable_compl,
    Cslib.ForMathlib.SimpleGraph.shannonCapacity_cycleGraph_four]
  review := .agentReviewed
  reviewNote := "Independent Codex reviewer sixsource checked the August 26, 2025 draft. \
    See https://github.com/cslib-community/cslib-frontier/pull/25489#issuecomment-8273719261."
  scope := "A complement coloring gives the upper bound at each length. The four-cycle has \
    graph capacity two."

register_result "grs-bsc-achievability" where
  title := "Binary symmetric channel achievability"
  topic := "coding theory"
  sources := [
    { paper := GuruswamiRudraSudan2025,
      theorem := "Theorem 6.3.1(1)",
      locator := "Chapter 6, pp. 119–120" }]
  theorems := [
    Cslib.BitString.exists_pos_forall_exists_isNearestDecoder_decodingError_le_exp]
  review := .agentReviewed
  reviewNote := "Independent Codex reviewer sixsource checked the August 26, 2025 draft. \
    See https://github.com/cslib-community/cslib-frontier/pull/25489#issuecomment-8273719261."
  scope := "Rates strictly below capacity. The code uses ceiling-rounded message bits and an \
    exponential error bound with a constant prefactor."

register_result "grs-bsc-converse" where
  title := "Strong converse above binary symmetric channel capacity"
  topic := "coding theory"
  sources := [
    { paper := GuruswamiRudraSudan2025,
      theorem := "Theorem 6.3.1(2) and Remark 6.3.2",
      locator := "Chapter 6, pp. 119–122" }]
  theorems := [
    Cslib.BitString.eventually_exists_lt_decodingError,
    Cslib.BitString.exists_pos_one_sub_two_mul_exp_le_expect_decodingError]
  review := .agentReviewed
  reviewNote := "Independent Codex reviewer sixsource checked the August 26, 2025 draft. \
    See https://github.com/cslib-community/cslib-frontier/pull/25489#issuecomment-8273719261."
  scope := "The strict gap corrects the printed zero-slack endpoint. The exponential average- \
    error result uses a fixed crossover and rate."

register_result "grs-bsc-expurgation" where
  title := "Expurgation from average error to maximal error"
  topic := "coding theory"
  sources := [
    { paper := GuruswamiRudraSudan2025,
      theorem := "Claim 6.3.3",
      locator := "Chapter 6, pp. 126–127" }]
  theorems := [
    Cslib.BitString.half_le_card_filter_error_le_twice,
    Cslib.BitString.exists_code_decodingError_le]
  review := .agentReviewed
  reviewNote := "Independent Codex reviewer sixsource checked the August 26, 2025 draft. \
    See https://github.com/cslib-community/cslib-frontier/pull/25489#issuecomment-8273719261."
  scope := "At least half of any even-sized error list lie below or at twice the mean bound, \
    equivalently a lower median bound. Applied to the union bound on individual \
    message errors."

register_result "grs-pentagon-channel" where
  title := "Five-cycle zero-error lower bound"
  topic := "coding theory"
  sources := [
    { paper := GuruswamiRudraSudan2025,
      theorem := "Exercise 6.14(4)",
      locator := "Chapter 6, pp. 131–132" }]
  theorems := [
    SimpleGraph.sqrt_five_le_shannonCapacity_cycleGraph_five]
  review := .agentReviewed
  reviewNote := "Independent Codex reviewer sixsource checked the August 26, 2025 draft. \
    See https://github.com/cslib-community/cslib-frontier/pull/25489#issuecomment-8273719261."
  scope := "The strong square contains five independent words. This yields graph capacity at \
    least the square root of five, or half a symbol per use in base five."
