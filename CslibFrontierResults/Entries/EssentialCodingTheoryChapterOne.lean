/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontier.Algorithms.WordRAM.BinaryErasureDecoding
import CslibFrontier.Foundations.Data.BitString.Hamming
import CslibFrontier.Foundations.Data.Code.ElementaryBinaryCodes
import CslibFrontier.Foundations.Data.Code.ErasureDistance
import CslibFrontier.Foundations.Data.Code.FamilyLimits
import CslibFrontier.Foundations.Data.Code.GeneratorWeight
import CslibFrontier.Foundations.Data.Code.Hamming74
import CslibFrontier.Foundations.Data.Code.HammingBound
import CslibFrontier.Foundations.Data.Code.Linear
import CslibFrontier.Foundations.Data.Code.NearestDecoding
import CslibFrontier.Foundations.Data.Code.Puncturing
import CslibFrontier.Foundations.Data.Code.SpherePacking
import CslibFrontier.GameTheory.HatGuessing
import CslibFrontierResults.Registry

/-!
# Results from the first chapter of Essential Coding Theory

The chapter audit in `results/guruswami-rudra-sudan-2025.md` maps the definitions, algorithms,
theorems, and exercises individually, including corrections to the printed statements.
-/

register_result "grs-worst-case-distance-thresholds" where
  title := "Distance thresholds for errors and erasures"
  topic := "coding theory"
  sources := [
    { paper := GuruswamiRudraSudan2025, theorem := "Proposition 1.4.2, Remark 1.4.3, and \
        Exercises 1.1 (forward implication), 1.3 and 1.6",
      locator := "§1.4, pp. 13–15 and §1.9, p. 24" }]
  theorems := [
    Cslib.Code.correctsErrors_iff,
    Cslib.Code.detectsErrors_iff,
    Cslib.Code.correctsErasures_iff,
    Cslib.Code.correctsErrors_exactly_iff,
    Cslib.Code.CorrectsErrors.detectsErrors,
    Cslib.Code.not_correctsErrors_card]
  review := .agentReviewed
  reviewNote := "Independent Codex agent source_review checked the August 26, 2025 draft and the \
    Lean statements. The six-point records are at \
    https://github.com/cslib-community/cslib-frontier/pull/23413."
  scope := "Correction of t substitutions requires distance greater than 2t. Detection of t \
    substitutions and correction of t erasures require distance greater than t. The Lean \
    equivalences give distance lower bounds, and the exact-distance corollary uses \
    maximality of the correction budget. Correction uses a total decoder with codewords \
    as messages. Correction implies detection. A code with two distinct words cannot \
    correct a budget equal to its block length. In Exercise 1.6, exact distance uses the \
    maximal correction budget."

register_result "grs-repetition-parity" where
  title := "Decoding binary repetition and detecting errors by parity"
  topic := "coding theory"
  sources := [
    { paper := GuruswamiRudraSudan2025, theorem := "Propositions 1.3.9 and 1.3.10, \
        Algorithm 1.3.1, example rates and blockwise noise, Equations (1.2) and (1.3), \
        and Exercises 1.1 (converse) and 1.13",
      locator := "§§1.2–1.3.1, pp. 6–7 and 10–12, and §1.9, pp. 24–25" }]
  theorems := [
    Cslib.Code.repetitionDecodeThree_eq,
    Cslib.Code.parityDetector_eq_true_iff,
    Cslib.Code.rate_range_parityEncode,
    Cslib.Code.rate_range_repetitionEncode,
    Cslib.Code.repetitionDecodeThree_eq_of_block,
    Cslib.Code.parityDetector_eq_true_iff_mem_range,
    Cslib.Code.parityCode_detectsErrors_one,
    Cslib.Code.parityEncode_apply,
    Cslib.Code.repetitionEncode_apply]
  review := .agentReviewed
  reviewNote := "Independent Codex agent source_review checked the August 26, 2025 draft and the \
    Lean statements. The six-point records are at \
    https://github.com/cslib-community/cslib-frontier/pull/23413."
  scope := "The three-copy encoder repeats each message bit in its own row. Row-wise majority \
    recovers the message from one substitution. A parity check on a word transmitted \
    with even parity accepts exactly when the number of flipped bits is even. The parity \
    and repetition rates are n/(n+1) and 1/r. The same majority decoder handles one \
    error in every row. The parity detector accepts exactly the parity code, which \
    detects one substitution but cannot correct one. The encoder formulas identify the \
    corresponding linear maps for Exercise 1.13."

register_result "grs-systematic-hamming-743" where
  title := "The systematic seven-bit Hamming code"
  topic := "coding theory"
  sources := [
    { paper := GuruswamiRudraSudan2025, theorem := "Proposition 1.5.2, seven-bit \
        optimality and perfection, and Exercises 1.9–1.11",
      locator := "§1.5, pp. 16–17, §§1.6–1.7, pp. 20 and 22, and §1.9, p. 25" }]
  theorems := [
    Cslib.Code.minDist_range_hamming74Encode,
    Cslib.Code.dimension_le_hamming74,
    Cslib.Code.existsUnique_hamming74_hammingDist_le_one,
    Cslib.Code.exists_alternative_hamming74,
    Cslib.Code.two_le_hammingNorm_hamming74Parity,
    Cslib.Code.one_le_hammingNorm_hamming74Parity]
  corollaries := [Cslib.Code.card_range_hamming74Encode]
  review := .agentReviewed
  reviewNote := "Independent Codex agents source_review and grs_exercise_source checked the August \
    26, 2025 draft and the Lean statements. The six-point records are at \
    https://github.com/cslib-community/cslib-frontier/pull/23413."
  scope := "The encoder sends four message bits followed by the three printed parity checks. Its \
    image has sixteen words and minimum distance exactly three. It meets the binary \
    Hamming bound at length seven and covers each received word exactly once at radius \
    one. A translate gives the alternate code. The weight-one and weight-two message \
    checks count satisfied output weight independently of the order of the parity bits."

register_result "grs-logarithmic-hamming-bound" where
  title := "Hamming sphere-packing bound in dimension form"
  topic := "coding theory"
  sources := [
    { paper := GuruswamiRudraSudan2025, theorem := "Theorems 1.6.2 and 1.7.2",
      locator := "§§1.6–1.7, pp. 19 and 21" }]
  theorems := [
    Cslib.Code.dimension_le_sub_logb_hammingVolume,
    Cslib.Code.dimension_le_sub_logb_of_three_le_minDist]
  review := .agentReviewed
  reviewNote := "Independent Codex agent source_review checked the August 26, 2025 draft \
    and the Lean statements at 79e45d4420. The six-point record is in the pull request \
    description at https://github.com/cslib-community/cslib-frontier/pull/23413."
  scope := "For a nonempty code over a finite alphabet of size at least two, the base-alphabet \
    logarithm of the number of codewords is at most the block length minus the logarithm \
    of the ball volume at radius floor((d-1)/2), for any positive lower bound d on \
    distance."

register_result "grs-hamming-family-limits" where
  title := "Limiting rate and relative distance of binary Hamming codes"
  topic := "coding theory"
  sources := [
    { paper := GuruswamiRudraSudan2025, theorem := "Binary Hamming family after Definition 1.8.1",
      locator := "§1.8, pp. 22–23" }]
  theorems := [Cslib.Code.hammingCode_hasAsymptoticParameters]
  review := .agentReviewed
  reviewNote := "Independent Codex agent source_review checked the August 26, 2025 draft \
    and the Lean statements at 79e45d4420. The six-point record is in the pull request \
    description at https://github.com/cslib-community/cslib-frontier/pull/23413."
  scope := "The full binary Hamming codes, indexed starting at length three, have strictly \
    increasing block lengths, limiting rate one and limiting relative distance zero."

register_result "grs-binary-hat-guessing" where
  title := "Optimal binary hat guessing at Hamming lengths"
  topic := "coding theory"
  sources := [
    { paper := GuruswamiRudraSudan2025, theorem := "Exercise 1.18",
      locator := "§1.9, pp. 25–26" }]
  theorems := [
    Cslib.HatGuessing.exists_half_le_probability,
    Cslib.HatGuessing.exists_strategy_iff_exists_graph,
    Cslib.HatGuessing.probability_winningSink_le,
    Cslib.HatGuessing.exists_probability_eq_of_hamming_length]
  review := .agentReviewed
  reviewNote := "Independent Codex agent source_review checked the August 26, 2025 draft \
    and the Lean statements at 79e45d4420. The six-point record is in the pull request \
    description at https://github.com/cslib-community/cslib-frontier/pull/23413."
  scope := "For independent fair hats, a strategy uses only the other players’ bits. The \
    achievable probabilities equal the sink probabilities of directed subgraphs of the \
    hypercube. One fixed player can attain one half. Every strategy wins with \
    probability at most n/(n+1), and the Hamming code attains this at lengths n = 2^m - \
    1."

register_result "grs-binary-errors-and-erasures" where
  title := "Binary errors-and-erasures decoding via two fillings"
  topic := "coding theory"
  sources := [
    { paper := GuruswamiRudraSudan2025, theorem := "Exercise 1.8(2)",
      locator := "§1.9, p. 25" }]
  theorems := [Cslib.WordRAM.BinaryErasureDecoding.program_exec_decode]
  corollaries := [
    Cslib.Code.eq_of_errors_and_erasures_lt_minDist,
    Cslib.WordRAM.BinaryErasureDecoding.program_exec]
  review := .agentReviewed
  reviewNote := "Independent Codex agent source_review checked the August 26, 2025 draft \
    and the Lean statements at 79e45d4420. The six-point record is in the pull request \
    description at https://github.com/cslib-community/cslib-frontier/pull/23413."
  scope := "The received symbols use one machine word each. The same errors-only decoder \
    handles both fillings of the erased positions, with a separate output buffer. If twice \
    the error budget plus the erasure count is less than distance, the wrapper returns the \
    transmitted codeword. For positive block length and sufficient word width, the total \
    run uses at most 51 times the supplied decoder's instruction bound."

register_result "grs-naive-nearest-decoding" where
  title := "Finite scan for nearest-codeword decoding"
  topic := "coding theory"
  sources := [
    { paper := GuruswamiRudraSudan2025, theorem := "Algorithm 1.4.1",
      locator := "§1.4, p. 14" }]
  theorems := [
    Cslib.BitString.isNearestDecoder_list_minOn]
  review := .agentReviewed
  reviewNote := "Independent Codex agent source_review checked the August 26, 2025 draft. The \
    chapter source-check record is at \
    https://github.com/cslib-community/cslib-frontier/pull/23413."
  scope := "The nonempty message list enumerates the finite code in scan order. The executable \
    list minimum retains the first message that attains the minimum distance. Its \
    encoding is the codeword returned by the scan."

register_result "grs-finite-code-parameters" where
  title := "Rate and distance parameters of finite codes"
  topic := "coding theory"
  sources := [
    { paper := GuruswamiRudraSudan2025, theorem := "Rate bound after Definition 1.2.4 and \
        Proposition 1.5.4",
      locator := "§1.2, p. 7 and §1.5, p. 18" }]
  theorems := [
    Cslib.Code.dimension_le_length,
    Cslib.Code.rate_le_one,
    Cslib.Code.minDist_eq_iInf_hammingNorm]
  review := .agentReviewed
  reviewNote := "Independent Codex agent source_review checked the August 26, 2025 draft. The \
    chapter source-check record is at \
    https://github.com/cslib-community/cslib-frontier/pull/23413."
  scope := "Dimension is at most block length and rate at most one over a finite alphabet of \
    size at least two. For binary linear codes, the minimum distance is the least weight \
    of a nonzero codeword, with infinite distance for the zero code. The Lean identity for \
    minimum weight also works over arbitrary rings with the stated module structure."

register_result "grs-radius-one-and-perfect-packing" where
  title := "Radius-one ball sizes and perfect packings"
  topic := "coding theory"
  sources := [
    { paper := GuruswamiRudraSudan2025, theorem := "Equation (1.13), the packing \
        characterization after Definition 1.7.3, and Exercise 1.16",
      locator := "§1.6, p. 19, §1.7, p. 22, and §1.9, p. 25" }]
  theorems := [
    Cslib.Code.card_filter_hammingDist_le_one,
    Cslib.Code.card_mul_card_filter_hammingDist_le_eq_prod_iff]
  review := .agentReviewed
  reviewNote := "Independent Codex agent source_review checked the August 26, 2025 draft. The \
    chapter source-check record is at \
    https://github.com/cslib-community/cslib-frontier/pull/23413."
  scope := "At alphabet size two the radius-one ball has n + 1 words. When minimum distance \
    exceeds twice the radius, equality in sphere packing holds exactly when the balls \
    cover. The Lean statements also allow general alphabet sizes."

register_result "grs-binary-distance-weight" where
  title := "Binary Hamming distance as the weight of the sum"
  topic := "coding theory"
  sources := [
    { paper := GuruswamiRudraSudan2025, theorem := "Exercise 1.12",
      locator := "§1.9, p. 25" }]
  theorems := [Cslib.BitString.hammingDist_eq_hammingNorm_add]
  review := .agentReviewed
  reviewNote := "Independent Codex agent source_review checked the August 26, 2025 draft. \
    The chapter source-check record is at \
    https://github.com/cslib-community/cslib-frontier/pull/23413."
  scope := "Two binary words differ at exactly the positions where their Boolean-ring sum is one."

register_result "grs-binary-parity-extension" where
  title := "Binary parity extension at odd minimum distance"
  topic := "coding theory"
  sources := [
    { paper := GuruswamiRudraSudan2025, theorem := "Exercise 1.7(2)",
      locator := "§1.9, pp. 24–25" }]
  theorems := [
    Cslib.Code.card_eq_and_minDist_image_parityComplete]
  review := .agentReviewed
  reviewNote := "Independent Codex agent grs_exercise_source checked the August 26, 2025 \
    draft. The chapter source-check record is at \
    https://github.com/cslib-community/cslib-frontier/pull/23413."
  scope := "Appending the parity of each word preserves code size and changes odd minimum \
    distance d to exactly d + 1."

register_result "grs-puncturing-exact-distance" where
  title := "Size-preserving puncturing from distance at least two"
  topic := "coding theory"
  original := true
  sources := [
    { paper := GuruswamiRudraSudan2025, theorem := "Exercise 1.7(1), corrected variant",
      locator := "§1.9, pp. 24–25" }]
  theorems := [
    Cslib.Code.exists_card_eq_minDist_puncture]
  review := .agentReviewed
  reviewNote := "Independent Codex agent grs_exercise_source checked the August 26, 2025 \
    draft. The chapter source-check record is at \
    https://github.com/cslib-community/cslib-frontier/pull/23413."
  scope := "Deleting a coordinate on which a closest pair differs preserves cardinality and \
    reduces the minimum distance by exactly one when the original distance is at least \
    two. That qualification excludes the full binary length-one counterexample."

register_result "grs-binary-generator-rows-and-coordinates" where
  title := "Weights and coordinates of binary linear codes"
  topic := "coding theory"
  sources := [
    { paper := GuruswamiRudraSudan2025, theorem := "Exercises 1.14 and 1.15",
      locator := "§1.9, p. 25" }]
  theorems := [
    Cslib.Code.mul_le_card_generator_entries,
    Cslib.Code.coordinate_eq_false_or_balanced]
  review := .agentReviewed
  reviewNote := "Independent Codex agent grs_exercise_source checked the August 26, 2025 \
    draft. The chapter source-check record is at \
    https://github.com/cslib-community/cslib-frontier/pull/23413."
  scope := "Each row of a full-row-rank binary generator matrix is a nonzero codeword, yielding \
    at least kd ones. In a binary linear code, any fixed coordinate is zero on every \
    word or takes each bit on half the codewords."

register_result "grs-no-radius-one-perfect-binary-length-four" where
  title := "No radius-one perfect binary code of length four"
  topic := "coding theory"
  original := true
  sources := [
    { paper := GuruswamiRudraSudan2025, theorem := "Exercise 1.17, positive-radius variant",
      locator := "§1.9, p. 25" }]
  theorems := [
    Cslib.Code.not_perfect_radius_one_length_four]
  review := .agentReviewed
  reviewNote := "Independent Codex agent grs_exercise_source checked the August 26, 2025 \
    draft. The chapter source-check record is at \
    https://github.com/cslib-community/cslib-frontier/pull/23413."
  scope := "A binary length-four code of distance at least three cannot cover all words at \
    radius one. At radius zero the full binary space meets the packing bound."
