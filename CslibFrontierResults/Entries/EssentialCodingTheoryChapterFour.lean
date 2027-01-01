/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontier.Computability.PolyTime.Code.ConditionalGenerator
import CslibFrontier.Computability.PolyTime.Code.Gilbert
import CslibFrontier.Computability.PolyTime.Code.ToeplitzSearch
import CslibFrontier.Foundations.Combinatorics.SimpleGraph.IndependentCover
import CslibFrontier.Foundations.Data.Code.AsymptoticBounds
import CslibFrontier.Foundations.Data.Code.ConditionalGenerator
import CslibFrontier.Foundations.Data.Code.Griesmer
import CslibFrontier.Foundations.Data.Code.GriesmerReedMuller
import CslibFrontier.Foundations.Data.Code.HammingBound
import CslibFrontier.Foundations.Data.Code.HammingTriangles
import CslibFrontier.Foundations.Data.Code.Plotkin
import CslibFrontier.Foundations.Data.Code.Puncturing
import CslibFrontier.Foundations.Data.Code.RandomKernels
import CslibFrontier.Foundations.Data.Code.RandomLinear
import CslibFrontier.Foundations.Data.Code.RandomNonlinear
import CslibFrontier.Foundations.Data.Code.SimplexEmbedding
import CslibFrontier.Foundations.Data.Code.Singleton
import CslibFrontier.Foundations.Geometry.Euclidean.Angle.Cap
import CslibFrontier.Foundations.Geometry.Euclidean.Obtuse
import CslibFrontier.Probability.SmallBias.Random
import CslibFrontierResults.Registry

/-!
# Essential Coding Theory, Chapter 4

See `results/guruswami-rudra-sudan-2025.md` for the finite results and exercises.
-/

register_result "grs-asymptotic-upper-bounds" where
  title := "Hamming, Singleton and Plotkin bounds for convergent code families"
  topic := "coding theory"
  sources := [
    { paper := GuruswamiRudraSudan2025,
      theorem := "Proposition 4.1.1, Theorem 4.3.1, Corollary 4.4.2 and Exercise 4.1",
      locator := "pp. 74, 79, 81, 88" }]
  theorems := [Cslib.Code.eventually_rate_lt_of_tendsto_relativeMinDist,
    Cslib.Code.HasAsymptoticParameters.hamming_bound,
    Cslib.Code.HasAsymptoticParameters.singleton_bound,
    Cslib.Code.HasAsymptoticParameters.plotkin_bound]
  review := .agentReviewed
  reviewNote := "Independent Codex agent ch4_primary_passages checked the August 26, 2025 \
    draft at 662c0fab84. \
    https://github.com/cslib-community/cslib-frontier/pull/25186#issuecomment-8266675552"
  scope := "Nontrivial codes with strictly growing lengths and convergent parameters. \
    The rate cutoff needs only distance convergence. Singleton allows varying alphabets. \
    Corollary 4.4.2 assumes δ ≤ 1 − 1/q. The regime above that threshold is excluded."

register_result "grs-gilbert-varshamov-families" where
  title := "Gilbert–Varshamov families over finite alphabets and finite fields"
  topic := "coding theory"
  sources := [
    { paper := GuruswamiRudraSudan2025, theorem := "Theorem 4.2.1 and Lemma 4.2.2, existence",
      locator := "§4.2, pp. 75, 77" }]
  theorems := [Cslib.Code.exists_gilbertGreedy_family,
    Cslib.Code.exists_linearCode_family_of_entropy]
  review := .agentReviewed
  reviewNote := "Independent Codex agent ch4_primary_passages checked the August 26, 2025 \
    draft at 662c0fab84. \
    https://github.com/cslib-community/cslib-frontier/pull/25186#issuecomment-8266675552"
  scope := "Greedy families attain the target distance up to and including 1 − 1/q. \
    Linear families take a field of order q and a target strictly below 1 − 1/q. \
    Both constructions pass to convergent subsequences."

register_result "grs-random-generator" where
  title := "Strict Gilbert–Varshamov probability bound for uniform generator matrices"
  topic := "coding theory"
  sources := [
    { paper := GuruswamiRudraSudan2025, theorem := "Theorem 4.2.1, random matrices",
      locator := "§4.2, pp. 75, 77" }]
  theorems := [Cslib.Code.one_sub_rpow_lt_card_filter_le_hammingDist]
  review := .agentReviewed
  reviewNote := "Independent Codex agent ch4_primary_passages checked the August 26, 2025 \
    draft at 662c0fab84. \
    https://github.com/cslib-community/cslib-frontier/pull/25186#issuecomment-8266675552"
  scope := "Use integral dimension k, slack t = εn and distance floor(δn) + 1. \
    Separation of distinct messages implies injectivity, \
    including when δ = 0. For k = 0 the separation condition is vacuous."

register_result "grs-geometric-lemma" where
  title := "At most twice the dimension many pairwise obtuse vectors"
  topic := "coding theory"
  sources := [
    { paper := GuruswamiRudraSudan2025, theorem := "Lemma 4.4.3 and Exercise 4.15",
      locator := "pp. 83, 91" }]
  theorems := [Cslib.ForMathlib.InnerProductGeometry.card_le_two_mul_finrank_of_inner_nonpos,
    Cslib.ForMathlib.InnerProductGeometry.exists_signed_unit_vectors]
  corollaries := [Cslib.ForMathlib.InnerProductGeometry.card_mul_sq_sub_le_of_le_inner]
  review := .agentReviewed
  reviewNote := "Independent Codex agent ch4_primary_passages checked the August 26, 2025 \
    draft at 662c0fab84. \
    https://github.com/cslib-community/cslib-frontier/pull/25186#issuecomment-8266675552"
  scope := "Nonzero vectors with pairwise nonpositive inner products in finite real dimension. \
    The cap estimate at center zero gives part 2, as shown in the chapter tests."

register_result "grs-geometric-plotkin" where
  title := "A simplex embedding and the geometric Plotkin bound"
  topic := "coding theory"
  sources := [
    { paper := GuruswamiRudraSudan2025, theorem := "Lemma 4.4.4 and Exercises 4.13, 4.14, 4.16",
      locator := "pp. 83, 91" }]
  theorems := [Cslib.Code.exists_unit_simplex, Cslib.Code.exists_inner_eq_one_sub_hammingDist,
    Cslib.Code.card_le_two_mul_of_hammingDist]
  corollaries := [Cslib.Code.finrank_reedMuller_firstOrder,
    Cslib.Code.minDist_reedMuller_firstOrder]
  review := .agentReviewed
  reviewNote := "Independent Codex agent ch4_primary_passages checked the August 26, 2025 \
    draft at 662c0fab84. \
    https://github.com/cslib-community/cslib-frontier/pull/25186#issuecomment-8266675552"
  scope := "The centered simplex uses q − 1 dimensions per coordinate."

register_result "grs-greedy-packing" where
  title := "Greedy packing by separation and covering"
  topic := "coding theory"
  sources := [
    { paper := GuruswamiRudraSudan2025, theorem := "Algorithm 4.2.1 and Lemma 4.2.2",
      locator := "pp. 75–77" }]
  theorems := [Cslib.Code.gilbertGreedy_spec,
    Cslib.Code.exists_le_minDist_and_pow_le_card_mul_sum_choose]
  corollaries := [Cslib.Code.gilbertGreedy_rate]
  review := .agentReviewed
  reviewNote := "Independent Codex agent ch4_primary_passages checked the August 26, 2025 \
    draft at 662c0fab84. \
    https://github.com/cslib-community/cslib-frontier/pull/25186#issuecomment-8266675552"
  scope := "Scan in reverse list order. The rate estimate assumes a complete \
    enumeration."

register_result "grs-greedy-machine" where
  title := "Machine implementation of Gilbert packing"
  topic := "coding theory"
  sources := [
    { paper := GuruswamiRudraSudan2025, theorem := "Algorithm 4.2.1",
      locator := "pp. 75–76" }]
  theorems := [Cslib.Code.gilbertGreedy_computableInO]
  review := .agentReviewed
  reviewNote := "Independent Codex agent ch4_primary_passages checked the August 26, 2025 \
    draft at 662c0fab84. \
    https://github.com/cslib-community/cslib-frontier/pull/25186#issuecomment-8266675552"
  scope := "Unary block length and radius. The machine writes a list representing the \
    greedy code over a fixed alphabet."

register_result "grs-finite-singleton" where
  title := "Singleton by coordinate restriction"
  topic := "coding theory"
  sources := [
    { paper := GuruswamiRudraSudan2025, theorem := "Theorem 4.3.1 and Exercises 4.11–4.12",
      locator := "pp. 79, 91" }]
  theorems := [Cslib.Code.injOn_restrict_of_card_lt_add,
    Cslib.Code.card_le_pow_of_le_minDist]
  corollaries := [Cslib.Code.exists_card_eq_minDist_puncture]
  review := .agentReviewed
  reviewNote := "Independent Codex agent ch4_primary_passages checked the August 26, 2025 \
    draft at 662c0fab84. \
    https://github.com/cslib-community/cslib-frontier/pull/25186#issuecomment-8266675552"
  scope := "The chapter examples also iterate the exact one-coordinate puncturing \
    theorem."

register_result "grs-finite-plotkin" where
  title := "Counting pairwise distances"
  topic := "coding theory"
  sources := [
    { paper := GuruswamiRudraSudan2025, theorem := "Theorem 4.4.1 and Exercise 4.17",
      locator := "pp. 81, 92" }]
  theorems := [Cslib.Code.card_mul_card_sub_one_mul_le_sum_sum_hammingDist,
    Cslib.Code.card_mul_sum_sum_hammingDist_add_le,
    Cslib.Code.card_mul_sub_le_of_le_minDist,
    Cslib.Code.card_le_mul_of_le_minDist_of_mul_eq]
  review := .agentReviewed
  reviewNote := "Independent Codex agent ch4_primary_passages checked the August 26, 2025 \
    draft at 662c0fab84. \
    https://github.com/cslib-community/cslib-frontier/pull/25186#issuecomment-8266675552"
  scope := "The threshold estimate qn improves the printed 2qn. The strict regime is \
    stated with the denominator cleared."

register_result "grs-random-checks" where
  title := "Uniform check matrices and simultaneous dual distance"
  topic := "coding theory"
  sources := [
    { paper := GuruswamiRudraSudan2025, theorem := "Exercises 4.2 and 4.4",
      locator := "p. 88" }]
  theorems := [Cslib.Code.card_bad_parityCheck_lt,
    Cslib.Code.card_bad_linearCode_or_dual_le,
    Cslib.Code.pow_mul_ball_le_pow]
  review := .agentReviewed
  reviewNote := "Independent Codex agent ch4_primary_passages checked the August 26, 2025 \
    draft at 662c0fab84. \
    https://github.com/cslib-community/cslib-frontier/pull/25186#issuecomment-8266675552"
  scope := "Use t field symbols of slack. Failure is below q⁻ᵗ for a kernel and at most \
    2/qᵗ for the two distances of a uniform fixed-dimension subspace."

register_result "grs-small-bias" where
  title := "Small-bias spaces by random sampling"
  topic := "coding theory"
  sources := [
    { paper := GuruswamiRudraSudan2025, theorem := "Exercise 4.3",
      locator := "p. 88" }]
  theorems := [Cslib.BitString.exists_smallBias_finset]
  review := .agentReviewed
  reviewNote := "Independent Codex agent ch4_primary_passages checked the August 26, 2025 \
    draft at 662c0fab84. \
    https://github.com/cslib-community/cslib-frontier/pull/25186#issuecomment-8266675552"
  scope := "Uniform sampling on a nonempty set of at most twice ceiling(4(k+1)/ε²) words. \
    As usual the bias condition excludes the empty parity, which is constant."

register_result "grs-random-nonlinear" where
  title := "Distance threshold for a random codebook"
  topic := "coding theory"
  sources := [
    { paper := GuruswamiRudraSudan2025, theorem := "Exercise 4.5",
      locator := "p. 88" }]
  theorems := [Cslib.Code.tendsto_randomCode_exists_close,
    Cslib.Code.tendsto_randomCode_forall_far]
  review := .agentReviewed
  reviewNote := "Independent Codex agent ch4_primary_passages checked the August 26, 2025 \
    draft at 662c0fab84. \
    https://github.com/cslib-community/cslib-frontier/pull/25186#issuecomment-8266675552"
  scope := "Independent words with replacement. Collisions have distance zero. Positive \
    limiting rate and inverse entropy arguments in [0,1]."

register_result "grs-toeplitz-count" where
  title := "Uniform Toeplitz images and packing"
  topic := "coding theory"
  sources := [
    { paper := GuruswamiRudraSudan2025, theorem := "Exercises 4.6(ii–iii) and 4.7",
      locator := "pp. 88–89" }]
  theorems := [Cslib.Code.card_filter_toeplitz_mulVec,
    Cslib.Code.card_bad_toeplitz_lt,
    Cslib.Code.exists_toeplitz_weight_add]
  review := .agentReviewed
  reviewNote := "Independent Codex agent ch4_primary_passages checked the August 26, 2025 \
    draft at 662c0fab84. \
    https://github.com/cslib-community/cslib-frontier/pull/25186#issuecomment-8266675552"
  scope := "Transpose convention for generator matrices. The systematic construction \
    controls the combined weight of a message and its Toeplitz image."

register_result "grs-generator-search" where
  title := "Exhaustive and Toeplitz searches on multi-tape machines"
  topic := "coding theory"
  sources := [
    { paper := GuruswamiRudraSudan2025, theorem := "Exercises 4.6 and 4.7",
      locator := "pp. 88–89" }]
  theorems := [Cslib.Code.exhaustiveGenerator_spec,
    Cslib.Code.exhaustiveGenerator_computableInO,
    Cslib.Code.toeplitzSearch_generator,
    Cslib.Code.toeplitzSearch_parityCheck,
    Cslib.Code.toeplitzSearch_computableInO]
  review := .agentReviewed
  reviewNote := "Independent Codex agent ch4_primary_passages checked the August 26, 2025 \
    draft at 662c0fab84. \
    https://github.com/cslib-community/cslib-frontier/pull/25186#issuecomment-8266675552"
  scope := "Fixed finite field, unary parameters. The check output is the variable block T \
    of [T | I]. Time and space include the enumeration and output."

register_result "grs-conditional-generator" where
  title := "Generator columns by conditional expectation"
  topic := "coding theory"
  sources := [
    { paper := GuruswamiRudraSudan2025, theorem := "Algorithm 4.5.1 and Exercise 4.8(i–iv)",
      locator := "pp. 89–90" }]
  theorems := [Cslib.Code.lightCount_lt_one_iff,
    Cslib.Code.sum_lightCount_mul_pow,
    Cslib.Code.sum_lightCount_lt_card,
    Cslib.Code.completionScore_minimizingColumn_le,
    Cslib.Code.conditionalGenerator_gilbertVarshamov]
  review := .agentReviewed
  reviewNote := "Independent Codex agent ch4_primary_passages checked the August 26, 2025 \
    draft at 662c0fab84. \
    https://github.com/cslib-community/cslib-frontier/pull/25186#issuecomment-8266675552"
  scope := "Uniform suffix matrices with denominators cleared. At each step, minimize over \
    the next column, starting with an empty prefix."

register_result "grs-conditional-machine" where
  title := "Binary scores for conditional generator search"
  topic := "coding theory"
  sources := [
    { paper := GuruswamiRudraSudan2025, theorem := "Algorithm 4.5.1 and Exercise 4.8(v)",
      locator := "p. 90" }]
  theorems := [Cslib.Code.conditionalGenerator_computableInO]
  review := .agentReviewed
  reviewNote := "Independent Codex agent ch4_primary_passages checked the August 26, 2025 \
    draft at 662c0fab84. \
    https://github.com/cslib-community/cslib-frontier/pull/25186#issuecomment-8266675552"
  scope := "Fixed field, unary dimensions and distance. Time is polynomial in n and q^k \
    for k,d ≤ n, including the output."

register_result "grs-graph-packing" where
  title := "Independent sets in Hamming graphs"
  topic := "coding theory"
  sources := [
    { paper := GuruswamiRudraSudan2025, theorem := "Exercise 4.9",
      locator := "p. 90" }]
  theorems := [Cslib.Code.le_minDist_of_isIndepSet_hammingGraph,
    Cslib.Code.degree_hammingGraph_add_one]
  corollaries := [Cslib.ForMathlib.SimpleGraph.card_le_sum_degree_add_one]
  review := .agentReviewed
  reviewNote := "Independent Codex agent ch4_primary_passages checked the August 26, 2025 \
    draft at 662c0fab84. \
    https://github.com/cslib-community/cslib-frontier/pull/25186#issuecomment-8266675552"
  scope := "The chapter examples combine the closed neighborhood count with the \
    independence bound for arbitrary graphs."

register_result "grs-sparse-triangles" where
  title := "Binary packing from a sparse-triangle independence bound"
  topic := "coding theory"
  sources := [
    { paper := GuruswamiRudraSudan2025, theorem := "Exercise 4.10",
      locator := "pp. 90–91" }]
  theorems := [Cslib.Code.card_triangles_hammingGraph_le,
    Cslib.Code.eventually_card_triangles_hammingGraph_le,
    Cslib.Code.exists_binary_code_of_sparse_triangles]
  corollaries := [Cslib.ForMathlib.SimpleGraph.card_triangles_le_card_mul_maxDegree_sq]
  review := .agentReviewed
  reviewNote := "Independent Codex agent ch4_primary_passages checked the August 26, 2025 \
    draft at 662c0fab84. \
    https://github.com/cslib-community/cslib-frontier/pull/25186#issuecomment-8266675552"
  scope := "Lengths 5k and distance k. Part (iv) assumes the general graph theorem \
    explicitly granted in the exercise."

register_result "grs-linear-griesmer" where
  title := "Griesmer sum and the linear Plotkin and Singleton bounds"
  topic := "coding theory"
  sources := [
    { paper := GuruswamiRudraSudan2025, theorem := "Exercises 4.18–4.20",
      locator := "p. 92" }]
  theorems := [Cslib.Code.sum_ceilDiv_pow_le_card,
    Cslib.Code.plotkin_le_sum_ceilDiv_pow]
  corollaries := [Cslib.Code.add_sub_one_le_sum_ceilDiv_pow]
  review := .agentReviewed
  reviewNote := "Independent Codex agent ch4_primary_passages checked the August 26, 2025 \
    draft at 662c0fab84. \
    https://github.com/cslib-community/cslib-frontier/pull/25186#issuecomment-8266675552"
  scope := "The chapter examples combine the sum inequalities for positive dimension and \
    distance."
