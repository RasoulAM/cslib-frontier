/-
Copyright (c) 2026 Pierre Tholoniat. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Tholoniat
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Privacy.DifferentialPrivacy.FiniteHistograms

/-!
# Collected results: finite-range histograms and sparse-histogram lower bounds
-/

register_result "balcer-vadhan-2018-finite-histograms" where
  title := "Bounded geometric mechanism, generic histogram composition, and sparse-histogram \
    per-query lower bounds"
  topic := "differential privacy"
  sources := [
    { paper := BalcerVadhan2018,
      theorem := "Lemma 2.3, Lemma 3.2 Part (i), Theorem 4.6, Theorem 5.2 Parts (i)–(iii), and \
        Theorems 7.1–7.2 (Theorem 1.5)",
      locator := "arXiv:1709.05396v3 (Dec 24, 2018 / Jan 17, 2019), §1 p. 5, §2.1 p. 7, \
        §3 p. 12, §4 pp. 13–15, §5.1 pp. 21–23, §7 pp. 39–40" }
  ]
  theorems := [
    Cslib.Privacy.DifferentiallyPrivate.mix_of_closeTo,
    Cslib.Privacy.differentiallyPrivate_boundedGeometric,
    Cslib.Privacy.boundedGeometric_accuracy_ge,
    Cslib.Privacy.differentiallyPrivate_basicHistogram,
    Cslib.Privacy.basicHistogram_perQuery_accuracy,
    Cslib.Privacy.basicHistogram_simultaneous_accuracy,
    Cslib.Privacy.differentiallyPrivate_boundedGeometricHistogram,
    Cslib.Privacy.boundedGeometricHistogram_perQuery_accuracy,
    Cslib.Privacy.boundedGeometricHistogram_simultaneous_accuracy,
    Cslib.Privacy.perQuery_error_lowerBound_approx,
    Cslib.Privacy.simultaneous_error_lowerBound_approx,
    Cslib.Privacy.sparseHistogram_perQuery_lowerBound,
    Cslib.Privacy.sparseHistogram_perQuery_lowerBound_pure
  ]
  corollaries := [
    Cslib.Privacy.closeTo_mix_of_closeTo,
    Cslib.Privacy.differentiallyPrivate_countAdjacent_iff_bool,
    Cslib.Privacy.DifferentiallyPrivate.comp_rowCount_bin,
    Cslib.Privacy.boundedGeometric_apply_zero,
    Cslib.Privacy.boundedGeometric_apply_of_pos_of_lt,
    Cslib.Privacy.boundedGeometric_apply_self,
    Cslib.Privacy.boundedGeometric_accuracy,
    Cslib.Privacy.basicHistogram_simultaneous_accuracy_union,
    Cslib.Privacy.mem_support_boundedGeometricHistogram_le,
    Cslib.Privacy.DifferentiallyPrivate.hammingDist_le_balcerVadhan,
    Cslib.Privacy.perQuery_error_lowerBound_pure,
    Cslib.Privacy.simultaneous_error_lowerBound_pure,
    Cslib.Privacy.sparseHistogram_perQuery_exp_bound,
    Cslib.Privacy.sparseHistogram_perQuery_lowerBound_pure_combined
  ]
  review := .agentReviewed
  reviewNote := "6-point primary-source check (SOURCE PASS; separate-context agent check, not \
    human review) by tholop-source-balcer-vadhan-finite-histograms at commit \
    72fa17a2981b61aab9cb378a8f08604aee81920f (meaning hash 6095fb14d79c49e9; delta-verified from \
    459cd5ff019ff38aff5c9dd72aeb1ddc27a88ccc; full 6-point report recorded in \
    https://github.com/cslib-community/cslib-frontier/pull/24718): verified BalcerVadhan2018 \
    (arXiv:1709.05396v3, December 24, 2018 / posted January 17, 2019, 51 pp., SHA-256 \
    f650d58505d8f15803831afec0eb0b491ab4363f107af0073d1d16f00b7559a8), §1 Theorem 1.5 (p. 5), \
    §2.1 Lemma 2.3 (p. 7), §3 Algorithm 3.1 and Lemma 3.2 Part (i) eq. (1) (p. 12), §4 Definition \
    4.1, Lemma 4.4, Algorithm 4.5, and Theorem 4.6 (pp. 13–15), §5.1 Algorithm 5.1, Theorem 5.2 \
    Parts (i)–(iii), and Figure 3 row 1 (pp. 21–23), and §7 Theorems 7.1–7.2 (pp. 39–40), \
    including the p. 40 m = ⌈2 a⌉ / h_x ≥ a slip at a = 0; ITCS 2018 LIPIcs pagination \
    uninspected locally."
  scope := "Distributional (PMF-level) formalization of BalcerVadhan2018 §§3–5 and §7 without \
    Word-RAM running-time bounds. Covers: (1) pure (ε, 0)-DP recovery by mixing a δ-close \
    mechanism with a background distribution of minimum point mass pmin at weight γ (Lemma 3.2 \
    Part (i), eq. (1), p. 12; Part (ii) runtime omitted); (2) counting-query privacy equivalence \
    (Definition 4.1, Lemma 4.4) and the Bounded (Clamped) Geometric Mechanism on {0, ..., n} \
    with exact boundary/interior masses, (ε / 2, 0)-DP, and (⌈(2 / ε) log (1 / β)⌉, β)-accuracy \
    (Algorithm 4.5, Theorem 4.6, pp. 13–15; also matching GhoshRoughgardenSundararajan2012); \
    (3) generic independent coordinatewise BasicHistogram composition on any fixed A : Finset X \
    giving (ε, 0)-DP under HammingAdjacent, (a, β)-per-query accuracy, and \
    (a, 1 - (1 - β) ^ |A|)-simultaneous accuracy (Theorem 5.2 Parts (i)–(iii), pp. 21–22; \
    Part (iv) runtime omitted), instantiated with boundedGeometric over X (Figure 3 row 1, p. 23); \
    and (4) group privacy (Lemma 2.3, p. 7) plus per-query, simultaneous, and sparse-histogram \
    per-query error lower bounds (Theorems 7.1 and 7.2 / Theorem 1.5, pp. 39–40) stated over \
    real-valued outputs X → ℝ (strictly generalizing Histogram X = X → ℕ), making implicit \
    [Nontrivial X], 0 < n', and 0 < δ hypotheses explicit (with dedicated δ = 0 pure-DP bounds \
    omitting the δ branch) and repairing the printed m = ⌈2 a⌉ / h_x ≥ a slip at a = 0 on p. 40 \
    via m = ⌊2 a⌋₊ + 1. Rational-CDF samplers GeoSample/FastSample (Theorems 4.7, 4.10, 5.3, \
    5.6), polynomial-time sparse histograms (§6 Theorem 6.11), and (n + 1)-wise independent \
    compact histograms (§8 Theorem 8.6) remain open."
