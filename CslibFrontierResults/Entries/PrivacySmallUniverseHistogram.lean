/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Privacy.DifferentialPrivacy.Histogram

/-!
# Collected results: Histogram adjacency, packing, and De's small-universe lower bound
-/

register_result "dwork-roth-small-universe-histogram" where
  title := "Histogram adjacency, packing/marginals bounds, and small-universe lower bound"
  topic := "differential privacy"
  sources := [
    { paper := DworkRoth2014,
      theorem := "Theorem 2.2, Lemma 8.4, Theorem 8.7, and Theorem 8.8",
      locator := "Section 2.3 (Definition 2.4, p. 17; Theorem 2.2 and footnote 1, p. 20) and \
        Section 8.2 (Lemma 8.4, p. 165; Theorem 8.7, p. 166; Theorem 8.8, statement p. 167 \
        and proof pp. 167-169 of the open monograph PDF vs. FnT journal pp. 211-407)" }
  ]
  theorems := [
    Cslib.Privacy.exists_histogram_query_forall_exists_half_lt,
    Cslib.Privacy.DifferentiallyPrivate.log_two_mul_le_of_oneWayMarginals_histogram,
    Cslib.Privacy.DifferentiallyPrivate.log_two_mul_le_of_histogramL1Dist_le,
    Cslib.Privacy.DifferentiallyPrivate.histogramL1Dist_le_of_pure,
    Cslib.Privacy.DifferentiallyPrivate.histogramL1Dist_le,
    Cslib.Privacy.DifferentiallyPrivate.histogramL1Dist_le'
  ]
  corollaries := [
    Cslib.Privacy.DifferentiallyPrivate.comp_rowCount,
    Cslib.Privacy.exists_histogram_lipschitz_extension
  ]
  scope := "Over a finite data universe X, datasets are represented as histograms \
    Histogram X := X → ℕ with ℓ₁ distance histogramL1Dist h₁ h₂ = ∑ a, Nat.dist (h₁ a) (h₂ a) and \
    add/remove adjacency HistogramAdjacent h₁ h₂ := histogramL1Dist h₁ h₂ ≤ 1. Mechanisms return \
    discrete distributions PMF R. DifferentiallyPrivate.histogramL1Dist_le_of_pure gives Theorem \
    2.2's pure (k ε, 0)-group privacy at ℓ₁ distance ≤ k, DifferentiallyPrivate.histogramL1Dist_le \
    adds the library's (ε, δ) geometric-sum refinement (k ε, ∑ i < k, exp (i ε) δ), and \
    .histogramL1Dist_le' gives the footnote's k exp ((k - 1) ε) δ for 0 ≤ ε. .comp_rowCount \
    transfers HistogramAdjacent (ε, δ)-privacy through rowCount to HammingAdjacent \
    (2 ε, (1 + exp ε) δ)-privacy. Under pure (ε, 0)-privacy, \
    log_two_mul_le_of_histogramL1Dist_le (Lemma 8.4) holds on arbitrary histograms and \
    log_two_mul_le_of_oneWayMarginals_histogram (Theorem 8.7) holds for mechanisms accurate on \
    histograms of weight n. \
    exists_histogram_query_forall_exists_half_lt proves Dwork–Roth Theorem 8.8 in add/remove \
    histogram adjacency for k ≥ 2, |X| ≥ 33 (Dwork–Roth assume min (k, |X|) ≥ 400), 0 < ε ≤ 1 / 36 \
    (covering Dwork–Roth's ε ≤ 1 / 40), and min (k, |X|) / (2 ε) ≤ n, using the McShane \
    ℓ₁-Lipschitz extension exists_histogram_lipschitz_extension in place of Claim 8.9 to give \
    sensitivity ≤ 1 (in fact 1 / 2) and noise bound min (k, |X|) / (2048 ε) with probability \
    > 1 / 2 on a histogram of weight n."
  review := .agentReviewed
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review) against DworkRoth2014 \
    (https://www.cis.upenn.edu/~aaroth/Papers/privacybook.pdf, open monograph PDF, 282 pp., \
    SHA-256 599bb0add9a0, Section 2.3 pp. 17 and 20, Section 8.2 pp. 165-169, Def. 2.4, Thm. 2.2 \
    and footnote 1, Lemma 8.4, Thm. 8.7, Thm. 8.8): verified all statements and locators match \
    the open monograph PDF."
