/-
Copyright (c) 2026 Pierre Tholoniat. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Tholoniat
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Privacy.DifferentialPrivacy.BinaryTreeMechanism

/-!
# Collected results: binary-tree mechanisms for thresholds, range queries, and continual counting
-/

register_result "dp-binary-tree-mechanism" where
  title := "Pure-DP and zCDP binary-tree mechanisms for thresholds, range queries, and continual \
    counting"
  topic := "differential privacy"
  original := true
  sources := []
  theorems := [
    Cslib.Privacy.sum_dyadicNodeSum_inPrefix,
    Cslib.Privacy.sum_abs_dyadicNodeSum_le_of_histogramAdjacent,
    Cslib.Privacy.sum_sq_dyadicNodeSum_le_of_histogramAdjacent,
    Cslib.Privacy.sum_abs_dyadicNodeSum_rowCount_le_of_hammingAdjacent,
    Cslib.Privacy.sum_sq_dyadicNodeSum_rowCount_le_of_hammingAdjacent,
    Cslib.Privacy.differentiallyPrivate_discreteLaplaceBinaryTreeHistogram,
    Cslib.Privacy.differentiallyPrivate_discreteLaplaceBinaryTreeThresholds,
    Cslib.Privacy.discreteLaplaceBinaryTreeThresholds_accuracy,
    Cslib.Privacy.discreteLaplaceBinaryTreeThresholds_range_accuracy,
    Cslib.Privacy.differentiallyPrivate_discreteLaplaceContinualCount,
    Cslib.Privacy.discreteLaplaceContinualCount_pointwise_accuracy,
    Cslib.Privacy.discreteLaplaceContinualCount_accuracy,
    Cslib.Privacy.zeroConcentratedDP_discreteGaussianBinaryTreeHistogram,
    Cslib.Privacy.zeroConcentratedDP_discreteGaussianBinaryTreeThresholds,
    Cslib.Privacy.differentiallyPrivate_discreteGaussianBinaryTreeThresholds_approx,
    Cslib.Privacy.discreteGaussianBinaryTreeThresholds_accuracy,
    Cslib.Privacy.discreteGaussianBinaryTreeThresholds_range_accuracy,
    Cslib.Privacy.zeroConcentratedDP_discreteGaussianContinualCount,
    Cslib.Privacy.discreteGaussianContinualCount_pointwise_accuracy,
    Cslib.Privacy.discreteGaussianContinualCount_accuracy
  ]
  corollaries := [
    Cslib.CompleteBinaryTree.Node.existsUnique_inPrefix_coversLeaf,
    Cslib.CompleteBinaryTree.Node.card_inPrefix_le,
    Cslib.CompleteBinaryTree.Node.card_inPrefix_le_of_lt,
    Cslib.Privacy.binaryTreeNoise_discreteLaplace_prefix_error_le,
    Cslib.Privacy.discreteLaplaceBinaryTreeHistogram_accuracy_fin,
    Cslib.Privacy.discreteLaplaceBinaryTreeThresholds_accuracy_fin,
    Cslib.Privacy.discreteLaplaceBinaryTreeThresholds_range_accuracy_fin,
    Cslib.Privacy.binaryTreeNoise_discreteGaussian_prefix_error_le,
    Cslib.Privacy.discreteGaussianBinaryTreeHistogram_accuracy_fin,
    Cslib.Privacy.discreteGaussianBinaryTreeThresholds_accuracy_fin,
    Cslib.Privacy.discreteGaussianBinaryTreeThresholds_range_accuracy_fin
  ]
  review := .agentReviewed
  reviewNote := "6-point source and statement audit PASS (6/6) by \
    tholop-source-dp-binary-tree-mechanism at commit 1b923d3354f0a0e8374874cf31acc8a0b862a0d4 \
    (meaning hash 646f475dbf52e7c5; https://github.com/cslib-community/cslib-frontier/pull/24187): \
    verified original := true, sources := [] appropriate under policy/statements.md; reused \
    CompleteBinaryTree.Node, Histogram, and DiscreteLaplaceHistogram primitives; unweakened \
    DifferentiallyPrivate, ZeroConcentratedDP, HistogramAdjacent, and HammingAdjacent hypotheses \
    (0 < δ ≤ 1); identical mechanism objects proved private and accurate across all 20 theorems \
    and 11 corollaries; zero sorry/axiom/native_decide; 4 non-vacuous witnesses; \
    batch/non-adaptive continual counting disclosed; Vadhan (2016) §7.2 Theorem 7.2 explicitly \
    left open."
  scope := "Self-contained discrete-PMF formalization of the dyadic binary-tree mechanism over \
    CompleteBinaryTree.Node h and Fin (2 ^ h) (plus embedded domains Fin d with d ≤ 2 ^ h via \
    Fin.castLE hd). Proves exact dyadic prefix-sum reconstruction from at most max 1 h (and at \
    most h for 0 < h or m < 2 ^ h) nodes, and ℓ₁ and squared ℓ₂ tree sensitivity upper bounds of \
    h + 1 under add/remove HistogramAdjacent (and event-level HammingAdjacent on binary streams \
    Fin (2 ^ h) → Bool, for all h : ℕ) and 2 * h under row-replacement HammingAdjacent on \
    ι → Fin (2 ^ h) (exploiting root invariance). Pairs binaryTreeNoise with independent \
    discreteLaplace noise for pure (ε, 0)-DP (ε > 0) with non-asymptotic Bernstein simultaneous \
    accuracy on nonempty datasets ([Nonempty ι], 0 < h, 0 < β) of \
    (2 * h / (ε * |ι|)) * (√(8 * h * L) + 4 * L) (L = log (2 * 2 ^ h / β), \
    O(h * (h + log (1 / β)) / (ε * |ι|))) and continual counting accuracy \
    ((h + 1) / ε) * (√(8 * max 1 h * log (2 / β)) + 4 * log (2 / β)) pointwise and \
    ((h + 1) / ε) * (√(8 * max 1 h * log (2 * 2 ^ h / β)) + 4 * log (2 * 2 ^ h / β)) \
    simultaneously, and with independent discreteGaussian noise for ρ-zCDP (ρ > 0) with \
    sub-Gaussian simultaneous accuracy (0 < h, [Nonempty ι], 0 < β) of \
    h * √(2 * log (2 * 2 ^ h / β)) / (√ρ * |ι|), calibrated (ε, δ)-DP conversion (0 < h, \
    0 < ε, 0 < δ ≤ 1) via zcdpBudgetOfApproxDP, and continual counting error \
    √(max 1 h * (h + 1) * log (2 / β) / ρ) pointwise and \
    √(max 1 h * (h + 1) * log (2 * 2 ^ h / β) / ρ) simultaneously, plus deterministic factor-2 \
    simultaneous range-query decoding via rangeOfThresholds without an extra union-bound factor \
    (and sharpened log (2 * d / β) versions on Fin d for d ≤ 2 ^ h). Continual counting is modeled \
    as batch, non-adaptive release of all 2 ^ h running counts (online causality and adaptive \
    streams are not formalized). Historical attribution to Dwork–Naor–Pitassi–Rothblum (STOC 2010) \
    and Chan–Shi–Song (ICALP 2010 / TISSEC 2011) is noted in prose only (original PDFs not \
    inspected locally). Does not model runtime or finite-coin sampling cost, does not output \
    synthetic datasets, and does not achieve the linear-in-bit-length O(h / (ε * n)) pure-DP rate \
    on universe [2 ^ h] of Vadhan (2016) §7.2 Theorem 7.2 (where Vadhan writes d for the \
    bit-length h; Theorem 7.2 remains open)."
