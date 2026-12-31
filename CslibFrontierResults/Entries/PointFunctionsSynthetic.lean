/-
Copyright (c) 2026 Pierre Tholoniat. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Tholoniat
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Privacy.DifferentialPrivacy.PointFunctionsSynthetic

/-!
# Collected results: differentially private point functions with synthetic data
-/

register_result "dp-point-functions-synthetic" where
  title := "Differentially private point functions via top-k truncated histograms and synthetic \
    dataset rounding"
  topic := "differential privacy"
  original := true
  sources := []
  theorems := [
    Cslib.Privacy.abs_topKTruncate_sub_le,
    Cslib.Privacy.abs_queryAvg_pointQuery_roundToSynthetic_sub_le,
    Cslib.Privacy.differentiallyPrivate_topKLaplacePointQueries,
    Cslib.Privacy.topKLaplacePointQueries_accuracy,
    Cslib.Privacy.differentiallyPrivate_topKLaplaceSynthetic,
    Cslib.Privacy.topKLaplaceSynthetic_accuracy,
    Cslib.Privacy.differentiallyPrivate_stabilitySynthetic,
    Cslib.Privacy.stabilitySynthetic_accuracy,
    Cslib.Privacy.pointFunctionsSyntheticSize_le,
    Cslib.Privacy.differentiallyPrivate_pointFunctionsSynthetic,
    Cslib.Privacy.pointFunctionsSynthetic_accuracy,
    Cslib.Privacy.pointFunctionsSynthetic_vadhan_accuracy
  ]
  corollaries := [
    Cslib.Privacy.card_topKSet,
    Cslib.Privacy.le_of_notMem_topKSet_of_mem,
    Cslib.Privacy.card_support_topKTruncate_le,
    Cslib.Privacy.topKLaplacePointQueries_support_card_le,
    Cslib.Privacy.rowCount_datasetOfHistogram,
    Cslib.Privacy.histogramWeight_roundToHistogram,
    Cslib.Privacy.rowCount_roundToSynthetic,
    Cslib.Privacy.pointFunctionsSyntheticSize_pos
  ]
  review := .agentReviewed
  reviewNote := "Independent non-author separate-context agent 6-point primary-source check \
    PASS (6/6, not human review) by tholop-source-dp-point-functions-synthetic on 2026-12-30 at \
    commit 46897a3030912c67aa1d71221c9dacc06c852d30 (meaning hash 4794857686ed5a41, 31 tracked \
    definitions; delta re-check after replacing univList with Finset.univ.toList and sharing \
    stabilityPointQueries_error_le_vadhan, following initial check at \
    65ca5bb9d4fa0d7e08c1e041162d79f9743a4b78) against Salil Vadhan, The Complexity of Differential \
    Privacy (August 9, 2016 tutorial manuscript PDF, SHA-256 \
    f5faee4d46634b9b9ca6c7c655f773ce428fc393ed485d53e4dabfd96da5b692, §7.1 printed pp. 58–59 / \
    PDF pp. 59–60, Theorem 7.1 printed p. 59 / PDF p. 60, bibliography [2] printed p. 83 / PDF \
    p. 84; Balcer–Vadhan [2] not inspected directly). Verified original := true, sources := [] \
    framing leaving Vadhan §7.1 Theorem 7.1's poly(n, log |X|) runtime and finite-coin \
    order-statistic sampling open; ideal PMF semantics; same-mechanism coupling across \
    topKLaplacePointQueries, topKLaplaceSynthetic, stabilitySynthetic, and \
    pointFunctionsSynthetic; minimal audited hypotheses; reuse of List.selectLargest over \
    Finset.univ.toList, Cslib.ForMathlib.Fin.balancedBlockSize, \
    stabilityPointQueries_error_le_vadhan, and LogTwoPow; standard-3 axioms only; all 3 inline \
    private example witnesses covering active < 1 error regimes of both log |X| and log (1 / δ) \
    branches plus pointFunctionsSyntheticSize_le; and consistency across docstrings, scope, and \
    manual/sources.md (#vadhan2016). Full 6-point report recorded at \
    https://github.com/cslib-community/cslib-frontier/pull/24516."
  scope := "Independent discrete-PMF formalization (original := true, sources := []) of the \
    information-theoretic and synthetic-dataset core inspired by Salil Vadhan's The Complexity of \
    Differential Privacy (August 9, 2016 tutorial manuscript PDF, SHA-256 \
    f5faee4d46634b9b9ca6c7c655f773ce428fc393ed485d53e4dabfd96da5b692, §7.1 printed pp. 58–59 / \
    PDF pp. 59–60, Theorem 7.1 on printed p. 59 / PDF p. 60; attributed there to Balcer–Vadhan \
    [2], July 2016, which was not inspected directly). Does NOT model poly(n, log |X|) \
    computational running time or finite-coin sampling of the top ⌈1 / α⌉ order statistics of \
    |X| - m i.i.d. discrete Laplace variables; Vadhan §7.1 Theorem 7.1's polynomial-time \
    efficiency claim remains open. Proves: (1) canonical top-k sparse truncation topKTruncate \
    over [Fintype X] via List.selectLargest has support ≤ k (exact topKSet size min k |X|, \
    dominance le_of_notMem_topKSet_of_mem) and uniform ℓ∞ error ≤ 1 / (k + 1) + 2 η for any \
    sub-probability vector p and η-approximation a, yielding pure (ε, 0)-DP \
    topKLaplacePointQueries with simultaneous error 1 / (k + 1) + 4 log (2 |X| / β) / (ε |ι|); \
    (2) deterministic synthetic-dataset rounding roundToSynthetic via balancedBlockSize converts \
    any η-approximation a of a probability distribution p (0 ≤ p u, ∑ u, p u = 1) into an \
    exact-size m-row synthetic dataset Fin m → X (m > 0) with uniform point-query error \
    ≤ 2 η + 2 / m, yielding pure (ε, 0)-DP topKLaplaceSynthetic and approximate (ε, δ)-DP \
    stabilitySynthetic; (3) the combined mechanism pointFunctionsSynthetic selects from public \
    parameters (n, |X|, ε, δ, β) among topKLaplaceSynthetic, stabilitySynthetic, and a 1-row \
    constant dataset, achieving (ε, δ)-DP for all ε > 0, δ > 0 under HammingAdjacent, synthetic \
    dataset size pointFunctionsSyntheticSize ≤ 8 / α + 1 for 0 < ηL and 0 < ηS, simultaneous \
    error min (8 · laplacePointError) (min (4 · stabilityPointError) 1) for all ε > 0, \
    0 < δ ≤ 2, β > 0, and explicit error \
    min (48 * log |X| / (ε * |ι|)) (min (56 * log (1 / δ) / (ε * |ι|)) 1) whenever \
    0 < δ ≤ min (1 / |ι|) (1 / 2), 0 < ε ≤ log (2 / δ), and max δ (1 / |X|) ≤ β."
