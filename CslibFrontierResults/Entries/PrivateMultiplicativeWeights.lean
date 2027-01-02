/-
Copyright (c) 2026 Pierre Tholoniat. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Tholoniat
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Privacy.DifferentialPrivacy.PrivateMultiplicativeWeights

/-!
# Collected results: Private Multiplicative Weights for linear query release
-/

register_result "vadhan2016-pmw" where
  title := "Private Multiplicative Weights for linear query release"
  topic := "differential privacy"
  sources := [
    { paper := Vadhan2016,
      theorem := "Section 4.2 Theorem 4.3 and Claim 4.4",
      locator := "August 9, 2016 tutorial manuscript, §4.2, printed pp. 29–32 (PDF pp. 30–33)" }
  ]
  theorems := [
    Cslib.Privacy.klDiv_mwUpdate_pmw_le,
    Cslib.Privacy.pmwTraceGood_exhausts,
    Cslib.Privacy.differentiallyPrivate_pmwTuned,
    Cslib.Privacy.pmwTuned_map_take,
    Cslib.Privacy.pmwTuned_accuracy,
    Cslib.Privacy.differentiallyPrivate_pmwQueryFamily,
    Cslib.Privacy.pmwQueryFamily_accuracy_standard
  ]
  corollaries := [
    Cslib.Privacy.klDiv_mwUpdate_le,
    Cslib.Privacy.differentiallyPrivate_pmwMechanism,
    Cslib.Privacy.pmwMechanism_accuracy,
    Cslib.Privacy.pmwMechanism_map_take,
    Cslib.Privacy.pmwError_le_standard,
    Cslib.Privacy.pmwQueryFamily_accuracy
  ]
  review := .agentReviewed
  reviewNote := "Independent non-author separate-context agent 6-point primary-source check (not \
    human review) by tholop-source-21343-r4 on 2026-12-29 at commit \
    3fc3c210bdc8cfe1f3291c156af2a2c46a7964c9 (delta over full audit tholop-source-21343 at \
    b4a99606ab5c5f5c8c93cb99b9ebca68ab44d247 and Round-3 delta tholop-source-21343-r3 at \
    a34e504e838e3bfeee65ceb466257035252069c5) on PR #21343 \
    (https://github.com/cslib-community/cslib-frontier/pull/21343; see PR body and reply comments) \
    against Vadhan2016 (August 9, 2016 tutorial manuscript PDF, SHA-256 \
    f5faee4d46634b9b9ca6c7c655f773ce428fc393ed485d53e4dabfd96da5b692; §4.2 Theorem 4.3 and \
    Claim 4.4, printed pp. 29–32 / PDF pp. 30–33). Verified all 6 points of policy/statements.md, \
    all opened definitions (including Probability.PMF.expect, expect_empiricalDist, and shared \
    Cslib.Privacy.queryAvg in Hamming.lean), all 7 primary theorems and 6 corollaries (including \
    dropping redundant [Nonempty ι] from differentiallyPrivate_pmwMechanism, \
    differentiallyPrivate_pmwTuned, and differentiallyPrivate_pmwQueryFamily), all 5 disclosed \
    deviations, Hardt–Rothblum (FOCS 2010, proceedings PDF not inspected directly) credited in \
    prose only and excluded from sources, all 3 non-vacuous witnesses in \
    CslibFrontierTests/Privacy/DifferentialPrivacy.lean \
    (namespace CslibFrontierTests.Privacy.PrivateMultiplicativeWeights), standard axioms only, \
    and manual/sources.md (#vadhan2016): SOURCE PASS."
  scope := "Private Multiplicative Weights (PMW) for releasing [0, 1]-valued linear/statistical \
    queries q : X → ℝ on finite nonempty domains X and datasets x : ι → X under HammingAdjacent \
    (originally Hardt–Rothblum, FOCS 2010, whose proceedings PDF was not inspected directly; \
    formalized from Vadhan2016 §4.2 Theorem 4.3 and Claim 4.4, printed pp. 29–32 / PDF pp. 30–33). \
    Deviations from Vadhan2016 §4.2: (1) uses discrete PMF mechanisms with discreteLaplace noise \
    (integer-valued AboveThreshold noise on scaled discrepancies n · |q(x) - q(h)| and a \
    grid-discretized noisy query noisyGridQuery at resolution k = ⌊16 / (α n)⌋₊ + 1 with \
    discretization error < α / 16) rather than continuous Lap noise on ℝ; (2) proves explicit \
    non-asymptotic fixed-parameter bounds with natural logarithms (Real.log), constant 34, and \
    ln (1 / δ) + ε / 8 for all ε > 0, 0 < δ ≤ 1, β > 0 (pmwError, pmwTuned_accuracy), and \
    recovers Vadhan's (ln |X| · ln (1 / δ))^(1/4) rate with explicit constant 41 whenever \
    ε ≤ 8 · ln (1 / δ) (pmwError_le_standard, pmwQueryFamily_accuracy_standard); (3) generalizes \
    {0, 1} counting queries to [0, 1]-valued linear queries and models online release via exact \
    prefix-causality on fixed query sequences (pmwMechanism_map_take, pmwTuned_map_take: the \
    marginal distribution of the first r answers on qs equals running on qs.take r), without \
    modeling an adaptive adversary choosing later queries from prior answers; (4) Claim 4.4's \
    KL-potential step uses Hoeffding's lemma (Probability.PMF.log_sum_mul_exp_le) unconditionally \
    for all η : ℝ, yielding the explicit formal constant 15 / 512 · α² at η = α / 8 for Vadhan's \
    Ω(α²) drop; (5) computational runtime (poly(n, |X|) per query) and exact \
    discrete sampling cost are not modeled in the semantic PMF kernel setting and remain open."
