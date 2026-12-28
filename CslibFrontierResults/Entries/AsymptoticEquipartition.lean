/-
Copyright (c) 2026 Maya Kaczorowski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Maya Kaczorowski
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Probability.Entropy.AEP

/-!
# Collected results: the asymptotic equipartition property
-/

register_result "asymptotic-equipartition" where
  title := "The asymptotic equipartition property: the sample entropy tends to the entropy rate \
    in probability, the typical set has probability near 1 and about 2^(nH) words, and for \
    independent letters no set of high probability is much smaller"
  topic := "probability"
  sources := [
    { paper := CoverThomas2006, theorem := "Theorems 3.1.1, 3.1.2 and 3.3.1",
      locator := "§3.1, p. 58, (3.2); typical set (3.6) and Theorem 3.1.2 with proof \
        (3.7)–(3.16), pp. 59–60; §3.3, (3.24) and Theorem 3.3.1, (3.25), pp. 62–63, \
        proof outlined in Problem 3.11, (3.34)–(3.38), p. 67" },
    { paper := Gray1990, theorem := "§3.5, the AEP",
      locator := "§3.5, pp. 67–68" }
  ]
  theorems := [
    Cslib.Probability.PMF.tendsto_iid_neg_logb,
    Cslib.Probability.StationarySource.tendsto_neg_logb_block,
    Cslib.Probability.StationarySource.eventually_lt_iid_logb_card
  ]
  corollaries := [
    Cslib.Probability.StationarySource.mem_typicalSet_iff,
    Cslib.Probability.StationarySource.card_typicalSet_le,
    Cslib.Probability.StationarySource.toReal_toOuterMeasure_typicalSet_mul_le_card,
    Cslib.Probability.StationarySource.toReal_toOuterMeasure_inter_typicalSet_mul_le_card,
    Cslib.Probability.StationarySource.eventually_lt_iid_typicalSet,
    Cslib.Probability.StationarySource.eventually_le_card_iid_typicalSet,
    Cslib.Probability.StationarySource.eventually_lt_typicalSet
  ]
  review := .recorded
  scope := "Independent letters: X₁, …, Xₙ i.i.d. ∼ p on a finite alphabet are the PMF iid p n \
    (IID.lean), and H(X) is entropy p, in bits. Theorem 3.1.1 is stated with the book's \
    convergence in probability (p. 58): for every ε > 0, P{ε < |−(1/n) log₂ p(X₁, …, Xₙ) − \
    H|} → 0, and is proved as in the book from the weak law of large numbers \
    (iid_expect_abs_sub_gt_le, by Chebyshev's inequality). The typical set (3.6) is \
    defined for any StationarySource at its entropyRate; for the iid source \
    (StationarySource.iid p, whose block law is iid p n and whose entropyRate is entropy p \
    by entropyRate_iid) it is the book's A_ε^(n). Theorem 3.1.2 (1) and (3) hold for any \
    stationary source and every n, (1) as an equivalence for n > 0 that also records that \
    typical words have positive probability. Property (4) is split into its counting step, \
    P(A_ε^(n)) 2^(n(H − ε)) ≤ |A_ε^(n)| for any source, and the iid bound for large n; (2) \
    and (4) are the iid statements. Ergodic sources: Gray's §3.5 concerns AMS ergodic \
    sources with a finite alphabet and the natural logarithm; here the source is the \
    two-sided process of a StationarySource whose shift is ergodic (as in \
    shannon-mcmillan-breiman), a special case, and the logarithm is log₂. \
    tendsto_neg_logb_block is the convergence in probability that Gray's §3.5 opens with, \
    from the almost sure convergence of shannon-mcmillan-breiman; eventually_lt_typicalSet \
    is his P(Gₙ) > 1 − ε for large n, and his bound of at most e^(n(H̄ + ε)) words (2^(n(H \
    + ε)) here, in bits) is card_typicalSet_le. Gray's display first defines Gₙ by |n⁻¹hₙ \
    − H̄| ≥ ε, evidently a slip for ≤ ε given his second description, which the typical \
    set here follows. Neither Gray nor this file states the lower bound on the number of \
    words, Theorem 3.1.2 (4), for ergodic sources. Real.logb gives 0 at 0, so a word of \
    probability 0 has sample entropy 0 in these formulas; such words carry no probability, \
    so the statements in probability are unaffected, and mem_typicalSet_iff requires \
    positive probability. Theorem 3.3.1 is stated for every set B of words with P(B) ≥ 1 − \
    δ, uniformly for large n, so it covers the book's smallest such set B_δ^(n) (3.24); \
    the book's hypotheses δ < 1/2 and P(B) > 1 − δ are relaxed to δ < 1 and P(B) ≥ 1 − δ, \
    and log means log₂. Its proof follows Problem 3.11: P(A_ε^(n) ∩ B) > 1 − ε − δ (part \
    (a)) and P(B ∩ A_ε^(n)) 2^(n(H − ε)) ≤ |B| ((3.35)–(3.38), \
    toReal_toOuterMeasure_inter_typicalSet_mul_le_card, for any stationary source), with ε \
    chosen in terms of δ and δ′ for part (c). Theorem 3.3.1 is not stated for ergodic \
    sources, and the restatement (3.27) in the notation of (3.26) is not stated."
