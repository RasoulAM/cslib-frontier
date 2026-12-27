/-
Copyright (c) 2026 Maya Kaczorowski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Maya Kaczorowski
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Probability.Entropy.Rate
import CslibFrontier.Probability.MarkovChain.EntropyRate

/-!
# Collected results: the entropy rate of a stationary source
-/

register_result "stationary-entropy-rate" where
  title := "The two entropy rates of a stationary process exist and are equal"
  topic := "probability"
  sources := [
    { paper := CoverThomas2006, theorem := "Theorems 4.2.1 and 4.2.2",
      locator := "2nd edition, §4.2, pp. 74–76: theorems on p. 75, equations (4.15)–(4.17); \
        (4.10) and (4.11) on p. 74; (4.22) on p. 76" }
  ]
  theorems := [
    Cslib.Probability.StationarySource.tendsto_entropy_block_div,
    Cslib.Probability.StationarySource.tendsto_nextLetterEntropy,
    Cslib.Probability.StationarySource.nextLetterEntropy_antitone
  ]
  corollaries := [
    Cslib.Probability.StationarySource.nextLetterEntropy_eq,
    Cslib.Probability.StationarySource.entropyRate_le_nextLetterEntropy,
    Cslib.Probability.StationarySource.entropyRate_iid
  ]
  review := .agentReviewed
  reviewNote := "Independent non-author agent source-checker-1 (Claude Opus 5.5, authoring \
    side, not human review), in a context separate from the code reviews, checked the statements \
    and opened definitions on 2026-12-26 against the 2nd edition, §2.1, §2.6 and §4.1–4.2, \
    pp. 14–15, 29 and 71–78, by text extraction: the whole check at f086bc11fc and the deltas to \
    cda2312bf2. Accepted deviations: finite alphabets, a process given by its block laws, Fekete's \
    lemma for the limit (4.10), and the index of the conditional entropies. Evidence: \
    https://github.com/cslib-community/cslib-frontier/pull/23008#issuecomment-8104946175"
  scope := "Finite alphabets only; Cover and Thomas allow any discrete alphabet. A stationary \
    source is given by consistent, shift-invariant laws of its finite blocks, which yields \
    stationarity in the sense of (4.1), p. 71. Theorem 4.2.1 is split into the existence of \
    the limit (4.10) (tendsto_entropy_block_div, proved by Fekete's lemma rather than the \
    source's Cesàro argument) and the convergence of the conditional entropies (4.14) to it \
    (tendsto_nextLetterEntropy). Theorem 4.2.2's monotonicity is nextLetterEntropy_antitone, \
    with nextLetterEntropy n = H(X_{n+1} | X_1, …, X_n). The chain rule step is (4.22), p. 76, \
    and the i.i.d. rate is (4.11), p. 74. Theorem 4.2.4 (stationary Markov chains) is \
    registered separately as stationary-markov-entropy-rate."

register_result "stationary-markov-entropy-rate" where
  title := "The entropy rate of a stationary Markov chain"
  topic := "probability"
  sources := [
    { paper := CoverThomas2006, theorem := "Theorem 4.2.4",
      locator := "2nd edition, §4.2, p. 77, equation (4.27)" }
  ]
  theorems := [
    Cslib.Probability.MarkovChain.entropyRate_toStationarySource_eq_neg_sum_mul_logb
  ]
  corollaries := [
    Cslib.Probability.MarkovChain.entropyRate_toStationarySource,
    Cslib.Probability.MarkovChain.nextLetterEntropy_toStationarySource
  ]
  review := .agentReviewed
  reviewNote := "Independent non-author agent source-checker-2 (Claude Opus 5.5, authoring \
    side, not human review), in a context separate from the code reviews, checked the statements \
    and opened definitions on 2026-12-26 against the 2nd edition, §2.1–2.2 and §4.1–4.2, \
    pp. 14–17 and 71–78, by text extraction: the whole check at 61d39ad01d and the deltas to \
    6dda164edd and 431f91352f. Accepted deviations: finite state spaces, a process given by its \
    block laws, base-2 notation, and the step lim H(Xₙ | Xₙ₋₁) of (4.25) merged with the \
    evaluation. Evidence: \
    https://github.com/cslib-community/cslib-frontier/pull/23035#issuecomment-8106180845"
  scope := "Finite state spaces. The chain is a Cslib MarkovChain with a stationary law π \
    (IsStationary, π = πP as in (4.26)), started from X₁ ∼ π, and its blocks are pathLaw. \
    Logarithms are to base 2, as in the source. The conditional entropies are \
    computed from the block entropies (entropy_pathLaw) by the chain rule: for n ≥ 1, \
    H(Xₙ₊₁ | X₁, …, Xₙ) = ∑ᵢ π(i) H(P(i)), the value H(X₂ | X₁) of (4.25). Theorem 4.2.1 then \
    identifies this limit with the entropy rate, as in the source. \
    Example 4.2.1 (two-state chain) is not covered."
