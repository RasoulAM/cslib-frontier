/-
Copyright (c) 2026 Maya Kaczorowski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Maya Kaczorowski
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Probability.Entropy.InfinitePast

/-!
# Collected results: conditioning on the infinite past in the Shannon–McMillan–Breiman theorem
-/

register_result "smb-infinite-past" where
  title := "Conditioned on the infinite past, a stationary ergodic process has rate H∞"
  topic := "probability"
  sources := [
    { paper := CoverThomas2006, theorem := "Lemma 16.8.1",
      locator := "§16.8, p. 646, second half (16.188); H∞ (16.178), p. 645; \
        proof (16.191)–(16.192), p. 647; (16.195), p. 647" }
  ]
  theorems := [
    Cslib.Probability.StationarySource.ae_tendsto_neg_logb_prod_condProbPast
  ]
  corollaries := [
    Cslib.Probability.StationarySource.entropyInfinitePast_eq_condEntropy,
    Cslib.Probability.condExp_comp_ae_eq,
    Cslib.Probability.ae_condProbObs_pos
  ]
  review := .recorded
  scope := "Second half only, (16.188); the first half, (16.187), is smb-markov-approximation, \
    and shannon-mcmillan-breiman combines both into the theorem. The \
    process is the two-sided process of a stationary source on a finite alphabet \
    (StationarySource.twoSided, stationary-source-two-sided), indexed by ℤ. Ergodic is \
    mathlib's Ergodic for the left shift and stationarity is mathlib's MeasurePreserving, \
    both stated with preimages; the source states stationarity and ergodicity with images \
    (p. 644). p(Xᵢ | Xᵢ₋₁, Xᵢ₋₂, …) is condProbPast i, that is condProbObs \
    (smb-conditional-surprisal) for the coordinate Xᵢ and the σ-algebra of the letters \
    before i: mathlib's conditional expectation of the indicator of {Xᵢ = a}, evaluated at \
    the observed letter a = Xᵢ. It is determined up to a null set, and the theorem holds \
    for the version mathlib's condExp picks. p(X₀, …, Xₙ₋₁ | X₋₁, X₋₂, …) is the product \
    ∏_{i < n} p(Xᵢ | Xᵢ₋₁, Xᵢ₋₂, …), the right side of (16.191), which the source equates \
    with it in (16.191) (the chain rule); that identification is not stated here. H∞ is \
    entropyInfinitePast, E[−log₂ p(X₀ | X₋₁, X₋₂, …)], the form (16.178); \
    entropyInfinitePast_eq_condEntropy rewrites it as condEntropy of X₀ given pastSigma 0, \
    the form (16.195) used by smb-no-gap-lemma; that lemma writes the past σ-algebra as a \
    supremum of coordinate σ-algebras, and pastSigma_zero_eq_iSup (smb-no-gap-rate) \
    equates the two. H∞'s equality with the entropy rate (Lemma 16.8.2, second half) is \
    entropyRate_eq_entropyInfinitePast (smb-no-gap-rate). The logarithm is log₂, the \
    book's convention from §2.1, and Real.logb gives 0 at 0; almost surely every factor is \
    positive (ae_condProbObs_pos), so this never occurs on the event of the theorem. The \
    proof is the source's: shifting carries p(Xᵢ | Xᵢ₋₁, …) to p(X₀ | X₋₁, …) almost \
    surely (the source cites that functions of ergodic processes are ergodic; here this is \
    condExp_comp_ae_eq, which the source does not state), so the logarithm of the product \
    is a Birkhoff sum, and Birkhoff's ergodic theorem ((16.172), p. 644; Einsiedler and \
    Ward, Theorem 2.30, birkhoff-pointwise-ergodic-theorem) applies. E[−log₂ p(X₀ | …)] is \
    finite by integrable_neg_logb_condProbObs, which the source does not state."
