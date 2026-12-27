/-
Copyright (c) 2026 Maya Kaczorowski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Maya Kaczorowski
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Probability.Entropy.NoGapRate

/-!
# Collected results: the entropy rate is the entropy given the infinite past
-/

register_result "smb-no-gap-rate" where
  title := "The entropy rate of a stationary source is the entropy of a letter given its whole past"
  topic := "probability"
  sources := [
    { paper := CoverThomas2006, theorem := "Lemma 16.8.2",
      locator := "§16.8, p. 647, second half (H = H∞) and proof (16.194)–(16.196); \
        Hₖ (16.174)–(16.175), H (16.176)–(16.177), H∞ (16.178), p. 645" }
  ]
  theorems := [
    Cslib.Probability.StationarySource.entropyRate_eq_entropyInfinitePast
  ]
  corollaries := [
    Cslib.Probability.StationarySource.nextLetterEntropy_eq_condEntropy,
    Cslib.Probability.StationarySource.pastSigma_zero_eq_iSup,
    Cslib.Probability.condEntropy_comap_eq
  ]
  review := .recorded
  scope := "Second half of the lemma, H = H∞, for the two-sided process of a StationarySource with \
    a finite alphabet (TwoSided.lean). H is the StationarySource's entropyRate, lim H(X₀ … \
    Xₙ₋₁)/n (Rate.lean); the book's (16.176) defines it as lim Hₖ, with the Cesàro form \
    (16.177), and the two agree by tendsto_nextLetterEntropy (Theorem 4.2.1). H∞ is \
    entropyInfinitePast (smb-infinite-past), E[−log₂ p(X₀ | X₋₁, X₋₂, …)], the form \
    (16.178), with p the conditional probability of the observed letter given the \
    σ-algebra of the letters before 0. The proof is the book's: Hₖ → H, and Hₖ → H∞ by the \
    first half (smb-no-gap-lemma), in the form (16.195), which \
    entropyInfinitePast_eq_condEntropy identifies with (16.178), the step (16.196). Two \
    bridges make the first half apply. pastSigma_zero_eq_iSup writes the σ-algebra of the \
    letters before 0 as the supremum of the σ-algebras of X₋₁, X₋₂, …. \
    nextLetterEntropy_eq_condEntropy identifies the StationarySource's Hₖ, \
    nextLetterEntropy = H(Xₖ | X₀ … Xₖ₋₁) for the joint law of the blocks (16.174), with \
    the conditional entropy of X₀ given X₋₁, …, X₋ₖ in the two-sided process, the form \
    (16.194) of (16.175). The book takes that equality from stationarity; here it comes \
    from the window laws of the two-sided process (map_twoSided_block). That step uses two \
    general facts the book does not state, since it works with elementary conditional \
    probabilities: given a variable with finitely many values, the conditional expectation \
    of an integrable function is almost everywhere its average over the observed fiber, \
    for an indicator the elementary conditional probability (condExp_comap_ae_eq), and the \
    conditional entropy is PMF.conditionalEntropy of the joint law, H(Y, X) − H(Y) \
    (condEntropy_comap_eq). Ergodicity is not assumed; the book's proof of this lemma uses \
    only stationarity. Logarithms are base 2."
