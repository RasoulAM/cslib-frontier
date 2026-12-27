/-
Copyright (c) 2026 Maya Kaczorowski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Maya Kaczorowski
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Probability.Entropy.ShannonMcMillanBreiman

/-!
# Collected results: the Shannon–McMillan–Breiman theorem
-/

register_result "shannon-mcmillan-breiman" where
  title := "The Shannon–McMillan–Breiman theorem: −(1/n) log p(X₀, …, Xₙ₋₁) tends to the entropy \
    rate almost surely"
  topic := "probability"
  sources := [
    { paper := CoverThomas2006, theorem := "Theorem 16.8.1",
      locator := "§16.8, p. 645, (16.179); proof (16.180)–(16.186), pp. 645–646; Lemma 16.8.3, \
        (16.197)–(16.198) and proof (16.199)–(16.211), pp. 648–649" }
  ]
  theorems := [
    Cslib.Probability.StationarySource.ae_tendsto_neg_logb_block
  ]
  corollaries := [
    Cslib.Probability.StationarySource.ae_eventually_log_markovApprox_div_block_le,
    Cslib.Probability.StationarySource.ae_eventually_log_block_div_prod_condProbPast_le,
    Cslib.Probability.StationarySource.lintegral_mul_prod_inv_condProbPast_le,
    Cslib.Probability.StationarySource.sum_markovApprox_le_one
  ]
  review := .recorded
  scope := "The theorem for the two-sided process of a StationarySource with a finite alphabet \
    (TwoSided.lean) whose shift is ergodic, the canonical realization of a finite-valued \
    stationary ergodic process (p. 644); §16.8's X₋₁, X₋₂, … need a two-sided process. H \
    is the StationarySource's entropyRate, lim H(X₀ … Xₙ₋₁)/n (Rate.lean), and p(X₀, …, \
    Xₙ₋₁) is the block probability S.block n. The logarithm is log₂, the book's convention \
    from §2.1; Real.logb gives 0 at 0, and almost surely every block has positive \
    probability. The proof is the book's sandwich (16.181)–(16.186): for every k, limsup \
    −(1/n) log p ≤ Hₖ by (16.197) and (16.187) (smb-sandwich-lemma, \
    smb-markov-approximation), liminf −(1/n) log p ≥ H∞ by (16.198) and (16.188) \
    (smb-infinite-past), and Hₖ → H = H∞ (tendsto_nextLetterEntropy, smb-no-gap-rate). \
    smb-markov-approximation states (16.187) for the process X ∘ Tⁿ of an ergodic \
    measure-preserving T; ofMeasurePreserving_shift shows that for the two-sided process \
    its source is S itself. Lemma 16.8.3, first half (16.197): the merged sandwich lemma \
    needs the Markov approximations of the blocks of length n to have total mass at most \
    1, the bound pₖ(A) ≤ 1 of (16.201)–(16.202), which sum_markovApprox_le_one proves for \
    n ≥ k (for n < k, where pₖ is undefined, the block law stands in). Second half \
    (16.198): the book compares p(X₀ … Xₙ₋₁) with p(X₀ … Xₙ₋₁ | X₋₁, X₋₂, …), which it \
    equates with the product of the one-letter conditional probabilities p(Xᵢ | Xᵢ₋₁, \
    Xᵢ₋₂, …) by the chain rule (16.191). Here the product is used directly, as in \
    smb-infinite-past: lintegral_mul_prod_inv_condProbPast_le shows E[f(X₀ … Xₙ₋₁) / ∏_{i \
    < n} p(Xᵢ | Xᵢ₋₁, Xᵢ₋₂, …)] ≤ ∑ f for every f ≥ 0, by conditioning on the letters \
    before n − 1, then before n − 2, and so on, the tower property behind \
    (16.203)–(16.206); the identification (16.191) itself is not stated. Both halves are \
    stated as in smb-sandwich-lemma: almost surely, for every ε > 0, (1/n) log (ratio) ≤ ε \
    for all large n, with the natural logarithm."
