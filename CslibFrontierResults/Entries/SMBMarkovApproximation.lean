/-
Copyright (c) 2026 Maya Kaczorowski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Maya Kaczorowski
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Probability.Entropy.MarkovApproximation

/-!
# Collected results: Markov approximations in the Shannon–McMillan–Breiman theorem
-/

register_result "smb-markov-approximation" where
  title := "The k-th order Markov approximation of a stationary ergodic process has rate Hₖ"
  topic := "probability"
  sources := [
    { paper := CoverThomas2006, theorem := "Lemma 16.8.1",
      locator := "§16.8, p. 646, first half (16.187); setting p. 644; (16.174), (16.180), \
        p. 645; proof (16.189)–(16.190), p. 647" }
  ]
  theorems := [
    Cslib.Probability.StationarySource.ae_tendsto_neg_logb_markovApprox
  ]
  review := .recorded
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review): blocked because the \
    sole cited primary source CoverThomas2006 (Elements of Information Theory, 2nd ed., Wiley \
    2006, DOI 10.1002/047174882X) is a paywalled textbook and could not be retrieved directly. \
    Internal Lean inspection of ae_tendsto_neg_logb_markovApprox found no defects. Not yet \
    verified."
  scope := "First half only, (16.187). The second half, (16.188), which conditions on the \
    infinite past, is smb-infinite-past, and shannon-mcmillan-breiman applies both to the \
    two-sided process. The process is the source's (p. 644): a probability space with an \
    ergodic measure-preserving T and a measurable X with finitely many values (the \
    source's finite alphabet), Xₙ = X ∘ Tⁿ for n ≥ 0. Stationary and ergodic are mathlib's \
    MeasurePreserving and Ergodic, stated with preimages: P(T⁻¹A) = P(A), and every \
    measurable A with T⁻¹A = A has measure 0 or 1; the source states them with images, \
    P(TA) = P(A) and TA = A a.e. The laws of the blocks (X₀, …, Xₙ₋₁) are packaged as a \
    StationarySource (StationarySource.ofMeasurePreserving), and Hₖ is its \
    nextLetterEntropy k, H(Xₖ | X₀ … Xₖ₋₁), the form (16.174). pₖ is (16.180) with the \
    conditional probabilities p(xᵢ | xᵢ₋ₖ … xᵢ₋₁) of the source, taken as the ratio of \
    block probabilities, 0 where the conditioning block has probability 0; for n < k, \
    where the source leaves pₖ undefined, the product is empty. The logarithm is log₂, the \
    book's convention from §2.1 (§16.8 names no base, and the limit holds in any base with \
    H in the same unit), and Real.logb gives 0 at 0; almost surely every block of the \
    process has positive probability, so this never occurs on the event of the theorem. \
    The proof is the source's: the first block over n tends to 0, and the rest is a \
    Birkhoff sum of −log p(Xᵢ | Xᵢ₋ₖ … Xᵢ₋₁), to which Birkhoff's ergodic theorem \
    (Einsiedler and Ward, Theorem 2.30, birkhoff-pointwise-ergodic-theorem) applies."
