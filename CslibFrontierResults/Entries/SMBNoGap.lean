/-
Copyright (c) 2026 Maya Kaczorowski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Maya Kaczorowski
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Probability.Entropy.NoGap

/-!
# Collected results: the no-gap lemma of the Shannon–McMillan–Breiman theorem
-/

register_result "smb-no-gap-lemma" where
  title := "Conditional entropy given a growing past decreases to the entropy given the whole past"
  topic := "probability"
  sources := [
    { paper := CoverThomas2006, theorem := "Lemma 16.8.2",
      locator := "§16.8, p. 647, first half (Hₖ ↘ H∞); proof (16.193)–(16.196)" }
  ]
  theorems := [
    Cslib.Probability.antitone_tendsto_condEntropy_past
  ]
  corollaries := [
    Cslib.Probability.condEntropy_le_of_le,
    Cslib.Probability.tendsto_condEntropy_iSup,
    Cslib.Probability.condEntropy_antitone
  ]
  review := .recorded
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review): blocked because the \
    sole cited primary source CoverThomas2006 (Elements of Information Theory, 2nd ed., Wiley \
    2006, DOI 10.1002/047174882X) is a paywalled textbook and could not be retrieved directly. \
    Internal Lean inspection of antitone_tendsto_condEntropy_past and corollaries found no \
    defects. Not yet verified."
  scope := "First half only, Hₖ ↘ H∞. The second half, H = H∞, is \
    entropyRate_eq_entropyInfinitePast (smb-no-gap-rate) for the two-sided process of a \
    StationarySource; it uses this lemma and nextLetterEntropy_eq_condEntropy, which \
    identifies that process's Hₖ with nextLetterEntropy (Rate.lean). Here, the source's \
    finite-alphabet stationary ergodic process is generalized: X₀ is any measurable \
    random variable with finitely many values, its past \
    X₋₁, X₋₂, … is any sequence of measurable maps into any measurable space, and the \
    measure is any finite measure; neither stationarity nor ergodicity is used. Hₖ and H∞ \
    are defined in the form (16.194)–(16.195), E ∑ₓ −p(x | past) log₂ p(x | past), with \
    p(x | past) the conditional expectation (condExp) of the indicator of {X₀ = x}; the \
    source defines them as E[−log p(X₀ | past)] ((16.175), (16.178)) and equates the two \
    forms in (16.194) and (16.196), proved in general as integral_neg_logb_condProbObs \
    (smb-conditional-surprisal). The source takes Hₖ ↘ from stationarity and 'conditioning \
    does not increase entropy'; here the decrease is proved directly by conditional Jensen \
    for the concave −p log p, for any nested σ-algebras. The limit is the source's proof: \
    Lévy's upward theorem (mathlib's tendsto_ae_condExp), then bounded (here dominated) \
    convergence. The monotonicity and the limit along any filtration are stated \
    separately, as corollaries."
