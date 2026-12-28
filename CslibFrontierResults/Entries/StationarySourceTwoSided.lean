/-
Copyright (c) 2026 Maya Kaczorowski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Maya Kaczorowski
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Probability.Entropy.TwoSided

/-!
# Collected results: the two-sided process of a stationary source
-/

register_result "stationary-source-two-sided" where
  title := "A one-sided stationary process extends uniquely to a two-sided stationary process"
  topic := "probability"
  sources := [
    { paper := Gray1988, theorem := "proof of Lemma 8.6.3",
      locator := "§8.6, p. 188; existence by the Kolmogorov extension theorem, Theorem 2.7.1, \
        §2.7, p. 37" }
  ]
  theorems := [
    Cslib.Probability.StationarySource.map_twoSided_block,
    Cslib.Probability.StationarySource.eq_twoSided_of_map_block,
    Cslib.Probability.StationarySource.measurePreserving_shift_twoSided
  ]
  review := .agentReviewed
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review) against Gray (1988, \
    author revised edition dated January 2, 2010, ee.stanford.edu/~gray/arp.pdf, SHA-256 \
    cd667d1dcc3e09084626604dcf9fb07694dc0fe9cade5c2bedc41d46b5b1274c): verified §8.6 proof of \
    Lemma 8.6.3 (printed p. 188, PDF p. 200) and §2.7 Theorem 2.7.1 (printed p. 37, PDF p. 49). \
    map_twoSided_block, eq_twoSided_of_map_block, and measurePreserving_shift_twoSided faithfully \
    formalize existence, uniqueness, and shift invariance for countable alphabets with measurable \
    singletons, with edition pagination and alphabet restriction clearly disclosed in scope."
  scope := "The one-sided process is a StationarySource, the laws of its blocks (X₀, …, Xₙ₋₁), on \
    a countable alphabet with measurable singletons (so every subset is measurable); the \
    source's alphabets are standard. The source's statement: given a one-sided process m, \
    the stationary two-sided process p with p((Xₖ, …, Xₖ₊ₙ₋₁) ∈ F) = m((X₀, …, Xₙ₋₁) ∈ F) \
    for all integers k and all n-dimensional sets F, which this condition specifies \
    uniquely. Here map_twoSided_block is the condition for StationarySource.twoSided, \
    eq_twoSided_of_map_block the uniqueness, and measurePreserving_shift_twoSided the \
    stationarity, which the source states as part of p's definition and which follows from \
    the condition and uniqueness. The source states the embedding inside the proof of \
    Lemma 8.6.3 and assumes its existence without proof; here it is the Kolmogorov \
    extension theorem (Theorem 2.7.1, for standard alphabets), in mathlib's form for \
    Polish alphabets (isProjectiveLimit_projectiveLimit), applied to the alphabet with the \
    discrete topology. The citation is to the author's revised edition of January 2, 2010 \
    of the 1988 first edition (not the 2009 second edition); its page numbers differ from \
    the printed edition."
