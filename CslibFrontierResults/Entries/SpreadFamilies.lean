/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Probability.Spread.Exceptional

/-!
# Talagrand's spread laws, weak smallness and thinning conjectures
-/

register_result "talagrand-small-family-weakly-small" where
  title := "A small family is weakly small at the same parameter"
  topic := "probability"
  sources := [
    { paper := Talagrand2010Small, theorem := "Proposition 6.2",
      locator := "Author manuscript, p. 6, following (6.3)" }
  ]
  theorems := [Cslib.Probability.Spread.IsSmall.isWeaklySmall]
  review := .agentReviewed
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review) against \
    Talagrand2010Small (author manuscript michel.talagrand.net/preprints/small.pdf, SHA-256 \
    4963c2394492c4aadf18d2a67749cbb72814a0684a9657b7c5b72f182f2d9e3c): verified Proposition 6.2 on \
    p. 6 following (6.3), together with Definitions 5.5 and 6.1. IsSmall.isWeaklySmall faithfully \
    matches the source statement and definitions."
  scope := "For a finite ground set and p > 0, an integral cover of cost at most one half \
    yields a probability witness whose normalized cover score is at least two on the family."

register_result "talagrand-weak-smallness-spread-witness" where
  title := "Failure of weak smallness yields a spread probability measure"
  topic := "probability"
  sources := [
    { paper := Talagrand2010Small, theorem := "Proposition 6.7(a)",
      locator := "Author manuscript, p. 7, following Definition 6.6" }
  ]
  theorems := [Cslib.Probability.Spread.exists_spread_of_not_isWeaklySmall]
  review := .agentReviewed
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review) against \
    Talagrand2010Small (author manuscript michel.talagrand.net/preprints/small.pdf, SHA-256 \
    4963c2394492c4aadf18d2a67749cbb72814a0684a9657b7c5b72f182f2d9e3c): verified Proposition 6.7(a) \
    on p. 7 following Definition 6.6. exists_spread_of_not_isWeaklySmall faithfully matches the \
    source statement, 2p-spread parameter, and support on A."
  scope := "For a finite ground set and p > 0, a family that fails weak p-smallness carries a \
    2p-spread probability law supported on that family."

register_result "talagrand-spread-obstruction-to-weak-smallness" where
  title := "A spread probability measure obstructs weak smallness"
  topic := "probability"
  sources := [
    { paper := Talagrand2010Small, theorem := "Proposition 6.7(b)",
      locator := "Author manuscript, p. 7, following Definition 6.6" }
  ]
  theorems := [Cslib.Probability.Spread.not_isWeaklySmall_of_spread]
  review := .agentReviewed
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review) against \
    Talagrand2010Small (author manuscript michel.talagrand.net/preprints/small.pdf, SHA-256 \
    4963c2394492c4aadf18d2a67749cbb72814a0684a9657b7c5b72f182f2d9e3c): verified Proposition 6.7(b) \
    and Definition 6.6 on p. 7. not_isWeaklySmall_of_spread faithfully matches the source \
    statement and definitions."
  scope := "A p-spread law supported on a family in a finite ground set rules out weak \
    p-smallness for p > 0. The weak cover uses a normalized score of at least two."

register_result "talagrand-thinning-conjecture-equivalence" where
  title := "Equivalence of Talagrand’s thinning conjectures 7.8 and 7.11"
  topic := "probability"
  sources := [
    { paper := Talagrand2010Small, theorem := "Equivalence of Conjectures 7.8 and 7.11",
      locator := "Author manuscript, pp. 10–11, after (7.11)" }
  ]
  theorems := [Cslib.Probability.Spread.conjecture78_iff_conjecture711]
  review := .agentReviewed
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review) against \
    Talagrand2010Small (author manuscript michel.talagrand.net/preprints/small.pdf, SHA-256 \
    4963c2394492c4aadf18d2a67749cbb72814a0684a9657b7c5b72f182f2d9e3c): verified Conjectures 7.8 \
    and 7.11 and both equivalence proofs on pp. 10-11. conjecture78_iff_conjecture711 faithfully \
    matches the source quantifiers, up-class domain, spread condition, and h(empty, J) = 1 \
    normalization."
  scope := "For up-classes in every finite dimension and 0 < p < 1, domination after thinning \
    and the existence of an event-dependent probability witness majorizing the thinning \
    profile give equivalent universal-constant conjectures."

register_result "talagrand-thinning-exceptional-family" where
  title := "Talagrand’s Conjecture 7.8 implies Conjecture 7.3 at half the thinning parameter"
  topic := "probability"
  sources := [
    { paper := Talagrand2010Small, theorem := "Implication from Conjecture 7.8 to Conjecture 7.3",
      locator := "Author manuscript, p. 10, proof following (7.9)" }
  ]
  theorems := [Cslib.Probability.Spread.conjecture73At_of_conjecture78At]
  review := .agentReviewed
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review) against \
    Talagrand2010Small (author manuscript michel.talagrand.net/preprints/small.pdf, SHA-256 \
    4963c2394492c4aadf18d2a67749cbb72814a0684a9657b7c5b72f182f2d9e3c): verified Conjecture 7.3 (p. \
    9) and the proof that Conjecture 7.8 implies Conjecture 7.3 with alpha/2 (p. 10, following \
    (7.9)). conjecture73At_of_conjecture78At faithfully matches the source statement and parameter \
    halving."
  scope := "Domination at α implies Conjecture 7.3 at α/2 for 0 < α < 1. For each up-class \
    and 0 < p < 1, the family on which thinning at α/2 exceeds the p-product probability \
    is weakly (αp/2)-small."
