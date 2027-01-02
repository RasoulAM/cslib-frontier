/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Languages.StarHeightOneDensity

/-! # Collected results: star height one and polynomial density -/

register_result "regular-star-height-one-polynomial-density" where
  title := "Star height one languages are the finite-substitution images of regular languages of \
    polynomial density"
  topic := "automata theory"
  sources := [
    { paper := Yu1997,
      theorem := "Theorem 3.9",
      locator := "Vol. 1, Ch. 2, §3.5, p. 82" }
  ]
  theorems := [
    Cslib.ForMathlib.Language.exists_starHeight_le_one_iff
  ]
  corollaries := [
    Cslib.ForMathlib.Language.IsRegular.starHeight_le_one_iff,
    Cslib.ForMathlib.Language.IsRegular.starHeight_eq_one_iff
  ]
  review := .externalAgentReviewed
  reviewNote := "Outside-authoring-fleet agent source check (0 human reviews) by \
    coordinator-codex-edemaine at 608175c69f7157d5e8ae57375528b42ef1e10f64 \
    (https://github.com/cslib-community/cslib-frontier/pull/22837#pullrequestreview-6567403650) \
    against Yu1997 (first edition, Vol. 1, Ch. 2; scan SHA-256 10c9ada5…a83bab), printed pp. 77, \
    80 and 82, Theorem 3.9 with Theorem 3.6 and the density definition: PASS. Earlier \
    separate-context author-fleet check: #22837 issuecomment-8090327004."
  scope := "Theorem 3.9: a regular language is of star height one if and only if it is the image \
    of a regular language of polynomial density under a finite substitution. Star height one is \
    read as at most one, as in the chapter's proof (finite languages, of star height zero, are \
    also such images); IsRegular.starHeight_eq_one_iff adds infiniteness for exactly one. The \
    headline is stated for a language L over any alphabet: L is r.matches' for a Mathlib \
    RegularExpression r with Cslib.ForMathlib.RegularExpression.starHeight r ≤ 1 iff there are a \
    finite alphabet β (in the universe of the alphabet of L), a regular P over β with \
    ∃ C k, ∀ n, ρ_P(n) ≤ C·(n+1)^k, and τ : β → Language α with every τ b finite, such that \
    Language.subst τ P = L. The corollaries restate it with Cslib.Language.IsRegular.starHeight \
    over a finite alphabet. Proof: the 'if' direction (called obvious in the chapter) uses \
    Theorem 3.6 to write P as a finite union of x y₁* z₁ ⋯ y_m* z_m, whose image is a \
    concatenation of finite languages and stars of finite languages. The 'only if' direction is \
    a structural induction on the expression rather than the chapter's renaming of starred \
    subexpressions to new letters: the images contain finite languages and stars of finite \
    languages and are closed under union and concatenation, with densities bounded by \
    Theorem 3.8 (d) and (f) over a sum alphabet."
