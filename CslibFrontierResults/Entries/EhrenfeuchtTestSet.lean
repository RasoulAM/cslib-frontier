/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Languages.TestSet

/-!
# Ehrenfeucht's Conjecture: finite test sets for morphism equality
-/

register_result "ehrenfeucht-finite-test-set" where
  title := "Ehrenfeucht's Conjecture: finite test sets for morphism equality"
  topic := "combinatorics on words"
  sources := [
    { paper := HarjuKarhumaki1997, theorem := "Theorem 6.1",
      locator := "Chapter 7, Section 6.2" },
    { paper := AlbertLawrence1985, theorem := unverified, locator := unverified },
    { paper := Guba1986,
      theorem := "Ehrenfeucht's Conjecture (*) and constant-free free-monoid case of Theorem \
        (compactness of word equations)",
      locator := "Russian original Mat. Zametki 40(3), 1986 (Math-Net.Ru mzm5162): statement (*) \
        p. 321 & deduction p. 322; Theorem pp. 321-324 eqs. (2)-(3)" }
  ]
  theorems := [
    Cslib.Language.exists_finite_testSet,
    Cslib.Language.exists_finite_equivalent_subsystem
  ]
  corollaries := [
    Cslib.Language.exists_finite_testSet_language,
    Cslib.Language.not_exists_finite_testSet_of_infinite
  ]
  review := .recorded
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review) against original \
    primary source Guba1986 (Russian original Mat. Zametki 40(3):321-324, 1986, Math-Net.Ru \
    mzm5162, SHA-256 b00e65a9: statement (*) pp. 321-322 and constant-free free-monoid case of \
    Theorem pp. 321-324 eqs. (2)-(3); English translation Math. Notes 40(3):688-690 pagination \
    unverified). Verified all 2 theorems and 2 corollaries in TestSet.lean plus \
    Language.Hom.equivFreeMonoidHom; all 6 points match (note Guba's Theorem also treats free \
    groups and equations with constants, while Lean formalizes the constant-free free-monoid \
    compactness used for Ehrenfeucht's Conjecture). Co-cited HarjuKarhumaki1997 (Springer \
    paywalled; Crossref confirms Ch. 7 'Morphisms' DOI 10.1007/978-3-642-59136-5_7) and \
    AlbertLawrence1985 (ScienceDirect HTTP 403) were not locally read. Kept at .recorded because \
    co-cited source AlbertLawrence1985 remains unverified."
  scope := "Proves that every language `L ⊆ FreeMonoid α` over a finite alphabet `α` admits a \
    finite subset `F ⊆ L` on which agreement of any two free-monoid morphisms `g, h : FreeMonoid α \
    →* FreeMonoid β` (into an arbitrary target alphabet `β`, independent of `F`) is equivalent to \
    agreement on `L`, via compactness of systems of word equations proved from Hilbert's Basis \
    Theorem and an embedding of binary free monoids into `M₂(ℤ)`. Also bridges to CSLib's \
    `Language` / `Language.Hom` API and proves finiteness of `α` is sharp. Non-constructive; no \
    effective test-set construction is claimed. Guba1986 (Russian original Mat. Zametki \
    40(3):321-324, 1986) was inspected locally; paywalled HarjuKarhumaki1997 and \
    AlbertLawrence1985 were not locally inspected, so AlbertLawrence1985 locators remain \
    unverified."
