/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.SymbolicDynamics.KriegerEmbedding
import CslibFrontier.Computability.SymbolicDynamics.Marker
import CslibFrontier.Computability.SymbolicDynamics.MarkovShift

/-! # Krieger's embedding theorem for mixing shifts of finite type -/

register_result "krieger-embedding" where
  title := "Krieger's embedding theorem for mixing shifts of finite type"
  topic := "automata theory"
  sources := [
    { paper := Krieger1982,
      theorem := "Lemma 2 and Theorem 3",
      locator := "Ergod. Th. & Dynam. Sys. 2 (1982), pp. 195-202, Lemma 2 and Theorem 3 on \
        p. 199 (PDF p. 5)" },
    { paper := BealPerrin1997,
      theorem := "Section 12, Theorem 14 (author updated copy, with mixing target hypothesis \
        restored)",
      locator := "author updated chapter copy miseAJourHandbook.pdf (Dec 17, 1999), Section 12, \
        p. 48 (confirms mixing hypothesis omitted verbatim)" }
  ]
  theorems := [
    Cslib.SymbolicDynamics.Subshift.properlyEmbeds_iff_of_isMixing_isSFT,
    Cslib.SymbolicDynamics.fullTwoShift_properlyEmbeds_reducible_equal_entropy
  ]
  corollaries := [
    Cslib.SymbolicDynamics.Subshift.topEntropy_lt_of_ssubset_of_isMixing_isSFT,
    Cslib.SymbolicDynamics.Subshift.properlyEmbeds_imp_of_isMixing_isSFT,
    Cslib.SymbolicDynamics.exists_markerSet
  ]
  review := .agentReviewed
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review) against Krieger1982 \
    (Ergod. Th. & Dynam. Sys. 2, pp. 195-202, SHA-256 b443bacc, Lemma 2 and Theorem 3 on p. 199) \
    and BealPerrin1997 (author updated chapter copy miseAJourHandbook.pdf, SHA-256 aaee2486, \
    Section 12, Theorem 14 on p. 48, confirming omitted mixing hypothesis): faithful across main \
    iff theorem, reducible boundary witness, and corollaries; Springer printed p. 503 not directly \
    inspected. Uninspected paywalled textbook reference (LindMarcus1995, Chapter 10, §10.1, \
    Theorem 10.1.1) kept out of sources. Pinned source: \
    https://www.cambridge.org/core/services/aop-cambridge-core/content/view/\
    1A63D60F432986459082642274B03DB3/S0143385700001516a.pdf/div-class-title-on-the-subsystems-of-\
    topological-markov-chains-div.pdf \
    (Ergod. Th. & Dynam. Sys. 2 (1982), pp. 195-202, Cambridge Core OA, SHA-256 b443baccc964c056); \
    http://igm.univ-mlv.fr/~beal/Recherche/Publications/miseAJourHandbook.pdf (author updated \
    chapter copy dated Dec 17, 1999, 55 pp., SHA-256 aaee2486f570a934)."
  scope := "For any two-sided subshift X over a finite alphabet A and any mixing shift of finite \
    type Y over a finite alphabet B, proves that X embeds properly into Y (via an injective, \
    non-surjective sliding block code) if and only if X.topEntropy < Y.topEntropy (in WithBot ℝ, \
    with ⊥ for the empty subshift) and X.leastPeriodCount p ≤ Y.leastPeriodCount p for every least \
    period p ≥ 1. Also proves the reducible boundary example \
    fullTwoShift_properlyEmbeds_reducible_equal_entropy: the full two-shift embeds properly into \
    its disjoint union with an isolated fixed point (a non-mixing SFT) with equal topological \
    entropy log 2, showing that the mixing hypothesis omitted in Béal-Perrin (1997, author updated \
    copy miseAJourHandbook.pdf, Section 12, Theorem 14, p. 48) is necessary for the strict entropy \
    inequality. Uses finite-alphabet subshifts on ℤ with the standard sliding-block-code / \
    higher-block-recoding / Krieger marker-lemma API; the irreducible non-mixing (periodic) \
    refinement of Krieger's theorem is not formalized."
