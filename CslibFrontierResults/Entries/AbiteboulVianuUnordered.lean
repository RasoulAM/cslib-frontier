/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Complexity.AbiteboulVianu.Unordered
import CslibFrontier.Computability.Complexity.AbiteboulVianu.Unordered.Pullback
import CslibFrontier.Computability.Complexity.AbiteboulVianu.Unordered.Quotient

/-! # Unordered Abiteboul–Vianu theorem and quotient engine -/

register_result "abiteboul-vianu-unordered" where
  title := "Unordered Abiteboul–Vianu theorem (FO(LFP) = FO(PFP) iff P = PSPACE)"
  topic := "descriptive complexity"
  sources := [
    { paper := Libkin2004, theorem := "Proposition 10.3, Theorem 11.26 (Abiteboul-Vianu), and \
        Corollary 11.27",
      locator := "Section 10.1 p. 180 (PDF p. 192) and Section 11.5 pp. 230-231 (PDF pp. 242-243)" }
  ]
  theorems := [
    Cslib.Logic.FO.Unordered.LFPDefinable.pfpDefinable,
    Cslib.Logic.FO.Unordered.forall_lfpDefinable_iff_pfpDefinable_iff_P_eq_PSPACE
  ]
  review := .agentReviewed
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review) against Libkin2004 \
    (SHA-256 dac2cdd4, Section 10.1 Proposition 10.3 p. 180, Section 10.2 Definitions 10.4 and \
    10.6 pp. 180-181, Section 11.5 Theorem 11.26 and Corollary 11.27 pp. 230-231): \
    LFPDefinable.pfpDefinable and forall_lfpDefinable_iff_pfpDefinable_iff_P_eq_PSPACE faithfully \
    formalize the unordered Abiteboul-Vianu theorem against native multi-tape P encBits = PSPACE \
    encBits, extending cleanly to arbitrary relational languages and small structures |M| <= 1. \
    AbiteboulVianu1995 (JCSS 1995) returned HTTP 403 and remains unverified. Pinned source: \
    Libkin2004 (https://homepages.inf.ed.ac.uk/libkin/fmt/fmt.pdf, 326 PDF pp., SHA-256 \
    dac2cdd4073f0232). Uninspected historical credit (AbiteboulVianu1995) kept out of sources."
  scope := "Full unordered Abiteboul–Vianu theorem on arbitrary finite relational structures \
    (arbitrary relational languages L : Language.{u, v}, arbitrary carrier universe \
    Bundled.{w} L.Structure, no built-in linear order, and no cardinality restriction—including \
    |M| = 0 with nullary relations and |M| = 1) against native multi-tape P encBits = PSPACE \
    encBits. Combines the ordered equivalence (Ordered.lean), finite sublanguage factoring \
    (PFP.exists_finite_sublanguage), finite-signature pure-FO cases for |M| ≤ 1, the canonical \
    k-pebble quotient engine (Quotient.lean), and the quotient-tuple pullback (Pullback.lean) in \
    both directions."

register_result "abiteboul-vianu-quotient-pullback" where
  title := "Quotient-tuple pullback of ordered FO(LFP) and FO(PFP) formulas"
  topic := "descriptive complexity"
  sources := [
    { paper := AbiteboulVianu1995, theorem := unverified, locator := unverified },
    { paper := Immerman1999, theorem := unverified, locator := unverified }
  ]
  theorems := [
    Cslib.Logic.FO.Unordered.Pullback.realize_eqvF,
    Cslib.Logic.FO.Unordered.Pullback.realize_bitF,
    Cslib.Logic.FO.Unordered.Pullback.wellFormed_onFormula,
    Cslib.Logic.FO.Unordered.Pullback.realize_onLFPSentence,
    Cslib.Logic.FO.Unordered.Pullback.realize_onPFPSentence
  ]
  review := .recorded
  reviewNote := "AI primary-source check blocked (source unavailable; not yet verified): all five \
    Lean theorems and supporting definitions in Pullback.lean were inspected with no internal \
    defects found, but neither cited source covering the LFP-definability of BIT and \
    quotient-tuple LFP/PFP pullback (AbiteboulVianu1995 and Immerman1999 Chapters 4, 10, and 12.6) \
    could be retrieved openly. Open Immerman1999 chapters cover only FO/SO query duals (Section \
    3.2) and a passing cross-reference to Exercise 4.18 (Section 5.1, p. 92)."
  scope := "Pullback component of the unordered Abiteboul–Vianu framework (wired into \
    abiteboul-vianu-unordered): given a closed checked FO(LFP) strict weak order ltF on \
    Fin k → M with surjective quotient ranking rank : (Fin k → M) → Fin q (2 ≤ q) and closed \
    FO(LFP) relation pullbacks, synthesizes checked FO(LFP) equality and BIT predicates and pulls \
    back ordered FO(LFP) and FO(PFP) sentences preserving exact truth on all finite structures."

register_result "abiteboul-vianu-canonical-pebble-quotient" where
  title := "Canonical k-pebble ordered quotient structure I_k(M) and FO(PFP) sentence translation"
  topic := "descriptive complexity"
  sources := [
    { paper := GurevichShelah1986, theorem := "Main Theorem, Corollary, and Section 3 Theorem 3",
      locator := "Section 0 p. 267 and Section 3 p. 276 (APAL 32, 1986)" },
    { paper := Libkin2004, theorem := "Theorem 11.20, Definition 11.22, Lemma 11.23, and Lemma \
        11.25(1)",
      locator := "Sections 11.4-11.5, printed pp. 227-232 (PDF pp. 239-244)" }
  ]
  theorems := [
    Cslib.Logic.FO.Unordered.Quotient.ltInf_isStrictWeakOrder,
    Cslib.Logic.FO.Unordered.Quotient.exists_quotRank,
    Cslib.Logic.FO.Unordered.Quotient.eqvInf_iff_pebbleWinsForever,
    Cslib.Logic.FO.Unordered.Quotient.exists_lfp_ltInf,
    Cslib.Logic.FO.Unordered.Quotient.realize_quotRelF,
    Cslib.Logic.FO.Unordered.Quotient.realize_translatePFPSentence
  ]
  review := .agentReviewed
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review) against Libkin2004 \
    (SHA-256 dac2cdd4, Sections 11.4-11.5, Theorem 11.20, Definition 11.22, Lemma 11.23, Lemma \
    11.25(1), pp. 227-232) and GurevichShelah1986 (SHA-256 9388a3ad, Section 0 Main Theorem and \
    Corollary p. 267; Section 3 Theorem 3 p. 276): all six quotient-engine theorems and supporting \
    LFP/IFP/PFP/pebble-game definitions match the sources and strictly generalize to arbitrary \
    parameters and arities. AbiteboulVianu1995 (JCSS 1995) returned HTTP 403 and remains \
    unverified. Pinned source: Libkin2004 (https://homepages.inf.ed.ac.uk/libkin/fmt/fmt.pdf, 326 \
    PDF pp., SHA-256 dac2cdd4073f0232) and GurevichShelah1986 \
    (https://web.eecs.umich.edu/~gurevich/Opera/70.pdf, APAL 32:265-280, 1986, 16 pp., SHA-256 \
    9388a3add27cfe99). Uninspected historical credit (AbiteboulVianu1995) kept out of sources."
  scope := "Core structural engine of the unordered Abiteboul–Vianu theorem (wired into \
    abiteboul-vianu-unordered) over any finite relational vocabulary v : Vocabulary L: constructs \
    the inflationary k-pebble refinement strict weak order ltInf (satisfying Mathlib's \
    IsStrictWeakOrder) whose incomparability relation equals infinite k-pebble equivalence, \
    proves uniform checked FO(LFP) definability via Gurevich–Shelah (IFP.toLFP), builds the \
    canonical ordered quotient I_k(M) on Fin q (2 ≤ q whenever 2 ≤ k and 2 ≤ |M|), and proves \
    exact FO(PFP) sentence translation between M and I_k(M)."
