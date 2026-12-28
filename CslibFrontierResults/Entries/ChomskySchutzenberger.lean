/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Languages.ChomskySchutzenberger
import CslibFrontier.Computability.Languages.ContextFreeLanguage

/-! # Collected results: Chomsky–Schützenberger representation by Dyck languages -/

register_result "chomsky-schutzenberger-dyck-representation" where
  title := "Chomsky–Schützenberger representation of context-free languages by Dyck languages"
  topic := "automata theory"
  sources := [
    { paper := AutebertBerstelBoasson1997,
      theorem := "Section 4.2, Theorem 4.2 (Chomsky–Schützenberger)",
      locator := "author chapter copy 1997CFLPDA.pdf (SHA-256 937f794b), §4.2, pp. 26-27" }
  ]
  theorems := [
    Cslib.Language.isContextFree_iff_exists_dyckLanguage_inf_isRegular
  ]
  corollaries := [
    Cslib.Language.isContextFree_dyckLanguage,
    Cslib.Language.dyckLanguage_eq_language_dyckMPDA,
    Cslib.Language.IsContextFree.image,
    Cslib.Language.IsContextFree.inf_isRegular
  ]
  review := .agentReviewed
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review) against \
    AutebertBerstelBoasson1997 (author chapter copy 1997CFLPDA.pdf, SHA-256 937f794b, Section 1.2 \
    pp. 4-5 and Section 4.2 Theorem 4.2 pp. 26-27): faithful across main theorem and all four \
    corollaries. Pinned source: http://www-igm.univ-mlv.fr/~berstel/Articles/1997CFLPDA.pdf \
    (author chapter copy of Handbook of Formal Languages Vol. 1 Ch. 3, 66 pp., SHA-256 \
    937f794b84683e7f)."
  scope := "Over any target alphabet Symbol : Type* (generalizing the source's finite alphabet, \
    since a Mathlib ContextFreeGrammar has finitely many rules and mentions only finitely many \
    terminals), proves both directions of the Chomsky–Schützenberger representation theorem: a \
    language L is context-free iff there exist a finite bracket alphabet B : Type, a regular \
    language K over DyckSymbol B, and a word homomorphism φ : Language.Hom (DyckSymbol B) Symbol \
    such that L = (dyckLanguage B ⊓ K).image φ. Reuses MPDA single-stack well-nested semantics \
    (dyckMPDA, MPDA.WellNested) and CSLib's Language.Hom and DA.FinAcc APIs, proving closure of \
    context-free languages under arbitrary (including erasing) homomorphic images and intersection \
    with regular languages without requiring normal forms or excluding the empty word."
