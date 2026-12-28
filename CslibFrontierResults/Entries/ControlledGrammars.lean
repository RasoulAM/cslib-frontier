/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Languages.ControlledGrammar.RegularControl
import CslibFrontier.Computability.Languages.ControlledGrammar.RandomContext

/-!
# Grammars with controlled derivations (Handbook of Formal Languages, Vol. 2, Ch. 3)
-/

register_result "controlled-grammars-matrix-programmed-regular-equivalence" where
  title := "Equivalence of regularly controlled, matrix, and programmed context-free grammars"
  topic := "automata theory"
  sources := [
    { paper := DassowPaunSalomaa1997, theorem := unverified, locator := unverified },
    { paper := DassowPaun1989, theorem := unverified, locator := unverified }
  ]
  theorems := [
    Cslib.Language.isRegularControlledCF_iff_isMatrixCF,
    Cslib.Language.isProgrammedCF_iff_isRegularControlledCF,
    Cslib.Language.isRegularControlledCFAC_iff_isMatrixCFAC,
    Cslib.Language.isProgrammedCFAC_iff_isRegularControlledCFAC
  ]
  review := .recorded
  reviewNote := "AI primary-source check blocked (source unavailable; not yet verified): cited \
    primary sources DassowPaunSalomaa1997 (doi:10.1007/978-3-662-07675-0_3) and DassowPaun1989 \
    (doi:10.1007/978-3-642-74932-2) are Springer paywalled and no open-access copy was retrieved; \
    Lean statements and helper definitions were inspected directly and show no internal defects; \
    not human review."
  scope := "Establishes the three-way equivalence L(rC, CF) = L(M, CF) = L(P, CF) without \
    appearance checking and L(rC, CF, ac) = L(M, CF, ac) = L(P, CF, ac) with appearance checking \
    for context-free core grammars (allowing erasing productions) over an arbitrary terminal type \
    `T`. The underlying translations (`toMatrixGrammar`, `toProgrammedGrammar`, \
    `toRegularControlledGrammar`, `toRegularControlledGrammarWithoutAC`) also apply to general \
    phrase-structure (`Domino`) rules. λ-free equivalence and Chomsky-hierarchy characterizations \
    with appearance checking (RE) remain open."

register_result "controlled-grammars-random-context-in-matrix" where
  title := "Random context grammars are simulated by context-free matrix grammars"
  topic := "automata theory"
  sources := [
    { paper := DassowPaunSalomaa1997, theorem := unverified, locator := unverified },
    { paper := DassowPaun1989, theorem := unverified, locator := unverified }
  ]
  theorems := [
    Cslib.Language.IsRandomContext.isMatrixCFAC,
    Cslib.Language.IsPermittingRandomContext.isMatrixCF
  ]
  review := .recorded
  reviewNote := "AI primary-source check blocked (source unavailable; not yet verified): cited \
    primary sources DassowPaunSalomaa1997 (doi:10.1007/978-3-662-07675-0_3) and DassowPaun1989 \
    (doi:10.1007/978-3-642-74932-2) are Springer paywalled and no open-access copy was retrieved; \
    Lean statements and helper definitions were inspected directly and show no internal defects; \
    not human review."
  scope := "Proves L(RC, CF) ⊆ L(M, CF, ac) for random context grammars with permitting and \
    forbidding nonterminal sets checked in the surrounding sentential form `p ++ q`, and \
    L(pRC, CF) ⊆ L(M, CF) when forbidding sets are empty, over an arbitrary terminal type `T` \
    with erasing productions permitted. The reverse inclusion L(M, CF, ac) ⊆ L(RC, CF) remains \
    open."
