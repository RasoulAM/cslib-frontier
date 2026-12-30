/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Languages.Code.ContextFreeHypercode

/-!
# Collected results: deciding hypercodes and uniform codes for context-free languages
-/

register_result "context-free-hypercode-uniform-decidability" where
  title := "Decidability of hypercodes and uniform codes for context-free languages"
  topic := "formal languages"
  sources := [
    { paper := JurgensenKonstantinidis1997,
      theorem := "Table 9.1 (row L_h, L_u: decidable always, always finite)",
      locator := "Vol. 1, Ch. 8, §9, p. 576; Theorem 6.2(e) on p. 553" }
  ]
  theorems := [
    Cslib.Language.isHypercode_language_iff,
    Cslib.Language.isUniformCode_language_iff
  ]
  review := .agentReviewed
  reviewNote := "Separate-context agent primary-source check by claude-source-main-23928 at main \
    commit f724b3064c against JurgensenKonstantinidis1997 (first edition, Vol. 1, Ch. 8; scan \
    SHA-256 10c9ada5…a83bab), printed pp. 522, 547–549, 552–554 and 575–576 from rendered page \
    images: PASS (#23928, issuecomment-8228823510)."
  scope := "Table 9.1 marks L_h and L_u as decidable 'always' (remark: 'always finite'), for L ⊆ \
    X⁺ given constructively (p. 575, footnote 40); the row names no language class. This entry \
    covers languages given by context-free grammars, and so linear ones: for a Mathlib \
    ContextFreeGrammar g over a finite alphabet with decidable equality on terminals and \
    nonterminals, the computable instances Cslib.Language.decidableIsHypercodeLanguage and \
    Cslib.Language.decidableIsUniformCodeLanguage decide whether g.language is a hypercode \
    (IsHypercode) or a uniform code (IsUniformCode); the ListGrammar versions cover grammars given \
    by lists of rules, in particular the linear grammars of the table's other rows. The regular \
    case is covered by instDecidableIsHypercodeAccepts and decidableExistsForallLengthEqAccepts, \
    which agree with these on languages without ε. The source's unrestricted 'always' (any \
    effectively given language) is not formalized; read literally, it cannot hold for every \
    effectively given language: by Rice's theorem the property is undecidable for recursively \
    enumerable presentations, since ∅ is a hypercode and a uniform code and X⁺ is neither (|X| > \
    1). IsHypercode (pre-existing) has no L ⊆ X⁺ condition, so {ε} is decided to be a hypercode, \
    while the source defines L_h only for subsets of X⁺, where the two agree; IsUniformCode \
    requires a positive common length and so excludes ε. The procedure is not taken from the \
    source, which gives none: such a language is finite (Theorem 6.2(e), IsHypercode.finite; \
    IsUniformCode.finite), so isHypercode_language_iff and isUniformCode_language_iff reduce the \
    question to finiteness and to the finite set shortLanguage g (pumpingBound g) of words shorter \
    than an explicit pumping length. Finiteness is decided as in the entry \
    context-free-finiteness-decidability. The source assumes an alphabet with |X| > 1 (p. 522); \
    the results here hold for every finite alphabet."
