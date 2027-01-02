/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Languages.ContextFreeFiniteness

/-!
# Collected results: deciding finiteness of context-free languages
-/

register_result "context-free-finiteness-decidability" where
  title := "Decidability of finiteness of context-free languages"
  topic := "formal languages"
  original := true
  sources := []
  theorems := [
    Cslib.ForMathlib.ContextFreeGrammar.infinite_language_of_le,
    Cslib.ForMathlib.ContextFreeGrammar.finite_language_iff,
    Cslib.ForMathlib.ContextFreeGrammar.finite_language_iff_shortLanguage,
    Cslib.ForMathlib.ContextFreeGrammar.coe_shortLanguage_of_finite
  ]
  review := .agentReviewed
  reviewNote := "Separate-context agent check by claude-source-main-23928 at main commit \
    f724b3064c: original result (the source states none), checked as mathematics against the scope \
    and the Table 9.1 context: PASS (#23928, issuecomment-8228823510)."
  scope := "For a Mathlib ContextFreeGrammar g with decidable equality on nonterminals \
    (needed for pumpingBound), with p = pumpingBound g the explicit pumping \
    length (max 2 of the longest right-hand side, raised to one more than the number of \
    left-hand sides; pumping_lemma_of_le, which makes the existing pumping lemma's length \
    explicit): a word of g.language of length at least p makes the language infinite \
    (infinite_language_of_le); the language is finite iff all its words are shorter than p \
    (finite_language_iff, for any terminal type, since the rules use only finitely many \
    terminals); over a finite alphabet this holds iff it has no word of length in [p, 2p) \
    (finite_language_iff_shortLanguage), and then it equals the finite set shortLanguage g p \
    (coe_shortLanguage_of_finite). With membership tested by the existing Earley recognizer, \
    the computable instances decidableFiniteLanguage (for ContextFreeGrammar with decidable \
    equality on terminals and nonterminals, and for ListGrammar via the computable \
    ListGrammar.toCFG) decide finiteness over a finite alphabet. This is the standard textbook \
    argument (going back to Bar-Hillel, Perles and Shamir, not checked against a source here), \
    written for this library; the enumeration is exponential in p and meant as a decision \
    procedure, not an efficient one."
