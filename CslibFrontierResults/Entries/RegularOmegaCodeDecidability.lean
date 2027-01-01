/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Languages.Code.RegularOmegaDecision

/-!
# Collected results: deciding whether a regular language is an ω-code or a (−ω)-code
-/

register_result "regular-omega-code-decidability" where
  title := "Decidability of the ω-code and (−ω)-code properties for regular languages"
  topic := "formal languages"
  original := false
  sources := [
    { paper := JurgensenKonstantinidis1997,
      theorem := "Theorem 3.2 (cases η = ω and η = −ω)",
      locator := "Vol. 1, Ch. 8, §3, pp. 527–528" }
  ]
  theorems := [
    Cslib.Language.isOmegaCode_accepts_iff,
    Cslib.Language.isNegOmegaCode_accepts_iff
  ]
  corollaries := [
    Cslib.Language.not_isOmegaCode_of_hasOmegaLasso,
    Cslib.Language.hasOmegaLasso_of_ne,
    Cslib.Language.exists_factorization_of_marked
  ]
  review := .agentReviewed
  reviewNote := "Two separate-context agent source checks (0 human reviews) at head 02315b6f77 \
    against JurgensenKonstantinidis1997 (Handbook of Formal Languages vol. 1, ch. 8, PDF SHA-256 \
    10c9ada5; Theorem 3.2 p. 527, proof sketch p. 528, conventions pp. 516–525): \
    coordinator-codex-source-23838, outside the authoring fleet, PASS \
    (https://github.com/cslib-community/cslib-frontier/pull/23838#pullrequestreview-6579876689), \
    and claude-source-23838-r3, a delta check over the r2 check at bb969aa94b, PASS \
    (https://github.com/cslib-community/cslib-frontier/pull/23838#issuecomment-8269166897). Both \
    checked the two headline statements, both decision instances and the scope. After that \
    head, the divergence component of pairDFA was rebuilt from markSeenDFA with the same \
    transitions, start and acceptance; the registered statements did not change."
  scope := "Original procedure; the source gives only a proof sketch (p. 528: overlaps of \
    codewords, and periodicity of overlap sequences for regular K) and attributes the ω case and \
    the ζ case to other papers, which were not consulted. For any Mathlib DFA M over an inhabited \
    alphabet with finitely many states and decidable acceptance, M.accepts is an ω-code \
    (IsOmegaCode, from omega-codes) iff M.start is not accepting and the product automaton \
    pairDFA M of regular-code-decidability has no lasso (HasOmegaLasso): a state reachable from \
    the start in which the two marking tracks have differed, the first track is at a factor end \
    and the second is not dead, together with a loop from that state back to itself that marks \
    both tracks. A lasso z₁ z₂ gives two distinct factorizations of the ω-word z₁ z₂ z₂ ⋯; \
    conversely, two distinct factorizations give a lasso by pigeonhole on the states of pairDFA M \
    at the factor ends of the first factorization. Both conditions are reachability questions in \
    finite automata, giving the computable instances \
    Cslib.Language.instDecidableIsOmegaCodeAccepts and instDecidableIsNegOmegaCodeAccepts for a \
    finite alphabet (checked by decide +kernel on {a}, an ω-code, and on {a, aa}, which is not \
    one). The (−ω) case reduces to the \
    ω case for the reversal, accepted by the subset construction on the reversed transitions \
    (reverseDFA, whose acceptance lemma accepts_reverseDFA is registered in \
    regular-left-decodable-decidability). The theorem assumes |X| > 1 and K ⊆ X⁺; the Lean \
    statements only need a nonempty (Inhabited) finite alphabet, and a language containing the \
    empty word gets the answer no. Not formalized: the case η = ζ (bi-infinite words)."
