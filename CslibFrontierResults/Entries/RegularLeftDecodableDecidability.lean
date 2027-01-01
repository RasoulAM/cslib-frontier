/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Languages.Code.RegularLeftDecodable

/-!
# Collected results: deciding left decodable codes for regular languages
-/

register_result "regular-left-decodable-decidability" where
  title := "Decidability of left decodable codes for regular languages"
  topic := "formal languages"
  sources := [
    { paper := JurgensenKonstantinidis1997,
      theorem := "Table 9.1 (row L_rdecodable, L_ldecodable: L_ldecodable for L regular)",
      locator := "Vol. 1, Ch. 8, §9, p. 576; Definition 4.4 on p. 538, left decodability by \
        duality on p. 539" }
  ]
  theorems := [
    Cslib.Language.accepts_reverseDFA
  ]
  review := .agentReviewed
  reviewNote := "Separate-context agent primary-source check by claude-source-main-23232 at main \
    commit f724b3064c against JurgensenKonstantinidis1997 (first edition, Vol. 1, Ch. 8; scan \
    SHA-256 10c9ada5…a83bab), printed pp. 522, 531, 538–539, 550, 559, 576 and 583–584 from \
    rendered page images: PASS (#23232, issuecomment-8228844214)."
  scope := "For any Mathlib DFA M over a finite alphabet with finitely many states, decidable \
    state equality and decidable acceptance, the computable definition \
    Cslib.Language.decidableLeftDecodableAccepts decides whether M.accepts is a code whose \
    reversal has some finite deciphering delay (IsUniquelyDecodable M.accepts ∧ ∃ d, \
    HasDecipheringDelay M.accepts.reverse d; left decodability, dual of Definition 4.4 for \
    the noiseless channel and η = *, p. 539), i.e. membership in L_ldecodable. The procedure \
    is original (the table cites [20] and gives no procedure): the subset construction on the \
    reversed transitions gives a DFA for the reversed language (accepts_reverseDFA), codes are \
    invariant under reversal, and the bounded-delay procedure \
    Cslib.Language.decidableRightDecodableAccepts (entry \
    regular-deciphering-delay-decidability) runs on that DFA. L_unif-synch for infinite \
    regular languages is the entry regular-uniform-synchronization-decidability. The ω-code \
    entry K^ω (Table 9.1, p. 576, referring to Theorem 3.2 for regular languages) is the entry \
    regular-omega-code-decidability, which also decides (−ω)-codes. Not formalized: the ζ-code \
    case and L_precirc. The source assumes an \
    alphabet with |X| > 1 (p. 522); the results here hold for every finite alphabet."
