/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Languages.Code.RegularDecipheringDelay

/-!
# Collected results: deciding bounded deciphering delay for regular languages
-/

register_result "regular-deciphering-delay-decidability" where
  title := "Decidability of right decodable codes (finite deciphering delay) for regular \
    languages"
  topic := "formal languages"
  sources := [
    { paper := JurgensenKonstantinidis1997,
      theorem := "Table 9.1 (row L_rdecodable, L_ldecodable: L_rdecodable for L regular)",
      locator := "Vol. 1, Ch. 8, §9, p. 576; Definition 4.4 and footnote 23 on p. 538; \
        p. 539 (the usual notion for η = * and the noiseless channel)" }
  ]
  theorems := [
    Cslib.Language.not_hasDecipheringDelay_accepts_iff,
    Cslib.Language.exists_hasDecipheringDelay_accepts_iff
  ]
  review := .agentReviewed
  reviewNote := "Separate-context agent primary-source check by claude-source-main-23175 at main \
    commit f724b3064c against JurgensenKonstantinidis1997 (first edition, Vol. 1, Ch. 8; scan \
    SHA-256 10c9ada5…a83bab), printed pp. 522, 531, 538–539, 550, 559, 576 and 583–584 from \
    rendered page images: PASS (#23175, issuecomment-8228843773)."
  scope := "For any Mathlib DFA M over a finite alphabet with finitely many states, decidable \
    state equality and decidable acceptance, the computable definition \
    Cslib.Language.decidableRightDecodableAccepts decides whether M.accepts is a code with \
    some finite deciphering delay (HasDecipheringDelay; Definition 4.4 for the noiseless \
    channel and η = *), i.e. membership in L_rdecodable. The procedure is original (the table \
    cites [20] and gives no procedure): a failure of delay d is guessed as a word over \
    α × Bool × Bool whose two marking tracks give the factorizations u v₁ … v_d and u' w, and \
    not_hasDecipheringDelay_accepts_iff shows that delay d fails iff the product automaton \
    delayDFA M accepts such a word with d + 1 marks on the first track (both step theorems \
    assume M.start ∉ M.accept, that is [] ∉ M.accepts, which the decision procedure derives \
    from unique decodability); a pumping argument \
    (exists_hasDecipheringDelay_accepts_iff) shows that a finite delay exists iff no \
    reachable, co-accessible state of delayDFA M lies on a cycle reading a first-track mark. \
    L_ldecodable (finite delay of the reversal) is the entry \
    regular-left-decodable-decidability; L_unif-synch for infinite regular languages is the \
    entry regular-uniform-synchronization-decidability. The ω-code entry K^ω (Table 9.1, \
    p. 576, referring to Theorem 3.2 for regular languages) is the entry \
    regular-omega-code-decidability, which also decides (−ω)-codes. Not formalized: the ζ-code \
    case and L_precirc. The source assumes an alphabet with \
    |X| > 1 (p. 522); the results here hold for every finite alphabet."
