/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Languages.Code.RegularUniformSynchronization

/-!
# Collected results: deciding uniformly synchronous codes for regular languages
-/

register_result "regular-uniform-synchronization-decidability" where
  title := "Decidability of uniformly synchronous codes for regular languages"
  topic := "formal languages"
  sources := [
    { paper := JurgensenKonstantinidis1997,
      theorem := "Table 9.1 (row L_unif-synch, L_circular: L_unif-synch for L regular)",
      locator := "Vol. 1, Ch. 8, §9, p. 576; Definition 4.2 on pp. 535–536" }
  ]
  theorems := [
    Cslib.Language.not_isUniformlySynchronous_accepts_iff,
    Cslib.Language.exists_isUniformlySynchronous_accepts_iff
  ]
  review := .agentReviewed
  reviewNote := "Separate-context agent primary-source check by claude-source-main-23890 at main \
    commit f724b3064c against JurgensenKonstantinidis1997 (first edition, Vol. 1, Ch. 8; scan \
    SHA-256 10c9ada5…a83bab), printed pp. 522, 535–536 and 576 from rendered page images: PASS \
    (#23890, issuecomment-8228798900)."
  scope := "For any Mathlib DFA M over a finite alphabet with finitely many states, decidable \
    state equality and decidable acceptance, the computable definition \
    Cslib.Language.decidableUniformlySynchronousCodeAccepts decides whether M.accepts is a \
    code that is uniformly synchronous for some delay (IsUniformlySynchronous; Definition 4.2 \
    for the noiseless channel and η = *), i.e. membership in L_unif-synch, including infinite \
    regular languages. The procedure is original (the table cites [73] and gives no \
    procedure): a failure of delay n is guessed as a word u w v whose letters carry their \
    region (u, w or v) and marks factorizing w into n codewords; \
    not_isUniformlySynchronous_accepts_iff shows that delay n fails iff one of two automata \
    syncFailDFA M left (left: u w ∉ M.accepts*, otherwise: w v ∉ M.accepts*) accepts such a \
    word with n marks (both step theorems assume M.start ∉ M.accept, that is \
    [] ∉ M.accepts, which the decision procedure derives from unique decodability); since \
    delays are monotone, exists_isUniformlySynchronous_accepts_iff reduces the existence of a \
    delay to the absence of reachable, co-accessible marked cycles. The automaton for \
    M.accepts* is the computable subset automaton Cslib.ForMathlib.DFA.starDFA. The finite \
    case is the entry regular-circular-code-decidability. The source assumes an alphabet with \
    |X| > 1 (p. 522); the results here hold for every finite alphabet."
