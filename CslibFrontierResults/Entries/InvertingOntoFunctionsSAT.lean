/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Complexity.Classes.TFNP.PropositionQ.SAT

/-! # Fenner, Fortnow, Naik and Rogers: Q, Q′, and satisfying assignments -/

register_result "ffnr-q-sat" where
  title := "Proposition Q through satisfying assignments of SAT"
  topic := "structural complexity"
  sources := [
    { paper := FennerFortnowNaikRogers2003, theorem := "Theorem 1, (1) ⇔ (4) and (1) ⇔ (6)",
      locator := "6 Nov 1995 preliminary version (On Inverting Onto Functions), §3, p. 4" }
  ]
  theorems := [
    Cslib.Complexity.propositionQ_iff_SAT,
    Cslib.Complexity.propositionQ_iff_SAT_translate
  ]
  review := .agentReviewed
  reviewNote := "Independent source check on PR #12836 (issuecomment-7535400893) against the \
    6 Nov 1995 preliminary version."
  scope := "Theorem 1, (1) ⇔ (4) and (1) ⇔ (6), of the 6 Nov 1995 version of the paper, for Q \
    relative to an oracle in P (which includes the unrelativized statement). Satisfying \
    assignments are witnesses of the library's NP relation of SAT, and an NP machine accepting \
    SAT is an NP relation with language SAT. The source uses that the range of Cook's reduction \
    is in P; here the formulas of the library's Cook–Levin Levin reduction are padded with their \
    input by SAT.pad, which makes the input recoverable."

register_result "ffnr-q-prime-sat" where
  title := "Proposition Q′ through the first bit of satisfying assignments of SAT"
  topic := "structural complexity"
  sources := [
    { paper := FennerFortnowNaikRogers2003, theorem := "Theorem 3, (1) ⇔ (4) and (1) ⇔ (5)",
      locator := "6 Nov 1995 preliminary version (On Inverting Onto Functions), §3, p. 5" }
  ]
  theorems := [
    Cslib.Complexity.propositionQ'_iff_SAT,
    Cslib.Complexity.propositionQ'_iff_SAT_translate
  ]
  review := .agentReviewed
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review) against \
    FennerFortnowNaikRogers2003 (6 Nov 1995 preliminary version On Inverting Onto Functions at \
    https://cse.sc.edu/~fenner/papers/q.pdf, Section 3, p. 5, Theorem 3 items (1), (4), (5); \
    SHA-256 b74fc6c9291dcc56): verified visual page images of Theorem 3 and Proposition Q' \
    definitions against propositionQ'_iff_SAT and propositionQ'_iff_SAT_translate; paywalled TCS \
    2003 journal pagination was not separately inspected."
  scope := "Theorem 3, (1) ⇔ (4) and (1) ⇔ (5), of the 6 Nov 1995 version of the paper, for Q′ \
    relative to an oracle in P (which includes the unrelativized statement). Satisfying \
    assignments are witnesses of the library's NP relation of SAT, whose length is (encCNF \
    φ).length: for the empty formula φ = [], encCNF [] = [] so its unique witness is w = [] with \
    w.take 1 = [] (length 0), while for every nonempty formula φ ≠ [], (encCNF φ).length ≥ 1 so \
    w.take 1 has length 1 (a single bit, which for every satisfiable nonempty formula is the truth \
    value of its first occurring variable). An NP machine accepting SAT is an NP relation with \
    language SAT. The source uses that the range of Cook's reduction is in P; here the Cook-Levin \
    formula is padded with its input by SAT.pad and preceded by a tautological clause on the first \
    certificate variable, so bit 0 of a SAT witness equals the first certificate bit and SAT.unpad \
    on the tail recovers the input."
