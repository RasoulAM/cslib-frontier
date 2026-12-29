/-
Copyright (c) 2026 Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Olivia Daniels
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Complexity.Classes.Oracle.TwoQueries.WinWinInst
import CslibFrontier.Computability.Complexity.Classes.Oracle.TwoQueries.WinWinOutput

/-! # Collected results: Fortnow's win-win lemma -/

register_result "fortnow-two-queries-win-win" where
  title := "Fortnow: the win-win lemma for incomplete proof systems (Lemma 10)"
  topic := "oracle complexity"
  sources := [
    { paper := Fortnow2026,
      theorem := "Lemma 10",
      locator := "Preprint of December 2026, revision 0325a7f45061 of fortnow/AI-Papers: \
        Lemma 10 on p. 6, proof in Section 5, pp. 6-8 (Claim 11 on p. 7)" }
  ]
  theorems := [
    Cslib.Complexity.TwoQueries.winWinOutput
  ]
  corollaries := [
    Cslib.Complexity.TwoQueries.winWin
  ]
  review := .agentReviewed
  reviewNote := "Independent agent source check (not human review). A six-point check by a \
    separate-context Claude Code agent, not the author, on 2026-12-29 read the pinned PDF \
    (SHA-256 bc78b0631e265b66, text extraction with printed page numbers) against winWinOutput, \
    winWin and the definitions they use at commit 2b4bbe4916 \
    (https://github.com/cslib-community/cslib-frontier/pull/24387#issuecomment-8198395002). \
    It did not inspect the Lean proofs or rendered page images."
  scope := "winWinOutput is Lemma 10 with no hypothesis beyond its statement: for a sound proof \
    system E in NP (an NP set with no satisfiable CNF encoding, the paper's R) and a function M \
    computable within polynomial space (a deterministic machine that runs in polynomial space and \
    halts on every input; the definition also bounds the length of the output by the space bound, \
    as in the paper, where M(x) is read off a configuration of s(n) bits) there is d₀ such that \
    for every d ≥ d₀ a polynomial-time algorithm with a SAT oracle, on x, h and ℓ (h and ℓ in \
    unary) with h ^ d ≤ 2 ^ ℓ ≤ h ^ (2 d) and h at least a polynomial in |x| (depending on E, M \
    and d), outputs M(x), or a gap of E of length at least h, or a string of 2 ^ ℓ bits that is \
    not the truth table of a circuit of size t for any t with t ^ 4 ≤ h. The corollary winWin is \
    the case of a machine that decides a language, which is the case that Section 6 uses; \
    winWinOutput is derived from it by running its algorithm on the deciders of the bits of M(x) \
    and of the comparisons j < |M(x)|. Formal-setting departures: the gap is at least h long \
    rather than of length exactly h; the satisfiability problem is CNF-SAT (encCNF '' SAT) rather \
    than Circuit-SAT; and the paper's binary search over the steps followed by a prefix search is \
    one search for the least accepting run, which carries its tableau."
