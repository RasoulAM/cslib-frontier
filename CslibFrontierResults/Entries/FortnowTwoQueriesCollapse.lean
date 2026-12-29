/-
Copyright (c) 2026 Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Olivia Daniels
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Complexity.Classes.Oracle.TwoQueries.SeedTest
import CslibFrontier.Computability.Complexity.Classes.Oracle.TwoQueries.Sigma2Form
import CslibFrontier.Computability.Complexity.Classes.Oracle.TwoQueries.WinWinInst

/-! # Collected results: Fortnow's win-win lemma and two-queries collapse -/

register_result "fortnow-two-queries-collapse" where
  title := "Fortnow: PH = P^{NP[1]} if P^{NP[1]} = P^{NP[2]} (Theorem 1), conditional on the \
    cited Theorems 2 and 3"
  topic := "oracle complexity"
  sources := [
    { paper := Fortnow2026,
      theorem := "Theorem 1",
      locator := "Preprint of December 2026, revision 0325a7f45061 of fortnow/AI-Papers: \
        Theorem 1 on p. 1, proof in Section 6, pp. 8-9 (Theorems 2 and 3 on p. 3, Lemma 8 and \
        Corollary 9 on p. 5, and Lemma 10 on p. 6 are used)" }
  ]
  theorems := [
    Cslib.Complexity.TwoQueries.PH_eq_PNPOne_of_twoQueryHypothesis
  ]
  corollaries := [
    Cslib.Complexity.TwoQueries.winWin,
    Cslib.Complexity.TwoQueries.sigma_two_normal_form,
    Cslib.Complexity.TwoQueries.seedTest_eq_true_iff,
    Cslib.Complexity.TwoQueries.exists_seed_of_fooling
  ]
  review := .agentReviewed
  reviewNote := "Independent agent source check (not human review). A six-point check by a \
    separate-context Claude Code agent, not the author, on 2026-12-29 read the pinned PDF \
    (SHA-256 bc78b0631e265b66, text extraction with printed page numbers) against winWin, \
    PH_eq_PNPOne_of_twoQueryHypothesis and the definitions they use at commit 6fcc725588 \
    (https://github.com/cslib-community/cslib-frontier/pull/24373#issuecomment-8196833024). \
    Its first pass, at commit 78c970dfaf, found that the scope omitted that M decides a language \
    and that Theorem 1 assumed Cai's part of Theorem 2, which the library proves; both are fixed \
    at the checked commit. A delta check by the same agent at commit 2b4bbe4916, where this \
    entry registers Theorem 1 only and Lemma 10 moved to fortnow-two-queries-win-win, passed \
    (https://github.com/cslib-community/cslib-frontier/pull/24387#issuecomment-8198395002). \
    It did not inspect the Lean proofs or rendered page images; the two-sided bound of Theorem 3 \
    on p. 3 was also confirmed by visual inspection in an earlier check of this entry (Gemini, \
    2026-12-27, commit f8f729208858, #23185)."
  scope := "PH_eq_PNPOne_of_twoQueryHypothesis is Theorem 1, PH = P^{NP[1]} from P^{NP[2]} ⊆ \
    P^{NP[1]}, conditional on two results that the paper cites from published work. Theorem 2 \
    enters as the implications TwoQueryHypothesis -> PNPCollapse (P^NP ⊆ P^{NP[1]}, \
    Buhrman-Fortnow) and TwoQueryHypothesis -> Σ₂ ⊆ S₂P (Fortnow-Pavan-Sengupta), which are not in \
    the library; its third part, Cai's S₂P ⊆ ZPP^NP, is Cslib.Complexity.S2P_subset_ZPPNP. Theorem \
    3 (HardTablePRG, a pseudorandom generator from one hard truth table, after \
    Impagliazzo-Wigderson, Kabanets-van Melkebeek, and Umans) is not in the library. It uses the \
    corollary winWin, Lemma 10 for a machine that decides a language, which is the case that \
    Section 6 uses; Lemma 10 as stated is winWinOutput, the entry fortnow-two-queries-win-win. \
    Formal-setting departures: HardTablePRG states Theorem 3 only for unit fractions δ = 1/e (Lean \
    uses e = 4*d with L = h^d, where Section 6 on p. 8 uses δ = 1/(16d)); the requests of Lemma 8 \
    and the gap of Lemma 10 are at least as long as the paper's bounds rather than of exact \
    length; the satisfiability problem is CNF-SAT (encCNF '' SAT) rather than Circuit-SAT; and the \
    paper's binary search over the steps followed by a prefix search is one search for the least \
    accepting run, which carries its tableau. The four-premise assembly step of Section 6 is \
    PH_eq_PNPOne_of_pnpCollapse_of_winWin."
