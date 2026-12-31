/-
Copyright (c) 2026 Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Olivia Daniels
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Complexity.Classes.Oracle.TwoQueries.FirstGap
import CslibFrontier.Computability.Complexity.Classes.Oracle.TwoQueries.UniformCharacterization

/-! # Collected results: a uniform characterization of the two-queries hypothesis -/

register_result "fortnow-two-queries-uniform-characterization" where
  title := "Fortnow: P^{NP[1]} = P^{NP[2]} iff there are a SAT search algorithm and a scaled \
    proof system that cannot both fail (Theorem 15), and Corollary 16 as printed, conditional \
    on the cited Theorems 2 and 3"
  topic := "oracle complexity"
  sources := [
    { paper := Fortnow2026,
      theorem := "Theorem 15 (both directions, with the proof of (a) implies (b)) and Corollary \
        16 (if P^{NP[1]} = P^{NP[2]}, every A in coNP is B ∪ C with B in NP and C in P/1, with A \
        agreeing with B or with C at every length)",
      locator := "Preprint of December 2026, revision 0325a7f45061 of fortnow/AI-Papers: the \
        definitions in Section 7 on p. 9; Section 7.1, Theorem 15 on p. 9, the proof of (a) \
        implies (b) on p. 10 and Corollary 16 on p. 10 (Remark 7 on p. 5 and Theorem 1 on p. 1 \
        are used)" }
  ]
  theorems := [
    Cslib.Complexity.TwoQueries.twoQueryHypothesis_iff_exists_finds,
    Cslib.Complexity.TwoQueries.exists_finds_of_twoQueryHypothesis,
    Cslib.Complexity.TwoQueries.coNP_eq_union_of_twoQueryHypothesis
  ]
  corollaries := [
    Cslib.Complexity.TwoQueries.exists_finds_of_PH_subset,
    Cslib.Complexity.TwoQueries.firstLang_mem_PH,
    Cslib.Complexity.TwoQueries.mem_firstLang_iff
  ]
  review := .agentReviewed
  reviewNote := "Independent agent source check (not human review). A six-point check by a \
    separate-context Claude Code agent, not the author, on 2026-12-30 read the pinned PDF \
    (SHA-256 bc78b0631e265b66, text extraction with printed page numbers) against \
    twoQueryHypothesis_iff_exists_finds, exists_finds_of_twoQueryHypothesis, \
    coNP_eq_union_of_twoQueryHypothesis, exists_finds_of_PH_subset, firstLang_mem_PH, \
    mem_firstLang_iff and the definitions they use at commit f450c86da6 \
    (https://github.com/cslib-community/cslib-frontier/pull/24485#issuecomment-8208167482). \
    It passed all six points and required two page fixes, which commit 571d9d5a69 applies with \
    its wording suggestions; a delta check by the same agent passed there \
    (https://github.com/cslib-community/cslib-frontier/pull/24485#issuecomment-8208168676). \
    After review, commit 02c97f847a changed the word code behind firstLang, and a delta check \
    by the same agent passed there \
    (https://github.com/cslib-community/cslib-frontier/pull/24485#issuecomment-8213522229). \
    After the second review, commit 07386f7b79 dropped the gap decoding hypotheses of \
    exists_finds_of_PH_subset, and a delta check by the same agent passed there \
    (https://github.com/cslib-community/cslib-frontier/pull/24485#issuecomment-8238947450). \
    These checks did not inspect the Lean proofs or rendered page images. A separate six-point \
    source check by an AI agent outside the authoring fleet (coordinator-codex-edemaine) at \
    commit cdc5b6310c read the pinned PDF (same SHA-256) against the statements, their \
    supporting definitions and the witness construction, and passed with no required fixes \
    (https://github.com/cslib-community/cslib-frontier/pull/24485#pullrequestreview-6568318895)."
  scope := "twoQueryHypothesis_iff_exists_finds is Theorem 15, under the hypotheses of \
    Theorem 1 named below: P^{NP[2]} ⊆ P^{NP[1]} (the \
    two-queries hypothesis TwoQueryHypothesis, equivalent to the paper's (a) since one query is \
    at most two) holds exactly when there is a pair Dichotomy (a polynomial-time search \
    algorithm and a scaled proof system with proofs of length polynomial in the scale, sound, \
    such that at every scale n the algorithm finds every satisfiable z of length at most n or \
    the system proves every unsatisfiable z of length at most n) whose search returns satisfying \
    assignments (Dichotomy.Finds: a polynomial-time find gives the candidate assignment, and the \
    search succeeds on z exactly when z encodes a formula that it satisfies, so the paper's \
    D(1^n, z) is find (n, z) on success and ⊥ otherwise). exists_finds_of_twoQueryHypothesis is \
    (a) ⇒ (b), and (b) ⇒ (a) is Dichotomy.twoQueryHypothesis of the entry \
    fortnow-two-queries-dichotomy-collapse, which needs only the decision form of the search. \
    The direction (a) ⇒ (b) uses Theorem 1 of the paper, PH_eq_PNPOne_of_twoQueryHypothesis \
    of the entry fortnow-two-queries-collapse, and so has its hypotheses: Theorem 2 as the two \
    implications from the two-queries hypothesis to PNPCollapse (P^NP ⊆ P^{NP[1]}, \
    Buhrman-Fortnow) and to Σ₂ ⊆ S₂P (Fortnow-Pavan-Sengupta), and Theorem 3 (HardTablePRG), \
    which are published results the paper cites and are not in the library. \
    coNP_eq_union_of_twoQueryHypothesis is Corollary 16 as printed, from the two-queries \
    hypothesis under the same hypotheses, by Dichotomy.coNP_eq_union of the entry \
    fortnow-two-queries-dichotomy. exists_finds_of_PH_subset is the proof of (a) ⇒ (b) from \
    PH ⊆ P^{NP[1]} alone, with no other hypothesis: PH ⊆ P^{NP[1]} gives the two-queries \
    hypothesis (P^{NP[2]} ⊆ P^NP ⊆ Σ₂ ⊆ PH) and so the gap decoding data of Lemma 6 \
    (gap_decoding of the entry fortnow-two-queries-gap-decoding); the bits of the least \
    gap (firstLang, in PH by firstLang_mem_PH, with mem_firstLang_iff describing its bits) are \
    p ⊕ s ∘ q by equation (1), the search runs the self-reduction of z with the gap decoder \
    under each request q (n, i) and returns the first result that satisfies z (the search V^s \
    of Remark 7), and the proofs certify the answers s (q (n, i)) and then the gap or, if there \
    is none, a padding of z in the proof system E. Formal-setting departures: the satisfiability \
    problem is CNF-SAT (encCNF '' SAT) rather than Circuit-SAT, and strings that do not encode a \
    formula count as unsatisfiable, as in the paper; the gaps considered at scale n have \
    lengths between n and a polynomial N n, and the flag and the first gap u are N n + 2 bits, \
    the flag and then N n - |u| zeros, a one and u (Cslib.BitString.encodeWord), in place of \
    the flag and a gap of length exactly n in n + 1 bits; and the requests are padded to length at \
    least SAT.queryBound n, which bounds the formulas that the self-reduction of a formula of \
    size at most n asks about, where the paper pads to length at least n."
