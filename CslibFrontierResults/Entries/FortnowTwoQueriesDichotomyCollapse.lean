/-
Copyright (c) 2026 Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Olivia Daniels
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Complexity.Classes.Oracle.TwoQueries.DichotomyCollapse

/-! # Collected results: a search algorithm and a proof system that cannot both fail -/

register_result "fortnow-two-queries-dichotomy-collapse" where
  title := "Fortnow: a SAT search algorithm and a scaled proof system that cannot both fail \
    give P^NP ⊆ P^{NP[1]}, hence P^{NP[2]} ⊆ P^{NP[1]}"
  topic := "oracle complexity"
  sources := [
    { paper := Fortnow2026,
      theorem := "Theorem 15, (b) implies (a): a pair of a SAT search algorithm and a scaled \
        proof system such that at every scale the algorithm does not miss or the system is \
        complete gives P^NP = P^{NP[1]}",
      locator := "Preprint of December 2026, revision 0325a7f45061 of fortnow/AI-Papers, \
        Section 7.1, p. 10 (proof of (b) implies (a))" }
  ]
  theorems := [
    Cslib.Complexity.TwoQueries.Dichotomy.PWithOracle_subset_PWithOracleQueries_one,
    Cslib.Complexity.TwoQueries.Dichotomy.twoQueryHypothesis
  ]
  review := .agentReviewed
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review) against Fortnow2026 \
    (rev 0325a7f45061, SHA-256 bc78b0631e265b66), Section 7.1, Theorem 15 (statement p. 9, proof \
    of (b) => (a) p. 10): PWithOracle_subset_PWithOracleQueries_one and twoQueryHypothesis \
    faithfully formalize (b) => (a) from a Dichotomy pair, with decision-form search, CNF-SAT vs \
    Circuit-SAT, and omission of (a) => (b) clearly stated in scope. At commit 571d9d5a69 that \
    sentence of the scope points to the entry fortnow-two-queries-uniform-characterization, \
    which formalizes (a) => (b), and names Sections 3 to 6 for Theorem 1; a delta check by a \
    separate-context Claude Code agent, not the author, passed there \
    (https://github.com/cslib-community/cslib-frontier/pull/24485#issuecomment-8208168676). \
    Note: the source is an unrefereed preprint of December 2026 (AI-assisted by its own account)."
  scope := "The pair (D, P) of the paper's condition (b) is a hypothesis, the structure \
    Dichotomy: a polynomial-time search algorithm search (n, z) in decision form (it answers \
    true only for satisfiable z, which is weaker than returning an assignment, so the theorem \
    is the stronger one), a polynomial-time verifier verify (n, z, w) of proofs of length \
    bounded by a polynomial in n that are sound (a proof of z means z is unsatisfiable), and \
    the dichotomy that at every scale n either search accepts every satisfiable z of length at \
    most n or verify has a proof for every unsatisfiable z of length at most n. Malformed \
    strings count as unsatisfiable. The theorems say that such a pair gives P^NP ⊆ \
    P^{NP[1]} and so P^{NP[2]} ⊆ P^{NP[1]} (the other inclusion of the paper's (a), \
    P^{NP[1]} ⊆ P^{NP[2]}, is immediate), for the oracle encCNF '' SAT. The implication \
    (a) ⇒ (b) of Theorem 15, which needs the main Theorem 1 of the paper (Sections 3 to 6), \
    and the equivalence are the entry fortnow-two-queries-uniform-characterization. The \
    proof follows the paper: the machine's \
    transcript of queries is answered by search at the scale given by the running time, which \
    is polynomial-time computable (Turing.MultiTapePTM.computableInPolyTime_oracleReplies); in \
    NP one guesses a transcript certified at that scale, with a satisfying assignment for each \
    positive reply and a proof for each negative reply; a certified transcript is the true \
    one, and if the default transcript is wrong the search misses at that scale, so the \
    proofs are complete there and the true transcript is certified. The output is therefore \
    the default output xor one NP question, which is one request to satisfiability."
