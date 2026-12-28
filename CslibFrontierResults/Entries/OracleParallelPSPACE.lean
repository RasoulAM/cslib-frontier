/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Complexity.Classes.Oracle.ParallelNP
import CslibFrontier.Computability.Complexity.Classes.Oracle.PSPACE

/-!
# Collected results: parallel NP queries (`Θ₂P`) and oracle PSPACE
-/

register_result "buss-hay-pnplog-eq-pnpparallel" where
  title := "Buss–Hay collapse: P^{NP[O(log n)]} = P^{NP||}"
  topic := "complexity classes"
  sources := [
    { paper := BussHay1991, theorem := "Section 2.3 Theorem 7 (with Section 3 parallel-query \
        equivalence of <=^p_tt(NP))",
      locator := "Author-hosted journal manuscript PDF (UCSD), Section 2.3 p. 10 and Section 3 p. \
        11" },
    { paper := HemaspaandraOgihara2002, theorem := "Section 1.2 Proposition 1.13",
      locator := "Author-hosted Chapter 1 PDF, Section 1.2, printed pp. 18-19" }
  ]
  theorems := [Cslib.Complexity.PNPLog_eq_PNPParallel]
  scope := "Unconditional over every instance encoding enc : α ↪ List Bool. Matches polynomial \
    time making at most c * Nat.log 2 |enc a| + c adaptive queries to an NP encBits oracle \
    (Cslib.Complexity.PNPLog) with polynomial time making a single non-adaptive round of parallel \
    queries to an NP encBits oracle (Cslib.Complexity.PNPParallel)."
  review := .agentReviewed
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review) against BussHay1991 \
    UCSD journal manuscript PDF (SHA-256 a16421fc) and HemaspaandraOgihara2002 Chapter 1 PDF \
    (SHA-256 4d94e8a0): verified BussHay1991 Sec. 2.3 Theorem 7 (manuscript p. 10, with Sec. 3 p. \
    11; typeset I&C 91(1) pp. 86-102 pagination not separately checked) and \
    HemaspaandraOgihara2002 Sec. 1.2 Proposition 1.13 (printed pp. 18-19). PNPLog_eq_PNPParallel \
    matches cleanly. Pinned source: Buss-Hay 1991 author-hosted journal manuscript PDF \
    (https://mathweb.ucsd.edu/~sbuss/ResearchWeb/ttreduce/paper.pdf, 20 pp., SHA-256 \
    a16421fc75e4e686); Hemaspaandra-Ogihara 2002 author-hosted Chapter 1 PDF \
    (https://www.cs.rochester.edu/u/lane/=companion/self-reducible.pdf, 29 pp., SHA-256 \
    4d94e8a070c185d6)."

register_result "wagner-oddmaxsat-pnplog-complete" where
  title := "Wagner completeness: clause-count parity OddMaxSAT is P^{NP[O(log n)]}-complete"
  topic := "complexity classes"
  sources := [
    { paper := Wagner1990, theorem := unverified,
      locator := "SIAM Journal on Computing 19(5), pp. 833-846 (1990)" },
    { paper := Wagner1987, theorem := unverified,
      locator := "Theoretical Computer Science 51(1-2), pp. 53-80 (1987)" }
  ]
  theorems := [Cslib.Complexity.OddMaxSAT_PNPLogComplete]
  corollaries := [Cslib.Complexity.OddMaxSAT_mem_PNPLog]
  review := .recorded
  reviewNote := "Kept .recorded after the #23185 check (Gemini, 2026-12-27, commit f8f729208858, \
    results/source-check-audit.md; not human review): removed spurious HemaspaandraOgihara2002 \
    Section 1.2 citation from sources after direct inspection of \
    http://www.cs.rochester.edu/u/lane/=companion/self-reducible.pdf (SHA-256 4d94e8a070c185d6, \
    Section 1.2 pp. 18-22 covers Proposition 1.13 R^p_tt(NP) = P^{NP[O(log n)]} and sparse-set \
    collapses, not OddMaxSAT completeness; ParallelNP.lean:1253 docstring cleanup remains a \
    follow-up outside registry files). Primary papers Wagner1990 (DOI 10.1137/0219058) and \
    Wagner1987 (TCS 51(1-2):53-80) are paywalled/gated and remain uninspected; Lean statements \
    show no internal defects."
  scope := "Unconditional under polynomial-time many-one reductions (PolyTimeComplete). \
    Cslib.Complexity.OddMaxSAT is the clause-count parity MaxSAT language: CNF formulas φ over ℕ \
    (encoded by encCNF) whose maximum number of simultaneously satisfiable clauses \
    (MaxSAT.maxClauseScore φ) is odd (complete for Θ₂P = P^{NP[O(log n)]}, distinct from \
    lexicographically maximum satisfying assignment parity). HemaspaandraOgihara2002 Section 1.2 \
    (pp. 18-19, Proposition 1.13) supplies only the PNPLog = PNPParallel characterization used in \
    the proof, not OddMaxSAT completeness."

register_result "pspace-with-pspace-oracle-eq-pspace" where
  title := "An oracle in PSPACE adds nothing to PSPACE (PSPACE^A = PSPACE)"
  topic := "space complexity"
  sources := [
    { paper := AroraBarak09, theorem := unverified,
      locator := "Section 3.4 (oracle Turing machines)" },
    { paper := LadnerLynch1976, theorem := unverified,
      locator := "Section 2 (contrast with uncharged write-only query-tape model)" }
  ]
  theorems := [Cslib.Complexity.PSPACEWithOracle_eq_PSPACE]
  corollaries := [
    Cslib.Complexity.PSPACE_subset_PSPACEWithOracle,
    Cslib.Complexity.PSPACEWithOracle_subset_PSPACE,
    Cslib.Complexity.PSPACEWithOracle_empty,
    Cslib.Complexity.PWithOracle_subset_PSPACEWithOracle
  ]
  scope := "Unconditional over every instance encoding enc : α ↪ List Bool and every oracle \
    language A ∈ PSPACE encBits. Cslib.Complexity.PSPACEWithOracle charges output length, every \
    work tape, the pending oracle query buffer, and the answer tape against a polynomial bound in \
    |enc a| on the deterministic multi-tape oracle machine (Turing.MultiTapePTM.answerStep), \
    contrasting with Ladner–Lynch's uncharged write-only query-tape model for sublinear space."
  review := .recorded
  reviewNote := "AI primary-source check blocked (source unavailable; not yet verified): neither \
    AroraBarak09 (Section 3.4) nor LadnerLynch1976 (Section 2, DOI 10.1007/BF01683260) could be \
    retrieved for direct verification. Lean statements in Classes/Oracle/PSPACE.lean were \
    inspected and found internally sound."
