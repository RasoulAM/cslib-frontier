/-
Copyright (c) 2026 Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Olivia Daniels
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Complexity.Parameterized.VertexCover.CliqueLocality
import CslibFrontier.Computability.Kolmogorov.MKtP.Locality
import CslibFrontier.Computability.MCSP.XorLocality

/-!
# Collected results: the upper halves of the locality barrier
-/

register_result "chen-et-al-locality-upper-bound-mktp" where
  title := "Chen–Hirahara–Oliveira–Pich–Rajgopal–Santhanam: MKtP at subpolynomial thresholds has \
    almost linear-size AND-O-XOR oracle circuits with small oracle fan-in"
  topic := "meta-complexity"
  sources := [
    { paper := ChenHiraharaOliveiraPichRajgopalSanthanam2020,
      theorem := "Proposition 39 (A1O)",
      locator := "ITCS 2020, Section 5.1.1, p. 70:26; Definition 11, p. 70:12" }
  ]
  theorems := [Cslib.Kolmogorov.localAndXorClass_MKtPAt]
  review := .agentReviewed
  reviewNote := "Codex source-fidelity worker checked the ITCS 2020 paper, Definition 11, \
    Section 3.1, and Proposition 39 (A1O), against Lean's Kt, threshold languages, \
    and oracle model."
  scope := "Unconditional, nonuniform. For every threshold s with s N ≤ N^ε at all large N for \
    each ε > 0, one oracle language and, at each length N, a conjunction of at most N/2 + 1 \
    oracle gates over parities and constants decides Kt ≤ s N. Lean's Kt charges the length of a \
    binary program (machine description and input) and the ceiling of the log₂ of steps of the \
    multi-tape machine. Each oracle gate has fan-in at most s N + 6·size N + 6 (size is the bit \
    length). At all large N there are at most N^(1+ε) leaves for each ε > 0. At N = 2^n and \
    s N = (log₂ N)^c, restricting the no-instances gives the source's gap in this machine model. \
    Leaves plus oracle gates plus one bound the circuit gates, hence N^1.01 eventually. The \
    oracle fan-in is polynomial in n, and the oracle language is unrestricted."

register_result "chen-et-al-locality-upper-bound-mcsp" where
  title := "Chen–Hirahara–Oliveira–Pich–Rajgopal–Santhanam: MCSP at size 2^o(n) has almost \
    linear-size Formula-XOR oracle circuits with oracle fan-in N^o(1)"
  topic := "meta-complexity"
  sources := [
    { paper := ChenHiraharaOliveiraPichRajgopalSanthanam2020,
      theorem := "Proposition 43 (B1O)",
      locator := "ITCS 2020, Section 5.1.2, p. 70:28; Definition 11, p. 70:12" }
  ]
  theorems := [Cslib.GapMCSP.localAndXorClass_yesSet]
  review := .agentReviewed
  reviewNote := "Codex source-fidelity worker checked the ITCS 2020 paper, Definitions 6 and 11 \
    and Proposition 43 (B1O), against Lean's MCSP promise, formula size, and oracle model."
  scope := "Unconditional, nonuniform. For every size bound s = 2^o(n) \
    (SubexponentiallyBounded s), one oracle language and, at each length N, a conjunction of at \
    most N/2 + 1 oracle gates, whose arguments are parities of the input and constants, decides \
    whether the word is the truth table of a function of circuit complexity at most s n, where N \
    = 2^n. The input problem measures De Morgan circuit size, counting AND, OR, NOT and constant \
    gates. At the source's two thresholds (floored), restricting the no-instances gives the \
    promise-problem statement in this basis. For each ε > 0, at all large N the oracle gates have \
    fan-in at most N^ε and lie directly above the parity leaves, and the number of leaves is at \
    most N^(1+ε), giving the source's N^1.01 budget eventually. The oracle language is \
    unrestricted."

register_result "chen-et-al-locality-upper-bound-gapand-mcsp" where
  title := "Chen–Hirahara–Oliveira–Pich–Rajgopal–Santhanam: MCSP at size 2^o(n) is a GapAND of \
    oracle gates of fan-in N^o(1) over parities, hence over quadratic-size formulas"
  topic := "meta-complexity"
  sources := [
    { paper := ChenHiraharaOliveiraPichRajgopalSanthanam2020,
      theorem := "Theorem 47 (D1O)",
      locator := "ITCS 2020, Section 5.1.4, p. 70:31; Definition 11, p. 70:12; Theorem 25, \
        p. 70:18" }
  ]
  theorems := [Cslib.GapMCSP.localGapAndXorClass_yesSet,
    Cslib.GapMCSP.localGapAndFormulaClass_yesSet]
  review := .agentReviewed
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review) against CHOPRS2020 \
    (ITCS 2020, LIPIcs 151:70, Section 5.1.4, Theorem 47 (D1O), p. 70:31; Definition 11, p. 70:12; \
    Theorem 25, p. 70:18; p. 70:4): faithful. Both the parity and quadratic-formula local GapAND \
    oracle upper bounds hold for every s = 2^o(n), specializing to s(n) = floor(2^sqrt(n)) with \
    GapAND 1/10 threshold and per-argument formula leaf count matching the paper. Pinned source: \
    https://drops.dagstuhl.de/storage/00lipics/lipics-vol151-itcs2020/LIPIcs.ITCS.2020.70/\
    LIPIcs.ITCS.2020.70.pdf \
    (LIPIcs 151:70, ITCS 2020, SHA-256 84b1d6b36082fa40)."
  scope := "Unconditional, nonuniform. For every size bound s = 2^o(n) \
    (SubexponentiallyBounded s), one oracle language and, at each length N, N + 1 oracle gates \
    of fan-in at most ℓ N = N^o(1), reading parities of the input and constants, such that every \
    gate answers 1 on a truth table of circuit complexity at most s n and at most a tenth of the \
    gates do on any other word (De Morgan basis of the library). The same holds with each \
    argument a De Morgan formula with at most 4^⌈log₂ N⌉ leaves (N^2 at the truth-table lengths \
    N = 2^n). The source's statement for MCSP[2^√n], a GapAND of fan-in O(N) over oracle gates \
    of fan-in N^o(1) over Formula[N^2], is the case s n = ⌊2^√n⌋. Formula size is counted for \
    each argument of an oracle gate, so one gate reads N^(2+o(1)) leaves in all. The proof the \
    source cites (Theorem 25) takes an oracle in NQP; no complexity bound on the oracle is \
    claimed here."

register_result "chen-et-al-locality-upper-bound-large-clique" where
  title := "Chen–Hirahara–Oliveira–Pich–Rajgopal–Santhanam: (n − k)-Clique for k = (log n)^C has \
    almost linear-size constant-depth oracle circuits with one small oracle gate"
  topic := "circuit complexity"
  sources := [
    { paper := ChenHiraharaOliveiraPichRajgopalSanthanam2020,
      theorem := "Proposition 50 (E1O)",
      locator := "ITCS 2020, Section 5.1.5, p. 70:33; Definition 11, p. 70:12" }
  ]
  theorems := [Cslib.Complexity.VertexCover.localAC0Class_largeCliqueWords]
  review := .agentReviewed
  reviewNote := "Codex source-fidelity worker checked the ITCS 2020 paper, Definition 11 and \
    Proposition 50 (E1O), against Lean's graph language, gate count, and oracle model."
  scope := "Unconditional, nonuniform. For natural C and every depth d ≥ 48C + 22 (negations \
    counted), there is a size bound S with S m ≤ m^(1+ε) at all large m for each ε > 0 such that \
    (n − (⌊log₂ n⌋)^C)-Clique, on the m = n(n−1)/2 edge bits of a graph on n vertices, has \
    circuits of depth d with at most S m gates and at most one oracle gate, of fan-in at most \
    (⌊log₂ n⌋)^(4C). The source states size m^(1+ε_d) with ε_d → 0 as d grows; here one S serves \
    all these depths. Words whose length is not a number of edges are rejected. No complexity \
    bound on the oracle is claimed."
