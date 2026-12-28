/-
Copyright (c) 2026 Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Olivia Daniels
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.MCSP.Magnification.GapAndXor

/-!
# Collected results: magnification from `NQuasiP ⊆ NC¹` into GapAND of Formula-XOR
-/

register_result "chen-et-al-magnification-gapand-formula-xor" where
  title := "Chen–Hirahara–Oliveira–Pich–Rajgopal–Santhanam: if MCSP[2^(n^(1/3))] is not a GapAND \
    of fan-in O(N) over Formula-XOR circuits of size N^ε, then NQP ⊄ NC¹"
  topic := "meta-complexity"
  sources := [
    { paper := ChenHiraharaOliveiraPichRajgopalSanthanam2020,
      theorem := "Theorem 25",
      locator := "ITCS 2020, Section 3.2.2, pp. 70:18–19; Formula-XOR size, Section 2.1, p. 70:11" }
  ]
  theorems := [Cslib.GapMCSP.not_NQuasiP_subset_NC_one_of_forall_not_gapAndFormulaXorClass]
  corollaries := [Cslib.GapMCSP.gapAndFormulaXorClass_yesSet_of_NQuasiP_subset_NC_one]
  review := .agentReviewed
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review) against CHOPRS2020 \
    (ITCS 2020, LIPIcs 151:70, Section 3.2.2, Theorem 25, pp. 70:18-70:19; Section 2.1, p. 70:11): \
    faithful. Quantifiers, NQuasiP vs NC 1, GapAND 1/10 threshold, Formula-XOR leaf size, and \
    generalization to arbitrary SubexponentiallyBounded s (including 2^(n^(1/3))) match Theorem \
    25, with minor formal-setting choices clearly documented in scope. Pinned source: \
    https://drops.dagstuhl.de/storage/00lipics/lipics-vol151-itcs2020/LIPIcs.ITCS.2020.70/\
    LIPIcs.ITCS.2020.70.pdf \
    (LIPIcs 151:70, ITCS 2020, SHA-256 84b1d6b36082fa40)."
  scope := "An implication; nothing is assumed beyond its hypothesis. If every language of \
    NQuasiP (nondeterministic multi-tape time 2^((log n)^O(1)), the source's NQP) is in NC 1 \
    (the library's nonuniform NC¹, equal to polynomial-size formulas), then for every size bound \
    s = 2^o(n) (SubexponentiallyBounded s) there is S with S N ≤ N^ε at all large N for each \
    ε > 0 such that, at every length N, a GapAND of N + 1 Formula-XOR circuits with at most S N \
    leaves each, constants included, has every input equal to 1 on a truth table of circuit \
    complexity at most s n (N = 2^n, De Morgan basis of the library) and at most a tenth of its \
    inputs equal to 1 on every other word of length N, including the words whose length is not a \
    power of two. The source's statement is the contrapositive at s n = ⌊2^(n^(1/3))⌋, with \
    fan-in O(N) and size N^ε for one ε > 0. Here the fan-in is exactly N + 1, which only weakens \
    the hypothesis, and the size bound N^ε is asymptotic (at all large N), the usual reading and \
    the bound the source's proof gives. The proof uses the small-bias code of \
    Alon–Goldreich–Håstad–Peralta in place of the source's linear code."
