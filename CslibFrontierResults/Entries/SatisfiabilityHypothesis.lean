/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Complexity.FineGrained.GapCMMSA
import CslibFrontier.Computability.Complexity.FineGrained.GapExactThreeSAT
import CslibFrontier.Computability.Complexity.FineGrained.GapHittingSet
import CslibFrontier.Computability.Complexity.FineGrained.GapIndependentSetClique
import CslibFrontier.Computability.Complexity.FineGrained.ChromaticNumberApproximation
import CslibFrontier.Computability.Complexity.FineGrained.CliqueCoverApproximation
import CslibFrontier.Computability.Complexity.FineGrained.GapFeedbackArcSet
import CslibFrontier.Computability.Complexity.FineGrained.GapFeedbackVertexSet
import CslibFrontier.Computability.Complexity.FineGrained.GapLabelCover
import CslibFrontier.Computability.Complexity.FineGrained.GapLabelCoverRepeated
import CslibFrontier.Computability.Complexity.FineGrained.GapLin
import CslibFrontier.Computability.Complexity.FineGrained.GapMaxCut
import CslibFrontier.Computability.Complexity.FineGrained.GapMaxExactThreeLin
import CslibFrontier.Computability.Complexity.FineGrained.GapMaxExactThreeSAT
import CslibFrontier.Computability.Complexity.FineGrained.GapMaxTwoSAT
import CslibFrontier.Computability.Complexity.FineGrained.GapSatisfiabilityHypothesis
import CslibFrontier.Computability.Complexity.FineGrained.GapSetCover
import CslibFrontier.Computability.Complexity.FineGrained.GapSmoothLabelCover
import CslibFrontier.Computability.Complexity.FineGrained.GapTwoCSP
import CslibFrontier.Computability.Complexity.FineGrained.GapTwoCSPAmplified
import CslibFrontier.Computability.Complexity.FineGrained.GapTwoCSPRegular
import CslibFrontier.Computability.Complexity.FineGrained.GapVertexCover
import CslibFrontier.Computability.Complexity.FineGrained.MaxThreeSATApproximation
import CslibFrontier.Computability.Complexity.FineGrained.PlanarSAT
import CslibFrontier.Computability.Complexity.FineGrained.RandomizedSatisfiabilityHypothesis
import CslibFrontier.Computability.Complexity.FineGrained.SATVariantsSH
import CslibFrontier.Computability.Complexity.FineGrained.SatisfiabilityHypothesis
import CslibFrontier.Computability.Complexity.FineGrained.Schaefer
import CslibFrontier.Computability.Complexity.FineGrained.SharpSatisfiabilityHypothesis
import CslibFrontier.Computability.Complexity.FineGrained.SharpThreeOccurrenceReduction
import CslibFrontier.Computability.Complexity.FineGrained.SharpTwoSATPower
import CslibFrontier.Computability.Complexity.FineGrained.WeakExponentialTimeHypothesis

/-!
# Collected results: the Satisfiability Hypothesis
-/

register_result "sh-fixed-width-size" where
  title := "The decision Satisfiability Hypothesis in terms of fixed-width formula size"
  topic := "fine-grained complexity"
  sources := [
    { paper := MITHardnessGroup2026SH,
      theorem := "Lemma 2.1 (decision case)",
      locator := "arXiv:2611.02650v2, §2.1, p. 5" }
  ]
  theorems := [Cslib.Complexity.SH_iff_KSAT]
  review := .agentReviewed
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review) against \
    arXiv:2611.02650v2 (16 Nov 2026), §2.1, Lemma 2.1 (decision case), p. 5: equivalence, width \
    bound k ≥ 3, size measures, and native encoding conventions match. Pinned source: \
    arXiv:2611.02650v2 (16 Nov 2026; https://arxiv.org/pdf/2611.02650v2.pdf; SHA-256 \
    279f40ba4af59dce)."
  scope := "On CNF ℕ with native binary labels (encCNF), unrestricted SAT has exponent measure \
    (occurring variables + clauses + literal occurrences), with polynomial overhead in encoded \
    input length. For each fixed k ≥ 3, SH is equivalent to the lack of a deterministic \
    multitape k-SAT solver with a fixed power saving in the exponent measured in occurring \
    variables plus clauses, with the same kind of polynomial overhead."

register_result "sharp-sh-fixed-width-size" where
  title := "The counting Satisfiability Hypothesis in terms of fixed-width formula size"
  topic := "fine-grained complexity"
  sources := [
    { paper := MITHardnessGroup2026SH,
      theorem := "Lemma 2.1 (counting case)",
      locator := "arXiv:2611.02650v2, §2.1, p. 5" }
  ]
  theorems := [Cslib.Complexity.SharpSH_iff_SharpKSAT]
  review := .agentReviewed
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review) against \
    arXiv:2611.02650v2 (16 Nov 2026), §2.1, Lemma 2.1 (counting case), p. 5 (proof pp. 5-6): #SH \
    <-> #kSAT size formulation equivalence matches. Pinned source: arXiv:2611.02650v2 (16 Nov \
    2026; https://arxiv.org/pdf/2611.02650v2.pdf; SHA-256 279f40ba4af59dce)."
  scope := "With native binary CNF inputs (encCNF) and binary outputs (encNat), exact counts \
    range over occurring variables. The unrestricted exponent measures occurring variables, \
    clauses, and literal occurrences. For each fixed k ≥ 3, the equivalent fixed-width \
    exponent measures occurring variables plus clauses. The deterministic multitape bounds \
    allow polynomial overhead in encoded input length, and the width-guarded counter returns \
    zero on inputs outside the width bound."

register_result "sh-iff-weak-eth" where
  title := "The Satisfiability Hypothesis is equivalent to Weak ETH"
  topic := "fine-grained complexity"
  sources := [
    { paper := MITHardnessGroup2026SH,
      theorem := "Theorem 2.4 (decision case)",
      locator := "arXiv:2611.02650v2, §2.3, p. 7" }
  ]
  theorems := [Cslib.Complexity.SH_iff_WeakETH]
  review := .agentReviewed
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review) against \
    arXiv:2611.02650v2 (16 Nov 2026), §2.3, Theorem 2.4 (decision case), p. 7: SH <-> WeakETH \
    equivalence and native binary-CNF/occurring-variable conventions match. Pinned source: \
    arXiv:2611.02650v2 (16 Nov 2026; https://arxiv.org/pdf/2611.02650v2.pdf; SHA-256 \
    279f40ba4af59dce)."
  scope := "On native binary CNF inputs (encCNF), SH for unrestricted SAT is equivalent to \
    ruling out any fixed power saving in the exponent measured in occurring variables \
    for deterministic multitape 3SAT solvers. Both bounds allow polynomial overhead in \
    encoded input length. The 3SAT language rejects wider formulas."

register_result "sh-iff-weak-k-eth" where
  title := "The Satisfiability Hypothesis is equivalent to Weak k-ETH at every fixed width k ≥ 3"
  topic := "fine-grained complexity"
  sources := [
    { paper := MITHardnessGroup2026SH,
      theorem := "Corollary 2.5",
      locator := "arXiv:2611.02650v2, §2.3, p. 7" }
  ]
  theorems := [Cslib.Complexity.SH_iff_WeakKETH]
  review := .agentReviewed
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review) against \
    arXiv:2611.02650v2 (16 Nov 2026), §2.3, Corollary 2.5, p. 7: fixed-width equivalence SH <-> \
    WeakKETH k (with WeakETH = WeakKETH 3) for k ≥ 3 matches. Pinned source: arXiv:2611.02650v2 \
    (16 Nov 2026; https://arxiv.org/pdf/2611.02650v2.pdf; SHA-256 279f40ba4af59dce)."
  scope := "For fixed k ≥ 3, SH and Weak ETH are each equivalent to ruling out any fixed \
    power saving in the exponent measured in occurring variables for deterministic \
    multitape k-SAT solvers. Inputs use the native binary CNF encoding (encCNF), with \
    polynomial overhead in encoded input length and rejection of wider formulas."

register_result "sharp-sh-iff-weak-sharp-eth" where
  title := "The counting Satisfiability Hypothesis is equivalent to Weak #ETH"
  topic := "fine-grained complexity"
  sources := [
    { paper := MITHardnessGroup2026SH,
      theorem := "Theorem 2.4 (counting case)",
      locator := "arXiv:2611.02650v2, §2.3, p. 7" }
  ]
  theorems := [Cslib.Complexity.SharpSH_iff_WeakSharpETH]
  review := .agentReviewed
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review) against \
    arXiv:2611.02650v2 (16 Nov 2026), §2.3, Theorem 2.4 (counting case), p. 7: #SH <-> Weak #ETH \
    equivalence and native counting conventions match. Pinned source: arXiv:2611.02650v2 (16 Nov \
    2026; https://arxiv.org/pdf/2611.02650v2.pdf; SHA-256 279f40ba4af59dce)."
  scope := "With native binary CNF input (encCNF) and binary counts (encNat), #SH measures \
    occurring variables, clauses, and literal occurrences of unrestricted formulas. Weak #ETH \
    measures occurring variables of width-at-most-three formulas. Both rule out fixed power \
    savings for deterministic multitape counters with polynomial overhead in the encoded \
    input length. The width-three counter returns zero on wider formulas."

register_result "sh-implies-sharp-sh" where
  title := "The Satisfiability Hypothesis implies its counting counterpart"
  topic := "fine-grained complexity"
  sources := [
    { paper := MITHardnessGroup2026SH,
      theorem := "Decision-to-counting implication",
      locator := "arXiv:2611.02650v2, §2, p. 5" }
  ]
  theorems := [Cslib.Complexity.SH.sharpSH]
  review := .agentReviewed
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review) against \
    arXiv:2611.02650v2 (16 Nov 2026), §2, p. 5: SH -> #SH implication, binary count encoding, and \
    full CNF size measure match. Pinned source: arXiv:2611.02650v2 (16 Nov 2026; \
    https://arxiv.org/pdf/2611.02650v2.pdf; SHA-256 279f40ba4af59dce)."
  scope := "For deterministic multitape machines on native binary CNF inputs (encCNF), \
    a positive binary model count (encNat) decides satisfiability. Both hypotheses measure \
    occurring variables plus clauses plus literal occurrences and allow polynomial overhead in \
    the encoded input length. The polynomial bit-length bound for the count lets the positivity \
    test preserve the exponent power."

register_result "rsh-implies-rsharp-sh" where
  title := "Randomized decision SH implies randomized counting SH"
  topic := "fine-grained complexity"
  original := true
  sources := [
    { paper := MITHardnessGroup2026SH,
      theorem := "Deterministic decision-to-counting implication (background)",
      locator := "arXiv:2611.02650v2, §2, p. 5" }
  ]
  theorems := [Cslib.Complexity.rSH.rSharpSH]
  scope := "For seeded multitape machines on native binary CNF inputs (encCNF), a linear-time \
    positivity test on the returned binary count (encNat) decides satisfiability whenever the \
    count is correct. The test preserves the error bound of one third, and the counter's clock \
    bounds the cost of reading its output even on incorrect seeds. Both hypotheses measure \
    occurring variables plus clauses plus literal occurrences and allow polynomial overhead in \
    the encoded input length."

register_result "sh-exponent-transfer" where
  title := "Exponent transfer under the Satisfiability Hypothesis"
  topic := "fine-grained complexity"
  sources := [
    { paper := MITHardnessGroup2026SH,
      theorem := "Theorem 3.1",
      locator := "arXiv:2611.02650v2, §3, p. 8" }
  ]
  theorems := [Cslib.Complexity.SH.not_decidableInPowerExpTime_of_reduction]
  review := .agentReviewed
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review) against \
    arXiv:2611.02650v2 (16 Nov 2026), §3, Theorem 3.1, p. 8: statement, quantifiers, size blowup, \
    and native multitape encoding conventions match. Pinned source: arXiv:2611.02650v2 (16 Nov \
    2026; https://arxiv.org/pdf/2611.02650v2.pdf; SHA-256 279f40ba4af59dce)."
  scope := "Under SH, a deterministic multitape many-one reduction from ThreeSAT, with source \
    size s = occurring variables + clauses, time 2 ^ O((s + 1) ^ q) times a polynomial in the \
    source encoding length, and target parameter N = O((s + 1) ^ (b + η)) for every η > 0, \
    rules out a deterministic target solver in 2 ^ O((N + 1) ^ p) times a polynomial in the \
    target encoding length whenever b > 0, p > 0 and b * p < 1. The hypothesis q < 1 allows \
    q = 0 for polynomial-time reductions. The reduction's time bounds the length it writes."

register_result "rsh-fixed-width-size" where
  title := "The randomized Satisfiability Hypothesis in terms of fixed-width formula size"
  topic := "fine-grained complexity"
  sources := [
    { paper := MITHardnessGroup2026SH,
      theorem := "Lemma 2.1 and Theorem 7.1(a) (fixed-width size step)",
      locator := "arXiv:2611.02650v2, §2.1, p. 5 and §7, p. 11" }
  ]
  theorems := [Cslib.Complexity.rSH_iff_KSAT]
  review := .agentReviewed
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review) against \
    MITHardnessGroup2026SH (arXiv:2611.02650v2, Section 2.1 Lemma 2.1 p. 5 and Section 7 Theorem \
    7.1(a) proof p. 11): verified rSH, KSAT, SolvesWithErrorInPowerExpTime, and rSH_iff_KSAT; all \
    6 points match. Pinned source: MITHardnessGroup2026SH arXiv:2611.02650v2 (16 Nov 2026; \
    https://arxiv.org/pdf/2611.02650v2, SHA-256 279f40ba4af59dce)."
  scope := "For each fixed k ≥ 3, rSH for unrestricted SAT is equivalent to ruling out any \
    fixed power saving for k-SAT measured in occurring variables plus clauses. The seeded \
    multitape solvers have two-sided error at most one third and a worst-case time bound over \
    all seeds. The native binary CNF encoding allows polynomial overhead in actual input \
    length. The fixed-width language rejects wider formulas."

register_result "rsh-weak-rketh-equivalence" where
  title := "Randomized SH is equivalent to Weak randomized ETH"
  topic := "fine-grained complexity"
  sources := [
    { paper := MITHardnessGroup2026SH,
      theorem := "Theorem 7.1(a) (decision equivalences)",
      locator := "arXiv:2611.02650v2, §7, pp. 10–11" }
  ]
  theorems := [Cslib.Complexity.rSH_iff_WeakRKETH, Cslib.Complexity.rSH_iff_WeakRETH]
  review := .agentReviewed
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review) against \
    MITHardnessGroup2026SH (arXiv:2611.02650v2, Section 7, Theorem 7.1(a), pp. 10-11): verified \
    rSH, WeakRKETH, WeakRETH, rSH_iff_WeakRKETH, and rSH_iff_WeakRETH; all 6 points match. Pinned \
    source: MITHardnessGroup2026SH arXiv:2611.02650v2 (16 Nov 2026; \
    https://arxiv.org/pdf/2611.02650v2, SHA-256 279f40ba4af59dce)."
  scope := "For each fixed k ≥ 3, randomized SH is equivalent to the absence of a fixed \
    power saving for bounded-error k-SAT in the number of occurring variables. Width three \
    gives Weak randomized ETH. The seeded multitape solvers have two-sided error at most \
    one third and worst-case time bounds. The native binary encoding uses occurring \
    variables and charges polynomial overhead in the actual encoded length, including \
    repeated clauses and large labels. The fixed-width language rejects wider formulas. \
    The entry covers the decision equivalences."

register_result "rsharp-sh-fixed-width-size" where
  title := "Randomized counting SH in terms of fixed-width formula size"
  topic := "fine-grained complexity"
  sources := [
    { paper := MITHardnessGroup2026SH,
      theorem := "Lemma 2.1 and Theorem 7.1(a) (counting fixed-width size step)",
      locator := "arXiv:2611.02650v2, §2.1, pp. 5–6 and §7, p. 11" }
  ]
  theorems := [Cslib.Complexity.rSharpSH_iff_SharpKSAT]
  review := .agentReviewed
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review) against \
    MITHardnessGroup2026SH (arXiv:2611.02650v2, Section 2.1 Lemma 2.1 pp. 5-6 and Section 7 \
    Theorem 7.1(a) proof p. 11): verified rSharpSH, SharpKSAT, ComputesWithErrorInPowerExpTime, \
    and rSharpSH_iff_SharpKSAT; all 6 points match. Pinned source: MITHardnessGroup2026SH \
    arXiv:2611.02650v2 (16 Nov 2026; https://arxiv.org/pdf/2611.02650v2, SHA-256 279f40ba4af59dce)."
  scope := "For each fixed k ≥ 3, randomized counting SH is equivalent to ruling out a fixed \
    power saving for exact #kSAT measured in occurring variables plus clauses. The unrestricted \
    measure also includes literal occurrences. The seeded multitape machines have worst-case \
    time bounds and error at most one third for the exact binary count. The native CNF encoding \
    allows polynomial overhead in actual input length. The width-guarded counter returns zero \
    on wider formulas."

register_result "rsharp-sh-iff-weak-rsharp-eth" where
  title := "Randomized counting SH is equivalent to Weak randomized #ETH"
  topic := "fine-grained complexity"
  sources := [
    { paper := MITHardnessGroup2026SH,
      theorem := "Theorem 7.1(a) (counting equivalence)",
      locator := "arXiv:2611.02650v2, §7, pp. 10–11" }
  ]
  theorems := [Cslib.Complexity.rSharpSH_iff_WeakRSharpETH]
  review := .agentReviewed
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review) against \
    MITHardnessGroup2026SH (arXiv:2611.02650v2, Section 7, Theorem 7.1(a), pp. 10-11): verified \
    rSharpSH, WeakRSharpETH, SharpThreeSAT, and rSharpSH_iff_WeakRSharpETH; all 6 points match. \
    Pinned source: MITHardnessGroup2026SH arXiv:2611.02650v2 (16 Nov 2026; \
    https://arxiv.org/pdf/2611.02650v2, SHA-256 279f40ba4af59dce)."
  scope := "Randomized counting SH for unrestricted CNF is equivalent to ruling out a fixed \
    power saving in occurring variables for exact #3SAT. Both hypotheses use worst-case seeded \
    multitape time, exact binary outputs with error at most one third, and polynomial overhead \
    in the encoded input length. Counts are over occurring variables, and the width-three \
    counter returns zero on wider formulas."

register_result "rsh-exponent-transfer" where
  title := "Exponent transfer under the randomized Satisfiability Hypothesis"
  topic := "fine-grained complexity"
  sources := [
    { paper := MITHardnessGroup2026SH,
      theorem := "Theorem 7.1(b) (exponent transfer)",
      locator := "arXiv:2611.02650v2, §7, p. 11" }
  ]
  theorems := [Cslib.Complexity.rSH.not_solvesWithErrorInPowerExpTime_of_reduction]
  review := .agentReviewed
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review) against \
    MITHardnessGroup2026SH (arXiv:2611.02650v2, Section 7, Theorem 7.1(b), p. 11, and Section 3, \
    Theorem 3.1, p. 8): verified rSH, SolvesWithErrorInPowerExpTime, ComputableInPowerExpTime, and \
    rSH.not_solvesWithErrorInPowerExpTime_of_reduction; all 6 points match. Pinned source: \
    MITHardnessGroup2026SH arXiv:2611.02650v2 (16 Nov 2026; https://arxiv.org/pdf/2611.02650v2, \
    SHA-256 279f40ba4af59dce)."
  scope := "Under rSH, a deterministic reduction from 3SAT with source size s = occurring \
    variables + clauses, time 2 ^ O((s + 1) ^ q) times a polynomial in source encoding length, \
    and target parameter N = O((s + 1) ^ (b + η)) for every η > 0 rules out worst-case seeded \
    target time 2 ^ O((N + 1) ^ p) times a polynomial in target encoding length when q < 1, \
    b > 0, p > 0, and b * p < 1. The target may be a promise problem. The solver must run within \
    the bound on every seed and has two-sided error at most one third on promised inputs."

register_result "sh-iff-schaefer-cspsat" where
  title := "SH is equivalent to variable-count lower bounds for hard Boolean constraint languages"
  topic := "fine-grained complexity"
  sources := [
    { paper := MITHardnessGroup2026SH,
      theorem := "Corollary 4.1",
      locator := "arXiv:2611.02650v2, §4, p. 9" }
  ]
  theorems := [Cslib.Complexity.SH_iff_CSPSAT_numVars]
  review := .agentReviewed
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review) against \
    arXiv:2611.02650v2 (16 Nov 2026), §4, Corollary 4.1, p. 9: equivalence, six-polymorphism \
    Schaefer hardness hypothesis, variable-count measure, and native CSP encoding conventions \
    match. Pinned source: arXiv:2611.02650v2 (16 Nov 2026; https://arxiv.org/pdf/2611.02650v2.pdf; \
    SHA-256 279f40ba4af59dce)."
  scope := "For each fixed finite Boolean constraint language without a common Schaefer \
    polymorphism, SH is equivalent to the absence of a deterministic multitape solver with any \
    fixed power saving in the exponent measured in occurring variables. The native CSP encoding \
    uses binary variable labels and the time bound allows polynomial overhead in encoded input \
    length. The exact-arity language permits repeated variables and constraints and rejects \
    malformed scopes."

register_result "rsh-iff-schaefer-cspsat" where
  title := "Randomized SH and variable-count lower bounds for hard Boolean CSP"
  topic := "fine-grained complexity"
  original := true
  sources := [
    { paper := MITHardnessGroup2026SH,
      theorem := "Corollary 4.1 and Theorem 7.1 (background)",
      locator := "arXiv:2611.02650v2, §4, p. 9 and §7, pp. 10–11" }
  ]
  theorems := [Cslib.Complexity.rSH_iff_CSPSAT_numVars]
  scope := "For each fixed finite Boolean constraint language without a common Schaefer \
    polymorphism, rSH is equivalent to ruling out bounded-error seeded multitape solvers with \
    any fixed power saving in the exponent measured in occurring variables. The time bound \
    holds on every seed and allows polynomial overhead in the binary encoding length. Each CSP \
    reduction uses one solver call with error at most one third. The exact-arity language \
    rejects malformed scopes."

register_result "rsh-sat-three-occurrences" where
  title := "Randomized SH gives clause-count and variable-count bounds for 3SAT-3"
  topic := "fine-grained complexity"
  original := true
  sources := [
    { paper := MITHardnessGroup2026SH,
      theorem := "Theorem 7.1(b) (randomized transfer framework)",
      locator := "arXiv:2611.02650v2, §7, p. 11" }
  ]
  theorems := [
    Cslib.Complexity.rSH.not_solvesWithErrorInPowerExpTime_threeSATThree_numVars,
    Cslib.Complexity.rSH.not_solvesWithErrorInPowerExpTime_threeSATThree_length
  ]
  scope := "Under randomized SH, width-three 3SAT with at most three literal occurrences \
    per variable admits no bounded-error multitape solver at a fixed positive exponent \
    power below one in the occurring-variable count or the clause count. The binary CNF \
    encoding and the width and occurrence guards are part of the language. The solver may err \
    with probability at most one third on either answer. The time bound applies on every seed \
    and includes seed preparation and polynomial overhead in the input length."

register_result "rsharp-sh-sat-three-occurrences" where
  title := "Randomized counting SH gives clause-count and variable-count bounds for #3SAT-3"
  topic := "fine-grained complexity"
  original := true
  sources := [
    { paper := MITHardnessGroup2026SH,
      theorem := "Proof of Theorem 7.1(a) (parsimonious counting transfer)",
      locator := "arXiv:2611.02650v2, §7, p. 11" }
  ]
  theorems := [
    Cslib.Complexity.rSharpSH.not_computesWithErrorInPowerExpTime_sharpThreeSATThree_numVars,
    Cslib.Complexity.rSharpSH.not_computesWithErrorInPowerExpTime_sharpThreeSATThree_length
  ]
  scope := "Under randomized counting SH, a multitape counter on native binary CNF inputs \
    cannot return the exact binary count with probability at least two thirds at any fixed \
    positive exponent power below one in the occurring-variable count or the clause count. \
    The counted formulas have width at most three and at most three literal occurrences per \
    variable. The guarded function returns zero on inputs outside those bounds. The runtime \
    includes seed preparation and polynomial overhead in the input length on every seed."

register_result "rsh-planar-sat-three-occurrences" where
  title := "Randomized SH gives variable-count lower bounds for planar SAT"
  topic := "fine-grained complexity"
  original := true
  sources := [
    { paper := MITHardnessGroup2026SH,
      theorem := "Theorem 7.1(b) (randomized transfer framework)",
      locator := "arXiv:2611.02650v2, §7, p. 11" }
  ]
  theorems := [
    Cslib.Complexity.rSH.not_solvesWithErrorInPowerExpTime_planarThreeSATThree,
    Cslib.Complexity.rSH.not_solvesWithErrorInPowerExpTime_planarPositiveOneInExactThreeSATThree,
    Cslib.Complexity.rSH.not_solvesWithErrorInPowerExpTime_planarPositiveOneInThreeSATThree
  ]
  scope := "A native application of the randomized exponent-transfer framework to quadratic \
    planarization. Under randomized SH, every fixed power 0 < p < 1/2 is excluded in time \
    2^O((n+1)^p) times a polynomial in encoded input length, where n counts occurring variables. \
    The seeded multitape solver has error at most one third and a worst-case time bound over \
    seeds. The formula-only languages require existence of an orthogonal incidence drawing \
    and at most three literal occurrences per variable. The range includes ordinary width-three \
    SAT and positive exact-one SAT with either exactly three distinct variables per clause or \
    width at most three."

register_result "sh-max-three-sat-search-approximation" where
  title := "Max-3SAT search approximation lower bounds under SH and randomized SH"
  topic := "fine-grained complexity"
  sources := [
    { paper := MITHardnessGroup2026SH,
      theorem := "Corollary 5.1 and Theorem 7.1(b) (Max-3SAT search approximation consequences)",
      locator := "arXiv:2611.02650v2, §5, p. 9 and §7, p. 11" }
  ]
  theorems := [Cslib.Complexity.maxThreeSAT_approximation_power_lower_bounds]
  review := .agentReviewed
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review) against \
    arXiv:2611.02650v2 (16 Nov 2026), §5, Corollary 5.1 (p. 9) and §7, Theorem 7.1(b) (p. 11): \
    deterministic and randomized Max-3SAT search approximation lower bounds with explicit ρ = \
    1/(3*2^77) match. Pinned source: arXiv:2611.02650v2 (16 Nov 2026; \
    https://arxiv.org/pdf/2611.02650v2.pdf; SHA-256 279f40ba4af59dce)."
  scope := "For each fixed ratio 1 ≤ r < 1/(1 − ρ) with ρ = 1/(3 · 2^77), and each fixed \
    0 < p < 1, the bounds exclude a multitape algorithm returning an assignment with satisfied \
    clause count within factor r of optimum in time 2^O((m + 1)^p) times a polynomial in the \
    binary input length, where m is the clause count. The Corollary 5.1 search consequence uses \
    SH and deterministic algorithms (seeded algorithms with zero error). The Theorem 7.1(b) \
    search consequence uses randomized SH and uniform seed bits with failure probability at \
    most one third. The bound includes seed preparation and holds on every seed. The native \
    3CNF input allows clauses of width at most three and counts repetitions. Output bits use \
    first-occurrence assignment encoding."

register_result "sh-native-max-three-sat-variable-count" where
  title := "Fixed-power Max-3SAT decision and search lower bounds in distinct variables"
  topic := "fine-grained complexity"
  original := true
  sources := [
    { paper := MITHardnessGroup2026SH,
      theorem := "Corollary 5.1 and Theorem 7.1(b) (gap and transfer background)",
      locator := "arXiv:2611.02650v2, §5, p. 9 and §7, p. 11" }
  ]
  theorems := [Cslib.Complexity.gapThreeSAT_numVars_power_lower_bounds]
  corollaries := [Cslib.Complexity.maxThreeSAT_approximation_numVars_power_lower_bounds]
  scope := "For width-at-most-three CNFs, the decision problem separates satisfiability from \
    optimum at most a fraction 1 − 1/(3 · 2^77) of the listed clauses. Search returns an \
    assignment within any fixed factor 1 ≤ r < 1/(1 − 1/(3 · 2^77)) of optimum. Under SH and \
    randomized SH respectively, zero-error and bounded-error seeded multitape algorithms \
    cannot run in time 2^O((n + 1)^p) times a polynomial in the binary input length for every \
    0 < p < 1, where n counts distinct occurring variables. The score counts satisfied clauses \
    with multiplicity. Bounded-error search permits failure probability at most 1/3."

register_result "sh-gap-exact-three-sat-repeated-literals" where
  title := "Fixed-power SH and randomized SH bounds for exact-width 3SAT with repeated literals"
  topic := "fine-grained complexity"
  original := true
  sources := [
    { paper := MITHardnessGroup2026SH,
      theorem := "Corollary 5.1 and Theorem 7.1(b) (gap transfer background)",
      locator := "arXiv:2611.02650v2, §5, p. 9 and §7, p. 11" }
  ]
  theorems := [
    Cslib.Complexity.gapExactThreeSAT_power_lower_bounds,
    Cslib.Complexity.gapExactThreeSAT_numVars_power_lower_bounds
  ]
  corollaries := [
    Cslib.Complexity.maxExactThreeSAT_satisfiable_approximation_power_lower_bounds,
    Cslib.Complexity.maxExactThreeSAT_satisfiable_approximation_numVars_power_lower_bounds
  ]
  scope := "The promise distinguishes satisfiable formulas from formulas in which every \
    assignment falsifies at least a 1/(3 · 2^77) fraction of the clauses. Every clause has \
    exactly three literal occurrences and may repeat a literal. Under SH and randomized SH, \
    respectively, deterministic and bounded-error seeded multitape solvers cannot run in time \
    2^O((n + 1)^p) times a polynomial in the encoded formula length for any 0 < p < 1. The \
    measure n may count listed clauses or distinct occurring variables. For every fixed factor \
    r < 1/(1 − 1/(3 · 2^77)), the same clocks rule out returning an assignment whose number \
    of satisfied clauses times r reaches the clause count on satisfiable inputs. Factors below \
    one are impossible at any runtime. The search reads first-occurrence assignment bits and \
    has error zero under SH or at most one third under randomized SH."

register_result "sh-gap-max-exact-three-sat-num-vars" where
  title := "SH and randomized SH variable-count lower bounds for perfect-completeness Max-E3SAT"
  topic := "fine-grained complexity"
  original := true
  sources := [
    { paper := Hastad2001,
      theorem := "Theorem 6.5 (gap reduction background)",
      locator := "§6, author PDF pp. 42–49" },
    { paper := MITHardnessGroup2026SH,
      theorem := "Corollary 5.1 and Theorem 7.1(b) (gap transfer background)",
      locator := "arXiv:2611.02650v2, §5, p. 9 and §7, p. 11" }
  ]
  theorems := [Cslib.Complexity.exists_gapMaxExactThreeSAT_one_numVars_power_lower_bounds]
  corollaries := [
    Cslib.Complexity.exists_maxExactThreeSAT_satisfiable_approximation_numVars_power_lower_bounds
  ]
  scope := "For every ε in (0, 1/8), some d ≥ 1 gives a lower bound for distinguishing \
    satisfiable formulas from formulas of value at most 7/8 + ε when every clause has exactly \
    three distinct variables. Under SH and randomized SH, deterministic and bounded-error \
    seeded multitape solvers, respectively, cannot run in time 2^O((n + 1)^p) times a polynomial \
    in encoded formula length for 0 < p < 1/d, where n counts distinct occurring variables. \
    For each approximation factor r < 8/7 the search corollary gives a positive d for the same \
    power range, requiring an assignment whose number of satisfied clauses times r reaches the \
    clause count only on satisfiable inputs. Factors below one are impossible at any runtime. \
    Each variable reads the bit at its first occurrence position \
    in the full literal list, and missing bits are read as false."

register_result "sh-gap-lin" where
  title := "GapLin equation-count lower bounds under SH and randomized SH"
  topic := "fine-grained complexity"
  original := true
  sources := [
    { paper := Goldreich2007DraftR5,
      theorem := "Exercise 10.5 (seven-equation reduction background)",
      locator := "§10.1 and Exercise 10.5" },
    { paper := MITHardnessGroup2026SH,
      theorem := "Corollary 5.1 and Theorem 7.1(b) (gap transfer background)",
      locator := "arXiv:2611.02650v2, §5, p. 9 and §7, p. 11" }
  ]
  theorems := [
    Cslib.Complexity.gapLin_widthThree_power_lower_bounds,
    Cslib.Complexity.gapLin_power_lower_bounds,
    Cslib.Complexity.gapLin_widthThree_numVars_power_lower_bounds
  ]
  scope := "On binary-encoded systems of Boolean linear equations, the promise separates \
    optimum fractions at least 4/7 from optimum fractions strictly below s, for any \
    (4/7) · (1 − 1/(3 · 2^77)) < s ≤ 4/7. Under SH and randomized SH, respectively, \
    deterministic and bounded-error multitape solvers cannot run in time 2^O((m + 1)^p) \
    times a polynomial in the encoded input length for 0 < p < 1, where m counts equations. \
    The seeded clock includes seed preparation and holds on every seed. On systems with at most \
    three variable occurrences per equation, counting repeats, the bound holds for both the \
    equation count and the number of distinct occurring variables."

register_result "sh-max-lin-search-approximation" where
  title := "MaxLin assignment-search lower bounds under SH and randomized SH"
  topic := "fine-grained complexity"
  original := true
  sources := [
    { paper := MITHardnessGroup2026SH,
      theorem := "Corollary 5.1 and Theorem 7.1(b) (gap transfer background)",
      locator := "arXiv:2611.02650v2, §5, p. 9 and §7, p. 11" }
  ]
  theorems := [
    Cslib.Complexity.maxLin_widthThree_approximation_power_lower_bounds,
    Cslib.Complexity.maxLin_approximation_power_lower_bounds,
    Cslib.Complexity.maxLin_widthThree_approximation_numVars_power_lower_bounds
  ]
  scope := "For any retained fraction ρ > 1 − 1/(3 · 2^77) and power 0 < p < 1, SH rules out \
    an algorithm returning an assignment satisfying at least ρ times the optimum number of \
    equations in time 2^O((m + 1)^p) times a polynomial in the binary input length. Randomized \
    SH gives the same bound with failure probability at most one third. The output bits follow \
    the distinct occurring labels, m counts equations with repetitions, and the worst-case \
    seeded clock includes seed preparation. When the approximation guarantee is required only \
    for systems with at most three variable occurrences per equation, the bound holds for both \
    the equation count and the number of distinct occurring variables."

register_result "sh-max-lin-half-approximation" where
  title := "Width-three MaxLin approximation lower bounds above one half"
  topic := "fine-grained complexity"
  original := true
  sources := [
    { paper := Hastad2001,
      theorem := "Theorem 5.4 (gap reduction background)",
      locator := "§5, author PDF pp. 27–29" },
    { paper := MITHardnessGroup2026SH,
      theorem := "Corollary 5.1 and Theorem 7.1(b) (gap transfer background)",
      locator := "arXiv:2611.02650v2, §5, p. 9 and §7, p. 11" }
  ]
  theorems := [
    Cslib.Complexity.exists_gapLin_widthThree_power_lower_bounds,
    Cslib.Complexity.exists_maxLin_widthThree_approximation_power_lower_bounds
  ]
  scope := "On binary-encoded Boolean systems of width at most three, the decision result \
    separates value at least 1 − δ from value strictly below 1/2 + ε for positive separated \
    δ and ε. For each retained fraction ρ > 1/2, the search result rules out returning an \
    assignment meeting that fraction of optimum. Each result gives a positive k, depending on \
    the gap or ratio, for which SH and randomized SH rule out deterministic and bounded-error \
    algorithms, respectively, in 2^O((m + 1)^p) times a polynomial in the encoded input length \
    for 0 < p < 1/k. The measure m counts listed equations and the search output follows the \
    compressed variable labels."

register_result "sh-max-lin-half-variable-count" where
  title := "Width-three MaxLin decision and search lower bounds in the variable count"
  topic := "fine-grained complexity"
  original := true
  sources := [
    { paper := Hastad2001,
      theorem := "Theorem 5.4 (gap reduction background)",
      locator := "§5, author PDF pp. 27–29" },
    { paper := MITHardnessGroup2026SH,
      theorem := "Corollary 5.1 and Theorem 7.1(b) (gap transfer background)",
      locator := "arXiv:2611.02650v2, §5, p. 9 and §7, p. 11" }
  ]
  theorems := [
    Cslib.Complexity.exists_gapLin_widthThree_numVars_power_lower_bounds,
    Cslib.Complexity.exists_maxLin_widthThree_approximation_numVars_power_lower_bounds
  ]
  scope := "For Boolean systems with at most three variable occurrences per equation, \
    decision distinguishes value at least 1 − δ from value strictly below 1/2 + ε for \
    positive separated δ and ε. Search returns an assignment retaining a fixed fraction \
    ρ > 1/2 of the optimum. Each gap or ratio gives some k > 0 for which SH and randomized \
    SH exclude deterministic and bounded-error algorithms, respectively, at every \
    0 < p < 1/k in time 2^O((n + 1)^p) times a polynomial in encoded input length. The \
    measure n counts distinct occurring labels. Search outputs bits in compressed label order."

register_result "sh-gap-max-exact-three-lin" where
  title := "SH and randomized SH equation-count lower bounds for Max-E3LIN-2"
  topic := "fine-grained complexity"
  original := true
  sources := [
    { paper := Hastad2001,
      theorem := "Theorem 5.4 (gap reduction background)",
      locator := "§5, author PDF pp. 27–29" },
    { paper := MITHardnessGroup2026SH,
      theorem := "Corollary 5.1 and Theorem 7.1(b) (gap transfer background)",
      locator := "arXiv:2611.02650v2, §5, p. 9 and §7, p. 11" }
  ]
  theorems := [Cslib.Complexity.exists_gapExactThreeLin_power_lower_bounds]
  scope := "For fixed δ, ε > 0 with 1/2 + ε < 1 − δ, some k ≥ 1 gives a lower bound for \
    distinguishing value at least 1 − δ from value at most 1/2 + ε. Every equation uses three \
    distinct variables. Under SH and randomized SH, respectively, deterministic and \
    bounded-error seeded multitape solvers cannot run in time 2^O((m + 1)^p) times a polynomial \
    in the encoded input length for 0 < p < 1/k, where m counts listed parity equations."

register_result "sh-gap-max-exact-three-lin-variable-count" where
  title := "SH and randomized SH variable-count lower bounds for Max-E3LIN-2"
  topic := "fine-grained complexity"
  original := true
  sources := [
    { paper := Hastad2001,
      theorem := "Theorem 5.4 (gap reduction background)",
      locator := "§5, author PDF pp. 27–29" },
    { paper := MITHardnessGroup2026SH,
      theorem := "Corollary 5.1 and Theorem 7.1(b) (gap transfer background)",
      locator := "arXiv:2611.02650v2, §5, p. 9 and §7, p. 11" }
  ]
  theorems := [Cslib.Complexity.exists_gapExactThreeLin_numVars_power_lower_bounds]
  scope := "For fixed δ, ε > 0 with 1/2 + ε < 1 − δ, some k ≥ 1 gives a lower bound for \
    distinguishing value at least 1 − δ from value at most 1/2 + ε. Every parity equation \
    uses exactly three distinct variables. Under SH and randomized SH respectively, \
    deterministic and bounded-error seeded multitape solvers cannot run in time \
    2^O((n + 1)^p) times a polynomial in the encoded input length for 0 < p < 1/k, \
    where n counts distinct variables occurring in the system."

register_result "sh-gap-max-exact-three-sat" where
  title := "SH and randomized SH clause-count lower bounds for perfect-completeness Max-E3SAT"
  topic := "fine-grained complexity"
  original := true
  sources := [
    { paper := Hastad2001,
      theorem := "Theorem 6.5 (gap reduction background)",
      locator := "§6, author PDF pp. 42–49" },
    { paper := MITHardnessGroup2026SH,
      theorem := "Corollary 5.1 and Theorem 7.1(b) (gap transfer background)",
      locator := "arXiv:2611.02650v2, §5, p. 9 and §7, p. 11" }
  ]
  theorems := [Cslib.Complexity.exists_gapMaxExactThreeSAT_one_power_lower_bounds]
  corollaries := [
    Cslib.Complexity.exists_maxExactThreeSAT_satisfiable_approximation_power_lower_bounds
  ]
  scope := "For every ε in (0, 1/8), some d ≥ 1 gives a lower bound for distinguishing \
    satisfiable formulas from formulas of value at most 7/8 + ε, with exactly three distinct \
    variables per clause in both branches. Under SH and randomized SH, respectively, \
    deterministic and bounded-error seeded multitape solvers cannot run in time \
    2^O((m + 1)^p) times a polynomial in encoded formula length for 0 < p < 1/d, where m \
    counts listed clauses. For every approximation factor r < 8/7, the search corollary \
    gives a positive d for which the same power range rules out returning an assignment \
    whose number of satisfied clauses times r reaches m on satisfiable distinct-variable \
    exact 3-CNF. Factors below one are impossible at any runtime. The search uses first-occurrence \
    assignment bits and has error zero under SH or at most one third under randomized SH."

register_result "sh-gap-max-two-sat" where
  title := "Gap Max-2SAT clause- and variable-count lower bounds under SH and randomized SH"
  topic := "fine-grained complexity"
  original := true
  sources := [
    { paper := GareyJohnsonStockmeyer1976,
      theorem := "Theorem 1.1 (ten-clause gadget)",
      locator := "p. 240" },
    { paper := MITHardnessGroup2026SH,
      theorem := "Corollary 5.1 and Theorem 7.1(b) (background)",
      locator := "arXiv:2611.02650v2, §5, p. 9 and §7, p. 11" }
  ]
  theorems := [
    Cslib.Complexity.gapMaxTwoSAT_power_lower_bounds,
    Cslib.Complexity.gapMaxTwoSAT_numVars_power_lower_bounds
  ]
  scope := "At width two and any larger allowed width, the promise separates formulas with \
    value at least 7/10 from formulas with value at most 7/10 − 1/(30 · 2^77). It also allows \
    lowering the completeness threshold or raising soundness while keeping a positive gap. \
    Under SH and randomized SH respectively, deterministic and bounded-error seeded multitape \
    solvers cannot run in time 2^O((N + 1)^p) times a polynomial in the binary encoding length \
    for 0 < p < 1, where N counts clauses with multiplicity or distinct occurring variables. \
    The promise measures satisfied clauses with multiplicity. The clock holds on every seed."

register_result "sh-max-two-sat-55-56" where
  title := "Gap Max-2SAT and approximation lower bounds near retained fraction 55/56"
  topic := "fine-grained complexity"
  original := true
  sources := [
    { paper := GareyJohnsonStockmeyer1976,
      theorem := "Theorem 1.1 (ten-clause gadget)", locator := "p. 240" },
    { paper := Hastad2001,
      theorem := "Theorem 6.5 (perfect-completeness gap reduction)",
      locator := "§6, author PDF pp. 42–49" },
    { paper := MITHardnessGroup2026SH,
      theorem := "Corollary 5.1 and Theorem 7.1(b) (gap transfer background)",
      locator := "arXiv:2611.02650v2, §5, p. 9 and §7, p. 11" }
  ]
  theorems := [
    Cslib.Complexity.exists_gapMaxTwoSAT_power_lower_bounds,
    Cslib.Complexity.exists_gapMaxTwoSAT_numVars_power_lower_bounds
  ]
  corollaries := [
    Cslib.Complexity.exists_maxTwoSAT_approximation_power_lower_bounds,
    Cslib.Complexity.exists_maxTwoSAT_approximation_numVars_power_lower_bounds
  ]
  scope := "For width at least two, completeness at most 7/10 and soundness above 11/16 \
    give decision lower bounds on the separated gap. On width-two formulas, every approximation \
    factor below 56/55 gives lower bounds for returning an assignment. Each result gives a \
    positive d depending on its gap or factor. Under SH and randomized SH respectively, \
    deterministic and bounded-error seeded multitape algorithms cannot run in time \
    2^O((N + 1)^p) times a polynomial in encoded input length for 0 < p < 1/d, where N counts \
    clauses with repetitions or distinct occurring variables. The approximation score always \
    counts satisfied clauses. Bounded-error search permits failure probability at most 1/3."

register_result "sh-max-two-sat-search-approximation" where
  title := "Max-2SAT search approximation lower bounds under SH and randomized SH"
  topic := "fine-grained complexity"
  original := true
  sources := [
    { paper := GareyJohnsonStockmeyer1976,
      theorem := "Theorem 1.1 (ten-clause gadget)",
      locator := "p. 240" },
    { paper := MITHardnessGroup2026SH,
      theorem := "Corollary 5.1 and Theorem 7.1(b) (Max-3SAT search background)",
      locator := "arXiv:2611.02650v2, §5, p. 9 and §7, p. 11" }
  ]
  theorems := [
    Cslib.Complexity.maxTwoSAT_approximation_power_lower_bounds,
    Cslib.Complexity.maxTwoSAT_approximation_numVars_power_lower_bounds
  ]
  scope := "For factors r < (7/10)/(7/10 − 1/(30 · 2^77)) and powers \
    0 < p < 1, the bounds exclude an assignment-valued r-approximation running in time \
    2^O((N + 1)^p) times a polynomial in binary input length, where N counts clauses with \
    multiplicity or distinct occurring variables. The inputs are CNF formulas of width at most \
    two, and the score counts satisfied clauses with multiplicity. Under SH the search has zero \
    error, and under randomized SH it has error at most one third. The clock charges seed \
    preparation and bounds the time on every seed. Each variable reads the bit at its first \
    occurrence position in the full literal list, with missing bits read as false. A unit \
    clause rules out factors below one even without a time bound."

register_result "sh-gap-simple-max-cut" where
  title := "Gap Max-Cut edge- and vertex-count lower bounds under SH and randomized SH"
  topic := "fine-grained complexity"
  original := true
  sources := [
    { paper := GareyJohnsonStockmeyer1976,
      theorem := "Theorem 1.2 (Max-2SAT to simple Max-Cut background)",
      locator := "pp. 240–242" },
    { paper := MITHardnessGroup2026SH,
      theorem := "Corollary 5.1 and Theorem 7.1(b) (Max-3SAT gap and transfer background)",
      locator := "arXiv:2611.02650v2, §5, p. 9 and §7, p. 11" }
  ]
  theorems := [
    Cslib.Complexity.gapSimpleMaxCut_power_lower_bounds,
    Cslib.Complexity.gapSimpleMaxCut_vertexCount_power_lower_bounds
  ]
  scope := "Let m be the number of edges in the induced simple graph. The promise distinguishes \
    a cut of size at least c · m from optimum at most s · m, with c ≤ 97/105 and \
    97/105 − 1/(315 · 2^77) ≤ s < c. The thresholds use m for both runtime bounds. \
    Under SH and randomized SH respectively, zero-error and bounded-error seeded multitape \
    solvers cannot run in time 2^O((N + 1)^p) times a polynomial in graph encoding length \
    for 0 < p < 1, where N is m or the number of distinct declared vertices. The bound includes \
    seed preparation and holds on every seed. The no side requires s · m < c · m, so edgeless \
    graphs belong to the yes side."

register_result "sh-gap-simple-max-cut-775-776" where
  title := "Gap Max-Cut lower bounds near retained fraction 775/776"
  topic := "fine-grained complexity"
  original := true
  sources := [
    { paper := GareyJohnsonStockmeyer1976,
      theorem := "Theorem 1.2 (Max-2SAT to simple Max-Cut background)",
      locator := "pp. 240–242" },
    { paper := Hastad2001,
      theorem := "Theorem 6.5 (perfect-completeness gap reduction background)",
      locator := "§6, author PDF pp. 42–49" },
    { paper := MITHardnessGroup2026SH,
      theorem := "Corollary 5.1 and Theorem 7.1(b) (gap transfer background)",
      locator := "arXiv:2611.02650v2, §5, p. 9 and §7, p. 11" }
  ]
  theorems := [
    Cslib.Complexity.exists_gapSimpleMaxCut_power_lower_bounds,
    Cslib.Complexity.exists_gapSimpleMaxCut_vertexCount_power_lower_bounds
  ]
  corollaries := [
    Cslib.Complexity.exists_maxCut_approximation_power_lower_bounds,
    Cslib.Complexity.exists_maxCut_vertexCount_approximation_power_lower_bounds
  ]
  scope := "Let m count the edges in the induced simple graph. The promise distinguishes a cut \
    of size at least c · m from optimum at most s · m, with 155/168 < s < c ≤ 97/105. The no \
    side requires s · m < c · m, so edgeless graphs belong to the yes side. For each such gap \
    some d > 0 gives a lower bound of 2^O((N + 1)^p) times polynomial encoding overhead for \
    every 0 < p < 1/d. Under SH and randomized SH respectively, this excludes zero-error and \
    bounded-error seeded multitape solvers. The clock measure N is m or the number of distinct \
    declared vertices. Both promise thresholds always scale with m. For each retained fraction \
    ρ > 775/776 the search corollaries give the same time lower bound for returning a cut, with \
    d depending on ρ. Cut quality counts crossing edges for either clock."

register_result "sh-max-cut-search-approximation" where
  title := "Max-Cut search approximation lower bounds under SH and randomized SH"
  topic := "fine-grained complexity"
  original := true
  sources := [
    { paper := GareyJohnsonStockmeyer1976,
      theorem := "Theorem 1.2 (Max-2SAT to simple Max-Cut background)",
      locator := "pp. 240–242" },
    { paper := MITHardnessGroup2026SH,
      theorem := "Corollary 5.1 and Theorem 7.1(b) (gap-to-search background)",
      locator := "arXiv:2611.02650v2, §5, p. 9 and §7, p. 11" }
  ]
  theorems := [
    Cslib.Complexity.maxCut_approximation_power_lower_bounds,
    Cslib.Complexity.maxCut_vertexCount_approximation_power_lower_bounds
  ]
  scope := "For any retained fraction ρ > 1 − 1/(291 · 2^77) and power 0 < p < 1, SH rules out \
    a deterministic algorithm returning one side of a cut of at least ρ times optimum in time \
    2^O((N + 1)^p) times a polynomial in the binary encoding length. Randomized SH gives the \
    same bound with failure probability at most one third. The clock measure N counts either \
    distinct edges of the induced simple graph or distinct declared vertices. The cut score \
    counts crossing edges for both clocks. Running time includes seed preparation and holds \
    on every seed."

register_result "sh-gap-two-csp-eight-labels" where
  title := "Eight-label gap 2-CSP lower bounds under SH and randomized SH"
  topic := "fine-grained complexity"
  original := true
  sources := [
    { paper := MITHardnessGroup2026SH,
      theorem := "Corollary 5.1 and Theorem 7.1(b) (gap transfer background)",
      locator := "arXiv:2611.02650v2, §5, p. 9 and §7, p. 11" }
  ]
  theorems := [
    Cslib.Complexity.gapTwoCSP_eightLabels_power_lower_bounds,
    Cslib.Complexity.gapTwoCSP_eightLabels_vertexCount_power_lower_bounds
  ]
  scope := "For well-formed eight-label constraint graphs, distinguish satisfiable instances \
    from those in which every labelling satisfies at most an s fraction of the listed constraints, \
    for 1 − 1/(9 · 2^77) ≤ s < 1. Under SH and randomized SH respectively, deterministic and \
    bounded-error seeded multitape solvers cannot run in time 2^O((k + 1)^p) times a polynomial \
    in the input encoding length for 0 < p < 1, whether k counts listed constraints or declared \
    vertices."

register_result "sh-gap-two-csp-amplified" where
  title := "Amplified 128-label gap 2-CSP lower bounds under SH and randomized SH"
  topic := "fine-grained complexity"
  original := true
  sources := [
    { paper := MITHardnessGroup2026SH,
      theorem := "Corollary 5.1 and Theorem 7.1(b) (gap transfer background)",
      locator := "arXiv:2611.02650v2, §5, p. 9 and §7, p. 11" }
  ]
  theorems := [
    Cslib.Complexity.gapTwoCSP_amplified_power_lower_bounds,
    Cslib.Complexity.gapTwoCSP_amplified_vertexCount_power_lower_bounds
  ]
  scope := "For well-formed 128-label constraint graphs, distinguish satisfiable instances \
    from those in which every labelling satisfies at most fraction 1 − 2^(-61) of the constraints. \
    Under SH and randomized SH respectively, deterministic and bounded-error seeded multitape \
    solvers cannot run in time 2^O((k + 1)^p) times a polynomial in the input encoding length \
    for 0 < p < 1, whether k counts the listed constraints or the declared vertices."

register_result "sh-gap-two-csp-regular" where
  title := "Regular 128-label gap 2-CSP lower bounds under SH and randomized SH"
  topic := "fine-grained complexity"
  original := true
  sources := [
    { paper := MITHardnessGroup2026SH,
      theorem := "Corollary 5.1 and Theorem 7.1(b) (gap transfer background)",
      locator := "arXiv:2611.02650v2, §5, p. 9 and §7, p. 11" }
  ]
  theorems := [
    Cslib.Complexity.gapTwoCSP_regular_power_lower_bounds,
    Cslib.Complexity.gapTwoCSP_regular_vertexCount_power_lower_bounds
  ]
  scope := "For well-formed 128-label constraint graphs with 1 + 2 · 257^12 incoming and \
    outgoing occurrences per declared vertex, distinguish satisfiable instances from those of \
    value at most 1 − 1/(2 · (1 + 2 · 257^12) · 2^61). Under SH and randomized SH respectively, \
    deterministic and bounded-error seeded multitape solvers cannot run in time \
    2^O((k + 1)^p) times a polynomial in the input encoding length for 0 < p < 1, where k \
    counts the listed constraints or the declared vertices."

register_result "sh-max-two-csp-regular-search-approximation" where
  title := "Regular 128-label Max 2-CSP search lower bounds under SH and randomized SH"
  topic := "fine-grained complexity"
  original := true
  sources := [
    { paper := MITHardnessGroup2026SH,
      theorem := "Corollary 5.1 and Theorem 7.1(b) (gap transfer background)",
      locator := "arXiv:2611.02650v2, §5, p. 9 and §7, p. 11" }
  ]
  theorems := [
    Cslib.Complexity.maxTwoCSP_regular_approximation_power_lower_bounds,
    Cslib.Complexity.maxTwoCSP_regular_vertexCount_approximation_power_lower_bounds
  ]
  scope := "For 128-label graphs with 1 + 2 · 257^12 incoming and outgoing occurrences per vertex, \
    return a vertex labelling retaining a fraction ρ of the optimum satisfied fraction. Under SH \
    and randomized SH respectively, deterministic and bounded-error seeded multitape algorithms \
    cannot guarantee ρ > 1 − 1/(2 · (1 + 2 · 257^12) · 2^61) in time 2^O((k + 1)^p) times a \
    polynomial in the input encoding length for 0 < p < 1, where k counts the listed constraints \
    or the declared vertices."

register_result "sh-max-two-csp-amplified-search-approximation" where
  title := "Amplified 128-label Max 2-CSP search lower bounds under SH and randomized SH"
  topic := "fine-grained complexity"
  original := true
  sources := [
    { paper := MITHardnessGroup2026SH,
      theorem := "Corollary 5.1 and Theorem 7.1(b) (gap transfer background)",
      locator := "arXiv:2611.02650v2, §5, p. 9 and §7, p. 11" }
  ]
  theorems := [
    Cslib.Complexity.maxTwoCSP_amplified_approximation_power_lower_bounds,
    Cslib.Complexity.maxTwoCSP_amplified_vertexCount_approximation_power_lower_bounds
  ]
  scope := "For well-formed 128-label constraint graphs, approximate the optimum satisfied \
    fraction by returning a vertex label list. Under SH and randomized SH respectively, \
    deterministic and bounded-error seeded multitape algorithms cannot guarantee a retained \
    fraction ρ > 1 − 2^(-61) in time 2^O((k + 1)^p) times a polynomial in the input encoding \
    length for 0 < p < 1, whether k counts the listed constraints or the declared vertices."

register_result "sh-max-two-csp-eight-labels-search-approximation" where
  title := "Eight-label Max 2-CSP search approximation lower bounds under SH and randomized SH"
  topic := "fine-grained complexity"
  original := true
  sources := [
    { paper := MITHardnessGroup2026SH,
      theorem := "Corollary 5.1 and Theorem 7.1(b) (gap transfer background)",
      locator := "arXiv:2611.02650v2, §5, p. 9 and §7, p. 11" }
  ]
  theorems := [
    Cslib.Complexity.maxTwoCSP_eightLabels_approximation_power_lower_bounds,
    Cslib.Complexity.maxTwoCSP_eightLabels_vertexCount_approximation_power_lower_bounds
  ]
  scope := "For well-formed eight-label constraint graphs, approximate the optimum satisfied \
    fraction by returning a vertex label list. Under SH and randomized SH respectively, \
    deterministic and bounded-error seeded multitape algorithms cannot guarantee a retained \
    fraction ρ > 1 − 1/(9 · 2^77) in time 2^O((k + 1)^p) times a polynomial in the input \
    encoding length for 0 < p < 1, whether k counts listed constraints or declared vertices."

register_result "sh-gap-cmmsa" where
  title := "SH and randomized SH formula-count lower bounds for constant-gap CMMSA"
  topic := "fine-grained complexity"
  original := true
  sources := [
    { paper := MITHardnessGroup2026SH,
      theorem := "Corollary 5.1 and Theorem 7.1(b) (gap transfer background)",
      locator := "arXiv:2611.02650v2, §5, p. 9 and §7, p. 11" },
    { paper := Hirahara2022,
      theorem := "CMMSA (problem background)",
      locator := "§II.B, p. 974" }
  ]
  theorems := [Cslib.Complexity.exists_gapCMMSA_power_lower_bounds]
  scope := "For each fixed gap g ≥ 1 some positive k gives a lower bound for the proportion-one \
    CMMSA promise with at most 2 · 128^(2k) literals per formula. Under SH and randomized SH, \
    respectively, deterministic and bounded-error seeded multitape solvers cannot run in time \
    2^O((m + 1)^p) times a polynomial in encoded input length for 0 < p and k · p < 1, where m \
    counts listed monotone formulas."

register_result "sh-gap-label-cover" where
  title := "Label Cover edge-count lower bounds under SH and randomized SH"
  topic := "fine-grained complexity"
  original := true
  sources := [
    { paper := MITHardnessGroup2026SH,
      theorem := "Corollary 5.1 and Theorem 7.1(b) (gap transfer background)",
      locator := "arXiv:2611.02650v2, §5, p. 9 and §7, p. 11" }
  ]
  theorems := [Cslib.Complexity.gapLabelCover_power_lower_bounds]
  scope := "On well-formed total-projection instances with 128² left labels and 128 right labels, \
    distinguish perfect completeness from value at most 1 − 2⁻⁶². Under SH and randomized SH, \
    respectively, this rules out deterministic and bounded-error seeded multitape solvers in \
    worst-case time 2^O((m + 1)^p) times a polynomial in the encoded input length for 0 < p < 1, \
    where m counts listed projection edge occurrences."

register_result "sh-gap-label-cover-repeated" where
  title := "SH and randomized SH lower bounds for repeated Label Cover"
  topic := "fine-grained complexity"
  original := true
  sources := [
    { paper := MITHardnessGroup2026SH,
      theorem := "Corollary 5.1 and Theorem 7.1(b) (gap transfer background)",
      locator := "arXiv:2611.02650v2, §5, p. 9 and §7, p. 11" }
  ]
  theorems := [Cslib.Complexity.gapLabelCover_repeated_power_lower_bounds]
  corollaries := [Cslib.Complexity.exists_gapLabelCover_smallSoundness_power_lower_bounds]
  scope := "For each fixed k ≥ 1, distinguish perfect completeness from value at most \
    (1 − 1/(6000 · 2¹⁸⁶))^(k/21) on well-formed total-projection instances with 128^(2k) left \
    labels and 128^k right labels. Under SH and randomized SH, respectively, deterministic and \
    bounded-error seeded multitape solvers cannot do so in worst-case time 2^O((m + 1)^p) times \
    a polynomial in the encoded input length, where m counts listed projection edges and the \
    power satisfies 0 < p and k · p < 1. For any requested soundness δ strictly between zero and \
    one, the corollary chooses a single k that provides the bound at soundness δ for this whole \
    range of powers."

register_result "sh-gap-label-cover-smooth" where
  title := "SH and randomized SH lower bounds for smooth, large-image Label Cover"
  topic := "fine-grained complexity"
  original := true
  sources := [
    { paper := MITHardnessGroup2026SH,
      theorem := "Corollary 5.1 and Theorem 7.1(b) (gap transfer background)",
      locator := "arXiv:2611.02650v2, §5, p. 9 and §7, p. 11" }
  ]
  theorems := [Cslib.Complexity.gapSmoothLabelCover_power_lower_bounds]
  corollaries := [Cslib.Complexity.exists_gapSmoothLabelCover_power_lower_bounds]
  scope := "For fixed smooth incidence parameter t and repetition count k ≥ 1, distinguish \
    perfect completeness from value at most (1 − 1/(6000 · 2¹⁸⁶))^(k/(28t + 21)). The \
    well-formed projection instances have smoothness at most 1/(t + 1) and every projection \
    has an image of size at least 128^(2tk). Under SH and randomized SH, respectively, \
    deterministic and bounded-error seeded multitape solvers cannot do so in worst-case time \
    2^O((m + 1)^p) times a polynomial in the encoded input length, where m counts listed \
    projection edges and 0 < p < 1/((t + 1)k). The corollary chooses a single t and k for any \
    soundness in (0, 1), positive smoothness ceiling, and minimum projection image size."

register_result "sh-independent-set-clique-seven-eighths" where
  title := "Independent Set and Clique lower bounds near retained fraction 7/8"
  topic := "fine-grained complexity"
  original := true
  sources := [
    { paper := Karp1972,
      theorem := "Satisfiability to Clique (formula graph background)",
      locator := "p. 97" },
    { paper := Hastad2001,
      theorem := "Theorem 6.5 (perfect-completeness gap reduction background)",
      locator := "§6, author PDF pp. 42–49" },
    { paper := MITHardnessGroup2026SH,
      theorem := "Corollary 5.1 and Theorem 7.1(b) (gap transfer background)",
      locator := "arXiv:2611.02650v2, §5, p. 9 and §7, p. 11" }
  ]
  theorems := [
    Cslib.Complexity.exists_gapIndependentSet_power_lower_bounds,
    Cslib.Complexity.exists_gapClique_power_lower_bounds
  ]
  corollaries := [
    Cslib.Complexity.exists_independentSet_approximation_power_lower_bounds,
    Cslib.Complexity.exists_clique_approximation_power_lower_bounds
  ]
  scope := "For every 0 < ε < 1/8, the decision promises distinguish optimum at least the \
    input target from optimum at most (7/8 + ε) times that target, with strict threshold \
    separation. The search corollaries exclude returning a vertex mask retaining a fraction \
    ρ > 7/8 of optimum. With n the number of declared vertex entries, SH excludes deterministic \
    multitape algorithms in time 2^O((n + 1)^p) times polynomial encoding overhead. Randomized \
    SH gives the same bound with error at most one third. The clock includes seed preparation \
    and holds on every seed. The range is 0 < p < 1/d for a positive integer d depending on \
    the decision gap or retained fraction."

register_result "sh-gap-independent-set-clique" where
  title := "Gap Independent Set and Clique vertex-count lower bounds under SH and randomized SH"
  topic := "fine-grained complexity"
  original := true
  sources := [
    { paper := Karp1972,
      theorem := "Satisfiability to Clique (formula graph background)",
      locator := "p. 97" },
    { paper := MITHardnessGroup2026SH,
      theorem := "Corollary 5.1 and Theorem 7.1(b) (gap transfer background)",
      locator := "arXiv:2611.02650v2, §5, p. 9 and §7, p. 11" }
  ]
  theorems := [
    Cslib.Complexity.gapIndependentSet_power_lower_bounds,
    Cslib.Complexity.gapClique_power_lower_bounds
  ]
  scope := "The promise separates optimum at least the requested size from optimum at most \
    (1 − 1/(3 · 2^77)) times that size, with strict separation of the thresholds on no-inputs. \
    Under SH and randomized SH respectively, deterministic and bounded-error seeded multitape \
    solvers cannot run in time 2^O((n + 1)^p) times a polynomial in the graph encoding length \
    for 0 < p < 1, where n counts declared vertex entries. The clock includes seed preparation \
    and holds on every seed."

register_result "sh-independent-set-search-approximation" where
  title := "Independent Set search approximation lower bounds under SH and randomized SH"
  topic := "fine-grained complexity"
  original := true
  sources := [
    { paper := Karp1972,
      theorem := "Satisfiability to Clique (formula graph background)", locator := "p. 97" },
    { paper := MITHardnessGroup2026SH,
      theorem := "Corollary 5.1 and Theorem 7.1(b) (gap transfer background)",
      locator := "arXiv:2611.02650v2, §5, p. 9 and §7, p. 11" }
  ]
  theorems := [Cslib.Complexity.independentSet_approximation_power_lower_bounds]
  scope := "For any retained fraction ρ > 1 − 1/(3 · 2^77) and power 0 < p < 1, SH rules out a \
    deterministic graph-only algorithm returning a vertex mask for an independent set of size at \
    least ρ times optimum in time 2^O((n + 1)^p) times a polynomial in the encoding length. \
    Randomized SH gives the same bound with failure probability at most one third. Here n counts \
    declared vertex entries. The clock includes seed preparation and holds on every seed."

register_result "sh-clique-search-approximation" where
  title := "Clique search approximation lower bounds under SH and randomized SH"
  topic := "fine-grained complexity"
  original := true
  sources := [
    { paper := Karp1972,
      theorem := "Satisfiability to Clique (formula graph background)", locator := "p. 97" },
    { paper := MITHardnessGroup2026SH,
      theorem := "Corollary 5.1 and Theorem 7.1(b) (gap transfer background)",
      locator := "arXiv:2611.02650v2, §5, p. 9 and §7, p. 11" }
  ]
  theorems := [Cslib.Complexity.clique_approximation_power_lower_bounds]
  scope := "For any retained fraction ρ > 1 − 1/(3 · 2^77) and power 0 < p < 1, SH rules out a \
    deterministic graph-only algorithm returning a vertex mask for a clique of size at least \
    ρ times optimum in time 2^O((n + 1)^p) times a polynomial in the encoding length. \
    Randomized SH gives the same bound with failure probability at most one third. Here n counts \
    declared vertex entries. The clock includes seed preparation and holds on every seed."

register_result "sh-gap-directed-feedback-vertex-set" where
  title := "Directed Feedback Vertex Set decision and search lower bounds"
  topic := "fine-grained complexity"
  original := true
  sources := [
    { paper := Karp1972,
      theorem := "Node Cover to Feedback Node Set (bidirected graph construction)",
      locator := "p. 98" },
    { paper := Hastad2001,
      theorem := "Theorem 6.5 (perfect-completeness gap reduction background)",
      locator := "§6, author PDF pp. 42–49" },
    { paper := MITHardnessGroup2026SH,
      theorem := "Corollary 5.1 and Theorem 7.1(b) (gap transfer background)",
      locator := "arXiv:2611.02650v2, §5, p. 9 and §7, p. 11" }
  ]
  theorems := [
    Cslib.Complexity.gapFeedbackVertexSet_power_lower_bounds,
    Cslib.Complexity.exists_gapFeedbackVertexSet_power_lower_bounds
  ]
  corollaries := [
    Cslib.Complexity.feedbackVertexSet_approximation_power_lower_bounds,
    Cslib.Complexity.exists_feedbackVertexSet_approximation_power_lower_bounds
  ]
  scope := "The promise separates a directed cycle-hitting set within the input budget \
    from minimum deletion size at least a specified ratio times the budget, with strict \
    threshold separation. The search corollaries concern deletion lists that leave an \
    acyclic graph. Under SH and randomized SH, respectively, deterministic and bounded-error \
    multitape algorithms cannot run in time 2^O((n + 1)^p) times polynomial \
    encoding overhead, where n counts declared vertex entries. The clock includes seed \
    preparation and holds on every seed. The native ratio 1 + 1/(3 · 2^78) admits every \
    0 < p < 1, as does search at any smaller factor. At decision ratios 17/16 − ε/2 \
    for 0 < ε < 1/8 and search factors below 17/16, the bound holds for every 0 < p < 1/d \
    for a positive integer d depending on the decision ratio or search factor."

register_result "sh-gap-directed-feedback-arc-set" where
  title := "Directed Feedback Arc Set decision and search lower bounds"
  topic := "fine-grained complexity"
  original := true
  sources := [
    { paper := Karp1972,
      theorem := "Node Cover to Feedback Arc Set (vertex-splitting background)",
      locator := "pp. 98 and 100" },
    { paper := Hastad2001,
      theorem := "Theorem 6.5 (perfect-completeness gap reduction background)",
      locator := "§6, author PDF pp. 42–49" },
    { paper := MITHardnessGroup2026SH,
      theorem := "Corollary 5.1 and Theorem 7.1(b) (gap transfer background)",
      locator := "arXiv:2611.02650v2, §5, p. 9 and §7, p. 11" }
  ]
  theorems := [
    Cslib.Complexity.gapFeedbackArcSet_power_lower_bounds,
    Cslib.Complexity.exists_gapFeedbackArcSet_power_lower_bounds
  ]
  corollaries := [
    Cslib.Complexity.feedbackArcSet_approximation_power_lower_bounds,
    Cslib.Complexity.exists_feedbackArcSet_approximation_power_lower_bounds
  ]
  scope := "The promise separates graphs made acyclic by deleting at most the input arc budget \
    from graphs with minimum deletion size at least a specified ratio times the budget, with \
    strict threshold separation. The search bounds concern deletion lists of arcs between \
    declared vertices. SH and randomized SH exclude deterministic and bounded-error \
    multitape algorithms, respectively, in time 2^O((n + 1)^p) times polynomial encoding \
    overhead, where n counts declared vertex entries. The clock includes seed preparation and \
    holds on every seed. At the native decision ratio 1 + 1/(3 · 2^78) and at smaller search \
    factors the bound holds for every 0 < p < 1. At decision ratios 17/16 − ε/2 for \
    0 < ε < 1/8 and search factors below 17/16, it holds for every 0 < p < 1/d for a \
    positive integer d depending on the decision ratio or search factor."

register_result "sh-chromatic-number-approximation" where
  title := "Chromatic number approximation below factor 4/3"
  topic := "fine-grained complexity"
  original := true
  sources := [
    { paper := MITHardnessGroup2026SH,
      theorem := "Theorem 3.1 and Theorem 7.1(b) (exponent transfer background)",
      locator := "arXiv:2611.02650v2, §3, p. 8 and §7, pp. 10–11" }
  ]
  theorems := [Cslib.Complexity.chromaticNumber_approximation_power_lower_bounds]
  scope := "For every factor ρ < 4/3 and power 0 < p < 1, SH excludes deterministic \
    multitape search for a proper coloring of the declared vertices whose number of distinct \
    colors is at most ρ times their chromatic number. Color labels are arbitrary natural \
    numbers. Randomized SH gives the same bound with error at most one third. Time is measured \
    by 2^O((n + 1)^p) times a polynomial in the graph encoding length, where n counts declared \
    vertex entries. The clock includes seed preparation and holds on every seed. The transfer \
    renumbers the used colors before checking the list at bound three to decide 3-colorability."

register_result "sh-clique-cover-approximation" where
  title := "Clique Cover approximation below factor 4/3"
  topic := "fine-grained complexity"
  original := true
  sources := [
    { paper := Karp1972,
      theorem := "Chromatic Number to Clique Cover (graph complement background)",
      locator := "p. 99" },
    { paper := MITHardnessGroup2026SH,
      theorem := "Theorem 3.1 and Theorem 7.1(b) (exponent transfer background)",
      locator := "arXiv:2611.02650v2, §3, p. 8 and §7, pp. 10–11" }
  ]
  theorems := [Cslib.Complexity.cliqueCover_approximation_power_lower_bounds]
  scope := "For every approximation factor ρ < 4/3 and power 0 < p < 1, SH excludes \
    deterministic multitape search that assigns labels to the declared vertices, with each \
    label class a clique and at most ρ times the optimum many distinct labels. Randomized SH \
    gives the same bound with error at most one third. Time is measured by 2^O((n + 1)^p) times \
    a polynomial in the graph encoding length, where n counts declared vertex entries. The \
    clock includes seed preparation and holds on every seed. Complementation keeps the vertex \
    list and uses the same labels as a coloring."

register_result "sh-gap-vertex-cover" where
  title := "Gap Vertex Cover vertex-count lower bounds under SH and randomized SH"
  topic := "fine-grained complexity"
  original := true
  sources := [
    { paper := Karp1972,
      theorem := "Satisfiability to Clique and Clique to Node Cover (formula graph background)",
      locator := "pp. 97–98" },
    { paper := MITHardnessGroup2026SH,
      theorem := "Corollary 5.1 and Theorem 7.1(b) (gap transfer background)",
      locator := "arXiv:2611.02650v2, §5, p. 9 and §7, p. 11" }
  ]
  theorems := [Cslib.Complexity.gapVertexCover_power_lower_bounds]
  scope := "The promise separates optimum at most the input budget from optimum at least \
    (1 + 1/(3 · 2^78)) times that budget, with strict separation of thresholds on no-inputs. \
    Under SH and randomized SH respectively, deterministic and bounded-error seeded multitape \
    solvers cannot run in time 2^O((n + 1)^p) times a polynomial in the encoding length for \
    0 < p < 1, where n counts declared vertex entries. The clock includes seed preparation \
    and holds on every seed."

register_result "sh-gap-hitting-set" where
  title := "Gap Hitting Set ground-size lower bounds under SH and randomized SH"
  topic := "fine-grained complexity"
  original := true
  sources := [
    { paper := Karp1972,
      theorem := "Node Cover to Set Covering (dual incidence construction)",
      locator := "p. 98" },
    { paper := MITHardnessGroup2026SH,
      theorem := "Corollary 5.1 and Theorem 7.1(b) (gap transfer background)",
      locator := "arXiv:2611.02650v2, §5, p. 9 and §7, p. 11" }
  ]
  theorems := [
    Cslib.Complexity.gapHittingSet_twoUniform_power_lower_bounds,
    Cslib.Complexity.gapHittingSet_power_lower_bounds
  ]
  scope := "The promise separates existence of a hitting set within the input budget from a \
    lower bound of (1 + 1/(3 · 2^78)) times the budget on every feasible hitting set, with \
    strict threshold separation. Under SH and randomized SH respectively, deterministic and \
    bounded-error seeded multitape solvers cannot run in time 2^O((n + 1)^p) times a polynomial \
    in the full encoding length for 0 < p < 1, where n counts ground-list entries. The clock \
    includes seed preparation and holds on every seed. The bound already holds when every \
    listed subset consists of two distinct declared ground elements."

register_result "sh-hitting-set-search-approximation" where
  title := "Hitting Set search approximation lower bounds under SH and randomized SH"
  topic := "fine-grained complexity"
  original := true
  sources := [
    { paper := Karp1972,
      theorem := "Node Cover to Set Covering (incidence construction background)",
      locator := "p. 98" },
    { paper := MITHardnessGroup2026SH,
      theorem := "Corollary 5.1 and Theorem 7.1(b) (gap transfer background)",
      locator := "arXiv:2611.02650v2, §5, p. 9 and §7, p. 11" }
  ]
  theorems := [
    Cslib.Complexity.hittingSet_twoUniform_approximation_power_lower_bounds,
    Cslib.Complexity.hittingSet_approximation_power_lower_bounds
  ]
  scope := "For any ratio ρ < 1 + 1/(3 · 2^78) and power 0 < p < 1, SH rules out a \
    deterministic algorithm returning a list of declared ground elements meeting every subset \
    with length at most ρ times optimum, in time 2^O((n + 1)^p) times a polynomial in the encoding \
    length. Randomized SH gives the same bound with failure probability at most one third. The \
    input is a feasible set system without a budget, n counts ground-list entries, and the clock \
    includes seed preparation and holds on every seed. The guarantee may be restricted to \
    systems in which every listed subset consists of two distinct declared ground elements."

register_result "sh-gap-set-cover" where
  title := "Gap Set Cover candidate-count lower bounds under SH and randomized SH"
  topic := "fine-grained complexity"
  original := true
  sources := [
    { paper := Karp1972,
      theorem := "Node Cover to Set Covering (incidence construction)",
      locator := "p. 98" },
    { paper := MITHardnessGroup2026SH,
      theorem := "Corollary 5.1 and Theorem 7.1(b) (gap transfer background)",
      locator := "arXiv:2611.02650v2, §5, p. 9 and §7, p. 11" }
  ]
  theorems := [
    Cslib.Complexity.gapSetCover_frequencyTwo_power_lower_bounds,
    Cslib.Complexity.gapSetCover_power_lower_bounds
  ]
  scope := "On coverable set systems, the promise separates optimum at most the budget from \
    optimum at least (1 + 1/(3 · 2^78)) times the budget, with strict threshold separation. \
    Under SH and randomized SH respectively, deterministic and bounded-error seeded multitape \
    solvers cannot run in time 2^O((n + 1)^p) times a polynomial in the full encoding length for \
    0 < p < 1, where n counts candidate-set entries. The clock includes seed preparation and \
    holds on every seed. The bound holds even when each ground element belongs to exactly \
    two candidate entries."

register_result "sh-set-cover-search-approximation" where
  title := "Set Cover search approximation lower bounds under SH and randomized SH"
  topic := "fine-grained complexity"
  original := true
  sources := [
    { paper := Karp1972,
      theorem := "Node Cover to Set Covering (incidence construction background)",
      locator := "p. 98" },
    { paper := MITHardnessGroup2026SH,
      theorem := "Corollary 5.1 and Theorem 7.1(b) (gap transfer background)",
      locator := "arXiv:2611.02650v2, §5, p. 9 and §7, p. 11" }
  ]
  theorems := [
    Cslib.Complexity.setCover_frequencyTwo_approximation_power_lower_bounds,
    Cslib.Complexity.setCover_approximation_power_lower_bounds
  ]
  scope := "For any ratio ρ < 1 + 1/(3 · 2^78) and power 0 < p < 1, SH rules out a \
    deterministic algorithm returning a covering list of binary candidate indices of length \
    at most ρ times optimum on coverable systems in time 2^O((n + 1)^p) times a polynomial \
    in the encoding length. Randomized SH gives the same bound with failure probability at \
    most one third. Here n counts candidate-set entries. The clock includes seed preparation \
    and holds on every seed. The guarantee may be restricted to systems in which every \
    ground element belongs to exactly two candidate entries."

register_result "sh-vertex-cover-search-approximation" where
  title := "Vertex Cover search approximation lower bounds under SH and randomized SH"
  topic := "fine-grained complexity"
  original := true
  sources := [
    { paper := Karp1972,
      theorem := "Satisfiability to Clique and Clique to Node Cover (formula graph background)",
      locator := "pp. 97–98" },
    { paper := MITHardnessGroup2026SH,
      theorem := "Corollary 5.1 and Theorem 7.1(b) (gap transfer background)",
      locator := "arXiv:2611.02650v2, §5, p. 9 and §7, p. 11" }
  ]
  theorems := [Cslib.Complexity.vertexCover_approximation_power_lower_bounds]
  scope := "For any ratio ρ < 1 + 1/(3 · 2^78) and power 0 < p < 1, SH rules out a \
    deterministic algorithm returning a list of declared vertices that covers the graph and \
    has length at most ρ times optimum in time 2^O((n + 1)^p) times a polynomial in the binary \
    encoding length. Randomized SH gives the same bound with failure probability at most one \
    third. Here n counts declared vertex entries. The clock includes seed preparation and \
    holds on every seed."

register_result "sh-vertex-cover-17-16" where
  title := "Vertex Cover approximation lower bounds near ratio 17/16"
  topic := "fine-grained complexity"
  original := true
  sources := [
    { paper := Karp1972,
      theorem := "Satisfiability to Clique and Clique to Node Cover (formula graph background)",
      locator := "pp. 97–98" },
    { paper := Hastad2001,
      theorem := "Theorem 6.5 (perfect-completeness gap reduction background)",
      locator := "§6, author PDF pp. 42–49" },
    { paper := MITHardnessGroup2026SH,
      theorem := "Corollary 5.1 and Theorem 7.1(b) (gap transfer background)",
      locator := "arXiv:2611.02650v2, §5, p. 9 and §7, p. 11" }
  ]
  theorems := [Cslib.Complexity.exists_gapVertexCover_power_lower_bounds]
  corollaries := [Cslib.Complexity.exists_vertexCover_approximation_power_lower_bounds]
  scope := "For every 0 < ε < 1/8, the decision promise separates cover size at most the budget \
    from optimum at least (17/16 − ε/2) times the budget, with strict threshold separation. \
    The search corollary excludes algorithms returning a cover within a factor ρ < 17/16 \
    of optimum. With n the number of declared vertex entries, SH excludes deterministic \
    multitape algorithms in time 2^O((n + 1)^p) times polynomial encoding overhead. \
    Randomized SH gives the same bound with error at most one third on either promised \
    decision side or on any search input. The clock holds on every seed and includes seed \
    preparation. In each case the bounds hold for 0 < p < 1/d with a positive integer d \
    depending on the gap or approximation factor."

register_result "sh-hitting-set-two-uniform-17-16" where
  title := "Two-uniform Hitting Set approximation lower bounds near ratio 17/16"
  topic := "fine-grained complexity"
  original := true
  sources := [
    { paper := Karp1972,
      theorem := "Node Cover to Set Covering (incidence construction background)",
      locator := "p. 98" },
    { paper := Hastad2001,
      theorem := "Theorem 6.5 (perfect-completeness gap reduction background)",
      locator := "§6, author PDF pp. 42–49" },
    { paper := MITHardnessGroup2026SH,
      theorem := "Corollary 5.1 and Theorem 7.1(b) (gap transfer background)",
      locator := "arXiv:2611.02650v2, §5, p. 9 and §7, p. 11" }
  ]
  theorems := [Cslib.Complexity.exists_gapHittingSet_twoUniform_power_lower_bounds]
  corollaries := [Cslib.Complexity.exists_hittingSet_twoUniform_approximation_power_lower_bounds]
  scope := "Each listed subset consists of exactly two distinct declared ground elements. \
    For every 0 < ε < 1/8, the decision promise separates hitting sets of size at most the \
    budget from optimum at least (17/16 − ε/2) times the budget, with strict threshold \
    separation. The search corollary excludes returning a hitting list within a factor \
    ρ < 17/16 of optimum. With n the number of ground-list entries, SH excludes deterministic \
    multitape algorithms in time 2^O((n + 1)^p) times polynomial encoding overhead. Randomized \
    SH gives the same bound with error at most one third. The clock includes seed preparation \
    and holds on every seed. The range is 0 < p < 1/d for a positive integer d depending on \
    the gap or approximation factor."

register_result "sh-set-cover-frequency-two-17-16" where
  title := "Frequency-two Set Cover approximation lower bounds near ratio 17/16"
  topic := "fine-grained complexity"
  original := true
  sources := [
    { paper := Karp1972,
      theorem := "Node Cover to Set Covering (incidence construction background)",
      locator := "p. 98" },
    { paper := Hastad2001,
      theorem := "Theorem 6.5 (perfect-completeness gap reduction background)",
      locator := "§6, author PDF pp. 42–49" },
    { paper := MITHardnessGroup2026SH,
      theorem := "Corollary 5.1 and Theorem 7.1(b) (gap transfer background)",
      locator := "arXiv:2611.02650v2, §5, p. 9 and §7, p. 11" }
  ]
  theorems := [Cslib.Complexity.exists_gapSetCover_frequencyTwo_power_lower_bounds]
  corollaries := [Cslib.Complexity.exists_setCover_frequencyTwo_approximation_power_lower_bounds]
  scope := "Each ground element belongs to exactly two candidate entries. For every \
    0 < ε < 1/8, the decision promise separates a cover of size at most the budget from \
    optimum at least (17/16 − ε/2) times the budget, with strict threshold separation. \
    The search corollary excludes returning a covering list of binary candidate indices \
    within a factor ρ < 17/16 of optimum. With n the number of candidate entries, SH excludes \
    deterministic multitape algorithms in time 2^O((n + 1)^p) times polynomial encoding \
    overhead. Randomized SH gives the same bound with error at most one third. The clock \
    includes seed preparation and holds on every seed. The range is 0 < p < 1/d for a \
    positive integer d depending on the gap or approximation factor."

register_result "sharp-sh-three-occurrence-sharp-two-sat" where
  title := "The counting Satisfiability Hypothesis gives a bounded-degree #2SAT lower bound"
  topic := "fine-grained complexity"
  sources := [
    { paper := MITHardnessGroup2026SH,
      theorem := "Corollary 6.1",
      locator := "arXiv:2611.02650v2, §6, p. 10" }
  ]
  theorems := [Cslib.Complexity.SharpSH.not_computableInPowerExpTime_sharpTwoSAT_threeOccurrence]
  review := .agentReviewed
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review) against \
    arXiv:2611.02650v2 (16 Nov 2026), §6, Corollary 6.1, p. 10: bounded-degree (≤3 occurrences per \
    variable) #2SAT lower bound under #SH matches. Pinned source: arXiv:2611.02650v2 (16 Nov 2026; \
    https://arxiv.org/pdf/2611.02650v2.pdf; SHA-256 279f40ba4af59dce)."
  scope := "Under #SH, for every fixed 0 < p < 1 a deterministic multitape machine cannot count \
    satisfying assignments in time 2 ^ O((n + m + 1) ^ p) times a polynomial in the encoded input \
    length, where n counts occurring variables and m counts clauses. The promise requires width \
    at most two and at most three literal occurrences per variable. Only promised inputs require \
    correct binary counts (encNat) within the time bound. The subtype encoding sends only the \
    ordinary binary CNF word (encCNF)."

register_result "rsharp-sh-three-occurrence-sharp-two-sat" where
  title := "Randomized counting SH gives a bounded-degree #2SAT lower bound"
  topic := "fine-grained complexity"
  sources := [
    { paper := MITHardnessGroup2026SH,
      theorem := "Theorem 7.1(c)",
      locator := "arXiv:2611.02650v2, §7, p. 11" }
  ]
  theorems := [
    Cslib.Complexity.rSharpSH.not_computesWithErrorInPowerExpTime_sharpTwoSAT_threeOccurrence
  ]
  review := .agentReviewed
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review) against \
    MITHardnessGroup2026SH (arXiv:2611.02650v2, Section 7, Theorem 7.1(c), p. 11): verified \
    rSharpSH, SharpTwoSAT, the width-<=2 / occurrence-<=3 subtype encoding, and \
    rSharpSH.not_computesWithErrorInPowerExpTime_sharpTwoSAT_threeOccurrence; all 6 points match. \
    Pinned source: MITHardnessGroup2026SH arXiv:2611.02650v2 (16 Nov 2026; \
    https://arxiv.org/pdf/2611.02650v2, SHA-256 279f40ba4af59dce)."
  scope := "Under randomized counting SH, for every fixed 0 < p < 1 there is no seeded \
    multitape solver for exact #2SAT with worst-case time 2 ^ O((n + m + 1) ^ p) times a \
    polynomial in the encoded input length and error at most one third. Here n counts occurring \
    variables and m counts clauses. The bound applies even on formulas of width at most two \
    and at most three literal occurrences per variable. Both guarantees apply only on the \
    promise. The solver reads the ordinary binary CNF word (encCNF) and returns binary \
    counts (encNat)."
