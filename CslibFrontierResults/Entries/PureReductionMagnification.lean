/-
Copyright (c) 2026 Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Olivia Daniels
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Circuit.Boolean.Oracle.BalancedFormula
import CslibFrontier.Computability.Circuit.Boolean.Oracle.WordProblem

/-!
# Collected results: local classes from the self-reductions of Allender and Koucký
-/

register_result "chopr-allender-koucky-locality" where
  title := "Chen–Hirahara–Oliveira–Pich–Rajgopal–Santhanam: balanced formula evaluation, the word \
    problem over S5 and width-five connectivity are in [O(n^(1−β)), n^β, O(1/β)] pure oracle \
    circuits of depth O(1/β) with O(n) wires, after Allender–Koucký"
  topic := "meta-complexity"
  sources := [
    { paper := ChenHiraharaOliveiraPichRajgopalSanthanam2020,
      theorem := "Proposition 63, [AK10] bullet",
      locator := "arXiv:1911.08297v1 (52 pp. full version matching TR19-168), Appendix A.2, \
        p. 52; Section 2.5, Definition 11, pp. 13-14" },
    { paper := AllenderKoucky2010,
      theorem := "Propositions 3.4, 3.6, and 3.9 (JACM 2010)",
      locator := "JACM 2010 author manuscript (amplifying.pdf), Sections 2.1-2.2, pp. 4-9; \
        Propositions 3.4, 3.6, 3.9, pp. 13, 14, 17-18" }
  ]
  theorems := [
    Cslib.Circuits.Boolean.localPureClass_balancedFormulaEvaluation,
    Cslib.Circuits.Boolean.exists_pureReduction_balancedFormulaEvaluation
  ]
  corollaries := [
    Cslib.Circuits.Boolean.localPureClass_wordProblemS5,
    Cslib.Circuits.Boolean.localPureClass_w5STConn,
    Cslib.Circuits.Boolean.exists_pureReduction_w5STConnProduct,
    Cslib.Circuits.Boolean.exists_pureReduction_chunkProd
  ]
  review := .agentReviewed
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review) against CHOPRS2020 \
    (arXiv:1911.08297v1, Appendix A.2, Proposition 63 [AK10] bullet, p. 52; Definition 11, pp. \
    13-14) and AllenderKoucky2010 (JACM 2010 manuscript amplifying.pdf, Sections 2.1-2.2 and \
    Propositions 3.4, 3.6, 3.9, pp. 4-9, 13-14, 17-18): faithful. All 6 points match and all \
    formal-setting deviations (0 < beta < 1, pure circuits without TC^0 inclusion, nonuniformity, \
    bit-oracle encoding) are accurately documented in scope. ECCC TR08-038r2 internal numbering \
    was not directly verified due to ECCC anti-bot gating. Pinned source: \
    https://arxiv.org/pdf/1911.08297.pdf (arXiv:1911.08297v1, 52 pp. full version matching \
    TR19-168, SHA-256 e3851494208edda6); \
    https://people.cs.rutgers.edu/~allender/papers/amplifying.pdf (JACM 2010 author manuscript, 35 \
    pp., SHA-256 967cd30cf8ee960c)."
  scope := "Unconditional and nonuniform. There is a constant A such that for every β in (0, 1) \
    there is a C such that, at input length n, balancedFormulaEvaluation (and likewise \
    wordProblemS5 and each w5STConn s t), with its complement as no-instances, is in Definition \
    11's class for pure oracle circuits (AND and OR of fan-in two, NOT, constants and oracle \
    gates; size is the number of wires) of depth at most A/β with at most Cn wires, at most \
    Cn^(1−β) oracle gates, each of fan-in at most n^β, and at most A/β oracle gates on any path, \
    all rounded down, under one oracle for all lengths. Pure circuits are particular \
    constant-depth threshold circuits; the inclusion into a threshold circuit class is not \
    stated in Lean. For BFE the oracle is BFE itself (Proposition 12 as a self-reduction); for \
    WS5 and W5-STCONN it is an oracle answering single bits of products of letters, one oracle \
    gate per output bit of a block (Propositions 7 and 9). Encodings: BFE words list the \
    connectives in the source's order and then the leaves, in three-bit letters; WS5 is the \
    language of words (m, m1, …, mn) with m = m1⋯mn, with permutations written as 25-bit \
    permutation matrices; w5STConn s t asks for entry (s, t) of the (OR, AND) product of 25-bit \
    matrices. The source's W5-STCONN outputs the whole product: \
    exists_pureReduction_w5STConnProduct computes it by one circuit with 25 outputs within the \
    same bounds, under the oracle w5STConnBits, which answers one bit of a product; it is a \
    circuit statement, since the local classes are for languages. All languages are \
    total: other bit strings are non-members. Deviations: the bounds are for 0 < β < 1, \
    although Proposition 63 says every β > 0 (Allender and Koucký state 0 < ε < 1; for β > 1 \
    the bound on the number of oracle gates would leave no oracle gates for large n); the BFE \
    reduction cuts the formula tree once into layers of depth about β log n instead of \
    iterating the source's reduction to size 4√n; the source's Dlogtime uniformity is not \
    formalized. The [LW13] bullet and the other open bullets of Proposition 63 are not covered."
