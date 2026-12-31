/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Complexity.Classes.A0PP
import CslibFrontier.Computability.Complexity.Classes.AmpMP
import CslibFrontier.Computability.Complexity.Classes.APP
import CslibFrontier.Computability.Complexity.Classes.BPP.Oracle
import CslibFrontier.Computability.Complexity.Classes.BPPpath.ApproximateCounting
import CslibFrontier.Computability.Complexity.Classes.BQP.Nondeterministic
import CslibFrontier.Computability.Complexity.Classes.Few
import CslibFrontier.Computability.Complexity.Classes.PostBQP
import CslibFrontier.Computability.Complexity.Classes.QMA.Counting
import CslibFrontier.Computability.Complexity.RealAlgebraic.ETRCounting
import CslibFrontier.Computability.Complexity.RealAlgebraic.SharedCircuitCounting
import CslibFrontier.Computability.Complexity.RealAlgebraic.TwoBlockCounting

/-!
# Counting characterizations and containments for encoded decision languages
-/

register_result "few-subset-spp" where
  title := "Few is contained in SPP"
  topic := "counting complexity"
  sources := [
    { paper := FennerFortnowKurtz1994, theorem := "Corollary 5.10",
      locator := "July 12, 1992 author manuscript, p. 20; Definitions 2.4 and 5.1, pp. 7 and 16" }
  ]
  theorems := [Cslib.Complexity.Few_subset_SPP]
  scope := "The source treats ordinary languages over words. Lean uses encoded languages, \
    specializing to bit strings with the identity encoding. Verifier counts and their \
    differences have existing native counting-machine characterizations. The deterministic \
    predicate reads a binary count; the proof uses unary candidate indices and an \
    alternating-binomial indicator in place of the source's product of two binomial coefficients."

register_result "ph-subset-ampmp" where
  title := "The polynomial hierarchy is contained in AmpMP"
  topic := "counting complexity"
  sources := [
    { paper := GreenKoblerReganSchwentickToran1995,
      theorem := "PH containment in the proof of Proposition 4.7",
      locator := "Author-hosted manuscript, §4, p. 14; carry from Proposition 4.2, p. 10" }
  ]
  theorems := [Cslib.Complexity.PH_subset_AmpMP]
  review := .recorded
  scope := "For every input encoding, Toda's arbitrary-error parity representation on the \
    unary-padded input gives one #P function and one FP offset that isolate the decision bit \
    between m zero slots on each side. This proves the containment, not lowness."

register_result "qma-subset-a0pp" where
  title := "QMA is contained in A₀PP"
  topic := "quantum complexity"
  sources := [
    { paper := Vyalyi2003, theorem := "Theorem 1",
      locator := "ECCC TR03-021, Definition 3 and the trace argument, pp. 5–7" }
  ]
  theorems := [Cslib.Complexity.QMA_subset_A0PP]
  review := .recorded
  reviewNote := "Kept .recorded after the #23185 pass (commit f8f729208858; not human review): \
    primary-source verification of qma-subset-a0pp against Vyalyi2003 (ECCC TR03-021) did not \
    complete during the Weizmann live-server outage; an archived copy of Vyalyi2003 is pinned in \
    a0pp-subset-pp (Wayback archive of https://eccc.weizmann.ac.il/report/2003/021/download/, \
    SHA-256 d4daccdf5635c732) and remains to be checked against Theorem 1 and the Definition 2 vs \
    Definition 3 citation in Entries/CountingContainments.lean and A0PP.lean. Lean statement \
    QMA_subset_A0PP and class definitions (QMA, UniformVerifierFamily, A0PP) showed no internal \
    defect."
  scope := "For every input encoding, a polynomial-time length-uniform real-gate verifier with \
    a pure quantum witness, completeness at least 2/3 and soundness at most 1/3 yields a GapP \
    function with a signed binary FP threshold. The source uses strict error inequalities."

register_result "awpp-subset-a0pp" where
  title := "AWPP is contained in A₀PP"
  topic := "counting complexity"
  sources := [
    { paper := Vyalyi2003, theorem := "Observation following Definition 2",
      locator := "ECCC TR03-021, §1, p. 3; AWPP argument on p. 4" }
  ]
  theorems := [Cslib.Complexity.AWPP_subset_A0PP]
  review := .agentReviewed
  reviewNote := "Independent six-point source check by codex-awpp-primary-24446 (agent, not \
    human review) against Vyalyi's 3 April 2003 manuscript, §1, pp. 3–4 (archived ECCC PDF, \
    SHA-256 d4daccdf5635c732): \
    https://github.com/cslib-community/cslib-frontier/pull/24446#pullrequestreview-6553609434"
  scope := "For every input encoding, Lean uses differences of verifier counts and AWPP's \
    dyadic denominator N rather than the paper's general FP denominator. The two membership \
    decision inequalities become strict since three divides neither N nor 2N. The range bounds \
    0 ≤ g ≤ N still allow equality. Gap 3g and binary FP threshold 2N avoid rounding the \
    threshold up to the gap on members."

register_result "awpp-subset-app" where
  title := "AWPP is contained in APP"
  topic := "counting complexity"
  sources := [
    { paper := Fenner2003, theorem := "Corollary 3.6, with Definition 1.3 and Theorem 1.4",
      locator := "June 16, 2003 author manuscript, §1, p. 3 and §3.2, p. 11" }
  ]
  theorems := [Cslib.Complexity.AWPP_subset_APP]
  scope := "Fenner's June 16, 2003 author manuscript \
    (https://www.cse.sc.edu/~fenner/papers/awpp.pdf, \
    SHA-256 123f7b365cb6e589584b5196d8a1d019a50f9a742c03792f7c1b63b454e5e4fc). \
    The constant-error AWPP witness and the padded APP witnesses use differences of \
    polynomial-time verifier counts. One pair of APP witnesses per natural-coefficient error \
    polynomial works uniformly over all inputs and all unary padding lengths at least the \
    encoded input length."

register_result "app-subset-pp" where
  title := "APP is contained in PP"
  topic := "counting complexity"
  original := true
  sources := [
    { paper := Fenner2003, theorem := "Definition 1.3 and forward proof of Corollary 3.7",
      locator := "June 16, 2003 author manuscript, §1, p. 3 and §3.2, p. 11" }
  ]
  theorems := [Cslib.Complexity.APP_subset_PP]
  scope := "Direct sign test after choosing constant error exponent two and using APP's \
    witnesses at the encoded input length. This does not claim Li's stronger PP-lowness result."

register_result "a0pp-subset-pp" where
  title := "A₀PP is contained in PP"
  topic := "counting complexity"
  sources := [
    { paper := Vyalyi2003, theorem := "Observation following Definition 2",
      locator := "ECCC TR03-021, p. 3" }
  ]
  theorems := [Cslib.Complexity.A0PP_subset_PP]
  review := .agentReviewed
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review) against Vyalyi2003 \
    (ECCC TR03-021, Section 1, Definition 2 and following observation, p. 3): verified A0PP, PP, \
    and A0PP_subset_PP; all 6 points match. Pinned source: Vyalyi2003 ECCC TR03-021 (3 Apr 2003; \
    Wayback archive of https://eccc.weizmann.ac.il/report/2003/021/download/, SHA-256 \
    d4daccdf5635c732)."
  scope := "The GapP value exceeds the polynomial-time threshold on members and lies in \
    [0, T(x)/2) on nonmembers. Subtracting the threshold gives the sign test for PP."

register_result "coceqp-subset-a0pp" where
  title := "coC₌P is contained in A₀PP"
  topic := "counting complexity"
  sources := [
    { paper := Vyalyi2003, theorem := "Observation following Definition 2",
      locator := "ECCC TR03-021 (3 April 2003), §1, p. 3; doubled-square witness on p. 4" }
  ]
  theorems := [Cslib.Complexity.coCeqP_subset_A0PP]
  scope := "For every injective input encoding, a nonzero test of a difference of two verifier \
    counts becomes the strict A₀PP threshold test. The doubled squared gap is zero on \
    nonmembers and at least two on members, with constant signed binary threshold one."

register_result "nqp-eq-coceqp" where
  title := "NQP equals coC₌P"
  topic := "quantum complexity"
  sources := [
    { paper := FennerGreenHomerPruim1999, theorem := "Theorem 1.1",
      locator := "arXiv:quant-ph/9812056v1, p. 2, with Theorem 3.2 and §4 on amplitudes" }
  ]
  theorems := [Cslib.Complexity.NQP_eq_coCeqP]
  review := .agentReviewed
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review) against \
    FennerGreenHomerPruim1999 arXiv:quant-ph/9812056v1 (SHA-256 c55a2175, Theorem 1.1 p. 2, \
    Theorem 3.2 p. 8, Definition 3.4 p. 10, and §4 pp. 11-13). Verified NQP_eq_coCeqP and class \
    definitions (NQP, coCeqP, GapP); all 6 points match and the uniform real-gate circuit vs QTM \
    model deviation is clearly stated in scope."
  scope := "For every input encoding, the positive-acceptance languages of polynomial-time \
    uniform Hadamard, NOT, CNOT and Toffoli circuits are precisely the nonzero sets of GapP \
    functions. The paper states the theorem for quantum Turing machines."

register_result "postbqp-eq-pp" where
  title := "PostBQP equals PP"
  topic := "quantum complexity"
  sources := [
    { paper := Aaronson2005Postselection,
      theorem := "Theorem 4 (with Definition 1 and Proposition 2)",
      locator := "arXiv:quant-ph/0412187v1, Section 3, pp. 3-5 (Definition 1 and Proposition 2 \
        on p. 3, Theorem 4 on pp. 4-5)" }
  ]
  theorems := [Cslib.Complexity.PostBQP_eq_PP]
  review := .agentReviewed
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review) against \
    Aaronson2005Postselection (https://arxiv.org/pdf/quant-ph/0412187v1.pdf, 23 Dec 2004, 8 pp., \
    SHA-256 7e05821eaae96aaf, Section 3: Definition 1 and Proposition 2 on p. 3, Theorem 4 on \
    pp. 4-5): updated locator to include Section 3, Theorem 4, and page numbers, and named the \
    Hadamard/NOT/CNOT/Toffoli gate set in scope; PostBQP_eq_PP matches Theorem 4 cleanly."
  scope := "For every input encoding, polynomial-time uniform Hadamard, NOT, CNOT, and Toffoli \
    quantum circuits postselect on a positive-probability output bit (qubit 1, with qubit 0 as \
    the decision bit, reversed relative to Aaronson's 1-indexed first/second qubits). \
    Conditional acceptance on the output bit is at least 2/3 for members and at most 1/3 for \
    nonmembers. PP uses strict majority."

register_result "bpppath-subset-bpp-with-sat-oracle" where
  title := "BPPpath is contained in bounded-error polynomial time with a SAT oracle"
  topic := "randomized complexity"
  sources := [
    { paper := HanHemaspaandraThierauf1997, theorem := "Theorem 3.11(2)",
      locator := "September 1995 revision, approximate-counting argument before Definition 3.8" }
  ]
  theorems := [
    Cslib.Complexity.BPPpath_subset_BPPWithOracle_SAT,
    Cslib.Complexity.BPPpath_subset_BPOp_PWithOracle_SAT
  ]
  corollaries := [
    Cslib.Complexity.BPOp_PWithOracle,
    Cslib.Complexity.mem_BPPpath_of_machine
  ]
  review := .recorded
  reviewNote := "AI primary-source check blocked (source unavailable; not yet verified): Lean \
    statements and opened definitions in BPPpath/ApproximateCounting.lean, BPPpath.lean, \
    Operators.lean, SharpP.lean, and Counting.lean have no internal defects, but the cited primary \
    source HanHemaspaandraThierauf1997 (SICOMP 26(1):59-78, September 1995 revision, DOI \
    10.1137/S0097539792240467) is paywalled and could not be retrieved directly. Not human review."
  scope := "The verifier-count model uses two #P counts with positive sum, with accepting \
    fraction at least 3/4 on members and at most 1/4 on nonmembers. Independent Stockmeyer \
    estimates yield a bounded-error decision procedure in BP·P^{SAT}, bridged via \
    BPOp_PWithOracle to the canonical oracle class BPPWithOracle (encCNF '' SAT) enc for \
    every input encoding enc. In the forward direction, mem_BPPpath_of_machine embeds any \
    fixed finite-control variable-path-length MultiTapeCTM with a 3/4 halting-branch gap \
    into BPPpath (and hence into BPPWithOracle (encCNF '' SAT) enc); the converse \
    equivalence with variable-path-length machines is not formalized here."

register_result "etr-and-exists-real-in-counting-level-26" where
  title := "ETR and ∃ℝ are contained in C₂₆P"
  topic := "counting complexity"
  sources := [
    { paper := OpenAI2026CountingHierarchy, theorem := "Theorem A.1",
      locator := "October 4, 2026 revision, p. 30" }
  ]
  theorems := [
    Cslib.Complexity.etr_mem_CountingLevel,
    Cslib.Complexity.existsReal_subset_CountingLevel
  ]
  review := .agentReviewed
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review) against \
    OpenAI2026CountingHierarchy (4 Oct 2026 revision adc7f1241b, Appendix A, Theorem A.1, p. 30): \
    verified ETR, ExistsReal, CountingLevel 26, etr_mem_CountingLevel, and \
    existsReal_subset_CountingLevel; all 6 points match with the disclosed flat-formula vs circuit \
    encoding difference. Pinned source: OpenAI2026CountingHierarchy revision \
    adc7f1241b42e322a6451854ab7e4b4c146bf78a (4 Oct 2026; \
    https://raw.githubusercontent.com/openai/math/adc7f1241b42e322a6451854ab7e4b4c146bf78a/\
    preprints/Existential-universal-real-sentences-in-the-counting-hierarchy-October-4-2026/etr-\
    counting-hierarchy.pdf, \
    SHA-256 151fe6144a42154d)."
  scope := "The preprint uses an arithmetic-circuit encoding. The Lean result uses flat \
    constructor words for integer terms and Boolean formulas, rejecting malformed bit words. \
    The class result applies to languages polynomial-time many-one reducible to this encoded \
    ETR language under any supplied input encoding."

register_result "exists-forall-real-in-counting-level-60" where
  title := "Encoded existential-universal real truth and ∃∀ℝ are contained in C₆₀P"
  topic := "counting complexity"
  sources := [
    { paper := LeanCannyRealCounting2026,
      theorem := "ExistsForall.mem_CountingLevel and ExistsForall.realClass_subset_CountingLevel",
      locator := "ExistsForallUpperBound.lean, lines 88-96 and 103-105 \
        (commit 970f28a5ecefc1327402ade16c068aa4b1b2c183)" }
  ]
  theorems := [
    Cslib.Complexity.existsForallTheory_mem_CountingLevel,
    Cslib.Complexity.existsForallReal_subset_CountingLevel
  ]
  review := .agentReviewed
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review) against \
    LeanCannyRealCounting2026 \
    (https://raw.githubusercontent.com/edemaine/lean-canny/\
    970f28a5ecefc1327402ade16c068aa4b1b2c183/LeanCanny/CountingHierarchy/\
    ExistsForallUpperBound.lean, SHA-256 51639894ed050075): corrected line locator from 77-95 \
    to lines 88-96 and 103-105; both theorems match cleanly."
  scope := "The native sentence word pairs a unary existential-block length with a flat \
    Boolean matrix of integer polynomial comparisons. Malformed frames and matrix words are \
    rejected. The class bound applies under any supplied input encoding via polynomial-time \
    many-one reduction to this language. The explicit level 60 is from the pinned Lean source."

register_result "shared-real-circuit-counting-bounds" where
  title := "Counting bounds for polynomial-time generated shared real circuits"
  topic := "counting complexity"
  sources := [
    { paper := LeanCannyRealCounting2026,
      theorem := "RealCircuit.generated_feasibility_mem_CountingLevel and \
        RealCircuit.generated_mem_CountingLevel",
      locator := "RealCircuit.lean, lines 224-239 (generated_feasibility_mem_CountingLevel) and \
        168-188 (generated_mem_CountingLevel) (commit 970f28a5ecefc1327402ade16c068aa4b1b2c183)" }
  ]
  theorems := [
    Cslib.Complexity.RealAlgebraic.realCircuitFeasibility_mem_CountingLevel,
    Cslib.Complexity.RealAlgebraic.realCircuitTwoBlock_mem_CountingLevel
  ]
  review := .agentReviewed
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review) against \
    LeanCannyRealCounting2026 \
    (https://raw.githubusercontent.com/edemaine/lean-canny/\
    970f28a5ecefc1327402ade16c068aa4b1b2c183/LeanCanny/CountingHierarchy/RealCircuit.lean, \
    SHA-256 af655b3ba1b5f2b8): corrected reversed/inaccurate line locator from 149-171 and \
    201-217 to lines 224-239 (generated_feasibility_mem_CountingLevel) and 168-188 \
    (generated_mem_CountingLevel); both theorems match cleanly."
  scope := "Feasibility is in C₂₆P and two-block truth is in C₆₀P for typed arithmetic program \
    families with polynomial-time writers for the exact gate-equation list and Boolean matrix. \
    The two-block transfer also takes a polynomial-time writer for the unary existential-block \
    length. The native guard conjoins one equation per gate, and gate values join the universal \
    block in the two-block case."
