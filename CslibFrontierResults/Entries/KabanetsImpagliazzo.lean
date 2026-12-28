/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Circuit.Arithmetic.KabanetsImpagliazzo
import CslibFrontier.Computability.Circuit.Arithmetic.PIT.CoRP
import CslibFrontier.Computability.Circuit.Arithmetic.Permanent.IntVerification
import CslibFrontier.Computability.Circuit.Arithmetic.Permanent.Verification

/-! # The Kabanets–Impagliazzo derandomization-to-circuit-lower-bounds theorem -/

open Cslib.Circuits.Arithmetic in
register_result "kabanets-impagliazzo" where
  title := "Kabanets-Impagliazzo (restricted model): division-free PIT derandomization and \
    BPP = P imply NEXP ⊄ P/poly or permanent bit-size lower bounds"
  topic := "circuit complexity"
  sources := [
    { paper := KabanetsImpagliazzo2004,
      theorem := "Section 2.3 (circuit size counting constants), Lemma 2.20 (ACIT in coRP), \
        Section 3.1 Lemma 3.3 and Corollaries 3.4-3.5 (division-free permanent verification), \
        Section 4.1-4.2 Theorem 4.1, Remark 4.4, and Corollary 4.8 (restricted to \
        division-free circuits)",
      locator := "author PDF poly_derand.pdf, §2.3 p. 12, §2.4 Lemma 2.20 p. 16, §3.1 pp. 18-19, \
        §§4.1-4.2 pp. 22-25" },
    { paper := AroraBarak07,
      theorem := "Section 16.3 Theorem 16.21, Remark 16.22, Theorem 16.23, and Lemma 16.25 \
        (restricted to division-free binary-bit-size circuits and bit-graph permanent oracle)",
      locator := "2007-01-08 web draft book.pdf, §16.3, printed pp. 16.13-16.14 / 293-294 \
        (PDF pp. 309-310)" }
  ]
  theorems := [
    kabanets_impagliazzo_of_BPP_eq_P,
    kabanets_impagliazzo_of_coRP_subset_NP,
    kabanets_impagliazzo_of_coRP_subset_NSUBEXP,
    kabanets_impagliazzo_of_IntPIT_mem_NSUBEXP,
    kabanets_impagliazzo_of_PIT_mem_NSUBEXP,
    kabanets_impagliazzo_of_IntPIT_mem_NP,
    kabanets_impagliazzo_of_PIT_mem_NP,
    kabanets_impagliazzo_of_IntPIT_mem_P,
    kabanets_impagliazzo_of_PITInP
  ]
  corollaries := [
    PIT_mem_coRP,
    IntPIT_mem_coRP,
    image_PIT_mem_coRP,
    PITInP_of_coRP_subset_P,
    exists_NEXP_notMem_PPoly_of_bitGraph_mem_NP_inter_coNP,
    exists_NEXP_notMem_PPoly_of_bitGraph_mem_NSUBEXP,
    bitGraph_zeroOnePermanent_mem_NP,
    bitGraph_zeroOnePermanent_mem_coNP,
    PWithOracle_bitGraph_zeroOnePermanent_subset,
    bitGraph_zeroOnePermanent_mem_NSUBEXP_of_IntPIT_mem_NSUBEXP,
    compl_bitGraph_zeroOnePermanent_mem_NSUBEXP_of_IntPIT_mem_NSUBEXP,
    bitGraph_zeroOnePermanent_mem_NSUBEXP_of_hasSubexpBitSizeIntCircuits,
    compl_bitGraph_zeroOnePermanent_mem_NSUBEXP_of_hasSubexpBitSizeIntCircuits,
    bitGraph_intPermanent_mem_NP,
    bitGraph_intPermanent_mem_coNP,
    PWithOracle_bitGraph_intPermanent_subset,
    mem_NP_inter_coNP_of_encTuringReducible_intPermanent,
    bitGraph_intPermanent_mem_NSUBEXP_of_IntPIT_mem_NSUBEXP,
    compl_bitGraph_intPermanent_mem_NSUBEXP_of_IntPIT_mem_NSUBEXP,
    bitGraph_intPermanent_mem_NSUBEXP_of_hasSubexpBitSizeIntCircuits,
    compl_bitGraph_intPermanent_mem_NSUBEXP_of_hasSubexpBitSizeIntCircuits
  ]
  review := .agentReviewed
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review) against \
    KabanetsImpagliazzo2004 author PDF (https://www.cs.sfu.ca/~kabanets/papers/poly_derand.pdf, \
    SHA-256 b116124df4bd39d0, visually inspected §2.3 p. 12, §2.4 Lemma 2.20 p. 16, §3.1 Lemma \
    3.3 and Corollaries 3.4-3.5 pp. 18-19, §§4.1-4.2 Theorem 4.1, Remark 4.4, and Corollary 4.8 \
    pp. 22-25) and AroraBarak07 web draft 2007-01-08 \
    (https://theory.cs.princeton.edu/complexity/book.pdf, SHA-256 da0881782a35bde6, §16.3 \
    Theorems 16.21 and 16.23, Remark 16.22, and Lemma 16.25, printed pp. 16.13-16.14 / 293-294, \
    PDF pp. 309-310): verified all 9 primary theorems and 21 corollaries match the transparently \
    scoped division-free binary-bit-size model; populated verified locators and removed \
    uninspected paywalled duplicate edition AroraBarak09 from sources."
  scope := "Restricted-model coverage (division-free circuits and binary constant bit-size bounds; \
    full circuit-model and function-oracle bridges remain open). Primary theorems in \
    KabanetsImpagliazzo combine NEXP ⊆ P/poly ⇒ NEXP = MA ⊆ PH ⊆ P^{bitGraph ZeroOnePermanent} \
    with oracle lowness (P^{NP ∩ coNP} ⊆ NP and P^{NSUBEXP ∩ coNSUBEXP} ⊆ NSUBEXP), \
    NEXP ⊄ NSUBEXP, Laplace-expansion verification of the 0/1 permanent \
    (PWithOracle_bitGraph_zeroOnePermanent_subset), and randomized modular Schwartz-Zippel \
    identity testing (PIT_mem_coRP, IntPIT_mem_coRP, and image_PIT_mem_coRP via a strict \
    polynomial-time partial decoder for encRatArithCircuit 1). Companion corollaries in \
    Permanent.IntVerification (PWithOracle_bitGraph_intPermanent_subset, \
    mem_NP_inter_coNP_of_encTuringReducible_intPermanent, and their bit-graph and NSUBEXP \
    siblings) extend verification to the delimited signed integer-matrix permanent bit graph \
    (bitGraph encIntTable (fun A => delimCode encIntBin (IntPermanent A))) by composing \
    metricReducible_intPermanent_zeroOnePermanent with Permanent.Verification. Formal PIT and \
    IntPIT restrict to single-output division-free rational and integer circuits with binary \
    constant encodings. Under IntPIT ∈ NSUBEXP, PIT ∈ NSUBEXP, or coRP encBits ⊆ NSUBEXP \
    encBits, either some language in NEXP encBits is outside PPoly or permFamily ℤ lacks \
    division-free integer circuits of polynomial encoded bit size (HasPolyBitSizeIntCircuits, \
    equivalent by hasPolyBitSizeIntCircuits_iff_signType to poly-size integer circuits with \
    constants in {0, 1, -1} and poly input count). Under IntPIT ∈ NP, PIT ∈ NP, IntPIT ∈ P, \
    PITInP, coRP encBits ⊆ NP encBits, or BPP encBits = P encBits (with coRP encBits ⊆ P \
    encBits giving PITInP via PITInP_of_coRP_subset_P), either NEXP ⊄ PPoly or permFamily ℤ \
    lacks integer circuits of subexponential bit size (HasSubexpBitSizeIntCircuits, strengthening \
    ¬ HasPolyBitSizeIntCircuits via HasPolyBitSizeIntCircuits.subexp). The registered theorems \
    above do not bridge unrestricted VP ℤ (without constant bit-length bounds); separate \
    unregistered restricted-model intermediate steps in Problems.Permanent.FunctionOracle, \
    KabanetsImpagliazzo.FunctionOracle, KabanetsImpagliazzo.Unrestricted, and PIT.ModPIT cover \
    circuit-free word-returning PWithFunctionOracle / NPWithFunctionOracle equivalences \
    (with intPermanentOracle backed by Goldreich's Proposition 6.22 reduction \
    intPermanent_computableInPolyTimeWithOracle_zeroOnePermanent and zeroOnePermanentOracle \
    backed directly by zeroOnePermanent_computableInPolyTimeWithOracle \
    ZeroOnePermanent.mem_SharpP), the \
    PWithFunctionOracle intPermanentOracle ⊆ NP ∩ coNP bridges for encoded-bit-size division-free \
    ℤ and ℚ-division models (under IntPIT ∈ NP) and for division-free unrestricted-constant VP ℤ \
    (under large-prime ModPIT ∈ NP, transferring to zeroOnePermanentOracle via \
    Problems.Permanent.FunctionOracle), and division-free unrestricted-constant VP ℤ and \
    PolynomialFamily.HasSubexpSizeCircuits bit-graph steps (bitGraph ZeroOnePermanent) from \
    large-prime ModPIT, coRP ⊆ NSUBEXP, coRP ⊆ NP, and BPP = P (registering those steps and \
    removing or demoting the three weaker coRP/BPP corollaries listed above are deferred under \
    #16470 until an independent source check). Unrestricted VP ℤ from IntPIT/PIT alone, \
    unrestricted delimited bitGraph IntPermanent, and unrestricted-constant VPDiv ℚ / AlgP/poly \
    with division (including word-returning permanent oracles for unrestricted VPDiv ℚ; \
    encoded-bit-size rational division and its IntPIT PWithFunctionOracle bridge live in \
    KabanetsImpagliazzo.Division and KabanetsImpagliazzo.FunctionOracle; AroraBarak07 Theorems \
    16.21 and 16.23, Remark 16.22, and Lemma 16.25; KabanetsImpagliazzo2004 rational circuits with \
    division, Theorem 4.1 and Remark 4.4) remain open (IntVerification models bit-graph queries \
    under IntPIT ∈ NP and bounded bit size in NP ∩ coNP rather than an unrestricted AroraBarak07 \
    endpoint). Cited AroraBarak07 (2007-01-08 web draft) and KabanetsImpagliazzo2004 are kept \
    distinct from paywalled AroraBarak09 (2009 Cambridge University Press edition, excluded from \
    sources)."
