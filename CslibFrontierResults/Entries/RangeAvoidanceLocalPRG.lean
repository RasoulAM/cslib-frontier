/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Complexity.Problems.RangeAvoidance.TwoLocal
import CslibFrontier.Computability.Complexity.Problems.RangeAvoidance.LocalPRGCellProbe

/-!
# Collected results: `NC⁰₂-Avoid ∈ FP` and local PRG linear-distinguisher barrier
-/

register_result "guruswami-lyu-wang-two-local-range-avoidance" where
  title := "Guruswami–Lyu–Wang: deterministic polynomial-time range avoidance for 2-local \
    circuits (NC⁰₂-Avoid ∈ FP)"
  topic := "search problems"
  sources := [
    { paper := GuruswamiLyuWang2022,
      theorem := "Theorem 3",
      locator := "LIPIcs APPROX/RANDOM 2022 Vol. 245, §1.1.2 p. 20:5" }
  ]
  theorems := [
    Cslib.Complexity.exists_twoLocal_avoid_computableInPolyTime,
    Cslib.Complexity.solveTwoLocal_rangeAvoidance,
    Cslib.Complexity.computableInPolyTime_solveTwoLocal
  ]
  review := .agentReviewed
  reviewNote := "Independent agent primary-source verification by up-rev-12185-r3 \
    (https://github.com/cslib-community/cslib-frontier/pull/12185#issuecomment-7497266377) \
    against LIPIcs APPROX/RANDOM 2022 Vol. 245 DROPS PDF (SHA-256 fcc6df26c73c8256, §1.1.2 \
    Thm. 3 p. 20:5), extending the Lean statement audit by up-rev-12185-r2 \
    (https://github.com/cslib-community/cslib-frontier/pull/12185#issuecomment-7494780260); \
    not human review."
  scope := "Deterministic, oracle-free native multi-tape Turing machine (ComputableInPolyTime) \
    solving RangeAvoidance for every admitted De Morgan RangeAvoidanceInstance (inputLen < \
    outputLen) satisfying syntactic 2-locality (IsKLocal 2, whose backward-cone soundness \
    dependsOn_of_isKLocal implies semantic 2-locality), proved via 2-variable F₂ ANF extraction, \
    iterative quadratic variable locking, and augmented F₂ Gaussian elimination."

register_result "mossel-shpilka-trevisan-local-prg-linear-barrier" where
  title := "Unconditional linear-distinguisher barrier for t-local PRGs at stretch O_t(n^⌊t/2⌋) \
    (after Mossel-Shpilka-Trevisan)"
  topic := "pseudorandomness and derandomization"
  original := true
  sources := []
  theorems := [
    Cslib.Complexity.localPRG_linear_distinguisher_barrier
  ]
  corollaries := [
    Cslib.Complexity.exists_evenLocal_resilient_avoid,
    Cslib.Complexity.exists_kLocal_degree_avoid,
    Cslib.Complexity.static_cellProbe_resilient_quadratic_break_lb
  ]
  review := .agentReviewed
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review) against \
    MosselShpilkaTrevisan2006 RSA 2006 author PDF \
    (https://www.cs.tau.ac.il/~shpilka/publications/MST_NC0.pdf, Oct. 23, 2007, 24 pp., SHA-256 \
    99981681211fb175, Section 1 p. 3, Lemma 8 p. 7, and Section 4 Theorem 3 p. 11) and ECCC \
    TR03-043 (23 pp., Wayback archive \
    https://web.archive.org/web/2025id_/https://eccc.weizmann.ac.il/report/2003/043/download/, \
    SHA-256 e781432e93cb9867, Section 4 Theorem 7 printed pp. 6-7 / PDF pp. 7-8; RSA 29(1) \
    typeset pagination not checked): reclassified as original := true with sources := [] as a \
    sharpened-exponent fixed-bias variant because ECCC TR03-043 Theorem 7 had an erroneous \
    arbitrary eps > 0 quantifier (fixed in RSA 2006 Theorem 3 to 0 <= eps < 2^(-2k-1) in \
    |Pr - 1/2| units), while Lean proves t >= 2 with Fourier bias >= 2^(-(2t+1)) (= 2^(-(2t+2)) \
    in |Pr - 1/2| units, half of RSA Theorem 3's threshold). Preserves prior authoring check \
    (2026-12-07 UTC) and PR #12185 audit comments by up-rev-12185-r2 \
    (https://github.com/cslib-community/cslib-frontier/pull/12185#issuecomment-7494780260) and \
    up-rev-12185-r3 \
    (https://github.com/cslib-community/cslib-frontier/pull/12185#issuecomment-7497266377)."
  scope := "Independent sharpened-exponent formulation (original := true) after \
    MosselShpilkaTrevisan2006 (RSA 2006 Theorem 3, author PDF MST_NC0.pdf Section 1 p. 3, \
    Lemma 8 p. 7, and Section 4 p. 11). Proves an unconditional linear-distinguisher barrier \
    for every t ≥ 2 and every semantic t-local Boolean map G : SemanticLocalMap n m t with \
    m > monomialCount n (t / 2) + 2 ^ (2 * t + 1) * nonemptySubsetCount n ((t - 1) / 2), \
    producing a nonempty XOR test J with Fourier bias linearTestBias G J = |E[χ_J(G x)]| ≥ \
    1 / 2 ^ (2 * t + 1) (sharpening the stretch exponent from n ^ ⌈t / 2⌉ to n ^ ⌊t / 2⌋ via \
    CorrelationImmunity / Siegenthaler). Disclosed differences from MosselShpilkaTrevisan2006: \
    (1) ECCC TR03-043 Theorem 7 (printed pp. 6-7) stated an erroneous arbitrary ε > 0 quantifier \
    corrected in RSA 2006 Theorem 3 to 0 ≤ ε < 2 ^ (-2 k - 1) in probability-gap units \
    |Pr[parity = 0] - 1 / 2|; (2) Lean assumes t ≥ 2 rather than k ≥ 1; and (3) Lean's fixed \
    Fourier bias ≥ 2 ^ (-(2 t + 1)) equals probability-gap bias ≥ 2 ^ (-(2 t + 2)), half of \
    RSA 2006 Theorem 3's threshold 2 ^ (-(2 t + 1)). Note: the corollary \
    static_cellProbe_resilient_quadratic_break_lb is a restricted (k - 1)-Fourier-resilient \
    w = 1 non-adaptive bound, not unrestricted Theorem 1 of KortenPitassiImpagliazzo2025 \
    (ECCC TR25-030, p. 4), which remains open."
