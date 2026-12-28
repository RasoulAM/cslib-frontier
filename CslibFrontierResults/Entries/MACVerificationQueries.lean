/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Computational.MAC.MultiKey
import CslibFrontier.Crypto.Computational.MAC.VerificationQueries

/-!
# Collected results: MAC security with verification queries
-/

register_result "boneh-shoup-mac-verification-queries" where
  title := "MAC security with verification queries is equivalent to standard strong MAC security"
  topic := "cryptography"
  sources := [
    { paper := BonehShoup2023,
      theorem := "Theorem 6.1",
      locator := "Section 6.2, Attack Game 6.2 and Theorem 6.1, pp. 220–223" }
  ]
  theorems := [
    Cslib.Crypto.MACScheme.sufCmaVq_iff_sufCma,
    Cslib.Crypto.MACScheme.SUFCMA.sufCmaVq,
    Cslib.Crypto.MACScheme.SUFCMAVq.sufCma,
    Cslib.Crypto.MACScheme.succProbability_sufCmaVqGame_le_mul_add,
    Cslib.Crypto.MACScheme.succProbability_sufCmaVqGame_le_mul
  ]
  review := .agentReviewed
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review) against \
    BonehShoup2023 v0.6 (https://crypto.stanford.edu/~dabo/cryptobook/BonehShoup_0_6.pdf, Jan. \
    2023, SHA-256 67bc4507f755, Section 6.2, Attack Game 6.2 and Theorem 6.1, pp. 220-223): \
    verified SUFCMAVq <-> SUFCMA equivalence, certified oracle-PPT reductions, and concrete \
    bounds accounting for fair-coin index sampling."
  scope := "For every uniform MACScheme M on M.msgLen n-bit messages against uniform strict \
    oracle-PPT adversaries (VqForger in sufCmaVqGame and Forger in sufCmaGame), strong \
    unforgeability with interleaved signing and verification queries (M.SUFCMAVq, Attack Game \
    6.2) is equivalent to standard strong fresh-pair unforgeability (M.SUFCMA, Attack Game 6.1). \
    Keys and honest tags are drawn by M.keyGen n and M.sign sk msg, and M.verify_sign guarantees \
    honest tags verify on M.msgLen n-bit messages. Wrong-length signing queries return [] without \
    being signed or logged; wrong-length verification messages return [false] without winning; \
    and verification queries replaying a previously signed pair (m, t) in log return [true] \
    without winning. Both reductions sufToVqForger and M.vqToSufForger carry uniform strict \
    IsOraclePPT certificates (isOraclePPT_sufToVqForger, M.isOraclePPT_vqToSufForger) and \
    signing-query preservation (M.isQueryBounded_vqToSufForger). Sampling the planted \
    verification-query index from fair coins via ProbComp.sampleModIndex (width n) (Qv n) gives \
    the general modular-sampling bias upper bound + Qv n / 2 ^ width n \
    (succProbability_sufCmaVqGame_le_mul_add). Separately, succProbability_sufCmaVqGame_le_mul \
    proves the bound with no additive error term when Qv n = 0 (where the interval below 0 is \
    empty and 0 verification queries give winning probability 0 via \
    succProbability_sufCmaVqGame_zero) or when Qv n ∣ 2 ^ width n (where 0 < Qv n and \
    sampleModIndex is uniform below Qv n)."

register_result "boneh-shoup-prf-mac-verification-queries" where
  title := "A pseudorandom function yields a MAC secure under verification queries without Q_v \
    PRF advantage loss"
  topic := "cryptography"
  sources := [
    { paper := BonehShoup2023,
      theorem := "Exercise 6.2",
      locator := "Section 6.14, p. 246" }
  ]
  theorems := [
    Cslib.Crypto.PseudorandomFunction.sufCmaVq_prfMAC,
    Cslib.Crypto.succProbability_sufCmaVqGame_prfMAC_le
  ]
  review := .agentReviewed
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review) against \
    BonehShoup2023 v0.6 (https://crypto.stanford.edu/~dabo/cryptobook/BonehShoup_0_6.pdf, Jan. \
    2023, SHA-256 67bc4507f755, Section 6.14, Exercise 6.2, printed p. 246): verified direct (Q_s \
    + Q_v)-query oracle-PPT reduction vqMacToPrfDistinguisher and exact PRFadv + Q_v / 2^n bound."
  scope := "For every length-preserving polynomial-time keyed function family (keyLen = msgLen = \
    outLen = n) and every uniform strict oracle-PPT VqForger making at most Q_v verification \
    queries at security parameter n, the Attack Game 6.2 winning probability against \
    prfMAC family hpoly is at most the word-level PRF distinguishing advantage of \
    vqMacToPrfDistinguisher adversary plus Q_v / 2 ^ n, avoiding Theorem 6.1's Q_v factor on the \
    PRF advantage. The direct reduction vqMacToPrfDistinguisher carries a uniform strict \
    IsOraclePPT certificate (isOraclePPT_vqMacToPrfDistinguisher), makes at most Q_s + Q_v PRF \
    queries when adversary makes at most Q_s signing and Q_v verification queries \
    (isQueryBounded_vqMacToPrfDistinguisher), and answers wrong-length signing/verification \
    queries and replayed (m, t) in log pairs locally."

register_result "boneh-shoup-multi-key-mac-verification-queries" where
  title := "Single-key MAC security with verification queries implies multi-key security"
  topic := "cryptography"
  sources := [
    { paper := BonehShoup2023,
      theorem := "Exercise 6.3(a)–(b)",
      locator := "Section 6.14, pp. 246–247, and Attack Game 6.2, p. 221" }
  ]
  theorems := [
    Cslib.Crypto.MACScheme.SUFCMAVq.negligible_multiKeyVqWordGameWithSetup,
    Cslib.Crypto.MACScheme.isOraclePPT_multiKeyVqWordReduction,
    Cslib.Crypto.MACScheme.multiKeyVqWordGameWithSetup_le_mul_single
  ]
  corollaries := [
    Cslib.Crypto.multiKeyVqForgeExperiment_eq_mul_single,
    Cslib.Crypto.multiKeyVqForgeExperiment_eq_mul_singleDyadic
  ]
  scope := "In the function-oracle game, a strict PPT setup chooses a positive key count Q and a \
    continuation before the challenger samples Q independent keys from the MAC's key generator. \
    The continuation is strict oracle-PPT. Lean routes signing and verification by key index, \
    answers previously signed pairs without win credit, and replies locally to invalid indices \
    and wrong-length messages. Attack Game 6.2 excludes previously signed pairs. The reduction \
    serves one guessed slot through its challenger and stops forwarding after the first fresh \
    accepted verification. The key count is encoded in unary, so the setup certificate supplies \
    a polynomial bound on Q. The finite uniform-guess law has exact loss Q. The strict word \
    reduction uses a bounded fair-coin draw over a padded range, with exact conditional loss \
    dyadicSize (Q - 1) and a loss of at most twice a cap on supported key counts after averaging \
    over setup. This proves the asymptotic implication in the strict total-reply word model."
  review := .externalAgentReviewed
  reviewNote := "Independent outside-fleet AI agent rev-6d07-12245 verified the source locators \
    and checked the Lean statements and definitions at 2c9b058e9a against BonehShoup_0_6.pdf \
    (v0.6, Jan. 2023, SHA-256 67bc4507f7558c99f0ecc331651da224f0a73b2453fdd8ff5e67c8d4e56cc7dd). \
    Review: https://github.com/cslib-community/cslib-frontier/pull/12245#issuecomment-7493962057"
