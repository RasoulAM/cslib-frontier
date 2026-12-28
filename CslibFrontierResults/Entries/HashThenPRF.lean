/-
Copyright (c) 2026 Samuel Schlesinger, Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Erik Demaine
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Computational.PseudorandomFunction.Encrypted
import CslibFrontier.Crypto.Computational.PseudorandomFunction.HashThenPRF

/-!
# Collected results: hash-then-PRF composition
-/

register_result "hash-then-prf-computational-security" where
  title := "Hash-then-PRF composition from a computational universal hash"
  topic := "cryptography"
  sources := [
    { paper := BonehShoup2023, theorem := "Theorem 7.7",
      locator := "v0.6, Section 7.3, printed pp. 262–265; equations (7.18)–(7.22)" }
  ]
  theorems := [
    Cslib.Crypto.PRF.hashThenPRFWord_indistinguishable,
    Cslib.Crypto.PRF.computableInPolyTime_hashThenPRFWord,
    Cslib.Crypto.PRF.advantage_hashThenPRFWord_le_add_multiQuery,
    Cslib.Crypto.PRF.advantage_hashThenPRFWord_le_add_collision
  ]
  review := .agentReviewed
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review) against \
    BonehShoup2023 v0.6 (https://crypto.stanford.edu/~dabo/cryptobook/BonehShoup_0_6.pdf, Jan. \
    2023, SHA-256 67bc4507f755, Section 7.3, Theorem 7.7, eqs. (7.18)-(7.22), pp. 262-265): \
    verified hashThenPRFWord, IsComputationalUHF, PseudorandomFunctionOver, and all four \
    registered concrete and asymptotic PRF security theorems."
  scope := "Uniform strict oracle-PPT word adversaries. The hash and PRF keys are sampled \
    independently at fixed widths computable from the unary security parameter. The message \
    domain has a polynomial-time validity test and maps to the fixed-width input of the PRF. \
    The ideal function consistently samples independent replies on valid messages. Repetitions \
    are allowed, and malformed messages receive empty replies in both games. The explicit \
    wrappers have strict PPT certificates and the single-pair bound uses bounded fair-bit \
    rejection sampling."

register_result "encrypted-prefix-free-prf" where
  title := "Encrypting an extendable prefix-free PRF gives a word PRF"
  topic := "cryptography"
  sources := [
    { paper := BonehShoup2023, theorem := "Theorem 6.5",
      locator := "v0.6, §6.5, (6.17) and Theorem 6.5, printed pp. 231–232, and §7.3.1, p. 265" }
  ]
  theorems := [
    Cslib.Crypto.PrefixFreePseudorandomFunctionOn.encrypted_indistinguishable
  ]
  review := .agentReviewed
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review) against \
    BonehShoup2023 v0.6 (https://crypto.stanford.edu/~dabo/cryptobook/BonehShoup_0_6.pdf, Jan. \
    2023, SHA-256 67bc4507f755, Section 6.5 eq. (6.17) and Theorem 6.5 pp. 231-232, Section 7.3.1 \
    p. 265): verified PrefixFreePseudorandomFunctionOn.encrypted_indistinguishable matches \
    asymptotic Theorem 6.5 via the Section 7.3.1 PRF(UHF) composition route."
  scope := "Strict oracle-PPT word tests on up to the unary polynomial-time block cap. \
    The two keys are independent, uniform n-bit strings. The inner prefix-free PRF accepts \
    nonempty queries through an extra block. The empty word's digest has the declared width, \
    and appending a common block preserves collisions on the smaller domain. The reciprocal \
    inner reply-space size is negligible. Both encrypted games accept the empty word and give \
    empty replies to malformed words. Width and block cap are unary polynomial-time schedules. \
    At width zero the only valid word is empty."
