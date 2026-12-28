/-
Copyright (c) 2026 Samuel Schlesinger, Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Erik Demaine
-/

-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Computational.CMAC
import CslibFrontier.Crypto.Computational.CMAC.Cascade
import CslibFrontier.Crypto.Computational.PseudorandomFunction.Precomposition
import CslibFrontier.Crypto.Computational.PseudorandomFunction.RandomizedPrefixFree
import CslibFrontier.Crypto.Primitives.PRF.RandPrefixFreeEncoding

register_result "randomized-prefix-free-append-block" where
  title := "Appending a uniform block gives a randomized prefix-free encoding"
  topic := "cryptography"
  sources := [
    { paper := BonehShoup2023, theorem := "Exercise 6.15",
      locator := "v0.6, Chapter 6 exercises, printed p. 250" }
  ]
  theorems := [Cslib.Crypto.PRF.isRandPrefixFreeEncoding_append_singleton]
  review := .agentReviewed
  reviewNote := "Independent agent source check at 8062bbdbe3 verified Boneh–Shoup v0.6, \
    Definitions 6.5–6.6 and Exercise 6.15, including the key law and bounded-list domain. \
    https://github.com/cslib-community/cslib-frontier/issues/5801#issuecomment-7341933109"
  scope := "The key is a uniform element of the nonempty finite block alphabet. Every message, \
    including the empty one, gains one block. For any two distinct messages the probability \
    that their encodings are prefix-compatible is at most the reciprocal of the alphabet size. \
    The theorem allows all finite lists. Restricting to messages of length at most ℓ gives the \
    exercise's domain and an encoding of length at most ℓ + 1."

register_result "block-wise-to-bit-wise-prf" where
  title := "A secure block-wise PRF extends to bounded bit words"
  topic := "cryptography"
  sources := [
    { paper := BonehShoup2023, theorem := "Theorem 6.10",
      locator := "v0.6, Section 6.8, printed pp. 239–240" }
  ]
  theorems := [
    Cslib.Crypto.PseudorandomFunctionOn.toBitwise,
    Cslib.Crypto.PseudorandomFunctionOn.precompose_injective
  ]
  review := .agentReviewed
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review) against \
    BonehShoup2023 v0.6 (https://crypto.stanford.edu/~dabo/cryptobook/BonehShoup_0_6.pdf, Jan. \
    2023, SHA-256 67bc4507f755, Section 6.8, Theorem 6.10 and Figure 6.7, printed pp. 239-240): \
    verified uniform strict oracle-PPT reduction, exact 10* padding (pad10star), and \
    nonemptyBlockWordValid domain."
  scope := "The PRF has uniform bit-string keys and fixed-width word replies at each security \
    parameter. It accepts nonempty aligned words of up to ℓ + 1 positive-width bit blocks (no \
    empty-word validity hypothesis is needed because 10* padding always emits at least one block). \
    The derived PRF accepts all bit words of length at most ℓ times the block width, using the \
    source's 10* padding. At width zero it rejects all queries. The width and bound are computable \
    in polynomial time on unary inputs. \
    The explicit strict oracle-PPT reduction preserves the real and ideal game laws, including \
    repeat queries and the empty reply for malformed queries."

register_result "randomized-prefix-free-prf-composition" where
  title := "Randomized prefix-free precomposition preserves PRF security"
  topic := "cryptography"
  sources := [
    { paper := BonehShoup2023, theorem := "Theorem 6.9",
      locator := "v0.6, Section 6.7, printed pp. 237–238, equations (6.21)–(6.22)" }
  ]
  theorems := [
    Cslib.Crypto.PRF.randomizedBlockPrecomposition_indistinguishable,
    Cslib.Crypto.PRF.exists_prefixFreeReductions_randomizedPrecomposition
  ]
  scope := "Strict oracle-PPT word model with uniform n-bit PRF keys, an independent efficient \
    encoding-key sampler, and fixed-width bit replies. The target PRF of the bounded-block \
    specialization accepts nonempty aligned words within the cap. Width may be zero at levels \
    with no valid source messages. Both games reject malformed source words. The concrete \
    inequality works across levels with two certified prefix-free reductions that preserve the \
    external query cap. Its additive term is the encoding error times the number of unordered \
    pairs from that cap."
  review := .externalAgentReviewed
  reviewNote := "Independent outside-fleet AI agent rev-6d07-12293 checked the Lean \
    statements and definitions at 762d0e78d02a56fdfceb207574ce32e6cd17124e against \
    BonehShoup_0_6.pdf (v0.6, Jan. 2023), Theorem 6.9, printed pp. 237–238. \
    PDF SHA-256 67bc4507f7558c99f0ecc331651da224f0a73b2453fdd8ff5e67c8d4e56cc7dd. \
    Review: https://github.com/cslib-community/cslib-frontier/pull/12293#issuecomment-7496658285"

register_result "independent-key-cmac-word-prf" where
  title := "CMAC with independent masks is a secure word PRF"
  topic := "cryptography"
  sources := [
    { paper := BonehShoup2023, theorem := "CMAC with independent keys",
      locator := "v0.6, Section 6.10, Security and the independent-key observation, \
        printed pp. 242–243" }
  ]
  theorems := [Cslib.Crypto.PseudorandomFunction.cmacIndependentMasks_word_indistinguishable]
  scope := "For a length-preserving word PRF, the CBC key and the two n-bit masks are drawn \
    independently. The real oracle masks the final block after padding when needed. It accepts \
    bounded bit messages at positive levels and returns full-width n-bit replies. The proof uses \
    the 2⁻ⁿ randomized prefix-free encoding bound and the strict oracle-PPT CBC and composition \
    results."
  review := .externalAgentReviewed
  reviewNote := "Independent outside-fleet AI agent rev-6d07-12293 checked the Lean \
    statements and definitions at 762d0e78d02a56fdfceb207574ce32e6cd17124e against \
    BonehShoup_0_6.pdf (v0.6, Jan. 2023), Section 6.10, printed pp. 242–243. \
    PDF SHA-256 67bc4507f7558c99f0ecc331651da224f0a73b2453fdd8ff5e67c8d4e56cc7dd. \
    Review: https://github.com/cslib-community/cslib-frontier/pull/12293#issuecomment-7496658285"

register_result "cascade-cmac-word-prf" where
  title := "The CMAC encoding extends cascade to bounded bit messages"
  topic := "cryptography"
  sources := [
    { paper := BonehShoup2023, theorem := "Exercise 6.14(b)",
      locator := "v0.6, printed p. 249 (PDF p. 265)" }
  ]
  theorems := [Cslib.Crypto.PseudorandomFunction.cascade_cmacRpfWord_indistinguishable]
  scope := "Strict oracle-PPT word model with a length-preserving base PRF. The real game samples \
    a cascade key and two encoding masks independently. At each positive level n it applies \
    the CMAC encoding to messages of at most n * ℓ n bits, then evaluates cascade on the \
    resulting nonempty sequence of at most ℓ n + 1 blocks. The cap schedule ℓ is polynomial-time \
    on unary inputs. Replies have full n-bit width. Invalid queries receive an empty reply, \
    and level zero has an empty domain."
  review := .externalAgentReviewed
  reviewNote := "Independent outside-fleet agent reviewer-jetski-a29a-13620-r1 checked the Lean \
    statement and definitions at 6e0b2550a2a75eaea1b9c8c28e28eca5850eee9d against \
    BonehShoup_0_6.pdf (v0.6, Jan. 2023), Exercise 6.14(b), printed p. 249, and the CMAC \
    encoding and independent-key discussion in §6.10, printed pp. 241–243. The review also \
    checked Theorems 6.4 and 6.9 and accepted the bounded word scope. \
    https://github.com/cslib-community/cslib-frontier/pull/13620#issuecomment-7585479677"
