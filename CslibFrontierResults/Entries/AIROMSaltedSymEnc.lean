/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Models.AIROM.SaltedSymEnc

/-!
# Collected results: Salted random-oracle symmetric encryption IND-CPA in AI-ROM and BF-ROM
-/

register_result "airom-salted-symenc-indcpa" where
  title := "BF-ROM and AI-ROM IND-CPA bounds for salted random-oracle symmetric encryption and \
    unsalted separation"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.saltedSymEncDecrypt_encrypt,
    Cslib.Crypto.AIROM.bfrom_saltedSymEncRealRand_le,
    Cslib.Crypto.AIROM.bfrom_saltedSymEncLR_le,
    Cslib.Crypto.AIROM.airom_saltedSymEncRealRand_le,
    Cslib.Crypto.AIROM.airom_saltedSymEncRealRand_le_sqrt,
    Cslib.Crypto.AIROM.airom_saltedSymEncLR_le,
    Cslib.Crypto.AIROM.negligible_airom_saltedSymEncRealRand,
    Cslib.Crypto.AIROM.negligible_airom_saltedSymEncLR,
    Cslib.Crypto.AIROM.advantage_unsaltedSymEncMajAdversary_realRand_eq,
    Cslib.Crypto.AIROM.advantage_unsaltedSymEncMajAdversary_lr_eq,
    Cslib.Crypto.AIROM.salted_vs_unsalted_symEnc_separation
  ]
  corollaries := [
    Cslib.Crypto.AIROM.isQueryBounded_saltedSymEncRealExp,
    Cslib.Crypto.AIROM.isQueryBounded_saltedSymEncRandExp,
    Cslib.Crypto.AIROM.isQueryBounded_saltedSymEncLRExp,
    Cslib.Crypto.AIROM.isQueryBounded_unsaltedSymEncMajAdversary
  ]
  review := .recorded
  scope := "Library-original formalization of multi-query IND$-CPA (real-vs-random) and \
    left-vs-right IND-CPA security for the salted random-oracle symmetric encryption scheme \
    Enc(a, k, m) = (r, m + H(a, k, r)) in the BF-ROM and AI-ROM, built on the bit-fixing \
    presampling engine in CslibFrontier.Crypto.Models.AIROM.Core. Each encryption query samples a \
    fresh uniform nonce r in N and XORs the message coordinatewise (+ on BitString mLen) with \
    H(a, k, r); decryption satisfies exact correctness (saltedSymEncDecrypt_encrypt). Reusing \
    BitFixingOracle.toPMF_bind_bind_extend, uniformOfFintype_map_add_left, \
    identicalUntilBad_latchHandler, toOuterMeasure_uniformOfFintype_mem_list_le, and \
    toOuterMeasure_not_injective_uniformOfFintype_le yields the sharp (P, T)-BF-ROM bounds (for an \
    adaptive q-encryption-query adversary making at most T random-oracle queries per round) \
    P / (|Salt| * |K|) + ((q + 1) * T) / |K| + q.choose 2 / |N| (real-vs-random) and \
    P / (|Salt| * |K|) + 2 * ((q + 1) * T) / |K| + q.choose 2 / |N| (left-vs-right). Lifting via \
    airom_to_bfrom_distinguish_exp_of_le gives concrete (S, T)-AI-ROM bounds (including the \
    balanced square-root choice of P) and asymptotic Negligible security for polynomially bounded \
    (q, T) (where T n is the per-round RO query budget) when \
    Negligible (fun n => (S n : NNReal) / (|Salt n| * |K n|)), \
    2 ^ n <= |K n|, and 2 ^ n <= |N n|. Finally, unsaltedSymEncMajAdversary (zero RO queries, \
    one encryption query, S >= |N| advice bits storing the majority first bit over K = Fin 3) \
    achieves exact advantage 1 / 4 (real-vs-random) and 1 / 2 (left-vs-right) without salt, \
    giving salted_vs_unsalted_symEnc_separation against Salt = BitString 20 (< 1 / 8 in both)."
