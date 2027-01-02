/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Models.AIROM.SaltedGCM

/-!
# Collected results: Salted random-oracle GCM-style AEAD in AI-ROM and BF-ROM
-/

register_result "airom-salted-gcm-int-ctxt" where
  title := "BF-ROM and AI-ROM INT-CTXT security of salted random-oracle GCM-style AEAD"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.bfrom_saltedGCM_intCtxt_le,
    Cslib.Crypto.AIROM.airom_saltedGCM_intCtxt_le,
    Cslib.Crypto.AIROM.negligible_airom_saltedGCM_intCtxt
  ]
  corollaries := [
    Cslib.Crypto.AIROM.rom_saltedGCM_intCtxt_le,
    Cslib.Crypto.AIROM.saltedGCM_dec_enc
  ]
  review := .recorded
  scope := "Library-original formulation and nonce-respecting ciphertext-integrity (INT-CTXT) \
    proof for domain-separated, salted random-oracle CTR + delta-universal (AXU) hash AEAD \
    (GCM-style) in CslibFrontier.Crypto.Models.AIROM.SaltedGCM.{Defs,IntCtxt}. A single salted \
    random oracle H : Salt x K x (Unit + (Bool x N)) -> BitString mLen supplies the universal-hash \
    key kh = H(a, k, inl ()), the CTR pad H(a, k, inr (false, iv)), and the tag mask \
    H(a, k, inr (true, iv)) (saltedGCM_dec_enc). Parameterized directly over \
    Cslib.Probability.IsDeltaUniversalHash (PMF.uniformOfFintype (BitString mLen)) hash eps, \
    averaging cylinderAcc over uniform kh while re-indexing enc replies by ciphertext tags yields \
    the concrete BF-ROM bound P / (|Salt| * |K|) + q * T / |K| + q * max eps (1 / 2 ^ mLen) for \
    all P, q, T : Nat (bfrom_saltedGCM_intCtxt_le), the AI-ROM bound for 1 <= P and all real slack \
    (airom_saltedGCM_intCtxt_le), the pure-ROM S = 0 corollary without P or slack parameters \
    (rom_saltedGCM_intCtxt_le), and the asymptotic corollary negligible_airom_saltedGCM_intCtxt \
    (without redundant salt- or nonce-size assumptions)."

register_result "airom-salted-gcm-ind-cpa" where
  title := "BF-ROM and AI-ROM IND$-CPA security of salted random-oracle GCM-style AEAD"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.bfrom_saltedGCM_indCpa_le,
    Cslib.Crypto.AIROM.airom_saltedGCM_indCpa_le,
    Cslib.Crypto.AIROM.negligible_airom_saltedGCM_indCpa
  ]
  corollaries := [
    Cslib.Crypto.AIROM.rom_saltedGCM_indCpa_le
  ]
  review := .recorded
  scope := "Library-original nonce-respecting IND$-CPA proofs for salted random-oracle GCM-style \
    AEAD in CslibFrontier.Crypto.Models.AIROM.SaltedGCM.IndCpa. Fresh nonces produce independent \
    uniform CTR pads and tag masks, so the blind IND$-CPA advantage is identically zero, yielding \
    the concrete BF-ROM bound P / (|Salt| * |K|) + (q + 1) * T / |K| for all P, q, T : Nat \
    (bfrom_saltedGCM_indCpa_le), the AI-ROM lift for 1 <= P and 0 <= slack \
    (airom_saltedGCM_indCpa_le), the pure-ROM S = 0 corollary without P or slack parameters \
    (rom_saltedGCM_indCpa_le), and the asymptotic corollary negligible_airom_saltedGCM_indCpa \
    requiring neither salt-size, nonce-size, length, nor AXU assumptions."

register_result "airom-salted-gcm-separation" where
  title := "Salted vs. unsalted AI-ROM separation for GCM-style AEAD"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.succProbability_unsaltedGCM_intCtxt_ge,
    Cslib.Crypto.AIROM.advantage_unsaltedGCM_indCpa_ge,
    Cslib.Crypto.AIROM.salted_vs_unsalted_gcm_separation
  ]
  review := .recorded
  scope := "Library-original separation in CslibFrontier.Crypto.Models.AIROM.SaltedGCM. The \
    preprocessing adversaries unsaltedGCMIntCtxtAdversary (q = 2) and unsaltedGCMCpaAdversary \
    (q = 1), which make zero online RO queries, break the unsalted Salt = Unit scheme whenever \
    mLen * 2 ^ mLen <= S (succProbability_unsaltedGCM_intCtxt_ge, \
    advantage_unsaltedGCM_indCpa_ge), yielding salted_vs_unsalted_gcm_separation using \
    ghashBits (BinaryField.equivBits (by decide : 6 != 0)) on two-block inputs with \
    K = BitString 6, N = BitString 3, AD = BitString 6, mLen = 6, S = 384, and T = 1 (>= 1/2 \
    unsalted vs < 1/4 salted with Salt = BitString 30 for both INT-CTXT and IND$-CPA)."
