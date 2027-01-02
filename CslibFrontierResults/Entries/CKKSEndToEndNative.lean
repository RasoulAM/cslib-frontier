/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Computational.RLWE.CKKS.EndToEndNative

/-!
# Collected results: End-to-end native CKKS pipelines

Result registry entries for the four uniform polynomial-time native residue-list CKKS workflows
(six `@[expose]` native definitions: three combined pipelines, `Std → CI`, and separate NTT
encrypt/decrypt) in `CslibFrontier/Crypto/Computational/RLWE/CKKS/EndToEndNative.lean`.
-/

register_result "ckks-bootstrap-linear-end-to-end-native" where
  title := "End-to-end native CKKS encrypt–multiply–rescale–modRaise–FFT–decrypt pipeline"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.RLWE.CKKS.ckksBootstrapLinearPipelineResidues_eq,
    Cslib.Crypto.RLWE.CKKS.computableInPolyTime_ckksBootstrapLinearPipelineResidues
  ]
  review := .recorded
  scope := "Composes `ckksEncryptResidues` (×2), `ckksMulRescaleResidues`, `modRaiseResidues`, \
    `coeffToSlotHalfFFTResidues` (`false` and `true`), `slotToCoeffFFTResidues`, and \
    `ckksDecryptIntResidues` into a single computable word-level pipeline with named \
    `enc_structure` key bundle `CKKSBootstrapFFTKeysResidues`. Proves exact semantic agreement \
    with the algebraic CKKS pipeline (at `d = 2 ^ m`, omitting `EvalMod` and inter-stage \
    rescaling) whenever `1 < q → 1 < q₀ → Q ≠ 0` (collapsing identically to zero when `q ≤ 1` or \
    `q₀ ≤ 1`), and certifies uniform `Turing.MultiTapeTM.ComputableInPolyTime` with unary ring \
    dimension `d` and all moduli, gadget parameters, keys, diagonals, secrets, masks, messages, \
    and errors in binary. Does not prove noise bounds, parameter selection, or security \
    reductions."

register_result "ckks-rns-hybrid-end-to-end-native" where
  title := "End-to-end native full-RNS CKKS multiply–rescale–hybrid-ModUp–phase pipeline"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.RLWE.CKKS.ckksRNSHybridPipelineResidues_eq,
    Cslib.Crypto.RLWE.CKKS.decode_ckksRNSHybridPipelineResidues_eq,
    Cslib.Crypto.RLWE.CKKS.computableInPolyTime_ckksRNSHybridPipelineResidues
  ]
  review := .recorded
  scope := "Composes `ckksRNSEncryptResidues` (×2), `ckksRNSMulRescaleResidues`, \
    `rnsBlockHybridModUpFastAutomorphKeySwitchResidues` (with plaintext modulus fixed to `1`, as \
    in `CKKS.rnsRescale`), and `rnsPhaseIntResidues` with named `enc_structure` key bundle \
    `CKKSRNSHybridKeysResidues`. Proves exact agreement with the centered CRT-lifted integer phase \
    over `B.init` (and direct decode agreement with `CKKS.rnsDecrypt` for `d ≠ 0`, gating \
    coprimality on `2 ≤ d → Δ ≠ 0 →`) under `Odd g` and `d ≠ 0 → Nat.Coprime B.init.Q B_aux.Q`, \
    and certifies uniform `Turing.MultiTapeTM.ComputableInPolyTime` with unary `d` and all other \
    inputs in binary. Does not prove noise bounds or security reductions."

register_result "ckks-conjugate-invariant-end-to-end-native" where
  title := "End-to-end native conjugate-invariant and Std→CI CKKS pipelines"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.RLWE.CKKS.ckksConjugateInvariantPipelineResidues_eq,
    Cslib.Crypto.RLWE.CKKS.ckksStdToCIPipelineResidues_eq,
    Cslib.Crypto.RLWE.CKKS.computableInPolyTime_ckksConjugateInvariantPipelineResidues,
    Cslib.Crypto.RLWE.CKKS.computableInPolyTime_ckksStdToCIPipelineResidues
  ]
  review := .recorded
  scope := "Composes `ciEncryptResidues`, `ciMulRescaleResidues`, `ciRotateResidues`, \
    `ciToRLWEResidues`, and `ckksDecryptIntResidues` (with named `enc_structure` bundle \
    `CKKSCIKeysResidues`), plus the `Std → CI` variant composing `ckksEncryptResidues` and \
    `stdToCIHalfResidues`. Proves unconditional exact agreement for \
    `ckksConjugateInvariantPipelineResidues_eq` for all `m, q, q', b, ℓ, r : ℕ` (collapsing to \
    zero when `q ≤ 1` or `q' ≤ 1`), exact agreement for `ckksStdToCIPipelineResidues_eq` under \
    `Odd q`, and uniform `Turing.MultiTapeTM.ComputableInPolyTime` certificates with unary `n` \
    and all other inputs binary. Does not prove noise bounds or security reductions."

register_result "ckks-ntt-end-to-end-native" where
  title := "End-to-end native radix-2 NTT CKKS encrypt–decrypt with exact centered recovery"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.RLWE.CKKS.ckksNTTEncryptResidues_eq,
    Cslib.Crypto.RLWE.CKKS.ckksNTTDecryptIntResidues_eq,
    Cslib.Crypto.RLWE.CKKS.ckksNTTEncryptDecryptResidues_recover,
    Cslib.Crypto.RLWE.CKKS.computableInPolyTime_ckksNTTEncryptResidues,
    Cslib.Crypto.RLWE.CKKS.computableInPolyTime_ckksNTTDecryptIntResidues
  ]
  review := .recorded
  scope := "Separately encrypts and decrypts CKKS ciphertexts via `negacyclicNTTMulResidues` \
    (using linear right-padded `List.zip` and `valMinAbsResidue`). Proves exact agreement with \
    `CKKS.encrypt` and `centerLiftPoly (ct.phase s)` under `(ψ : ZMod q) ^ (2 ^ m) = -1` and \
    `Nat.Coprime (2 ^ m) q`, cross-pairs `ckksNTTEncryptResidues` with schoolbook \
    `ckksDecryptIntResidues` to recover `List.ofFn (msg + err).coeffs` under \
    `2 * |msg.coeffs i + err.coeffs i| < q` for all coefficients `i`, and certifies uniform \
    `Turing.MultiTapeTM.ComputableInPolyTime` for both with unary `2 ^ m` and all other inputs \
    binary. Does not prove asymptotic runtime speedups or security reductions."
