/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Computational.RLWE.MultiKey.OpsNative

/-!
# Collected results: native multi-key RLWE decryption, BFV/CKKS, and automorphism operations

Result registry entry for the eleven native residue-list multi-key Ring-LWE operations (1-round
partial decryption, linear zipped partywise partial decryption, share combination, BFV/BGV final
decryption, BFV rescaled tensor product and multiplication, CKKS modulus rescaling and
multiply-relinearize-rescale, Galois automorphism, and per-party automorphism key-switching) and
three end-to-end pipelines in `CslibFrontier/Crypto/Computational/RLWE/MultiKey/OpsNative.lean`.
-/

register_result "multikey-rlwe-ops-native" where
  title := "Native polynomial-time multi-key RLWE partial/final decryption, BFV multiplication, \
    CKKS rescaling, and Galois automorphism key-switching"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.RLWE.MultiKey.mkPartialResidues_eq,
    Cslib.Crypto.RLWE.MultiKey.mkPartialsZip_eq,
    Cslib.Crypto.RLWE.MultiKey.mkCombineResidues_eq,
    Cslib.Crypto.RLWE.MultiKey.mkBFVDecryptResidues_eq,
    Cslib.Crypto.RLWE.MultiKey.mkBGVDecryptResidues_eq,
    Cslib.Crypto.RLWE.MultiKey.mkBFVTensorMulResidues_eq,
    Cslib.Crypto.RLWE.MultiKey.mkBFVMulResidues_eq,
    Cslib.Crypto.RLWE.MultiKey.mkRescaleResidues_eq,
    Cslib.Crypto.RLWE.MultiKey.mkCKKSMulRescaleResidues_eq,
    Cslib.Crypto.RLWE.MultiKey.mkMapAutResidues_eq,
    Cslib.Crypto.RLWE.MultiKey.mkAutomorphKeySwitchResidues_eq,
    Cslib.Crypto.RLWE.MultiKey.mkBFVEvalDecryptResidues_eq,
    Cslib.Crypto.RLWE.MultiKey.mkCKKSEvalAutRescaleResidues_eq,
    Cslib.Crypto.RLWE.MultiKey.mkBGVAutDecryptResidues_eq,
    Cslib.Crypto.RLWE.MultiKey.computableInPolyTime_mkPartialResidues,
    Cslib.Crypto.RLWE.MultiKey.computableInPolyTime_mkPartialsZip,
    Cslib.Crypto.RLWE.MultiKey.computableInPolyTime_mkCombineResidues,
    Cslib.Crypto.RLWE.MultiKey.computableInPolyTime_mkBFVDecryptResidues,
    Cslib.Crypto.RLWE.MultiKey.computableInPolyTime_mkBGVDecryptResidues,
    Cslib.Crypto.RLWE.MultiKey.computableInPolyTime_mkBFVTensorMulResidues,
    Cslib.Crypto.RLWE.MultiKey.computableInPolyTime_mkBFVMulResidues,
    Cslib.Crypto.RLWE.MultiKey.computableInPolyTime_mkRescaleResidues,
    Cslib.Crypto.RLWE.MultiKey.computableInPolyTime_mkCKKSMulRescaleResidues,
    Cslib.Crypto.RLWE.MultiKey.computableInPolyTime_mkMapAutResidues,
    Cslib.Crypto.RLWE.MultiKey.computableInPolyTime_mkAutomorphKeySwitchResidues,
    Cslib.Crypto.RLWE.MultiKey.computableInPolyTime_mkBFVEvalDecryptResidues,
    Cslib.Crypto.RLWE.MultiKey.computableInPolyTime_mkCKKSEvalAutRescaleResidues,
    Cslib.Crypto.RLWE.MultiKey.computableInPolyTime_mkBGVAutDecryptResidues
  ]
  review := .recorded
  scope := "Realizes eleven multi-key Ring-LWE operations over native residue lists (reusing \
    ThresholdFHE partial/combine/decrypt, BFV roundScaleResidues, negacyclicMulIntResidues, \
    ZMod.modulusSwitchResidue, galoisAutomorphResidues, keySwitchResidues, mkRelinResidues, and \
    mkBGVMulResidues, with mkPartialsZip calling mkPartialResidues linearly over zipped inputs) \
    plus three end-to-end pipelines (mkBFVEvalDecryptResidues, mkCKKSEvalAutRescaleResidues with \
    binary enc_structure MKCKKSAutMulParams, and mkBGVAutDecryptResidues). Six semantic \
    equivalences hold unconditionally for all n, d, t, q, q', b, ℓ (including q = 0, q' = 0, \
    t ∈ {0, 1}, d = 0, n = 0): mkBFVDecryptResidues_eq, mkBFVTensorMulResidues_eq, \
    mkBFVMulResidues_eq, mkRescaleResidues_eq, mkCKKSMulRescaleResidues_eq, and \
    mkBFVEvalDecryptResidues_eq. mkCKKSEvalAutRescaleResidues_eq holds unconditionally in \
    n, d, q, q', b, ℓ, bAk, ellAk assuming Odd g. The remaining seven carry zero-collapse 0 < q \
    guards: d ≠ 0 → (1 < d ∨ η ≠ 0) → 0 < q on mkPartialResidues_eq, \
    d ≠ 0 → n ≠ 0 → (1 < d ∨ η ≠ 0) → 0 < q on mkPartialsZip_eq, d ≠ 0 → n ≠ 0 → 0 < q on \
    mkCombineResidues_eq, d ≠ 0 → t ≠ 1 → (n ≠ 0 ∨ 2 < t) → 0 < q on mkBGVDecryptResidues_eq, \
    1 < d → g % (2 * d) ≠ 1 → 0 < q on mkMapAutResidues_eq, \
    d ≠ 0 → ((n ≠ 0 ∧ b ≠ 0 ∧ ℓ ≠ 0) ∨ (1 < d ∧ g % (2 * d) ≠ 1)) → 0 < q on \
    mkAutomorphKeySwitchResidues_eq, and \
    d ≠ 0 → t ≠ 1 → ((n ≠ 0 ∧ (t ≠ 0 ∨ (b ≠ 0 ∧ ℓ ≠ 0))) ∨ (1 < d ∧ g % (2 * d) ≠ 1) ∨ 2 < t) → \
    0 < q on mkBGVAutDecryptResidues_eq. All four automorphism theorems \
    (mkMapAutResidues_eq, mkAutomorphKeySwitchResidues_eq, mkCKKSEvalAutRescaleResidues_eq, and \
    mkBGVAutDecryptResidues_eq) assume Odd g (not Nat.Coprime g d). Uniform ComputableInPolyTime \
    multi-tape Turing machine witnesses encode only d in unary (with mkRescaleResidues all-binary \
    and no d argument), deriving party count n from list lengths and encoding all moduli, \
    scalars, gadget parameters, party index i, exponent g, keys, shares, smudging noise lists, \
    and ciphertexts in binary. Does not prove new noise bounds, smudging simulation bounds, or \
    computational security reductions."
