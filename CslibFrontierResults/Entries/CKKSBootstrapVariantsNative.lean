/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Computational.RLWE.CKKS.BootstrapVariantsNative

/-!
# Collected results: Native CKKS sparse, meta, and arcsin bootstrapping
-/

section
open Cslib.Crypto.RLWE.CKKS

register_result "ckks-sparse-bootstrap-native-exactness" where
  title := "Exactness and error bounds for native sparse-secret-encapsulated CKKS bootstrapping"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    sparseEncapsulateResidues_eq,
    ckksSparseBootstrapResidues_eq,
    ckksSparseBootstrapDecryptResidues_eq,
    decode_ckksSparseBootstrapDecryptResidues_eq_decrypt,
    decode_ckksSparseBootstrapDecryptResidues_error_le
  ]
  review := .recorded
  scope := "Original library formulation (original := true, sources := [], no claim of historical \
    novelty, background references cited in the defining modules are context only). Realizes \
    sparseEncapsulate, ckksSparseBootstrap, and encrypt-bootstrap-centered-integer-decrypt from \
    CslibFrontier/Crypto/Computational/RLWE/CKKS/SparseBootstrap.lean in \
    CslibFrontier/Crypto/Computational/RLWE/CKKS/BootstrapVariantsNative/Core.lean, reusing \
    CslibFrontier/Crypto/Computational/RLWE/CKKS/BootstrapNative.lean. Guards: \
    sparseEncapsulateResidues_eq requires Q ≠ 1 → q₀ ≠ 0 and Q ≠ 0. \
    ckksSparseBootstrapResidues_eq and ckksSparseBootstrapDecryptResidues_eq require \
    m ≠ 0 → P.q ℓ_out ≠ 1 → P.q (ℓ_out + r + b + s + 1) ≠ 1 → q₀ ≠ 0 and \
    m ≠ 0 → P.q ℓ_out ≠ 1 → ℓ_out + r + b + s + 1 ≤ top. \
    decode_ckksSparseBootstrapDecryptResidues_eq_decrypt quantifies over arbitrary Δ : ℝ with \
    Δ ≠ 0 → gating hq₀/htop (unconditional at m = 0 or Δ = 0). \
    decode_ckksSparseBootstrapDecryptResidues_error_le requires P.q ℓ_out ≠ 1 → L_top ≤ top \
    (where L_top := ℓ_out + r + b + s + 1) and \
    chains to decrypt_ckksSparseBootstrap_error_le (j : Fin (2 ^ m / 2) forces 1 ≤ m). Spec \
    bridges (sparseEncapKeysResidues, bootstrapKeysResidues, chebBSGSLeafCoeffs) and CKKS.decode \
    are noncomputable. LeveledParams allows non-monotone P.q with intermediate P.q k = 1, not \
    separately gated. Does not prove new noise bounds, key generation, or IND-CPA security \
    reductions."

register_result "ckks-sparse-bootstrap-native-ppt" where
  title := "Uniform polynomial-time centered integer decryption for native \
    sparse-secret-encapsulated CKKS bootstrapping"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    computableInPolyTime_sparseEncapsulateResidues,
    computableInPolyTime_ckksSparseBootstrapResidues,
    computableInPolyTime_ckksSparseBootstrapDecryptResidues
  ]
  review := .recorded
  scope := "Original library formulation (original := true, sources := [], no claim of historical \
    novelty, background references cited in the defining modules are context only). Companion to \
    ckks-sparse-bootstrap-native-exactness (split because register_result requires a single \
    defining module). The three @[fun_prop] ComputableInPolyTime theorems in \
    CslibFrontier/Crypto/Computational/RLWE/CKKS/BootstrapVariantsNative.lean keep only ring \
    degree d in encUnary and cover native residue evaluation and centered integer decryption only. \
    Noncomputable maps (sparseEncapKeysResidues, bootstrapKeysResidues, chebBSGSLeafCoeffs) are \
    passed as binary inputs, so bounds are polynomial in their encoded sizes rather than in \
    binary b, s, r, or real coefficients. Complex-slot CKKS.decode is noncomputable and lies \
    outside the PPT theorems. Does not prove key generation or IND-CPA security reductions."

register_result "ckks-meta-bootstrap-native-exactness" where
  title := "Exactness and error bounds for native iterative META-BTS CKKS bootstrapping"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    ckksMetaBootstrapStepResidues_eq,
    ckksMetaBootstrapResidues_eq,
    ckksMetaBootstrapDecryptResidues_eq,
    decode_ckksMetaBootstrapDecryptResidues_eq_decrypt,
    decode_ckksMetaBootstrapDecryptResidues_error_le
  ]
  review := .recorded
  scope := "Original library formulation (original := true, sources := [], no claim of historical \
    novelty, background references cited in the defining modules are context only). Realizes \
    ckksMetaBootstrapStep, ckksMetaBootstrap, and encrypt-bootstrap-centered-integer-decrypt from \
    CslibFrontier/Crypto/Computational/RLWE/CKKS/MetaBootstrap.lean in \
    CslibFrontier/Crypto/Computational/RLWE/CKKS/BootstrapVariantsNative/Core.lean, reusing \
    CslibFrontier/Crypto/Computational/RLWE/CKKS/BootstrapNative.lean and folding binary \
    CKKSMetaStepResidues descriptors linearly. Guards: ckksMetaBootstrapStepResidues_eq requires \
    m ≠ 0 → P.q ℓ_out ≠ 1 → M ≠ 0 → P.q L_top ≠ 1 → q₀ ≠ 0 and m ≠ 0 → P.q ℓ_out ≠ 1 → \
    L_top ≤ top (where L_top := ℓ_out + r + b + s + 1). ckksMetaBootstrapResidues_eq requires \
    m ≠ 0 → P.q ℓ_out ≠ 1 → \
    (2 < P.q L_top ∨ (P.q L_top ≠ 1 ∧ ∃ k : Fin t, M k ≠ 0)) → q₀ ≠ 0 and \
    m ≠ 0 → P.q ℓ_out ≠ 1 → L_top ≤ top. ckksMetaBootstrapDecryptResidues_eq requires \
    m ≠ 0 → P.q ℓ_out ≠ 1 → P.q L_top ≠ 1 → q₀ ≠ 0 and m ≠ 0 → P.q ℓ_out ≠ 1 → L_top ≤ top. \
    decode_ckksMetaBootstrapDecryptResidues_eq_decrypt quantifies over arbitrary Δ : ℝ with \
    Δ ≠ 0 → gating hq₀/htop (unconditional at m = 0 or Δ = 0). \
    decode_ckksMetaBootstrapDecryptResidues_error_le requires P.q ℓ_out ≠ 1 → L_top ≤ top and \
    chains to decrypt_ckksMetaBootstrap_error_le (j : Fin (2 ^ m / 2) forces 1 ≤ m). Spec \
    bridges (bootstrapKeysResidues, metaStepResidues, chebBSGSLeafCoeffs) and CKKS.decode are \
    noncomputable. LeveledParams allows non-monotone P.q with intermediate P.q k = 1, not \
    separately gated. Does not prove new noise bounds, parameter selection, or IND-CPA security \
    reductions."

register_result "ckks-meta-bootstrap-native-ppt" where
  title := "Uniform polynomial-time centered integer decryption for native iterative META-BTS CKKS \
    bootstrapping"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    computableInPolyTime_ckksMetaBootstrapStepResidues,
    computableInPolyTime_ckksMetaBootstrapResidues,
    computableInPolyTime_ckksMetaBootstrapDecryptResidues
  ]
  review := .recorded
  scope := "Original library formulation (original := true, sources := [], no claim of historical \
    novelty, background references cited in the defining modules are context only). Companion to \
    ckks-meta-bootstrap-native-exactness (split because register_result requires a single defining \
    module). The three @[fun_prop] ComputableInPolyTime theorems in \
    CslibFrontier/Crypto/Computational/RLWE/CKKS/BootstrapVariantsNative.lean keep only ring \
    degree d in encUnary and cover native residue evaluation and centered integer decryption only. \
    Noncomputable maps (bootstrapKeysResidues, metaStepResidues, chebBSGSLeafCoeffs) are passed \
    as binary inputs, so bounds are polynomial in their encoded sizes rather than in binary b, s, \
    r, or real coefficients. Complex-slot CKKS.decode is noncomputable and lies outside the PPT \
    theorems. Does not prove parameter selection or IND-CPA security reductions."

register_result "ckks-arcsin-bootstrap-native-exactness" where
  title := "Exactness and error bounds for native degree-3 and degree-5 arcsin-EvalMod CKKS \
    bootstrapping"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    ckksArcsinPoly3Residues_eq,
    ckksArcsinPoly5Residues_eq,
    ckksArcsinBootstrap3Residues_eq,
    ckksArcsinBootstrap5Residues_eq,
    ckksArcsinBootstrap3DecryptResidues_eq,
    ckksArcsinBootstrap5DecryptResidues_eq,
    decode_ckksArcsinBootstrap3DecryptResidues_eq_decrypt,
    decode_ckksArcsinBootstrap5DecryptResidues_eq_decrypt,
    decode_ckksArcsinBootstrap3DecryptResidues_error_le,
    decode_ckksArcsinBootstrap5DecryptResidues_error_le
  ]
  review := .recorded
  scope := "Original library formulation (original := true, sources := [], no claim of historical \
    novelty, background references cited in the defining modules are context only). Realizes \
    ckksArcsinPoly3, ckksArcsinPoly5, ckksArcsinBootstrap3, ckksArcsinBootstrap5, and \
    encrypt-bootstrap-centered-integer-decrypt from \
    CslibFrontier/Crypto/Computational/RLWE/CKKS/ArcsinEvalMod.lean in \
    CslibFrontier/Crypto/Computational/RLWE/CKKS/BootstrapVariantsNative/Core.lean, reusing \
    CslibFrontier/Crypto/Computational/RLWE/CKKS/BootstrapNative.lean and taking precomputed \
    binary integers c1_6 := round (P.Δ (ℓ_out + 2) * (1 / 6)) and \
    c3_40 := round (P.Δ (ℓ_out + 3) * (3 / 40)). Guards: ckksArcsinPoly3Residues_eq and \
    ckksArcsinPoly5Residues_eq require P.q ℓ ≠ 1 → ℓ + 2 ≤ top (resp. ℓ + 3 ≤ top). \
    ckksArcsinBootstrap3Residues_eq and ckksArcsinBootstrap5Residues_eq require \
    m ≠ 0 → P.q ℓ_out ≠ 1 → 2 < P.q L_top → q₀ ≠ 0 and m ≠ 0 → P.q ℓ_out ≠ 1 → L_top ≤ top \
    (where L_top := ℓ_out + k + r + b + s + 1 for k ∈ {2, 3}). \
    ckksArcsinBootstrap3DecryptResidues_eq and ckksArcsinBootstrap5DecryptResidues_eq require \
    m ≠ 0 → P.q ℓ_out ≠ 1 → P.q L_top ≠ 1 → q₀ ≠ 0 and m ≠ 0 → P.q ℓ_out ≠ 1 → L_top ≤ top. \
    Both decode_*DecryptResidues_eq_decrypt theorems quantify over arbitrary Δ : ℝ with \
    Δ ≠ 0 → gating hq₀/htop (unconditional at m = 0 or Δ = 0). Both \
    decode_*DecryptResidues_error_le theorems require P.q ℓ_out ≠ 1 → L_top ≤ top and chain to \
    decrypt_ckksArcsinBootstrap3_error_le / decrypt_ckksArcsinBootstrap5_error_le \
    (j : Fin (2 ^ m / 2) forces 1 ≤ m). Spec bridges (bootstrapKeysResidues, \
    chebBSGSLeafCoeffs, rounded arcsin constants) and CKKS.decode are noncomputable. \
    LeveledParams allows non-monotone P.q with intermediate P.q k = 1, not separately gated. Does \
    not prove new noise bounds, minimax synthesis, or IND-CPA security reductions."

register_result "ckks-arcsin-bootstrap-native-ppt" where
  title := "Uniform polynomial-time centered integer decryption for native degree-3 and degree-5 \
    arcsin-EvalMod CKKS bootstrapping"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    computableInPolyTime_ckksArcsinPoly3Residues,
    computableInPolyTime_ckksArcsinPoly5Residues,
    computableInPolyTime_ckksArcsinBootstrap3Residues,
    computableInPolyTime_ckksArcsinBootstrap5Residues,
    computableInPolyTime_ckksArcsinBootstrap3DecryptResidues,
    computableInPolyTime_ckksArcsinBootstrap5DecryptResidues
  ]
  review := .recorded
  scope := "Original library formulation (original := true, sources := [], no claim of historical \
    novelty, background references cited in the defining modules are context only). Companion to \
    ckks-arcsin-bootstrap-native-exactness (split because register_result requires a single \
    defining module). The six @[fun_prop] ComputableInPolyTime theorems in \
    CslibFrontier/Crypto/Computational/RLWE/CKKS/BootstrapVariantsNative.lean keep only ring \
    degree d in encUnary and cover native residue evaluation and centered integer decryption only. \
    Noncomputable maps (bootstrapKeysResidues, chebBSGSLeafCoeffs, rounded arcsin constants) are \
    passed as binary inputs, so bounds are polynomial in their encoded sizes rather than in \
    binary b, s, r, or real coefficients. Complex-slot CKKS.decode is noncomputable and lies \
    outside the PPT theorems. Does not prove minimax synthesis or IND-CPA security reductions."

end
