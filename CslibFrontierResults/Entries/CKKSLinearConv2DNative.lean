/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Computational.RLWE.CKKS.LinearConv2DNative

/-!
# Collected results: native polynomial-time packed CKKS BSGS linear and 2D convolution pipelines
-/

section
open Cslib.Crypto.RLWE.CKKS

register_result "ckks-linear-conv2d-native-equiv" where
  title := "Exact semantic equivalences, CKKS.decrypt bridges, and complex-slot error bounds \
    for native packed CKKS BSGS linear transforms and 2D cross-correlation"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    ckksBsgsDiagRescaleResidues_eq,
    ckksBsgsDiagDecryptIntResidues_eq,
    ckksBsgsDiagRescaleDecryptIntResidues_eq,
    ckksBsgsDiagEncryptEvalDecryptResidues_eq,
    decode_ckksBsgsDiagDecryptIntResidues_eq_decrypt,
    decode_ckksBsgsDiagRescaleDecryptIntResidues_eq_decrypt,
    decode_ckksBsgsDiagEncryptEvalDecryptResidues_eq_decrypt,
    decode_ckksBsgsDiagDecryptIntResidues_error_le,
    decode_ckksBsgsDiagDecryptIntResidues_approx_error_le,
    decode_ckksBsgsDiagRescaleDecryptIntResidues_approx_error_le,
    ckksSlotConv2DRescaleResidues_eq,
    ckksSlotConv2DDecryptIntResidues_eq,
    ckksSlotConv2DRescaleDecryptIntResidues_eq,
    ckksSlotConv2DEncryptEvalDecryptResidues_eq,
    decode_ckksSlotConv2DDecryptIntResidues_eq_decrypt,
    decode_ckksSlotConv2DRescaleDecryptIntResidues_eq_decrypt,
    decode_ckksSlotConv2DEncryptEvalDecryptResidues_eq_decrypt,
    decode_ckksSlotConv2DDecryptIntResidues_error_le,
    decode_ckksSlotConv2DRescaleDecryptIntResidues_error_le
  ]
  review := .recorded
  scope := "Original formalization (original := true, sources := [], background references \
    CheonHanKimKimSong2018, CheonKimKimSong2017, GentryHaleviSmart2012, and \
    GentryHaleviSmart2012b are cited in the defining module as background context only). Covers \
    CslibFrontier/Crypto/Computational/RLWE/CKKS/LinearConv2DNative.lean composing \
    CslibFrontier/Crypto/Computational/RLWE/BSGS/Native.lean, \
    CslibFrontier/Crypto/Computational/RLWE/SlotBatching/Conv2DNative.lean, \
    CslibFrontier/Crypto/Computational/RLWE/AsymModSwitch/Native.lean, and \
    CslibFrontier/Crypto/Computational/RLWE/CKKS/Native.lean into eight native residue-list \
    pipelines using two enc_structure bundles (CKKSBsgsConfigResidues and \
    CKKSSlotConv2DConfigResidues). All six rescaled exactness theorems and all four rescaled \
    decode_*_eq_decrypt bridges hold unconditionally for all parameters (including q = 0, q' = 0, \
    q = 1, q' = 1, n₁ = 0, n₂ = 0, H = 0, W = 0, kH = 0, and kW = 0). Unrescaled decryption \
    agreements guard on n₁ ≠ 0 → n₂ ≠ 0 → 0 < q (BSGS) and \
    slotConv2DActiveCount H W kH kW ≠ 0 → 0 < q (2D convolution), and their generalized (Δ : ℝ) \
    decode_*_eq_decrypt bridges additionally gate on 1 ≤ m → Δ ≠ 0 →. The five \
    decode_*_error_le theorems chain CKKS.bsgsDiag_phase_and_error_le, \
    CKKS.bsgsDiag_approx_phase_and_error_le, CKKS.rescale_phase_error_le, \
    CKKS.abs_coeffs_int_le_of_embedInt, CKKS.norm_decode_sub_le, \
    CKKS.decrypt_slotConv2D_ckks_error_le, and \
    CKKS.decrypt_rescale_slotConv2D_ckks_error_le (deriving 0 < q on unrescaled BSGS/Conv2D and \
    0 < q' on rescaled BSGS from hdec). CKKS.decode and CKKS.encode are noncomputable functions \
    over ℂ used only in the semantic bridge and error-bound statements. No security, hardness, \
    or sampling claims are made."

register_result "ckks-linear-conv2d-native-polytime" where
  title := "Uniform polynomial-time Turing machine certificates for native packed CKKS BSGS \
    linear transforms, 2D cross-correlation, and centered integer decryption"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    computableInPolyTime_ckksBsgsDiagRescaleResidues,
    computableInPolyTime_ckksBsgsDiagDecryptIntResidues,
    computableInPolyTime_ckksBsgsDiagRescaleDecryptIntResidues,
    computableInPolyTime_ckksBsgsDiagEncryptEvalDecryptResidues,
    computableInPolyTime_ckksSlotConv2DRescaleResidues,
    computableInPolyTime_ckksSlotConv2DDecryptIntResidues,
    computableInPolyTime_ckksSlotConv2DRescaleDecryptIntResidues,
    computableInPolyTime_ckksSlotConv2DEncryptEvalDecryptResidues
  ]
  review := .recorded
  scope := "Original formalization (original := true, sources := [], background references \
    CheonHanKimKimSong2018, CheonKimKimSong2017, GentryHaleviSmart2012, and \
    GentryHaleviSmart2012b are cited in the defining module as background context only). Covers \
    CslibFrontier/Crypto/Computational/RLWE/CKKS/LinearConv2DNative.lean. All eight @[fun_prop] \
    Turing.MultiTapeTM.ComputableInPolyTime certificates are unconditional and keep only ring \
    degree d in unary (encUnary). Moduli q and q', gadget parameters b and ℓ, grid dimensions \
    H and W, rotation keys, pre-rotated diagonals, integer masks (via CKKSBsgsConfigResidues and \
    CKKSSlotConv2DConfigResidues), ciphertexts, secret keys sIn and sOut, encryption masks a, \
    and signed messages/errors m and e all use binary encodings (encNat / encIntBin via \
    enc_structure). These certificates cover native residue-list evaluation and centered integer \
    decryption (outputting List ℤ in encList encIntBin), not complex-slot decoding: CKKS.decode \
    and CKKS.encode are noncomputable functions over ℂ outside the computable word layer \
    (bridged in ckks-linear-conv2d-native-equiv). No security, hardness, or sampling claims are \
    made."

end
