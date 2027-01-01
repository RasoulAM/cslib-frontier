/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Computational.RLWE.BFV.BootstrapNative

/-!
# Collected results: native residue arithmetic for exact BFV bootstrapping
-/

section
open Cslib.Crypto.RLWE.BFV

register_result "bfv-bootstrap-native" where
  title := "Full-input uniform polynomial-time native residue arithmetic for exact BFV \
    bootstrapping"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    bfvHornerCtResidues_eq,
    computableInPolyTime_bfvHornerCtResidues,
    bfvDigitExtractWithResidues_eq,
    computableInPolyTime_bfvDigitExtractWithResidues,
    bfvHomCoeffPhaseResidues_eq,
    computableInPolyTime_bfvHomCoeffPhaseResidues,
    bfvPackedHomPhaseResidues_eq,
    computableInPolyTime_bfvPackedHomPhaseResidues,
    bfvBootstrapCoeffWithResidues_eq,
    computableInPolyTime_bfvBootstrapCoeffWithResidues,
    bfvBootstrapWithResidues_eq,
    computableInPolyTime_bfvBootstrapWithResidues,
    bfvPackedBootstrapWithResidues_eq,
    computableInPolyTime_bfvPackedBootstrapWithResidues,
    bfvBootstrapDecryptResidues_eq,
    computableInPolyTime_bfvBootstrapDecryptResidues,
    bfvPackedBootstrapDecryptResidues_eq,
    computableInPolyTime_bfvPackedBootstrapDecryptResidues
  ]
  review := .recorded
  scope := "Original formalization (original := true, sources := [], background references \
    BeigelTarui1994, ChenHan2018, FanVercauteren2012, Gentry2009, GentryHaleviSmart2012b, \
    HaleviShoup2014, and HaleviShoup2018 are cited in the defining module as background context \
    only). Covers CslibFrontier/Crypto/Computational/RLWE/BFV/BootstrapNative.lean (reusing \
    CslibFrontier/Crypto/Computational/RLWE/BFV/Native.lean, \
    CslibFrontier/Crypto/Computational/RLWE/AsymModSwitch/Native.lean, \
    CslibFrontier/Crypto/Computational/RLWE/KeySwitch/Native.lean, \
    CslibFrontier/Crypto/Computational/RLWE/BSGS/Native.lean, and \
    CslibFrontier/Crypto/Computational/RLWE/SlotBatching/LinearNative.lean). Realizes the \
    exact BFV bootstrapping specifications in \
    CslibFrontier/Crypto/Computational/RLWE/BFV/DigitExtract.lean, \
    CslibFrontier/Crypto/Computational/RLWE/BFV/DigitExtractChenHan.lean, \
    CslibFrontier/Crypto/Computational/RLWE/BFV/Bootstrap.lean, \
    CslibFrontier/Crypto/Computational/RLWE/BFV/BootstrapChenHan.lean, and \
    CslibFrontier/Crypto/Computational/RLWE/BFV/PackedBootstrap.lean. Provides 9 computable \
    native residue-list operations, semantic agreement theorems, and unconditional @[fun_prop] \
    ComputableInPolyTime witnesses for reverse-Horner polynomial evaluation, unified step-list \
    digit extraction covering both Beigel-Tarui and Chen-Han lifting polynomials, linear \
    take/drop/reverse coefficientwise phase evaluation, single-key packed phase evaluation, \
    coefficient-level and full-polynomial BFV bootstrapping, packed SIMD BFV bootstrapping, and \
    both end-to-end bootstrap-and-decrypt pipelines. Evaluation keys and diagonal tables are \
    bundled in shared enc_structure records (PackedBootstrapKeysResidues and \
    PackedBootstrapDiagsResidues) and step lists use encLiftStepsResidues from \
    CslibFrontier/Crypto/Computational/RLWE/BSGS/Native.lean, alongside BFVCoeffBootstrapParams. \
    Model boundary and limitations: only ring degree d uses unary encUnary. Plaintext powers \
    T = p ^ (e + r), shift h = (p ^ r - 1) / 2, output plaintext modulus t_out = p ^ e, qIn, Q, b, \
    ℓ, step lists steps, keys, diagonals, and ciphertexts all use binary encodings, keeping \
    r = steps.length, n₁ = babyKeys.length, and n₂ = giantKeys.length derived from list lengths \
    (e enters via binary T = p ^ (e + r), t_out = p ^ e, and steps). Lifting-polynomial step \
    lists and the four C2S/S2C diagonal tables are precomputed inputs. Their computation from \
    (p, e, r, ζ₀) is not realized or proved polynomial-time here, and the polynomial-time bounds \
    are polynomial in the encoded sizes of those tables rather than in binary (p, e, r). \
    Agreement guards: bfvHornerCtResidues_eq, \
    bfvDigitExtractWithResidues_eq, bfvBootstrapDecryptResidues_eq, and \
    bfvPackedBootstrapDecryptResidues_eq are unconditional for all parameters. \
    bfvHomCoeffPhaseResidues_eq assumes Q ≠ 1 → Q ≠ 2 → 0 < p ^ (e + r) and \
    1 < p ^ (e + r) → 0 < Q. bfvPackedHomPhaseResidues_eq assumes \
    d ≠ 0 → Q ≠ 1 → Q ≠ 2 → 0 < p ^ (e + r) and d ≠ 0 → 1 < p ^ (e + r) → 0 < Q. \
    bfvBootstrapCoeffWithResidues_eq assumes r = 0 → 1 < q_in → 1 < p ^ (e + r) → 0 < Q. \
    bfvBootstrapWithResidues_eq assumes r = 0 → d ≠ 0 → 1 < q_in → 1 < p ^ (e + r) → 0 < Q. \
    bfvPackedBootstrapWithResidues_eq assumes \
    r = 0 → 1 < q_in → 1 < p ^ (e + r) → n₁ ≠ 0 → n₂ ≠ 0 → 0 < Q. No new noise bounds, \
    modulus-switching margins, key generation, RNS/NTT optimizations, or computational security \
    reductions are proved here."

end
