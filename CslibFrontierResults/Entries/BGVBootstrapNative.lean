/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Computational.RLWE.BGV.BootstrapNative

/-!
# Collected results: Native exact BGV bootstrapping
-/

section
open Cslib.Crypto.RLWE.BGV

register_result "bgv-bootstrap-native-equiv" where
  title := "Native exact coefficient and packed SIMD BGV bootstrapping (semantic equivalences)"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    bgvDivPlainResidues_eq,
    bgvHornerCtResidues_eq,
    bgvDigitExtractWithResidues_eq,
    bgvHomLinearPhaseResidues_eq,
    bgvPackedHomPhaseResidues_eq,
    bgvBootstrapCoeffWithResidues_eq,
    bgvBootstrapWithResidues_eq,
    bgvPackedBootstrapWithResidues_eq,
    bgvBootstrapDecryptResidues_eq,
    bgvPackedBootstrapDecryptResidues_eq
  ]
  review := .recorded
  scope := "Original library formulation (original := true, sources := [], no claim of historical \
    novelty, background references cited in the defining module are context only). Covers \
    CslibFrontier/Crypto/Computational/RLWE/BGV/BootstrapNative/Core.lean (re-exported by \
    CslibFrontier/Crypto/Computational/RLWE/BGV/BootstrapNative.lean). Provides native \
    residue-list arithmetic and exact semantic equivalences under zero-collapse guards for \
    CslibFrontier/Crypto/Computational/RLWE/BGV/Bootstrap.lean and \
    CslibFrontier/Crypto/Computational/RLWE/BGV/PackedBootstrap.lean, reusing \
    BinaryGcd.modInv, BinaryGcd.natCast_modInv_mod_eq_inv, \
    RLWE.digitExtractLiftSteps, RLWE.packedBootstrapDiagsOfParams, RLWE.ct_eq_zero_of_q_one, \
    RLWE.centerLiftPoly_zero, BGV.bgvModSwitchResidues, BGV.bgvDecryptResidues, \
    SlotBatching.fullLinearResidues, KeySwitch.kskFamilyResidues, \
    RLWE.encLiftStepsResidues, RLWE.PackedBootstrapKeysResidues, \
    RLWE.PackedBootstrapDiagsResidues, mulRelinResidues, \
    ctAddResidues, ctSubResidues, ctScalarMulResidues, ctMulConstResidues, ctMonomialMulResidues, \
    and valMinAbsResidue. Adds @[expose] to bgvHornerCt, bgvBootstrapCoeffWith, bgvBootstrapWith, \
    and bgvPackedBootstrapWith, reusing RLWE.digitExtractLiftSteps. Semantic equivalences: \
    bgvDivPlainResidues_eq holds unconditionally for all d, p, Q (including d = 0, p = 0, Q = 0, \
    Q = 1, and non-coprime pairs) using BinaryGcd.modInv (p % Q) Q for Q > 0 and Int.sign p at \
    Q = 0. bgvHornerCtResidues_eq assumes d ≠ 0 → cs ≠ [] → Q ≠ 1 → 0 < T and \
    d ≠ 0 → cs ≠ [] → T ≠ 1 → 0 < Q. bgvHomLinearPhaseResidues_eq assumes Q ≠ 1 → 0 < T and \
    T ≠ 1 → 0 < Q. bgvPackedHomPhaseResidues_eq assumes d ≠ 0 → Q ≠ 1 → 0 < T and \
    d ≠ 0 → T ≠ 1 → 0 < Q. \
    bgvDigitExtractWithResidues_eq assumes d ≠ 0 → r ≠ 0 → 1 < p → 0 < Q (at p = 0, both sides \
    collapse to zero via bgvDivPlain). bgvBootstrapCoeffWithResidues_eq assumes \
    Q ≠ 1 → p ^ e ≠ 1 → 0 < p and p ^ e ≠ 1 → 0 < Q. bgvBootstrapWithResidues_eq and \
    bgvBootstrapDecryptResidues_eq assume d ≠ 0 → Q ≠ 1 → p ^ e ≠ 1 → q_in ≠ 1 → q₀ ≠ 1 → 0 < p, \
    d ≠ 0 → Q ≠ 1 → p ^ e ≠ 1 → q₀ ≠ 1 → 0 < q_in, \
    d ≠ 0 → Q ≠ 1 → p ^ e ≠ 1 → q_in ≠ 1 → 0 < q₀, and \
    d ≠ 0 → p ^ e ≠ 1 → (¬ p ^ e ∣ q₀ ∧ r ≠ 0 ∧ 0 < p ∨ q_in ≠ 1 ∧ q₀ ≠ 1) → 0 < Q. \
    bgvPackedBootstrapWithResidues_eq and bgvPackedBootstrapDecryptResidues_eq assume 1 ≤ m, \
    Odd p, ζ₀ ^ (2 ^ m) = -1, Q ≠ 1 → p ^ e ≠ 1 → q₀ ≠ 1 → 0 < q_in, \
    Q ≠ 1 → p ^ e ≠ 1 → q_in ≠ 1 → 0 < q₀, and \
    p ^ e ≠ 1 → (¬ p ^ e ∣ q₀ ∧ r ≠ 0 ∧ n₁ ≠ 0 ∧ n₂ ≠ 0 ∨ q_in ≠ 1 ∧ q₀ ≠ 1) → 0 < Q. \
    Does not prove noise bounds, CRT root lifting, probabilistic tails, or \
    computational RLWE security."

register_result "bgv-bootstrap-native-polytime" where
  title := "Native exact coefficient and packed SIMD BGV bootstrapping (polynomial-time witnesses)"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    computableInPolyTime_bgvDivPlainResidues,
    computableInPolyTime_bgvHornerCtResidues,
    computableInPolyTime_bgvDigitExtractWithResidues,
    computableInPolyTime_bgvHomLinearPhaseResidues,
    computableInPolyTime_bgvPackedHomPhaseResidues,
    computableInPolyTime_bgvBootstrapCoeffWithResidues,
    computableInPolyTime_bgvBootstrapWithResidues,
    computableInPolyTime_bgvPackedBootstrapWithResidues,
    computableInPolyTime_bgvBootstrapDecryptResidues,
    computableInPolyTime_bgvPackedBootstrapDecryptResidues
  ]
  review := .recorded
  scope := "Original library formulation (original := true, sources := [], no claim of historical \
    novelty, background references cited in the defining module are context only). Covers \
    CslibFrontier/Crypto/Computational/RLWE/BGV/BootstrapNative.lean, providing unconditional \
    uniform ComputableInPolyTime multi-tape Turing machine witnesses for all 10 native BGV \
    bootstrapping operations (semantic equivalences registered in bgv-bootstrap-native-equiv). \
    On all 10 PPT witnesses, only ring degree d (where present) uses unary encUnary. Step count r \
    is derived from steps.length, BSGS counts n₁ and n₂ are derived from key list lengths, and all \
    moduli p, Q, T, T_e (instantiated at p ^ e), q_in, q₀, gadget parameters b and ℓ, index i, \
    lifting-polynomial steps, diagonal tables, keys, secrets, and ciphertexts use binary \
    encodings. Lifting-polynomial step lists (RLWE.digitExtractLiftSteps) and C2S/S2C diagonal \
    tables are precomputed inputs. Their computation from (p, e, r, ζ₀) is not realized or proved \
    polynomial-time here, and the PPT bounds are polynomial in their encoded size rather than in \
    binary (p, e, r). Does not prove noise bounds, CRT root lifting, probabilistic tails, or \
    computational RLWE security."

end
