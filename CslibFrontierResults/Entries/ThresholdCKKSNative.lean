/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Computational.RLWE.ThresholdFHE.CKKSNative

/-!
# Result Entry: Native Threshold and Shamir CKKS Pipelines
-/

section

open Cslib.Crypto.RLWE.ThresholdFHE

register_result "threshold-ckks-native" where
  title := "Native Threshold and Shamir CKKS Centered Integer Decryption, Linear Maps, and RKG"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    thresholdCkksDecryptIntResidues_eq,
    shamirCkksDecryptIntResidues_eq,
    thresholdBsgsDiagCKKSDecryptIntResidues_eq,
    shamirBsgsDiagCKKSDecryptIntResidues_eq,
    thresholdTotalSumCKKSDecryptIntResidues_eq,
    shamirTotalSumCKKSDecryptIntResidues_eq,
    thresholdRkgCkksMulRescaleDecryptIntResidues_eq,
    shamirRkgCkksMulRescaleDecryptIntResidues_eq,
    decode_thresholdCkksDecryptIntResidues_eq,
    decode_shamirCkksDecryptIntResidues_eq,
    decode_thresholdBsgsDiagCKKSDecryptIntResidues_eq,
    decode_shamirBsgsDiagCKKSDecryptIntResidues_eq,
    decode_thresholdTotalSumCKKSDecryptIntResidues_eq,
    decode_shamirTotalSumCKKSDecryptIntResidues_eq,
    decode_thresholdRkgCkksMulRescaleDecryptIntResidues_eq,
    decode_shamirRkgCkksMulRescaleDecryptIntResidues_eq,
    decode_thresholdCkksDecryptIntResidues_error_le,
    decode_shamirCkksDecryptIntResidues_error_le,
    decode_thresholdBsgsDiagCKKSDecryptIntResidues_error_le,
    decode_shamirBsgsDiagCKKSDecryptIntResidues_error_le,
    decode_thresholdTotalSumCKKSDecryptIntResidues_error_le,
    decode_shamirTotalSumCKKSDecryptIntResidues_error_le,
    computableInPolyTime_thresholdCkksDecryptIntResidues,
    computableInPolyTime_shamirCkksDecryptIntResidues,
    computableInPolyTime_thresholdBsgsDiagCKKSDecryptIntResidues,
    computableInPolyTime_shamirBsgsDiagCKKSDecryptIntResidues,
    computableInPolyTime_thresholdTotalSumCKKSDecryptIntResidues,
    computableInPolyTime_shamirTotalSumCKKSDecryptIntResidues,
    computableInPolyTime_thresholdRkgCkksMulRescaleDecryptIntResidues,
    computableInPolyTime_shamirRkgCkksMulRescaleDecryptIntResidues
  ]
  review := .recorded
  scope := "Original library formulation (original := true, sources := [], background references \
    cited in the defining module are context only). Provides native centered integer-phase \
    realizations, exact semantic equivalences, direct CKKS.decode bridges, end-to-end approximate \
    decode error bounds, and unconditional uniform @[fun_prop] ComputableInPolyTime witnesses in \
    CslibFrontier/Crypto/Computational/RLWE/ThresholdFHE/CKKSNative.lean corresponding to \
    CslibFrontier/Crypto/Computational/RLWE/ThresholdFHE/CKKS.lean, \
    CslibFrontier/Crypto/Computational/RLWE/ThresholdFHE/BSGSLinear.lean, and \
    CslibFrontier/Crypto/Computational/RLWE/ThresholdFHE/TotalSums.lean. Reuses combineResidues, \
    additivePartialsZip, shamirCombineResidues, shamirPartialsZip, \
    collectiveAutKeyFamilyResidues, thresholdBsgsDiagCombineResidues, bsgsDiagResidues, \
    totalSumsCtResidues, collectiveRkgKeyResidues (from \
    CslibFrontier/Crypto/Computational/RLWE/ThresholdFHE/CollectiveNative.lean), \
    CKKS.ckksMulRescaleResidues, valMinAbsResidue, CollectiveBsgsKeysResidues, and \
    CollectiveRkgShares. All six composite pipelines are single-machine evaluators taking all \
    parties' shares and smudging errors eSm together. Encoding boundaries: only ring degree d \
    uses unary encUnary on the four additive pipelines, and only d and n use encUnary on the four \
    Shamir pipelines (plus unary gadget count ℓ on both collective-RKG pipelines, as required by \
    collectiveRkgKeyResidues), while moduli q and q', gadget parameters b and non-RKG ℓ, \
    coalitions, keys, shares, diagonals, ciphertexts, and smudging noise use binary encodings \
    (min i n caps coalition indices into unary). \
    Semantic guards: thresholdCkksDecryptIntResidues_eq assumes d ≠ 0 → 0 < q, \
    shamirCkksDecryptIntResidues_eq assumes d ≠ 0 → 0 < q (with hnodup/hbound gated on \
    d ≠ 0 → 1 < q → S.Nonempty → and hS on d ≠ 0 → 1 < q →), \
    thresholdBsgsDiagCKKSDecryptIntResidues_eq assumes ((n₁ ≠ 0 ∧ n₂ ≠ 0) ∨ n ≠ 0) → 0 < q, \
    shamirBsgsDiagCKKSDecryptIntResidues_eq assumes ((n₁ ≠ 0 ∧ n₂ ≠ 0) ∨ S.Nonempty) → \
    0 < q (with hnodup/hbound gated on 1 < q → S.Nonempty → and hS on 1 < q →), \
    thresholdTotalSumCKKSDecryptIntResidues_eq assumes 0 < q, \
    shamirTotalSumCKKSDecryptIntResidues_eq assumes 0 < q (with hnodup/hbound gated on \
    1 < q → S.Nonempty → and hS on 1 < q →), thresholdRkgCkksMulRescaleDecryptIntResidues_eq \
    assumes d ≠ 0 → n ≠ 0 → 0 < q' (no q guard), and \
    shamirRkgCkksMulRescaleDecryptIntResidues_eq assumes d ≠ 0 → S.Nonempty → 0 < q' (no q \
    guard, with hnodup/hbound gated on d ≠ 0 → 1 < q' → S.Nonempty → and hS on d ≠ 0 → 1 < q' →). \
    The eight decode_*_eq bridges add 2 ≤ d → Δ ≠ 0 → (or m ≠ 0 → Δ ≠ 0 → for power-of-two ring \
    degrees). The six decode_*_error_le corollaries \
    inherit their spec noise budgets and wrap-around bounds, deriving 0 < q from hnowrap on \
    additive bounds. On collective-RKG pipelines, sOutShares and shamirShares are independent \
    mod-q' decryption shares distinct from the mod-q additive key-generation shares inside \
    CollectiveRkgShares. Complex-slot CKKS.decode (Negacyclic ℤ d → Fin (d / 2) → ℂ) is \
    noncomputable and outside the PPT theorems (which cover centered integer decryption only). \
    Does not prove post-mulRescale noise bounds, statistical flooding, \
    IND-CPA^D security, or distributed key-generation security."

end
