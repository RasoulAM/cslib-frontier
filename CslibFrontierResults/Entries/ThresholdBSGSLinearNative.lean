/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Computational.RLWE.ThresholdFHE.BSGSLinearNative

/-!
# Collected results: Native threshold collective-autkey BSGS linear maps and total sums
-/

section
open Cslib.Crypto.RLWE.ThresholdFHE

register_result "threshold-bsgs-linear-native" where
  title := "Native threshold collective-autkey BSGS linear maps, total sums, and decrypt pipelines"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    collectiveAutKeyFamilyResidues_eq,
    thresholdBsgsDiagCombineResidues_eq,
    thresholdBsgsDiagBFVDecryptResidues_eq,
    thresholdBsgsDiagBGVDecryptResidues_eq,
    shamirBsgsDiagBFVDecryptResidues_eq,
    shamirBsgsDiagBGVDecryptResidues_eq,
    thresholdTotalSumCombineResidues_eq,
    thresholdTotalSumBFVDecryptResidues_eq,
    thresholdTotalSumBGVDecryptResidues_eq,
    shamirTotalSumBFVDecryptResidues_eq,
    shamirTotalSumBGVDecryptResidues_eq,
    computableInPolyTime_collectiveAutKeyFamilyResidues,
    computableInPolyTime_thresholdBsgsDiagCombineResidues,
    computableInPolyTime_thresholdBsgsDiagBFVDecryptResidues,
    computableInPolyTime_thresholdBsgsDiagBGVDecryptResidues,
    computableInPolyTime_shamirBsgsDiagBFVDecryptResidues,
    computableInPolyTime_shamirBsgsDiagBGVDecryptResidues,
    computableInPolyTime_thresholdTotalSumCombineResidues,
    computableInPolyTime_thresholdTotalSumBFVDecryptResidues,
    computableInPolyTime_thresholdTotalSumBGVDecryptResidues,
    computableInPolyTime_shamirTotalSumBFVDecryptResidues,
    computableInPolyTime_shamirTotalSumBGVDecryptResidues
  ]
  review := .recorded
  scope := "Original library formulation (original := true, sources := [], background references \
    cited in the defining module are context only). Provides native residue-list realizations, \
    exact semantic equivalences, and unconditional uniform @[fun_prop] ComputableInPolyTime \
    witnesses in CslibFrontier/Crypto/Computational/RLWE/ThresholdFHE/BSGSLinearNative.lean \
    corresponding to CslibFrontier/Crypto/Computational/RLWE/ThresholdFHE/BSGSLinear.lean and \
    CslibFrontier/Crypto/Computational/RLWE/ThresholdFHE/TotalSums.lean. Reuses \
    ThresholdFHE.collectiveAutKeyResidues, KeySwitch.kskFamilyResidues, bsgsDiagResidues, \
    SlotBatching.totalSumResidues, ThresholdFHE.partialScaledResidues, \
    ThresholdFHE.additivePartialsZip (with _eq and computableInPolyTime_additivePartialsZip from \
    CslibFrontier/Crypto/Computational/RLWE/ThresholdFHE/DecryptNative.lean), \
    ThresholdFHE.combineResidues, ThresholdFHE.bfvDecryptResidues, \
    ThresholdFHE.bgvDecryptResidues, ThresholdFHE.shamirPartialsZip, \
    ThresholdFHE.shamirBfvDecryptResidues, ThresholdFHE.shamirBgvDecryptResidues, \
    BFV.bfvDecryptResidues_eq_replicate_zero, BGV.bgvDecryptResidues_t_one, \
    BGV.bgvDecryptResidues_zero_ct, subResidues_replicate_zero, and encIntPolyList, \
    and defines CollectiveBsgsKeysResidues and CollectiveTotalSumKeysResidues via enc_structure. \
    Encoding boundaries: only ring degree d uses unary encUnary on \
    collectiveAutKeyFamilyResidues and all six additive pipelines (with \
    party and step counts derived from list lengths and all moduli, scale, gadget parameters, \
    keys, shares, diagonals, ciphertexts, and smudging noise binary), and only d and party count \
    n use unary encUnary on all four Shamir pipelines (coalition remains binary via min i n). \
    Semantic guards: thresholdBsgsDiagBFVDecryptResidues_eq, shamirBsgsDiagBFVDecryptResidues_eq, \
    thresholdTotalSumBFVDecryptResidues_eq, and shamirTotalSumBFVDecryptResidues_eq carry no \
    modulus guards (Shamir variants assume Nat.Coprime (n!) t and gate coalition guards on \
    1 < t → 1 < q, with S.Nonempty on hnodup and hbound). collectiveAutKeyFamilyResidues_eq \
    assumes d ≠ 0 → ℓ ≠ 0 → 1 < n → k ≠ 0 → 0 < q. thresholdBsgsDiagCombineResidues_eq assumes \
    ((n₁ ≠ 0 ∧ n₂ ≠ 0) ∨ (n ≠ 0 ∧ scale ≠ 0)) → 0 < q. thresholdBsgsDiagBGVDecryptResidues_eq \
    assumes t ≠ 1 → n₁ ≠ 0 → n₂ ≠ 0 → 0 < q. shamirBsgsDiagBGVDecryptResidues_eq assumes \
    Nat.Coprime (n!) t, t ≠ 1 → n₁ ≠ 0 → n₂ ≠ 0 → 0 < q, and coalition guards gated on \
    t ≠ 1 → 1 < q (with S.Nonempty on hnodup and hbound, and unused when \
    t = 0 ∧ (n₁ = 0 ∨ n₂ = 0)). \
    thresholdTotalSumCombineResidues_eq assumes (m ≠ 0 ∨ n ≠ 0) → 0 < q. \
    thresholdTotalSumBGVDecryptResidues_eq assumes t ≠ 1 → (m ≠ 0 ∨ n ≠ 0 ∨ 2 < t) → 0 < q. \
    shamirTotalSumBGVDecryptResidues_eq assumes Nat.Coprime (n!) t, \
    t ≠ 1 → (m ≠ 0 ∨ n ≠ 0 ∨ 2 < t) → 0 < q, and coalition \
    guards gated on t ≠ 1 → 1 < q (with S.Nonempty on hnodup and hbound). Does not prove noise \
    bounds, CRT slot batching, smudging simulation, distributed key generation, or computational \
    RLWE security."

end
