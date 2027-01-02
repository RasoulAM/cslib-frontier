/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Computational.RLWE.MultiKey.BSGSLinearNative

/-!
# Collected results: Native multi-key BSGS linear maps and total sums
-/

section
open Cslib.Crypto.RLWE.MultiKey

register_result "multikey-bsgs-linear-native" where
  title := "Native multi-key BSGS linear transforms, total sums, and decrypt pipelines"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    mkRotStepResidues_eq,
    mkBsgsDiagResidues_eq,
    mkTotalSumsCtResidues_eq,
    mkTotalSumResidues_eq,
    mkRotStepBGVDecryptResidues_eq,
    mkBsgsDiagCombineResidues_eq,
    mkBsgsDiagBFVDecryptResidues_eq,
    mkBsgsDiagBGVDecryptResidues_eq,
    mkTotalSumsCombineResidues_eq,
    mkTotalSumBFVDecryptResidues_eq,
    mkTotalSumBGVDecryptResidues_eq,
    computableInPolyTime_mkRotStepResidues,
    computableInPolyTime_mkBsgsDiagResidues,
    computableInPolyTime_mkTotalSumsCtResidues,
    computableInPolyTime_mkTotalSumResidues,
    computableInPolyTime_mkRotStepBGVDecryptResidues,
    computableInPolyTime_mkBsgsDiagCombineResidues,
    computableInPolyTime_mkBsgsDiagBFVDecryptResidues,
    computableInPolyTime_mkBsgsDiagBGVDecryptResidues,
    computableInPolyTime_mkTotalSumsCombineResidues,
    computableInPolyTime_mkTotalSumBFVDecryptResidues,
    computableInPolyTime_mkTotalSumBGVDecryptResidues
  ]
  review := .recorded
  scope := "Original library formulation (original := true, sources := [], no claim of historical \
    novelty, background references cited in the defining module are context only). Provides native \
    residue-list arithmetic, exact semantic equivalences under zero-collapse guards, and uniform \
    ComputableInPolyTime multi-tape Turing machine witnesses for \
    CslibFrontier/Crypto/Computational/RLWE/MultiKey/BSGSLinear.lean and \
    CslibFrontier/Crypto/Computational/RLWE/MultiKey/TotalSums.lean, reusing MKCtResidues, \
    encMKCtResidues, encKeySwitchKeyResidues, encIntPolyList, mkAddResidues, mkMulConstResidues, \
    mkAutomorphKeySwitchResidues, mkPartialsZip, mkCombineResidues, mkBFVDecryptResidues, \
    mkBGVDecryptResidues, and powMod, and defines encMKRotKeyTable. Semantic equivalences: \
    mkBsgsDiagBFVDecryptResidues_eq and \
    mkTotalSumBFVDecryptResidues_eq hold unconditionally for all m, n, n₁, n₂, t, q, b, ℓ \
    (including q = 0, t ∈ {0, 1}, m = 0, n = 0). mkRotStepResidues_eq guards 0 < q on \
    r ≠ 0 → ((n ≠ 0 ∧ b ≠ 0 ∧ ℓ ≠ 0) ∨ (1 < 2 ^ m ∧ Nat.powMod 5 r (2 * 2 ^ m) ≠ 1)) →, \
    mkBsgsDiagResidues_eq guards 0 < q on n₁ ≠ 0 → n₂ ≠ 0 →, mkTotalSumsCtResidues_eq guards \
    0 < q on k ≠ 0 →, mkTotalSumResidues_eq guards 0 < q on \
    ((n ≠ 0 ∧ b ≠ 0 ∧ ℓ ≠ 0) ∨ 0 < m) →, mkRotStepBGVDecryptResidues_eq guards 0 < q on \
    t ≠ 1 → ((n ≠ 0 ∧ (t ≠ 0 ∨ r = 0 ∨ (b ≠ 0 ∧ ℓ ≠ 0))) ∨ \
    (r ≠ 0 ∧ 1 < 2 ^ m ∧ Nat.powMod 5 r (2 * 2 ^ m) ≠ 1) ∨ 2 < t) →, \
    mkBsgsDiagCombineResidues_eq guards 0 < q on ((n₁ ≠ 0 ∧ n₂ ≠ 0) ∨ (n ≠ 0 ∧ η ≠ 0)) →, \
    mkBsgsDiagBGVDecryptResidues_eq guards 0 < q on t ≠ 1 → n₁ ≠ 0 → n₂ ≠ 0 →, \
    mkTotalSumsCombineResidues_eq guards 0 < q on (k ≠ 0 ∨ n ≠ 0) →, and \
    mkTotalSumBGVDecryptResidues_eq guards 0 < q on t ≠ 1 → (n ≠ 0 ∨ 0 < m ∨ 2 < t) →. On all 11 \
    PPT witnesses, only ring degree d uses unary encUnary. Party and step counts (n, n₁, n₂, k, m) \
    are derived from list lengths, and all moduli, scale η, gadget parameters (b, ℓ), shift r, \
    keys, diagonals, ciphertexts, shares, and smudging noise lists use binary encodings. Does not \
    prove noise bounds, CRT slot batching correctness, smudging simulation, or computational RLWE \
    security."

end
