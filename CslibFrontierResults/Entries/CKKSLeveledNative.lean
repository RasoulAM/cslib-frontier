/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Computational.RLWE.CKKS.LeveledNative

/-!
# Collected results: Shared native leveled CKKS primitives
-/

section
open Cslib.Crypto.RLWE.CKKS

register_result "ckks-leveled-native-equiv" where
  title := "Exact semantic equivalences for shared native leveled CKKS primitives"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    ckksScalarResidues_eq,
    ckksLinCombRescaleResidues_eq,
    ckksDropLevelResidues_eq,
    ckksDropLevelsResidues_eq
  ]
  review := .recorded
  scope := "Original library formulation (original := true, sources := [], no claim of historical \
    novelty, background references cited in the defining module are context only). Realizes \
    ckksScalar, ckksLinCombRescale, ckksDropLevel, and ckksDropLevels from \
    CslibFrontier/Crypto/Computational/RLWE/CKKS/LeveledOps.lean in \
    CslibFrontier/Crypto/Computational/RLWE/CKKS/LeveledNative.lean with zero Chebyshev \
    dependency. All exactness theorems quantify over P : LeveledParams m (supplying P.q_pos at \
    every level), and ckksDropLevelsResidues_eq guards its level-table bound on \
    r ≠ 0 → P.q ℓ ≠ 1 → ℓ + r ≤ top. Does not prove new noise bounds, polynomial-approximation \
    bounds, or IND-CPA security reductions."

register_result "ckks-leveled-native-polytime" where
  title := "Uniform polynomial-time witnesses for shared native leveled CKKS primitives"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    computableInPolyTime_ckksScalarResidues,
    computableInPolyTime_ckksLinCombRescaleResidues,
    computableInPolyTime_ckksDropLevelResidues,
    computableInPolyTime_ckksDropLevelsResidues
  ]
  review := .recorded
  scope := "Original library formulation (original := true, sources := [], no claim of \
    historical novelty, background references cited in the defining module are context only). \
    Supplies @[fun_prop] ComputableInPolyTime witnesses in \
    CslibFrontier/Crypto/Computational/RLWE/CKKS/LeveledNative.lean keeping only ring degree d \
    in encUnary across the four registered theorems, and keeping q, q', k, ℓ, keys, cs, and \
    ciphertexts in binary (encNat / encIntBin / encList / encCtResidues / \
    encCKKSLeveledKeysResidues). Precomputed leveled key bundles (keys) are passed as binary \
    inputs (computing leveledKeysResidues is noncomputable and out of scope). \
    ckksDropLevelsResidues clamps step count to min k keys.qs.length. Does not prove new noise \
    bounds or IND-CPA security reductions."

end
