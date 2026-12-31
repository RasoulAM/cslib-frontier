/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Computational.RLWE.CKKS.ChebyshevNative

/-!
# Collected results: Native leveled CKKS Chebyshev BSGS evaluation
-/

section
open Cslib.Crypto.RLWE.CKKS

register_result "ckks-chebyshev-native-equiv" where
  title := "Exact semantic equivalences and analytic error-bound bridges for native leveled CKKS \
    Chebyshev BSGS evaluation"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    ckksScalarResidues_eq,
    ckksLinCombRescaleResidues_eq,
    ckksDropLevelResidues_eq,
    ckksDropLevelsResidues_eq,
    ckksChebBSGSResidues_eq,
    ckksChebBSGSDecryptResidues_eq,
    decode_ckksChebBSGSDecryptResidues_eq_decrypt,
    decode_ckksChebBSGSDecryptResidues_error_le
  ]
  review := .recorded
  scope := "Original library formulation (original := true, sources := [], no claim of historical \
    novelty, background references cited in the defining module are context only). Realizes \
    ckksScalar, ckksLinCombRescale, ckksDropLevel, ckksDropLevels, ckksChebBSGS, and the \
    encrypt-evaluate-decrypt pipeline from \
    CslibFrontier/Crypto/Computational/RLWE/CKKS/Chebyshev.lean in \
    CslibFrontier/Crypto/Computational/RLWE/CKKS/ChebyshevNative.lean (eleven accompanying stage \
    theorems, six *_eq in \
    CslibFrontier/Crypto/Computational/RLWE/CKKS/ChebyshevNative/Core.lean re-exported by \
    ChebyshevNative.lean and five PPT, for ckksChebDouble, ckksChebBabyStep, \
    ckksChebBabyTableResidues, ckksChebGiantChainResidues, ckksChebCombineStep, and \
    ckksChebBSGSRec_fold_eq remain public in that module). All \
    exactness theorems quantify over P : LeveledParams m (supplying P.q_pos at every level), plus \
    level-table bounds guarded on non-trivial output modulus/size: P.q ℓ ≠ 1 → ℓ + r ≤ top when \
    r ≠ 0 (ckksDropLevelsResidues_eq), P.q ℓ ≠ 1 → ℓ + b + s + 1 ≤ top \
    (ckksChebBSGSResidues_eq, ckksChebBSGSDecryptResidues_eq), m ≠ 0 → P.q ℓ ≠ 1 → \
    ℓ + b + s + 1 ≤ top (decode_ckksChebBSGSDecryptResidues_eq_decrypt), and ℓ + b + s + 1 ≤ top \
    (decode_ckksChebBSGSDecryptResidues_error_le). Only the decrypt \
    pipeline theorems take a signed secret key s_key (reduced modulo both top and output level \
    moduli). decode_ckksChebBSGSDecryptResidues_eq_decrypt and \
    decode_ckksChebBSGSDecryptResidues_error_le chain directly to CKKS.decrypt and \
    decrypt_ckksChebBSGS_error_le, inheriting the latter's input-range and no-wrap-around \
    hypotheses. Does not prove new noise bounds, polynomial-approximation bounds, or IND-CPA \
    security reductions."

register_result "ckks-chebyshev-native-polytime" where
  title := "Uniform polynomial-time witnesses for native leveled CKKS Chebyshev BSGS evaluation \
    and end-to-end centered integer decryption"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    computableInPolyTime_ckksScalarResidues,
    computableInPolyTime_ckksLinCombRescaleResidues,
    computableInPolyTime_ckksDropLevelResidues,
    computableInPolyTime_ckksDropLevelsResidues,
    computableInPolyTime_ckksChebBSGSResidues,
    computableInPolyTime_ckksChebBSGSDecryptResidues
  ]
  review := .recorded
  scope := "Original library formulation (original := true, sources := [], no claim of \
    historical novelty, background references cited in the defining module are context only). \
    Supplies @[fun_prop] ComputableInPolyTime witnesses in \
    CslibFrontier/Crypto/Computational/RLWE/CKKS/ChebyshevNative.lean keeping only ring degree d \
    in encUnary across the six registered headline theorems, and keeping q, q', b, s, k, ℓ, keys, \
    cs, leafCoeffs, signed secret key s_key, mask a, message m, error e, and ciphertexts in binary \
    (encNat / encIntBin / encList / encCtResidues / encCKKSLeveledKeysResidues). Inside \
    ckksChebBSGSResidues, the baby-step and giant-step loop caps maxBaby and maxSteps are derived \
    from the lengths of leafCoeffs (which has 2 ^ s blocks of length 2 ^ b, exponential in binary \
    b and s), keeping b, s, and ℓ binary throughout. The uncollected stage helpers \
    ckksChebBabyStep, ckksChebBabyTableResidues, and ckksChebGiantChainResidues take \
    caller-supplied unary caps maxBaby and maxSteps. Precomputed leveled key bundles (keys) and \
    rounded leaf coefficient blocks (leafCoeffs) are passed as binary inputs, so the bounds are \
    polynomial in their encoded sizes rather than in binary b, s, or real coefficients (computing \
    leveledKeysResidues or chebBSGSLeafCoeffs is noncomputable and out of scope). Complex-slot \
    CKKS.decode (Negacyclic ℤ (2 ^ m) → Fin (2 ^ m / 2) → ℂ) is noncomputable and outside the \
    PPT theorems (bridged only in ckks-chebyshev-native-equiv). Does not prove new noise bounds \
    or IND-CPA security reductions."

end
