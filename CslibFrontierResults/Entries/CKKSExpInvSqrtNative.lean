/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Computational.RLWE.CKKS.ExpInvSqrtNative

/-!
# Collected results: Native leveled CKKS Exp, Inv, Div, Sqrt, and InvSqrt
-/

section
open Cslib.Crypto.RLWE.CKKS

register_result "ckks-exp-inv-sqrt-native-equiv" where
  title := "Exact semantic equivalences and analytic error-bound bridges for native leveled CKKS \
    exponential, Goldschmidt inverse/division, and Wilkes–Goldschmidt sqrt/invSqrt"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    ckksRepeatSquareResidues_eq,
    ckksExpResidues_eq,
    ckksInvResidues_eq,
    ckksDivResidues_eq,
    ckksSqrtResidues_eq,
    ckksInvSqrtResidues_eq,
    ckksExpDecryptResidues_eq,
    ckksInvDecryptResidues_eq,
    ckksDivDecryptResidues_eq,
    ckksSqrtDecryptResidues_eq,
    ckksInvSqrtDecryptResidues_eq,
    decode_ckksExpDecryptResidues_eq_decrypt,
    decode_ckksInvDecryptResidues_eq_decrypt,
    decode_ckksDivDecryptResidues_eq_decrypt,
    decode_ckksSqrtDecryptResidues_eq_decrypt,
    decode_ckksInvSqrtDecryptResidues_eq_decrypt,
    decode_ckksExpDecryptResidues_error_le,
    decode_ckksInvDecryptResidues_error_le,
    decode_ckksDivDecryptResidues_error_le,
    decode_ckksSqrtDecryptResidues_error_le,
    decode_ckksInvSqrtDecryptResidues_error_le
  ]
  review := .recorded
  scope := "Original library formulation (original := true, sources := [], no claim of historical \
    novelty, background references cited in the defining modules are context only). Realizes \
    ckksRepeatSquare, ckksExp, ckksInv, ckksDiv, ckksSqrt, ckksInvSqrt, and the five \
    encrypt–evaluate–centered integer decrypt pipelines from \
    CslibFrontier/Crypto/Computational/RLWE/CKKS/ExpApprox.lean, \
    CslibFrontier/Crypto/Computational/RLWE/CKKS/InverseApprox.lean, and \
    CslibFrontier/Crypto/Computational/RLWE/CKKS/SqrtApprox.lean in \
    CslibFrontier/Crypto/Computational/RLWE/CKKS/ExpInvSqrtNative/Core.lean (re-exported by \
    CslibFrontier/Crypto/Computational/RLWE/CKKS/ExpInvSqrtNative.lean), reusing \
    CslibFrontier/Crypto/Computational/RLWE/CKKS/LeveledNative.lean. All exactness \
    theorems quantify over P : LeveledParams m (supplying P.q_pos at every level), with \
    level-table bounds \
    guarded on non-trivial output modulus/iteration count: r ≠ 0 → P.q ℓ ≠ 1 → ℓ + r ≤ top \
    (ckksRepeatSquareResidues_eq), P.q ℓ ≠ 1 → ℓ + r + 1 ≤ top (ckksExpResidues_eq, \
    ckksExpDecryptResidues_eq), P.q ℓ ≠ 1 → ℓ + r ≤ top (ckksInvResidues_eq, \
    ckksInvDecryptResidues_eq), P.q ℓ ≠ 1 → ℓ + 1 + r ≤ top (ckksDivResidues_eq, \
    ckksDivDecryptResidues_eq), r ≠ 0 → P.q ℓ ≠ 1 → ℓ + 2 * r ≤ top (ckksSqrtResidues_eq), \
    P.q ℓ ≠ 1 → ℓ + 2 * r ≤ top (ckksInvSqrtResidues_eq, ckksInvSqrtDecryptResidues_eq), \
    (r = 0 ∨ P.q ℓ ≠ 1) → ℓ + 2 * r ≤ top (ckksSqrtDecryptResidues_eq), m ≠ 0 → ... on all five \
    decode_*_eq_decrypt bridges, P.q ℓ ≠ 1 → ℓ + r + 1 ≤ top / P.q ℓ ≠ 1 → ℓ + 1 + r ≤ top on \
    decode_ckks{Exp,Div}DecryptResidues_error_le, and 2 < P.q ℓ → ℓ + ... ≤ top on \
    decode_ckks{Inv,Sqrt,InvSqrt}DecryptResidues_error_le (where j : Fin (2 ^ m / 2) forces \
    m ≥ 1, and at r = 0, P.q ℓ ≤ 2, no-wrap-around forces trivial 0 outputs). \
    ckksRepeatSquareResidues clamps r and ckksInvResidues clamps r - 1 \
    against keys.qs.length, while ckksSqrtResidues and ckksInvSqrtResidues derive \
    r = wilkesConsts.length. On the final Wilkes step, cQuarter and cThreeQuarter are unused. \
    ckksDivDecryptResidues reduces s_key modulo q_{ℓ+1}, q_{ℓ+1+r}, and q_ℓ. The decode bridges \
    and error bounds chain directly to CKKS.decrypt and \
    decrypt_ckks{Exp,Inv,Div,Sqrt,InvSqrt}_error_le, inheriting their analytic, range, and \
    no-wrap-around hypotheses. Does not prove \
    new noise bounds, range reduction, or IND-CPA security reductions."

register_result "ckks-exp-inv-sqrt-native-polytime" where
  title := "Uniform polynomial-time witnesses for native leveled CKKS exponential, Goldschmidt \
    inverse/division, Wilkes–Goldschmidt sqrt/invSqrt, and end-to-end centered integer decryption"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    computableInPolyTime_ckksRepeatSquareResidues,
    computableInPolyTime_ckksExpResidues,
    computableInPolyTime_ckksInvResidues,
    computableInPolyTime_ckksDivResidues,
    computableInPolyTime_ckksSqrtResidues,
    computableInPolyTime_ckksInvSqrtResidues,
    computableInPolyTime_ckksExpDecryptResidues,
    computableInPolyTime_ckksInvDecryptResidues,
    computableInPolyTime_ckksDivDecryptResidues,
    computableInPolyTime_ckksSqrtDecryptResidues,
    computableInPolyTime_ckksInvSqrtDecryptResidues
  ]
  review := .recorded
  scope := "Original library formulation (original := true, sources := [], no claim of \
    historical novelty, background references cited in the defining module are context only). \
    Supplies @[fun_prop] ComputableInPolyTime witnesses in \
    CslibFrontier/Crypto/Computational/RLWE/CKKS/ExpInvSqrtNative.lean keeping only ring degree d \
    in encUnary across all 11 theorems, and keeping r, ℓ, keys, invTwoPow, wilkesConsts, signed \
    secret key s_key, masks, messages, errors, and ciphertexts in binary (encNat / encIntBin / \
    encList / encCtResidues / encCKKSLeveledKeysResidues / encWilkesStepConsts). \
    ckksRepeatSquareResidues clamps r and ckksInvResidues clamps r - 1 against keys.qs.length, \
    while \
    ckksSqrtResidues and ckksInvSqrtResidues derive r = wilkesConsts.length. Precomputed leveled \
    key bundles (keys), invTwoPow, and wilkesConsts are passed as binary inputs, so the bounds \
    are polynomial in their encoded sizes rather than in binary r or real coefficients (computing \
    leveledKeysResidues, invTwoPow, or ckksWilkesConsts is noncomputable / precomputed outside \
    the PPT theorems). Complex-slot CKKS.decode (Negacyclic ℤ (2 ^ m) → Fin (2 ^ m / 2) → ℂ) is \
    noncomputable and outside the PPT theorems (which cover residue evaluation and centered \
    integer decryption only, bridged in ckks-exp-inv-sqrt-native-equiv). Does not prove new \
    noise bounds or IND-CPA security reductions."

end
