/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Computational.RLWE.CKKS.BootstrapNative

/-!
# Collected results: Native four-stage CKKS bootstrapping
-/

section
open Cslib.Crypto.RLWE.CKKS

register_result "ckks-bootstrap-native-equiv" where
  title := "Exact semantic equivalences and approximate-decryption error-bound bridges for native \
    four-stage CKKS bootstrapping"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    ckksDoubleAngleResidues_eq,
    ckksEvalModResidues_eq,
    ckksBootstrapFromRaisedResidues_eq,
    ckksBootstrapResidues_eq,
    ckksBootstrapDecryptResidues_eq,
    decode_ckksDoubleAngleResidues_eq_decrypt,
    decode_ckksEvalModResidues_eq_decrypt,
    decode_ckksBootstrapDecryptResidues_eq_decrypt,
    decode_ckksBootstrapDecryptResidues_error_le
  ]
  review := .recorded
  scope := "Original library formulation (original := true, sources := [], no claim of historical \
    novelty, background references cited in the defining module are context only). Realizes \
    ckksDoubleAngle, ckksEvalMod, ckksBootstrapFromRaised, ckksBootstrap, and the end-to-end \
    encrypt-bootstrap-centered-integer-decrypt pipeline from \
    CslibFrontier/Crypto/Computational/RLWE/CKKS/Bootstrap.lean in \
    CslibFrontier/Crypto/Computational/RLWE/CKKS/BootstrapNative.lean, reusing \
    CslibFrontier/Crypto/Computational/RLWE/CKKS/ChebyshevNative/Core.lean, \
    CslibFrontier/Crypto/Computational/RLWE/CKKS/ChebyshevNative.lean, \
    CslibFrontier/Crypto/Computational/RLWE/CKKS/ModRaiseNative.lean, and \
    CslibFrontier/Crypto/Computational/RLWE/BSGS/Native.lean. All exactness theorems quantify over \
    P : LeveledParams m (supplying P.q_pos at every level), with level-table and input-modulus \
    guards gated on non-trivial regimes: r ≠ 0 → P.q ℓ ≠ 1 → ℓ + r ≤ top \
    (ckksDoubleAngleResidues_eq), P.q ℓ_out ≠ 1 → ℓ_out + r + b + s + 1 ≤ top \
    (ckksEvalModResidues_eq), m ≠ 0 → P.q ℓ_out ≠ 1 → ℓ_out + r + b + s + 1 ≤ top \
    (ckksBootstrapFromRaisedResidues_eq), m ≠ 0 → P.q ℓ_out ≠ 1 → \
    2 < P.q (ℓ_out + r + b + s + 1) → q₀ ≠ 0 and m ≠ 0 → P.q ℓ_out ≠ 1 → \
    ℓ_out + r + b + s + 1 ≤ top (ckksBootstrapResidues_eq), \
    m ≠ 0 → P.q ℓ_out ≠ 1 → P.q (ℓ_out + r + b + s + 1) ≠ 1 → q₀ ≠ 0 and \
    m ≠ 0 → P.q ℓ_out ≠ 1 → ℓ_out + r + b + s + 1 ≤ top (ckksBootstrapDecryptResidues_eq), \
    matching m ≠ 0 → guards on the three decode_*_eq_decrypt bridges (with \
    decode_ckksBootstrapDecryptResidues_eq_decrypt quantified over arbitrary Δ : ℝ and gating \
    hq₀/htop on Δ ≠ 0 →, holding unconditionally at Δ = 0), and 2 * B_v < q₀ plus \
    P.q ℓ_out ≠ 1 → ℓ_out + r + b + s + 1 ≤ top on decode_ckksBootstrapDecryptResidues_error_le \
    (where j : Fin (2 ^ m / 2) forces 1 ≤ m). LeveledParams allows non-monotone P.q with \
    intermediate P.q k = 1, which are not separately gated. The decrypt pipeline takes a signed \
    secret key s_key reduced modulo both q₀ and q_{ℓ_out}. The decode bridges and error bound \
    chain directly to CKKS.decrypt and CKKS.decrypt_ckksBootstrap_error_le, inheriting their \
    key-validity, diagonal-approximation, Chebyshev-approximation, input-bound, and \
    no-wrap-around hypotheses. Does not prove new noise bounds, polynomial-approximation bounds, \
    or IND-CPA security reductions."

register_result "ckks-bootstrap-native-polytime" where
  title := "Uniform polynomial-time witnesses for native four-stage CKKS bootstrapping and \
    end-to-end centered integer decryption"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    computableInPolyTime_ckksDoubleAngleResidues,
    computableInPolyTime_ckksEvalModResidues,
    computableInPolyTime_ckksBootstrapFromRaisedResidues,
    computableInPolyTime_ckksBootstrapResidues,
    computableInPolyTime_ckksBootstrapDecryptResidues
  ]
  review := .recorded
  scope := "Original library formulation (original := true, sources := [], no claim of \
    historical novelty, background references cited in the defining module are context only). \
    Supplies @[fun_prop] ComputableInPolyTime witnesses in \
    CslibFrontier/Crypto/Computational/RLWE/CKKS/BootstrapNative.lean keeping only ring degree d \
    in encUnary across all five theorems, and keeping b, s, r, ℓ_out, q₀, keys, diags, leaves, \
    signed secret key s_key, mask a, message msg, error e, and ciphertexts in binary \
    (encNat / encIntBin / encList / encCtResidues / encIntPolyList / \
    encCKKSBootstrapKeysResidues / encCKKSBootstrapDiagsResidues). Double-angle step counts are \
    clamped at min r keys.qs.length and BSGS baby/giant caps are derived from leaves. Precomputed \
    key bundles (bootstrapKeysResidues / leveledKeysResidues), diagonal tables (diags), and \
    Chebyshev leaf tables (chebBSGSLeafCoeffs, having 2 ^ s blocks of length 2 ^ b) are passed as \
    binary inputs, so the bounds are polynomial in their encoded sizes rather than in binary b, \
    s, r, or real coefficients (computing bootstrapKeysResidues, leveledKeysResidues, or \
    chebBSGSLeafCoeffs is noncomputable and out of scope). Complex-slot CKKS.decode \
    (Negacyclic ℤ (2 ^ m) → Fin (2 ^ m / 2) → ℂ) is noncomputable and outside the PPT theorems \
    (bridged only in ckks-bootstrap-native-equiv). Does not prove new noise bounds or IND-CPA \
    security reductions."

end
