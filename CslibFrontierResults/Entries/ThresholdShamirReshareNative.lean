/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Computational.RLWE.ThresholdFHE.ShamirReshareNative

/-!
# Collected results: Native proactive refresh and dynamic-committee Shamir threshold FHE
-/

section
open Cslib.Crypto.RLWE.ThresholdFHE

register_result "threshold-shamir-reshare-native" where
  title := "Native proactive multi-epoch refresh and dynamic-committee Shamir threshold FHE"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    shamirFHERefreshResidues_eq,
    shamirFHEEpochSharesResidues_eq,
    shamirReshareResidues_eq_zero,
    shamirReshareResidues_eq,
    shamirBfvEpochDecryptResidues_eq,
    shamirBgvEpochDecryptResidues_eq,
    shamirBfvReshareDecryptResidues_eq,
    shamirBgvReshareDecryptResidues_eq,
    shamirBfvEpochDecryptResidues_correct,
    shamirBgvEpochDecryptResidues_correct,
    shamirBfvReshareDecryptResidues_correct,
    shamirBgvReshareDecryptResidues_correct,
    computableInPolyTime_shamirFHERefreshResidues,
    computableInPolyTime_shamirFHEEpochSharesResidues,
    computableInPolyTime_shamirReshareResidues,
    computableInPolyTime_shamirBfvEpochDecryptResidues,
    computableInPolyTime_shamirBgvEpochDecryptResidues,
    computableInPolyTime_shamirBfvReshareDecryptResidues,
    computableInPolyTime_shamirBgvReshareDecryptResidues
  ]
  review := .recorded
  scope := "Original library formulation (original := true, sources := [], background references \
    cited in the defining module are context only). Provides native residue-list realizations, \
    exact semantic equivalences, end-to-end BFV/BGV exact plaintext recovery corollaries, and \
    unconditional uniform @[fun_prop] ComputableInPolyTime witnesses in \
    CslibFrontier/Crypto/Computational/RLWE/ThresholdFHE/ShamirReshareNative.lean corresponding \
    to CslibFrontier/Crypto/Computational/RLWE/ThresholdFHE/ShamirReshare.lean. Reuses \
    PublicKey.shamirShareWord, PublicKey.decodeShamirRand, PublicKey.shamirShareWord_eq, \
    ThresholdFHE.shamirPartialsZip, ThresholdFHE.shamirBfvDecryptResidues, \
    ThresholdFHE.shamirBgvDecryptResidues, ThresholdRSA.lagrangeIntList, BinaryGcd.modInv, \
    addResidues, scaleResidues, padResidues, encCtResidues, encPolyVecResidues, and \
    encIntPolyList. Encoding boundaries: only degree d and committee parameters k, n (plus k', n' \
    on re-sharing operations, with shamirReshareResidues taking no k) use unary encUnary, while \
    epoch count E = deltas.length is derived from deltas and all moduli, coalitions, secrets, \
    ciphertexts, flat randomness lists, shares, and smudging noise use binary encodings \
    (min i n and min i' n' cap coalition indices into unary). \
    Semantic guards: shamirFHERefreshResidues_eq and shamirFHEEpochSharesResidues_eq hold \
    unconditionally under [Fact q.Prime], k < n, and n < q. shamirReshareResidues_eq_zero holds \
    with no primality, degree, or modulus guard whenever n' = 0, d = 0, q ≤ 1, or every capped \
    coalition index lies past shares.length and either k' = 0 or it lies past rNewFlats.length. \
    shamirReshareResidues_eq assumes [Fact q.Prime], k' < n', and n' < q (gating hnodup and \
    hbound on d ≠ 0 → S.Nonempty → and hS on d ≠ 0 →, including q ≤ n). BFV and BGV epoch \
    equivalences carry no extra modulus guard and gate coalition guards on d ≠ 0 → 1 < t → (BFV) \
    or d ≠ 0 → t ≠ 1 → (BGV), with S.Nonempty on hnodup and hbound. BFV and BGV re-share \
    equivalences additionally gate all old-committee coalition guards on S'.Nonempty →. The four \
    *_correct corollaries inherit their spec noise budgets, [NeZero t] on BFV, and coprimality \
    hypotheses, omitting derived hkn (all four), hkn' (re-share), hnq (epoch), and hnq' \
    (re-share) while retaining old-committee hnq on both re-share theorems, and gating coalition \
    guards on d ≠ 0 → 1 < t → (BFV) or d ≠ 0 → t ≠ 1 → (BGV). The four end-to-end \
    pipelines are single-machine composites that take the secret s and all dealers' randomness \
    (not a per-party distributed protocol). Does not prove \
    statistical privacy, mobile-adversary CloseTo bounds, VSS/complaints, malicious dealers, or \
    adaptive corruptions."

end
