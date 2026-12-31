/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Computational.RLWE.ThresholdFHE.ComparePolyEvalNative

/-!
# Collected results: Native threshold collective-RKG comparison and BSGS polynomial evaluation
-/

section
open Cslib.Crypto.RLWE.ThresholdFHE

register_result "threshold-compare-polyeval-native" where
  title := "Native threshold collective-RKG comparison and BSGS polynomial evaluation"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    thresholdRkgBgvLtDecryptResidues_eq,
    thresholdRkgBfvLtDecryptResidues_eq,
    thresholdRkgBgvPolyEvalBSGSDecryptResidues_eq,
    thresholdRkgBfvPolyEvalBSGSDecryptResidues_eq,
    shamirRkgBgvLtDecryptResidues_eq,
    shamirRkgBfvLtDecryptResidues_eq,
    shamirRkgBgvPolyEvalBSGSDecryptResidues_eq,
    shamirRkgBfvPolyEvalBSGSDecryptResidues_eq,
    computableInPolyTime_thresholdRkgBgvLtDecryptResidues,
    computableInPolyTime_thresholdRkgBfvLtDecryptResidues,
    computableInPolyTime_thresholdRkgBgvPolyEvalBSGSDecryptResidues,
    computableInPolyTime_thresholdRkgBfvPolyEvalBSGSDecryptResidues,
    computableInPolyTime_shamirRkgBgvLtDecryptResidues,
    computableInPolyTime_shamirRkgBfvLtDecryptResidues,
    computableInPolyTime_shamirRkgBgvPolyEvalBSGSDecryptResidues,
    computableInPolyTime_shamirRkgBfvPolyEvalBSGSDecryptResidues
  ]
  review := .recorded
  scope := "Original library formulation (original := true, sources := [], no claim of historical \
    novelty, background references cited in the defining module are context only). Provides native \
    residue-list arithmetic, exact semantic agreement theorems, and uniform ComputableInPolyTime \
    multi-tape Turing machine witnesses for end-to-end threshold RLWE pipelines composing 1-round \
    collectivePK, 2-round collective RKG (bundled in CollectiveRkgParty and CollectiveRkgShares \
    with encCollectiveRkgParty, encCollectiveRkgShares, and collectiveRkgSharesResidues), \
    BGV.bgvLtResidues / BFV.bfvLtResidues or BGV.bgvPolyEvalBSGSResidues / \
    BFV.bfvPolyEvalBSGSResidues, and additive n-of-n decryption (reusing \
    additivePartialsZip from \
    CslibFrontier/Crypto/Computational/RLWE/ThresholdFHE/DecryptNative.lean) or Shamir \
    (k + 1)-of-n decryption (taking a separate shamirShares argument independent of the additive \
    RKG shares in shares). On the semantic equivalences, all four BFV pipelines hold \
    unconditionally in q : ℕ including q = 0. thresholdRkgBgvLtDecryptResidues_eq and \
    shamirRkgBgvLtDecryptResidues_eq guard d ≠ 0 → 3 ≤ t → 0 < q, and \
    thresholdRkgBgvPolyEvalBSGSDecryptResidues_eq and \
    shamirRkgBgvPolyEvalBSGSDecryptResidues_eq guard d ≠ 0 → t ≠ 1 → k ≠ 0 → 0 < q. Shamir \
    pipelines quantify over independent sh : Fin n → Negacyclic (ZMod q) d, assume \
    Nat.Coprime (Nat.factorial n) t, and gate coalition well-formedness on \
    d ≠ 0 → 1 < t → 1 < q (BFV), d ≠ 0 → 2 ≤ t → 1 < q (BGV Lt), or d ≠ 0 → t ≠ 1 → 1 < q (BGV \
    PolyEvalBSGS), with hnodup and hbound also gated on S.Nonempty. On the PPT witnesses, d and \
    ℓ are encoded in unary (encUnary), t is unary on the four Lt pipelines and binary (encNat) on \
    the four PolyEvalBSGS pipelines, n is unary on the four Shamir pipelines, and q, η, b, \
    coalition, shares, shamirShares (encPolyVecResidues), ciphertexts, blocks (encIntPolyList), \
    and e_sm (encIntPolyList) are binary throughout. collectiveRkgKeyResidues (and its semantic \
    equivalence and PPT witness) lives in \
    CslibFrontier/Crypto/Computational/RLWE/ThresholdFHE/CollectiveNative.lean. Does not prove \
    new noise bounds, smudging simulation, or computational security."

end
