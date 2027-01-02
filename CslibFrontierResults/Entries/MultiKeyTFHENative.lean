/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Computational.RLWE.MultiKey.TFHENative

/-!
# Collected results: Native multi-key TFHE bootstrapping and gates
-/

section
open Cslib.Crypto.RLWE.MultiKey

register_result "multikey-tfhe-native" where
  title := "Native multi-key TFHE bootstrapping, bootstrapped Boolean gates, and smudged decoding"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    mkExtProdResidues_eq,
    mkCMuxResidues_eq,
    mkBlindRotateResidues_eq,
    mkPBSResidues_eq,
    mkSampleExtractResidues_eq,
    mkLWEKeySwitchResidues_eq,
    mkFullPBSResidues_eq,
    mkBootBinGateAffineResidues_eq,
    mkBootBinGateResidues_eq,
    mkLWEPartialResidues_eq,
    mkLWECombineResidues_eq,
    mkLWEDecodeBoolResidues_eq,
    mkTFHEGateEvalDecodePipelineResidues_eq,
    computableInPolyTime_mkExtProdResidues,
    computableInPolyTime_mkCMuxResidues,
    computableInPolyTime_mkBlindRotateResidues,
    computableInPolyTime_mkPBSResidues,
    computableInPolyTime_mkSampleExtractResidues,
    computableInPolyTime_mkLWEKeySwitchResidues,
    computableInPolyTime_mkFullPBSResidues,
    computableInPolyTime_mkBootBinGateAffineResidues,
    computableInPolyTime_mkBootBinGateResidues,
    computableInPolyTime_mkLWEPartialResidues,
    computableInPolyTime_mkLWECombineResidues,
    computableInPolyTime_mkLWEDecodeBoolResidues,
    computableInPolyTime_mkTFHEGateEvalDecodePipelineResidues
  ]
  review := .recorded
  scope := "Original library formulation (original := true, sources := [], no claim of historical \
    novelty, background references cited in the defining module are context only). Provides native \
    residue-list arithmetic, exact semantic equivalences, and uniform ComputableInPolyTime \
    multi-tape Turing machine witnesses for \
    CslibFrontier/Crypto/Computational/RLWE/MultiKey/TFHE.lean and \
    CslibFrontier/Crypto/Computational/RLWE/MultiKey/TFHEGates.lean, reusing \
    TFHEPBSParams, MKCtResidues, mkAddResidues, lweModSwitchResidues, sampleExtractResidues, \
    lweKeySwitchResidues, and signLUTResidues. Modulus guards on the semantic equivalences: \
    mkExtProdResidues_eq and mkCMuxResidues_eq guard 0 < q on d ≠ 0 → ℓ ≠ 0 → b ≠ 0 →, \
    mkBlindRotateResidues_eq and mkPBSResidues_eq guard 0 < q on d ≠ 0 →, \
    mkSampleExtractResidues_eq requires [NeZero d] and guards 0 < q on 1 < d → k ≠ 0 →, \
    mkLWEKeySwitchResidues_eq guards 0 < q on k ≠ 0 → d ≠ 0 → b_ks ≠ 0 → ℓ_ks ≠ 0 →, \
    mkFullPBSResidues_eq requires [NeZero d] and guards 0 < q unconditionally, \
    mkBootBinGateAffineResidues_eq and mkLWEPartialResidues_eq guard 0 < q unconditionally, \
    mkLWECombineResidues_eq guards 0 < q on k ≠ 0 →, and mkBootBinGateResidues_eq, \
    mkLWEDecodeBoolResidues_eq, and mkTFHEGateEvalDecodePipelineResidues_eq require no 0 < q \
    guard (with [NeZero d] on the gate and pipeline theorems, including q = 0 and q = 1). Unary \
    parameters on the PPT \
    witnesses: d on ring, PBS, sample extraction, gate, and pipeline operations, and n on \
    mkLWEKeySwitchResidues, mkFullPBSResidues, mkBootBinGateResidues, and \
    mkTFHEGateEvalDecodePipelineResidues (all other parameters binary). Does not prove new noise \
    bounds, 8 ∣ q decoding soundness, or IND-CPA^D security."

end
