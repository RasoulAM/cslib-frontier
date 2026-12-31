/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Computational.RLWE.TFHE.ApplicationsEndToEndNative

/-!
# Collected results: End-to-end native TFHE application pipelines
-/

section
open Cslib.Crypto.RLWE.TFHE

register_result "tfhe-applications-end-to-end-native" where
  title := "End-to-end native TFHE application pipelines (boolean gates, radix arithmetic, \
    oblivious arrays, DFAs, quantized MLPs, decision trees, and weighted forests)"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    tfheGateEvalDecodeResidues_eq,
    tfheRadixArithPhaseResidues_eq,
    tfheArrayExecPhaseResidues_eq,
    tfheDFAEvalPhaseResidues_eq,
    tfheMLPEvalPhaseResidues_eq,
    tfheThresholdCmpPhaseResidues_eq,
    tfheDecisionTreePhaseResidues_eq,
    tfheDecisionForestPhaseResidues_eq,
    computableInPolyTime_tfheGateEvalDecodeResidues,
    computableInPolyTime_tfheRadixArithPhaseResidues,
    computableInPolyTime_tfheArrayExecPhaseResidues,
    computableInPolyTime_tfheDFAEvalPhaseResidues,
    computableInPolyTime_tfheMLPEvalPhaseResidues,
    computableInPolyTime_tfheThresholdCmpPhaseResidues,
    computableInPolyTime_tfheDecisionTreePhaseResidues,
    computableInPolyTime_tfheDecisionForestPhaseResidues
  ]
  review := .recorded
  scope := "Original library formulation (original := true, sources := [], no claim of historical \
    novelty, background references cited in the defining module are context only). Composes six \
    native TFHE application modules (
    CslibFrontier/Crypto/Computational/RLWE/TFHE/GatesNative.lean, \
    RadixArithNative.lean, ObliviousArrayNative.lean, HomomorphicDFANative.lean, \
    QuantizedNNNative.lean, and DecisionTreeNative.lean) with sampleExtractResidues, \
    lwePhaseResidues, and decodeBoolResidues into eight end-to-end Eval-to-Phase/Decode pipelines \
    with exact semantic equivalences (no 0 < q guard on tfheGateEvalDecodeResidues_eq, \
    tfheDFAEvalPhaseResidues_eq, tfheThresholdCmpPhaseResidues_eq, \
    tfheDecisionTreePhaseResidues_eq, or tfheDecisionForestPhaseResidues_eq, guarding 0 < q on \
    k = 0 -> n ≠ 0 -> for tfheRadixArithPhaseResidues_eq, on net.depth = 0 -> m_out ≠ 0 -> n ≠ 0 \
    -> for tfheMLPEvalPhaseResidues_eq, and unconditionally for tfheArrayExecPhaseResidues_eq, \
    plus the Odd q zero-collapse guards inherited from the underlying native modules) and uniform \
    ComputableInPolyTime multi-tape Turing machine witnesses (unary d on all pipelines, unary \
    TFHECircuitBootParams.ellOut on circuit-bootstrapping pipelines, and unary n on \
    tfheRadixArithPhaseResidues, with all other parameters binary). Does not prove new noise \
    bounds, bootstrapping failure probabilities, or IND-CPA security reductions."

end
