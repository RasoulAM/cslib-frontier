/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Computational.RLWE.TFHE.BitonicSortNative

/-!
# Collected results: Native TFHE homomorphic bitonic sorting
-/

section
open Cslib.Crypto.RLWE.TFHE

register_result "tfhe-bitonic-sort-native-equiv" where
  title := "Exact semantic equivalences for native TFHE ReLU LUT, compare-and-swap, comparator \
    layer, iterative Batcher bitonic sorting network, and modulus-switch decoding"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    tfheReluLUTResidues_eq,
    tfheCompareSwapResidues_eq,
    tfheCompareLayerResidues_eq,
    tfheBitonicMergeResidues_eq,
    tfheBitonicSortResidues_eq,
    tfheBitonicSortResidues_eq_gates,
    tfheBitonicDecodeResidues_eq,
    tfheCompareSwapDecodeResidues_eq,
    tfheBitonicSortDecodeResidues_eq
  ]
  review := .recorded
  scope := "Original library formulation (original := true, sources := [], no claim of historical \
    novelty, background references cited in the defining module are context only). Realizes \
    tfheReluLUT, tfheCompareSwap, tfheCompareLayerVec, tfheBitonicMergeVec, tfheBitonicSort, \
    tfheBitonicSortGates, and tfheBitonicDecode from \
    CslibFrontier/Crypto/Computational/RLWE/TFHE/BitonicSort.lean in \
    CslibFrontier/Crypto/Computational/RLWE/TFHE/BitonicSortNative.lean (three accompanying \
    structural laws for tfheBitonicLayerStepResidues—_length, _bound, and _append—remain public \
    in that module). All nine semantic equivalences hold for every modulus q : ℕ (including \
    q = 0 and q = 1) with no [NeZero q] or 0 < q guard, because tfheReluLUT collapses to 0 at \
    q = 0 (triggering pbs_zero_lut_eq) and ZMod.modulusSwitch collapses to 0 for q ≤ 1. \
    tfheReluLUTResidues_eq and tfheBitonicDecodeResidues_eq carry no [NeZero d] guard, while the \
    remaining seven carry [NeZero d] from tfheCompareSwap, tfheCompareLayerVec, \
    tfheBitonicMergeVec, tfheBitonicSort, and tfheBitonicSortGates. Does not prove new noise \
    bounds, decoding-error probabilities, or IND-CPA security reductions."

register_result "tfhe-bitonic-sort-native-polytime" where
  title := "Uniform polynomial-time witnesses for native TFHE homomorphic bitonic sorting and \
    decoding"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    computableInPolyTime_tfheReluLUTResidues,
    computableInPolyTime_tfheCompareSwapResidues,
    computableInPolyTime_tfheCompareLayerResidues,
    computableInPolyTime_tfheBitonicLayerStepResidues,
    computableInPolyTime_tfheBitonicMergeResidues,
    computableInPolyTime_tfheBitonicSortResidues,
    computableInPolyTime_tfheBitonicDecodeResidues,
    computableInPolyTime_tfheCompareSwapDecodeResidues,
    computableInPolyTime_tfheBitonicSortDecodeResidues
  ]
  review := .recorded
  scope := "Original library formulation (original := true, sources := [], no claim of \
    historical novelty, background references cited in the defining module are context only). \
    Supplies @[fun_prop] ComputableInPolyTime witnesses in \
    CslibFrontier/Crypto/Computational/RLWE/TFHE/BitonicSortNative.lean keeping q, b_g, b_ks, \
    ℓ, ℓ_ks, S, B, r, TFHEPBSParams, keys, secret key, and ciphertexts in binary (encNat / \
    encTFHEPBSParams / encBKResidues / encLWEKSKResidues / encLWECtResidues), ascending in \
    encBool, and d in encUnary (except tfheBitonicDecodeResidues, where d is also binary \
    encNat). Derives mask dimension n from the input ciphertext list, and derives network depth \
    cts.length.size - 1 from the input ciphertext list in tfheBitonicMergeResidues (as m), \
    tfheBitonicSortResidues, and tfheBitonicSortDecodeResidues, while \
    computableInPolyTime_tfheBitonicLayerStepResidues instead takes explicit binary depth \
    (encNat) and kj (encProd encNat encNat). Does not prove new noise bounds, decoding-error \
    probabilities, or IND-CPA security reductions."

end
