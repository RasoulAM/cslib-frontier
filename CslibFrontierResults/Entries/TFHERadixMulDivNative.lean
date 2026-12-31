/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Computational.RLWE.TFHE.RadixMulDivNative

/-!
# Collected results: Native TFHE radix select, equality, multiplication, and division
-/

section
open Cslib.Crypto.RLWE.TFHE

register_result "tfhe-radix-mul-div-native-equiv" where
  title := "Exact semantic equivalences for native TFHE multi-limb radix select, max, min, \
    equality, multiplication, and restoring radix-2^w division"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    tfheMaskLimbResidues_eq,
    tfheRadixSelectResidues_eq,
    tfheRadixMaxResidues_eq,
    tfheRadixMinResidues_eq,
    tfheRadixEqResidues_eq,
    tfheRadixMulLimbResidues_eq,
    tfheRadixMulModResidues_eq,
    tfheRadixMulResidues_eq,
    tfheRadixDivModRemResidues_eq,
    tfheRadixDivModStepResidues_eq,
    tfheRadixDivModResidues_eq
  ]
  review := .recorded
  scope := "Original library formulation (original := true, sources := [], no claim of historical \
    novelty, background references cited in the defining module are context only). Realizes \
    tfheMaskLimb, tfheRadixSelect, tfheRadixMax, tfheRadixMin, tfheRadixEq, tfheRadixMulLimb, \
    tfheRadixMulMod, tfheRadixMul, tfheRadixDivModRem, tfheRadixDivModStep, and tfheRadixDivMod \
    from CslibFrontier/Crypto/Computational/RLWE/TFHE/RadixMul.lean and \
    CslibFrontier/Crypto/Computational/RLWE/TFHE/RadixDiv.lean in \
    CslibFrontier/Crypto/Computational/RLWE/TFHE/RadixMulDivNative/Core.lean. Exact semantic \
    equivalences assume [NeZero d] and guard Odd q on nonzero radix/key/width branches (with \
    B ≤ d and 2 * B ≤ q on mask/select/max/min/eq/mul, B ≠ 0 on select/max/min, 2 ≤ B on \
    mask/eq/mulLimb/mulMod/mul, and 1 ≤ w, 2 ^ w ≤ d, 2 * 2 ^ w ≤ q on divMod*). Does not prove \
    new noise bounds, failure probabilities, signed radix arithmetic, or IND-CPA security \
    reductions."

register_result "tfhe-radix-mul-div-native-polytime" where
  title := "Uniform polynomial-time witnesses for native TFHE multi-limb radix select, max, min, \
    equality, multiplication, and restoring radix-2^w division"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    computableInPolyTime_tfheMaskLimbResidues,
    computableInPolyTime_tfheRadixSelectResidues,
    computableInPolyTime_tfheRadixMaxResidues,
    computableInPolyTime_tfheRadixMinResidues,
    computableInPolyTime_tfheRadixEqResidues,
    computableInPolyTime_tfheRadixMulLimbResidues,
    computableInPolyTime_tfheRadixMulModResidues,
    computableInPolyTime_tfheRadixMulResidues,
    computableInPolyTime_tfheRadixDivModRemResidues,
    computableInPolyTime_tfheRadixDivModStepResidues,
    computableInPolyTime_tfheRadixDivModResidues
  ]
  review := .recorded
  scope := "Original library formulation (original := true, sources := [], no claim of \
    historical novelty, background references cited in the defining module are context only). \
    Supplies uniform ComputableInPolyTime witnesses in \
    CslibFrontier/Crypto/Computational/RLWE/TFHE/RadixMulDivNative/PolyTime.lean keeping d, \
    ℓ_out, n (only on tfheRadixEqResidues and tfheRadixMulModResidues), and m (on \
    tfheRadixMulModResidues) in unary encUnary, while q, B, w, \
    b_*, ell_br, ell_ks, ell_pf, keys, and ciphertexts are binary encNat (guarding w = 0 or \
    q.size ≤ w + 1 or d.size ≤ w before evaluating 2 ^ w in the restoring division operations). \
    Does not prove new noise bounds, failure probabilities, signed radix arithmetic, or IND-CPA \
    security reductions."

register_result "tfhe-radix-mul-div-native" where
  title := "Composed native TFHE radix max, min, equality, multiplication, and restoring \
    radix-2^w division phase pipeline"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    tfheRadixMulDivPhaseResidues_eq,
    computableInPolyTime_tfheRadixMulDivPhaseResidues
  ]
  review := .recorded
  scope := "Original library formulation (original := true, sources := [], no claim of historical \
    novelty, background references cited in the defining module are context only). Defines the \
    composed evaluation-to-phase pipeline tfheRadixMulDivPhaseResidues returning \
    TFHERadixMulDivPhases in CslibFrontier/Crypto/Computational/RLWE/TFHE/RadixMulDivNative.lean. \
    tfheRadixMulDivPhaseResidues_eq assumes [NeZero d] and guards Odd q on nonzero \
    radix/key/width branches with B ≠ 0, B ≤ d, 2 * B ≤ q (for max/min/eq/mul) and \
    1 ≤ w, 2 ^ w ≤ d, 2 * 2 ^ w ≤ q (for divMod), with no separate 0 < q guard. \
    computableInPolyTime_tfheRadixMulDivPhaseResidues keeps d and TFHECircuitBootParams.ellOut \
    in unary encUnary, with q, B, w, b_*, ell_br, ell_ks, ell_pf, keys, ciphertexts, and secret \
    key binary encNat. Does not prove new noise bounds, failure probabilities, signed radix \
    arithmetic, or IND-CPA security reductions."

end
