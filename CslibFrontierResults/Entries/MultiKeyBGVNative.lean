/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Computational.RLWE.MultiKey.BGVNative

/-!
# Collected results: Native polytime multi-key leveled BGV evaluator
-/

section
open Cslib.Crypto.RLWE.MultiKey

register_result "multikey-bgv-native-equiv" where
  title := "Native multi-key leveled BGV evaluator (semantic and decryption equivalences)"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    mkBGVModSwitchResidues_eq,
    mkBGVMulModSwitchResidues_eq,
    mkBGVEvalGateResidues_add_eq,
    mkBGVEvalGateResidues_mulModSwitch_eq,
    mkBGVEvalGateResidues_modSwitch_eq,
    mkBGVEvalCircuitResidues_compile_eq,
    mkBGVEvalCircuitDecryptResidues_compile_eq,
    mkBGVEvalCircuitDecryptResidues_compile_eq_plain
  ]
  review := .recorded
  scope := "Original library formulation (original := true, sources := [], no claim of historical \
    novelty, background references cited in the defining module are context only). Covers \
    CslibFrontier/Crypto/Computational/RLWE/MultiKey/BGVNative.lean. Realizes multi-key BGV \
    modulus switching (mkBGVModSwitchResidues), multiply-relinearize-switch \
    (mkBGVMulModSwitchResidues), per-level key table MKBGVLeveledKeysResidues, and a total native \
    DAG evaluator reusing BGV.BGVLeveledGate, BGV.BGVCircuitResidues, and BGV.compileBGVCircuit \
    from CslibFrontier/Crypto/Computational/RLWE/BGV/LeveledNative.lean, \
    RLWE.bgvModSwitchPolyResidues from \
    CslibFrontier/Crypto/Computational/RLWE/RNSArithmetic/Native.lean, MKCtResidues and \
    mkBGVMulResidues from CslibFrontier/Crypto/Computational/RLWE/MultiKey/Native.lean, and \
    mkPartialsZip and mkBGVDecryptResidues from \
    CslibFrontier/Crypto/Computational/RLWE/MultiKey/OpsNative.lean. mkBGVModSwitchResidues_eq \
    assumes d ≠ 0 → 2 < q' → 0 < q and d ≠ 0 → t ≠ 1 → t ≠ 2 → 2 < q → 0 < q' (holding \
    unconditionally when d = 0 or q' = 1, at q = 0 when q' ≤ 2, and at q' = 0 when t ∈ {1, 2} or \
    q ≤ 2). mkBGVMulModSwitchResidues_eq assumes d ≠ 0 → q' ≠ 1 → (n ≠ 0 ∨ 1 < d ∨ 2 < q') → \
    0 < q and d ≠ 0 → t ≠ 1 → t ≠ 2 → 2 < q → 0 < q' (holding unconditionally when d = 0 or \
    q' = 1, at q = 0 when n = 0, d = 1, and q' ≤ 2, and at q' = 0 when t ∈ {1, 2} or q ≤ 2). \
    Gates with tag ≥ 3, d = 0, qLvl = 0, or qHi = 0 on \
    tags 1/2 fall back to the zero ciphertext derived from (keys.rks.getD 0 []).length, and \
    out-of-range wire and level reads default to that zero ciphertext and 0 or []. The three \
    standalone gate laws mkBGVEvalGateResidues_add_eq (d ≠ 0 → ℓ ≤ L), \
    mkBGVEvalGateResidues_mulModSwitch_eq (d ≠ 0 → ℓ < L), and \
    mkBGVEvalGateResidues_modSwitch_eq (d ≠ 0 → ℓ < L) cover arbitrary wire-sharing DAG traces \
    (unconditional at d = 0, operand hypotheses guarded on d ≠ 0 →). \
    mkBGVEvalCircuitResidues_compile_eq and mkBGVEvalCircuitDecryptResidues_compile_eq cover \
    compiled tree circuits under d ≠ 0 → c.AllInputsLt nIn (unconditional at d = 0), reducing \
    every party share in s_keys modulo keys.qs.getD outLvl 0 and truncating mkPartialsZip to \
    the shortest of (ctOut.masks, sMod, e_sm). mkBGVEvalCircuitDecryptResidues_compile_eq_plain \
    assumes BGV.LeveledParams d t L plus d ≠ 0 → bounds on s, ValidMKRelinKeys, \
    ValidMKFreshInputs, mkBGVSatisfiesChain, bounds on e_sm, \
    2 * (A * B + t * n * B_sm) < P.q 0, c.maxAddFactor ≤ A, and c.AllInputsLt nIn, chaining \
    directly to Cslib.Crypto.RLWE.MultiKey.mkBGVLeveledEval_correct_of_chain in \
    CslibFrontier/Crypto/Computational/RLWE/MultiKey/BGV.lean. Does not claim sampling, NTT \
    optimization, smudging simulation realization, or computational security."

register_result "multikey-bgv-native-polytime" where
  title := "Native multi-key leveled BGV evaluator (polynomial-time witnesses)"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    computableInPolyTime_mkBGVModSwitchResidues,
    computableInPolyTime_mkBGVMulModSwitchResidues,
    computableInPolyTime_mkBGVEvalGateResidues,
    computableInPolyTime_mkBGVEvalTraceResidues,
    computableInPolyTime_mkBGVEvalCircuitResidues,
    computableInPolyTime_mkBGVEvalCircuitDecryptResidues
  ]
  review := .recorded
  scope := "Original library formulation (original := true, sources := [], no claim of historical \
    novelty, background references cited in the defining module are context only). Covers \
    CslibFrontier/Crypto/Computational/RLWE/MultiKey/BGVNative.lean, providing unconditional \
    uniform ComputableInPolyTime multi-tape Turing machine witnesses for all six native multi-key \
    BGV operations (semantic equivalences registered in multikey-bgv-native-equiv). \
    computableInPolyTime_mkBGVModSwitchResidues uses binary encodings exclusively (no degree \
    parameter). On the remaining five certificates, only ring degree d uses unary encUnary. \
    Party count n is derived from (keys.rks.getD 0 []).length and list lengths, and plaintext \
    modulus t, level moduli qs, gadget parameters bs and ksLens, CRS vectors aPrimes, \
    relinearization keys rks, signed secret shares s_keys, smudging errors e_sm, ciphertexts, \
    circuit records (gates and outWire), gate operands (lhs, rhs), and level indices (lvl, \
    outLvl) all use binary encodings. Does not claim sampling, NTT optimization, smudging \
    simulation realization, or computational security."

end
