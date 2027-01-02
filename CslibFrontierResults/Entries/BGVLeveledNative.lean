/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Computational.RLWE.BGV.LeveledNative

/-!
# Collected results: Native polytime leveled BGV circuit evaluator
-/

section
open Cslib.Crypto.RLWE.BGV

register_result "bgv-leveled-native-equiv" where
  title := "Native leveled BGV circuit evaluator (semantic and plaintext equivalences)"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    bgvEvalGateResidues_add_eq,
    bgvEvalGateResidues_mulModSwitch_eq,
    bgvEvalGateResidues_modSwitch_eq,
    bgvEvalCircuitResidues_compile_eq,
    bgvEvalCircuitDecryptResidues_compile_eq,
    bgvEvalCircuitDecryptResidues_compile_eq_plain,
    bgvEncryptEvalDecryptResidues_compile_eq_plain
  ]
  review := .recorded
  scope := "Original library formulation (original := true, sources := [], no claim of historical \
    novelty, background references cited in the defining module are context only). Covers \
    CslibFrontier/Crypto/Computational/RLWE/BGV/LeveledNative.lean. Provides a total native \
    residue-list DAG evaluator (tags 0 = add, 1 = mulModSwitch, 2 = modSwitch, while tag ≥ 3, \
    d = 0, qLvl = 0, or qHi = 0 on level-dropping tags 1/2 fall back to \
    (List.replicate d 0, List.replicate d 0)), named circuit record BGVCircuitResidues, \
    canonical post-order compiler compileBGVCircuit, per-gate DAG exactness theorems \
    bgvEvalGateResidues_add_eq (d ≠ 0 → ℓ ≤ L), bgvEvalGateResidues_mulModSwitch_eq \
    (d ≠ 0 → ℓ < L), and bgvEvalGateResidues_modSwitch_eq (d ≠ 0 → ℓ < L) (all holding \
    unconditionally at d = 0 on any trace, with operand hypotheses guarded on d ≠ 0 →), and \
    exact circuit equivalences reusing BGV.Native and KeySwitch.Native. \
    bgvEvalCircuitResidues_compile_eq and \
    bgvEvalCircuitDecryptResidues_compile_eq assume d ≠ 0 → c.AllInputsLt n (holding \
    unconditionally at d = 0) and reduce s_int modulo keys.qs.getD ℓ 0. \
    bgvEvalCircuitDecryptResidues_compile_eq_plain assumes LeveledParams d t L (2 ≤ t, positive \
    monotone congruent moduli, decomposition coverage) plus d ≠ 0 → bounds on s_int, \
    ValidRelinKeys, ValidFreshInputs, SatisfiesChain A B, 2 * (A * B) < q 0, c.maxAddFactor ≤ A, \
    and c.AllInputsLt n, chaining directly to BGV.leveledEval_correct_of_chain. \
    bgvEncryptEvalDecryptResidues_compile_eq_plain replaces ValidFreshInputs with fresh error \
    bound d ≠ 0 → ∀ i < n, ∀ j : Fin d, |(errs i).coeffs j| ≤ B_e and \
    d ≠ 0 → t / 2 + t * B_e ≤ P.freshBd, zipping (msgs, masks, errs) pairwise (truncating to \
    the shortest list when lengths differ), encrypting at top level L, and decrypting at level 0. \
    Does not claim sampling, NTT optimization, or computational security."

register_result "bgv-leveled-native-polytime" where
  title := "Native leveled BGV circuit evaluator (polynomial-time witnesses)"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    computableInPolyTime_bgvEvalGateResidues,
    computableInPolyTime_bgvEvalTraceResidues,
    computableInPolyTime_bgvEvalCircuitResidues,
    computableInPolyTime_bgvEvalCircuitDecryptResidues,
    computableInPolyTime_bgvEncryptEvalDecryptResidues
  ]
  review := .recorded
  scope := "Original library formulation (original := true, sources := [], no claim of historical \
    novelty, background references cited in the defining module are context only). Covers \
    CslibFrontier/Crypto/Computational/RLWE/BGV/LeveledNative.lean, providing unconditional \
    uniform ComputableInPolyTime multi-tape Turing machine witnesses for all five native leveled \
    BGV DAG/circuit evaluation operations (semantic equivalences registered in \
    bgv-leveled-native-equiv). On all five certificates, only ring degree d uses unary encUnary. \
    Plaintext modulus t, level moduli qs, gadget parameters bs and ksLens, relinearization keys \
    rlks, signed integer secret key s_key, masks, errors, plaintexts, circuit records (gates and \
    outWire), gate operands (lhs, rhs), and level indices (topLvl, outLvl, lvl) use binary \
    encodings. Does not claim sampling, NTT optimization, or computational security."

end
