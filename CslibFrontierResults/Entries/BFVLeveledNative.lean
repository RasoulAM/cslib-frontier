/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Computational.RLWE.BFV.LeveledNative

/-!
# Collected results: native polynomial-time leveled BFV DAG circuit evaluation
-/

section
open Cslib.Crypto.RLWE.BFV

register_result "bfv-leveled-native-equiv" where
  title := "Exact semantic equivalence and plaintext recovery for native leveled BFV DAG \
    circuit evaluation"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    bfvEvalGateResidues_eq,
    bfvEvalTraceResidues_eq,
    bfvEvalCircuitResidues_eq,
    bfvEvalCircuitDecryptResidues_eq,
    bfvEvalCircuitDecryptResidues_eq_plain,
    bfvEncryptEvalDecryptCircuitResidues_eq_plain
  ]
  review := .recorded
  scope := "Original formalization (original := true, sources := [], background references \
    Brakerski2012 and FanVercauteren2012 are cited in the defining module as background context \
    only). Covers CslibFrontier/Crypto/Computational/RLWE/BFV/LeveledNative.lean realizing \
    CslibFrontier/Crypto/Computational/RLWE/BFV/Leveled.lean over arbitrary topologically ordered \
    multi-output shared DAG circuits (addition, relinearized multiplication, lifted plaintext \
    constants, and Galois automorphisms with key-switching), reusing \
    CslibFrontier/Crypto/Computational/RLWE/BFV/Native.lean, \
    CslibFrontier/Crypto/Computational/RLWE/KeySwitch/Native.lean, and \
    Cslib.Circuits.Wire.toNat from CslibFrontier/Computability/Circuit/WireNumber.lean. \
    Agreement guards: \
    bfvEvalGateResidues_eq assumes \
    d ≠ 0 → (line.op = .arith .add ∨ ∃ j, line.op = .automorph j) → 0 < q. \
    bfvEvalTraceResidues_eq assumes \
    d ≠ 0 → (∃ k : Fin g, (p.lines k).op = .arith .add ∨ ∃ j, (p.lines k).op = .automorph j) → \
    0 < q. bfvEvalCircuitResidues_eq assumes \
    d ≠ 0 → o ≠ 0 → (∃ k : Fin c.size, (c.program.lines k).op = .arith .add ∨ \
    ∃ j, (c.program.lines k).op = .automorph j) → 0 < q. bfvEvalCircuitDecryptResidues_eq is \
    unconditional for all parameters (including d = 0, q = 0, q = 1, t = 0, t = 1, m = 0, g = 0, \
    o = 0, and n = 0). bfvEvalCircuitDecryptResidues_eq_plain and \
    bfvEncryptEvalDecryptCircuitResidues_eq_plain chain BFV.decrypt_circuit_eval under \
    o ≠ 0 → d ≠ 0 → t ≠ 0 and o ≠ 0 → d ≠ 0 → t ≠ 1 → guarding P.ValidKeys, noise bounds, and \
    the per-output decryption guard ∀ j : Fin o, 2 * (t * c.eval (noiseInterpretation P) B j + \
    (q % t) * (t - 1)) < q. At q = 0, bfvEvalGateResidues returns the length-d zero ciphertext. \
    No key generation, noise sampling, RNS/NTT optimizations, bootstrapping, or security \
    reductions are claimed here."

register_result "bfv-leveled-native-polytime" where
  title := "Uniform polynomial-time Turing machine certificates for native leveled BFV DAG \
    circuit evaluation"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    computableInPolyTime_bfvEvalGateResidues,
    computableInPolyTime_bfvEvalTraceResidues,
    computableInPolyTime_bfvEvalCircuitResidues,
    computableInPolyTime_bfvEvalCircuitDecryptResidues,
    computableInPolyTime_bfvEncryptEvalDecryptCircuitResidues
  ]
  review := .recorded
  scope := "Original formalization (original := true, sources := [], background references \
    Brakerski2012 and FanVercauteren2012 are cited in the defining module as background context \
    only). Covers CslibFrontier/Crypto/Computational/RLWE/BFV/LeveledNative.lean. All five \
    @[fun_prop] Turing.MultiTapeTM.ComputableInPolyTime certificates are unconditional and keep \
    only ring degree d in unary (encUnary). Plaintext modulus t, ciphertext modulus q, gadget \
    parameters b and ksLen, relinearization and automorphism keys (BFVLeveledEvalKeysResidues), \
    circuit gates and output indices (BFVCircuitResidues), input ciphertexts, secret key, \
    encryption masks, signed noise vectors, and plaintext residue lists all use binary encodings \
    (encNat / encIntBin via enc_structure). Running time is polynomial in d and the binary \
    encoded lengths of all remaining inputs."

end
