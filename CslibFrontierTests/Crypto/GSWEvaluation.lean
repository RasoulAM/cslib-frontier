/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

import CslibFrontier.Computability.Circuit.Boolean.Layered.Compile.Correctness
import CslibFrontier.Computability.Circuit.Boolean.Layered.Compile.Size
import CslibFrontier.Computability.Circuit.Boolean.Modular.InnerProduct.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Crypto.Computational.Homomorphic.GSW.FullyHomomorphic
import CslibFrontier.Probability.PMF.Uniform

/-!
# GSW Homomorphic Encryption Tests (Decryption, Native, Sampling, Evaluation, Circuits, Parameters)

Consolidated concrete and boundary regression tests for GSW decryption, serialized LWE/GSW
operations, centered-binomial and binary sampling, circuit evaluation, decryption circuits,
and parameter families.
-/

section

namespace CslibFrontierTests.GSWDecryption

open Cslib.Crypto Cslib.Crypto.Homomorphic.GSW

private def rawCiphertext (w : ℕ) (a b : ZMod (2 ^ w)) : Ciphertext 1 w :=
  ⟨fun _ j => (if j.1 = 0 then a else b).val.testBit j.2.val⟩

-- The selected row's recomposed entries are the chosen a,b, so its phase is a-b*t.
example : ([0, 1, 2, 3, 4, 5, 6, 7] : List (ZMod (2 ^ 3))).map
    (fun a => (decryptionPhase (fun _ => 0) (rawCiphertext 3 a 0) (0, 2)).val) =
      [0, 1, 2, 3, 4, 5, 6, 7] := by
  decide +kernel

example : ([0, 1, 2, 3, 4, 5, 6, 7] : List (ZMod (2 ^ 3))).map
    (fun a => decrypt (fun _ => 0) (rawCiphertext 3 a 0)) =
      [false, false, true, true, true, true, false, false] := by
  decide +kernel

-- The raw signed products -1 and -5 wrap to 7 and 3 modulo 8.
example : ([1, 5] : List (ZMod (2 ^ 3))).map
    (fun b => ((decryptionPhase (fun _ => 1) (rawCiphertext 3 0 b) (0, 2)).val,
      decrypt (fun _ => 1) (rawCiphertext 3 0 b))) = [(7, false), (3, true)] := by
  decide +kernel

example : ([0, 1] : List (ZMod (2 ^ 1))).map
    (fun a => decrypt (fun _ => 0) (rawCiphertext 1 a 0)) = [false, true] := by
  decide +kernel

example : decrypt (fun _ => 0) (rawCiphertext 0 0 0) = false := by
  decide +kernel

-- The row identity applies after separate total decoding of arbitrary input words.
example :
    decrypt (LWE.decodeSecret 1 3 [true, false, true])
      (decodeCiphertext 1 3 [false, true, true]) =
      LWE.decode 3 (decryptionPhase (LWE.decodeSecret 1 3 [true, false, true])
        (decodeCiphertext 1 3 [false, true, true]) (0, ⟨3 - 1, by omega⟩)) :=
  decrypt_eq_decode_decryptionPhase (by decide) _ _

-- At the lower boundary the two top bits differ; at the upper boundary they agree.
example : ((2 : ZMod (2 ^ 3)).val.testBit 2 ^^ (2 : ZMod (2 ^ 3)).val.testBit 1) = true ∧
    ((6 : ZMod (2 ^ 3)).val.testBit 2 ^^ (6 : ZMod (2 ^ 3)).val.testBit 1) = false := by
  decide +kernel

end CslibFrontierTests.GSWDecryption

end

section

namespace CslibFrontierTests.GSWNative

open Cslib Cslib.Probability Cslib.Crypto Cslib.Crypto.Homomorphic.GSW
open Turing.MultiTapeTM

example : BitString.lowBits 4 5 = [true, false, true, false] ∧
    BitString.lowBits 2 5 = [true, false] := by decide +kernel

-- Row order and low-order-first digits are checked independently of the roundtrip theorem.
private def smallMatrix : _root_.Matrix (Fin 2) (Fin 2) (ZMod (2 ^ 3)) :=
  fun i j => ((2 * i.val + j.val + 1 : ℕ) : ZMod (2 ^ 3))

example : Cslib.Matrix.toBinary smallMatrix =
    [true, false, false, false, true, false, true, true, false, false, false, true] := by
  decide +kernel

-- Binary representatives exceeding the modulus normalize before encoding.
example : LWE.secretSerialized 1 6 [69, 99] = [true, false, true, false, false, false] := by
  decide +kernel

-- The leading public residue is 3*5-16 = -1, hence 63 modulo64.
example : LWE.publicMatrixSerialized 1 1 6
    { secret := [5], publicPart := [[3]], error := [-16] } =
    [true, true, true, true, true, true, true, true, false, false, false, false] := by
  decide +kernel

-- Missing numeric entries are zero; excess rows/errors are ignored.
private def ragged : LWE.SerializedKeyInputs :=
  { secret := [3], publicPart := [[2, 5], [], [99]], error := [-1, 66, 42] }

example :
    Cslib.Matrix.binaryEntry 3 3 (LWE.publicMatrixSerialized 2 2 3 ragged) 0 0 = 5 ∧
    Cslib.Matrix.binaryEntry 3 3 (LWE.publicMatrixSerialized 2 2 3 ragged) 0 1 = 2 ∧
    Cslib.Matrix.binaryEntry 3 3 (LWE.publicMatrixSerialized 2 2 3 ragged) 0 2 = 5 ∧
    Cslib.Matrix.binaryEntry 3 3 (LWE.publicMatrixSerialized 2 2 3 ragged) 1 0 = 2 ∧
    (LWE.publicMatrixSerialized 2 2 3 ragged).length = 18 := by
  decide +kernel

-- A short public word decodes to [5,0]. Only the first coin is present and true.
example : encryptWithCoinsSerialized 1 1 3 [true, false, true, false] false [[[true]]] =
    [true, false, true, false, false, false] ++ List.replicate 30 false := by
  decide +kernel

-- No public rows: encrypting true still constructs the full identity ciphertext.
example : encryptWithCoinsSerialized 1 0 2 [] true [] =
    [true, false, false, false, false, true, false, false,
      false, false, true, false, false, false, false, true] := by
  decide +kernel

example : LWE.publicMatrixSerialized 0 1 3 { secret := [], publicPart := [[]], error := [-1] } =
    [true, true, true] := by
  decide +kernel

example (n m : ℕ) (inputs : LWE.SerializedKeyInputs) (publicWord : List Bool) (message : Bool)
    (coins : SerializedCoins) :
    LWE.publicMatrixSerialized n m 0 inputs = [] ∧
      encryptWithCoinsSerialized n m 0 publicWord message coins = [] := by
  constructor
  · apply List.eq_nil_of_length_eq_zero
    rw [LWE.length_publicMatrixSerialized, Nat.mul_zero]
  · apply List.eq_nil_of_length_eq_zero
    rw [length_encryptWithCoinsSerialized, Nat.mul_zero]
    rfl

example : LWE.publicMatrixSerialized 0 0 4 ragged = [] := rfl

private def keyInputs : LWE.KeyInputs 1 1 6 :=
  ⟨fun _ => 5, fun _ _ => 3, fun _ => 1⟩

private def keys :=
  (LWE.publicMatrixInt keyInputs.publicPart keyInputs.secret keyInputs.error, keyInputs.secret)

private def coins : _root_.Matrix (Fin 2 × Fin 6) (Fin 1) Bool := fun _ _ => true

private def wordKeys : List Bool × List Bool :=
  (LWE.publicMatrixSerialized 1 1 6 (LWE.serializeKeyInputs keyInputs),
    LWE.secretSerialized 1 6 (LWE.serializeKeyInputs keyInputs).secret)

private theorem wordKeys_eq :
    wordKeys = (LWE.serializePublicMatrix keys.1, LWE.serializeSecret keys.2) := by
  simp [wordKeys, keys, LWE.publicMatrixSerialized_serializeKeyInputs,
    LWE.secretSerialized_serializeKeyInputs]

private def wordCipher (message : Bool) : List Bool :=
  encryptWithCoinsSerialized 1 1 6 wordKeys.1 message (serializeCoins coins)

private theorem wordCipher_eq (message : Bool) :
    wordCipher message = serializeCiphertext (encryptWithCoins keys.1 message coins) := by
  rw [wordCipher, wordKeys_eq, encryptWithCoinsSerialized_serialize]

-- This fixture is actually supported by the sampler, with nonzero signed error.
private theorem keys_supported : keys ∈ (ProbComp.eval (LWE.keyGen 1 1 6 1)).support := by
  simp only [LWE.keyGen, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.mem_support_bind_iff, PMF.mem_support_pure_iff]
  refine ⟨keyInputs, ?_, by decide +kernel⟩
  rw [LWE.mem_support_sampleKeyInputs_iff]
  decide +kernel

example : wordKeys ∈ (ProbComp.eval (LWE.keyGenSerialized 1 1 6 1)).support := by
  rw [wordKeys_eq, LWE.eval_keyGenSerialized, PMF.mem_support_map_iff]
  exact ⟨keys, keys_supported, rfl⟩

example (message : Bool) :
    wordCipher message ∈ (ProbComp.eval (encryptSerialized 1 1 6 wordKeys.1 message)).support := by
  have hne : keys.1 ≠ 0 := by decide +kernel
  simp only [wordCipher_eq, wordKeys_eq, eval_encryptSerialized_serializePublicMatrix, hne,
    ↓reduceIte, PMF.mem_support_map_iff]
  exact ⟨encryptWithCoins keys.1 message coins,
    (mem_support_encrypt_iff _ _ _).mpr ⟨coins, rfl⟩, rfl⟩

example (message : Bool) : decrypt (LWE.decodeSecret 1 6 wordKeys.2)
    (decodeCiphertext 1 6 (wordCipher message)) = message := by
  rw [wordCipher_eq, wordKeys_eq, LWE.decode_serializeSecret, decode_serializeCiphertext]
  exact decrypt_encryptWithCoins (bound := 1) keyInputs.publicPart keyInputs.secret keyInputs.error
    message coins (by decide) (by decide +kernel) (by decide)

-- Arbitrary malformed coins are also part of the deterministic input encoding.
example : ComputableInPolyTime
    (fun p : ℕ × (List Bool × (Bool × SerializedCoins)) =>
      encryptWithCoinsSerialized p.1 p.1 (p.1 + 1) p.2.1 p.2.2.1 p.2.2.2)
    (encProd encUnary (encProd encBits (encProd encBool encSerializedCoins))) encBits :=
  computableInPolyTime_encryptWithCoinsSerialized
    (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)

-- The joint client preserves the sampled keys while encrypting under the generated public key.
example : IsPPTOn (encProd encUnary encBool) (encProd (encProd encBits encBits) encBits)
    (fun p => do
      let keys ← LWE.keyGenSerialized p.1 p.1 (p.1 + 1) p.1
      let ciphertext ← encryptSerialized p.1 p.1 (p.1 + 1) keys.1 p.2
      return (keys, ciphertext)) := by
  ppt

end CslibFrontierTests.GSWNative

end

namespace CslibFrontierTests.Crypto.Merged.GSWSampling

namespace CslibFrontierTests.GSWSampling

open Cslib Cslib.ProbComp Cslib.Probability Cslib.Crypto Cslib.Crypto.Homomorphic.GSW
open Turing.MultiTapeTM

-- The smallest nontrivial noise law has masses 1/4, 1/2 and 1/4.
example : (ProbComp.eval (sampleCenteredBinomial 1)) (-1) = 1 / 4 ∧
    (ProbComp.eval (sampleCenteredBinomial 1)) 0 = 1 / 2 ∧
    (ProbComp.eval (sampleCenteredBinomial 1)) 1 = 1 / 4 := by
  simp only [sampleCenteredBinomial, OracleComp.countTrue, OracleComp.replicate_succ,
    OracleComp.replicate_zero, map_pure]
  norm_num [ProbComp.eval_bind, ProbComp.eval_map, PMF.bind_apply, PMF.pure_apply,
    PMF.map_apply, tsum_fintype]
  have hquarter : (2 : ENNReal)⁻¹ * 2⁻¹ = 4⁻¹ := by
    rw [← ENNReal.mul_inv (by simp) (by simp)]
    norm_num
  exact ⟨hquarter, by rw [← add_mul, ENNReal.inv_two_add_inv_two, one_mul], hquarter⟩

example : (-3 : ℤ) ∈ (ProbComp.eval (sampleCenteredBinomial 3)).support ∧
    (3 : ℤ) ∈ (ProbComp.eval (sampleCenteredBinomial 3)).support ∧
    (4 : ℤ) ∉ (ProbComp.eval (sampleCenteredBinomial 3)).support := by
  norm_num only [mem_support_sampleCenteredBinomial_iff, Int.natAbs_neg, Int.natAbs_natCast]
  decide

example : ProbComp.eval (sampleCenteredBinomial 0) = pure 0 := by simp

example : (3 : ℕ) ∈ (ProbComp.eval (sampleBinaryNat 2)).support ∧
    (4 : ℕ) ∉ (ProbComp.eval (sampleBinaryNat 2)).support := by
  norm_num only [mem_support_sampleBinaryNat_iff]
  decide

example : ProbComp.eval (LWE.sampleResidue 0) = pure 0 := by
  simp [LWE.sampleResidue]

private def keyInputs : LWE.KeyInputs 1 1 6 :=
  ⟨fun _ => 5, fun _ _ => 3, fun _ => 1⟩

private def keys : Matrix (Fin 1) (Fin 2) (ZMod (2 ^ 6)) × (Fin 1 → ZMod (2 ^ 6)) :=
  (LWE.publicMatrixInt keyInputs.publicPart keyInputs.secret keyInputs.error, keyInputs.secret)

private def coins : Matrix (Fin 2 × Fin 6) (Fin 1) Bool := fun _ _ => true

private def ciphertext (μ : Bool) : Ciphertext 1 6 := encryptWithCoins keys.1 μ coins

private theorem keyInputs_supported :
    keyInputs ∈ (ProbComp.eval (LWE.sampleKeyInputs 1 1 6 1)).support := by
  rw [LWE.mem_support_sampleKeyInputs_iff]
  decide +kernel

private theorem keys_supported : keys ∈ (ProbComp.eval (LWE.keyGen 1 1 6 1)).support := by
  simp only [LWE.keyGen, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.mem_support_bind_iff, PMF.mem_support_pure_iff]
  exact ⟨keyInputs, keyInputs_supported, by decide +kernel⟩

private theorem ciphertext_supported (μ : Bool) :
    ciphertext μ ∈ (ProbComp.eval (encrypt keys.1 μ)).support :=
  (mem_support_encrypt_iff _ _ _).mpr ⟨coins, rfl⟩

-- Both actual sampled messages decrypt correctly, with positive noise width and nonzero error.
example (μ : Bool) : decrypt keys.2 (ciphertext μ) = μ :=
  keyGen_encrypt_correct (by decide) (by decide) (by decide) keys_supported μ
    (ciphertext_supported μ)

-- The same generated key satisfies the stronger NAND margin: 4*(1+12)*1 < 64.
example (μ₁ μ₂ : Bool) :
    decrypt keys.2 (nand (ciphertext μ₁) (ciphertext μ₂)) = !(μ₁ && μ₂) :=
  keyGen_nand_correct (by decide) (by decide) (by decide) keys_supported μ₁ μ₂
    (ciphertext_supported μ₁) (ciphertext_supported μ₂)

-- The opposite signed endpoint is also an actual key-generation input.
example : (LWE.KeyInputs.mk (fun _ : Fin 1 => (5 : ZMod (2 ^ 6))) (fun _ _ => 3)
    (fun _ : Fin 1 => (-1 : ℤ))) ∈ (ProbComp.eval (LWE.sampleKeyInputs 1 1 6 1)).support := by
  rw [LWE.mem_support_sampleKeyInputs_iff]
  decide +kernel

example : (LWE.KeyInputs.mk (fun _ : Fin 1 => (5 : ZMod (2 ^ 6))) (fun _ _ => 3)
    (fun _ : Fin 1 => (2 : ℤ))) ∉ (ProbComp.eval (LWE.sampleKeyInputs 1 1 6 1)).support := by
  rw [LWE.mem_support_sampleKeyInputs_iff]
  decide +kernel

-- Empty vectors and zero-width matrices have their full, singleton typed support.
example (inputs : LWE.KeyInputs 0 0 0) :
    inputs ∈ (ProbComp.eval (LWE.sampleKeyInputs 0 0 0 0)).support := by
  simp only [LWE.mem_support_sampleKeyInputs_iff, Fin.forall_fin_zero]

example (R : Matrix (Fin 1 × Fin 0) (Fin 0) Bool) :
    R ∈ (ProbComp.eval (sampleCoins 0 0 0)).support := by
  rw [eval_sampleCoins]
  exact PMF.mem_support_uniformOfFintype R

-- The complete secret/public/ciphertext law is supplied by exactly 26 independent bits.
example (μ : Bool) :
    ∃ evaluate : List Bool →
        ((Matrix (Fin 1) (Fin 2) (ZMod (2 ^ 6)) × (Fin 1 → ZMod (2 ^ 6))) × Ciphertext 1 6),
      ProbComp.eval (do
        let keys ← LWE.keyGen 1 1 6 1
        let ciphertext ← encrypt keys.1 μ
        return (keys, ciphertext)) = (BitString.uniformList 26).map evaluate :=
  exists_uniform_seed_keyGen_encrypt 1 1 6 1 μ

-- These certificates grow with unary width and retain binary numeric outputs.
example : IsPPTOn encUnary (encProd encNat encIntBin)
    (fun width => do
      let a ← sampleBinaryNat width
      (a, ·) <$> sampleCenteredBinomial width) :=
  isPPTOn_sampleBinaryNat.bind_with
    ((isPPTOn_sampleCenteredBinomial.preprocess (by fun_prop)).map_with (by fun_prop))

example : LWE.serializeKeyInputs keyInputs =
    { secret := [5], publicPart := [[3]], error := [1] } := by decide +kernel

-- The total decoder reduces representatives, crops excess entries and pads missing entries.
example : ((LWE.decodeKeyInputs 1 1 6
      { secret := [69, 7], publicPart := [[67, 8], [9]], error := [1, 2] }).secret 0).val = 5 ∧
    ((LWE.decodeKeyInputs 1 1 6
      { secret := [69, 7], publicPart := [[67, 8], [9]], error := [1, 2] }).publicPart
        0 0).val = 3 ∧
    (LWE.decodeKeyInputs 1 1 6 { secret := [], publicPart := [], error := [] }).error 0 = 0 := by
  decide +kernel

example : decodeCoins 1 1 6 [[[true]]] (0, 0) 0 = true ∧
    decodeCoins 1 1 6 [[[true]]] (0, 1) 0 = false ∧
    decodeCoins 1 1 6 [[[true]]] (1, 0) 0 = false := by
  decide +kernel

section Unopened

open Cslib.Crypto.LWE (SerializedKeyInputs encSerializedKeyInputs)

example : Turing.MultiTapeTM.ComputableInPolyTime
    (fun inputs : SerializedKeyInputs =>
      ({ secret := inputs.secret, publicPart := inputs.publicPart,
         error := inputs.error } : SerializedKeyInputs))
    encSerializedKeyInputs encSerializedKeyInputs := by
  fun_prop

end Unopened

end CslibFrontierTests.GSWSampling

namespace CslibFrontierTests.GSWSamplingUnopened

example : Turing.MultiTapeTM.ComputableInPolyTime
    (fun inputs : Cslib.Crypto.LWE.SerializedKeyInputs =>
      ({ secret := inputs.secret, publicPart := inputs.publicPart,
         error := inputs.error } : Cslib.Crypto.LWE.SerializedKeyInputs))
    Cslib.Crypto.LWE.encSerializedKeyInputs Cslib.Crypto.LWE.encSerializedKeyInputs := by
  fun_prop

end CslibFrontierTests.GSWSamplingUnopened

end CslibFrontierTests.Crypto.Merged.GSWSampling

section

namespace CslibFrontierTests.GSWEvaluation

open Cslib Cslib.Probability Cslib.Crypto Cslib.Crypto.Homomorphic.GSW
open Turing.MultiTapeTM

example (n : ℕ) (secret ciphertext left right : List Bool) :
    decryptSerialized n 0 secret ciphertext = false ∧ nandSerialized n 0 left right = [] := by
  constructor
  · simp [decryptSerialized]
  · apply List.eq_nil_of_length_eq_zero
    simp

-- Width one is not the width-zero convention: either plaintext can be recovered.
example : decryptSerialized 0 1 [] [true] = true ∧
    decryptSerialized 0 1 [] [] = false := by decide +kernel

private def phaseWord (value : ℕ) : List Bool := List.replicate 6 false ++ BitString.lowBits 3 value

-- Both half-open endpoints are tested through the actual raw-word program.
example : decryptSerialized 0 3 [] (phaseWord 1) = false ∧
    decryptSerialized 0 3 [] (phaseWord 2) = true ∧
    decryptSerialized 0 3 [] (phaseWord 5) = true ∧
    decryptSerialized 0 3 [] (phaseWord 6) = false := by decide +kernel

-- The selected row is [0,2], secret is 1: signed subtraction gives -2 mod4 = 2.
private def negativePhase : List Bool := [false, false, false, false, false, false, false, true]

example : decryptResidue 1 2 [true] negativePhase = 2 ∧
    decryptSerialized 1 2 [true] negativePhase = true := by decide +kernel

-- Missing secret/ciphertext bits are zero; bits beyond the declared widths are ignored.
example : decryptSerialized 1 2 [true] negativePhase =
      decryptSerialized 1 2 [true, false] (negativePhase ++ List.replicate 8 false) ∧
    decryptSerialized 1 2 [true, false, true, true]
      (negativePhase ++ List.replicate 8 false ++ [true, true]) = true := by decide +kernel

private def leftWord : List Bool := [true, true, false, false]
private def rightWord : List Bool := [true, false, true, false]

-- The forward product contains a count of 2. The reverse product is different; both have
-- negative entries before modular reduction, so parity or truncated subtraction is detected.
example : nandSerialized 0 2 leftWord rightWord = [true, true, false, true] ∧
    nandSerialized 0 2 rightWord leftWord = [false, true, true, true] := by decide +kernel

-- Off-diagonal gadget zero minus one must wrap to 3, not truncate to zero.
example : nandEntry 1 2 [true] [false, false, true] 0 0 1 = 3 := by decide +kernel

example : nandSerialized 0 2 [true] [true] = [false, false, false, true] ∧
    nandSerialized 0 2 (leftWord ++ [true, false, true]) (rightWord ++ [true, true]) =
      nandSerialized 0 2 leftWord rightWord := by decide +kernel

private def keyInputs : LWE.KeyInputs 1 1 6 :=
  ⟨fun _ => 5, fun _ _ => 3, fun _ => 1⟩

private def typedKeys :=
  (LWE.publicMatrixInt keyInputs.publicPart keyInputs.secret keyInputs.error, keyInputs.secret)

private def wordKeys : List Bool × List Bool :=
  (LWE.serializePublicMatrix typedKeys.1, LWE.serializeSecret typedKeys.2)

private def coins : _root_.Matrix (Fin 2 × Fin 6) (Fin 1) Bool := fun _ _ => true

private def wordCipher (message : Bool) : List Bool :=
  encryptWithCoinsSerialized 1 1 6 wordKeys.1 message (serializeCoins coins)

private theorem keys_supported :
    wordKeys ∈ (ProbComp.eval (LWE.keyGenSerialized 1 1 6 1)).support := by
  rw [LWE.eval_keyGenSerialized, PMF.mem_support_map_iff]
  refine ⟨typedKeys, ?_, rfl⟩
  simp only [LWE.keyGen, ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
    PMF.mem_support_pure_iff]
  refine ⟨keyInputs, ?_, by decide +kernel⟩
  rw [LWE.mem_support_sampleKeyInputs_iff]
  decide +kernel

private theorem cipher_supported (message : Bool) :
    wordCipher message ∈ (ProbComp.eval (encryptSerialized 1 1 6 wordKeys.1 message)).support := by
  have hne : typedKeys.1 ≠ 0 := by decide +kernel
  rw [show wordKeys.1 = LWE.serializePublicMatrix typedKeys.1 from rfl]
  simp only [eval_encryptSerialized_serializePublicMatrix, hne, ↓reduceIte,
    PMF.mem_support_map_iff]
  refine ⟨encryptWithCoins typedKeys.1 message coins, ?_, ?_⟩
  · exact (mem_support_encrypt_iff _ _ _).mpr ⟨coins, rfl⟩
  · exact (encryptWithCoinsSerialized_serialize typedKeys.1 message coins).symm

-- This supported key/coin fixture checks both messages and the entire Boolean NAND table.
example (message : Bool) : decryptSerialized 1 6 wordKeys.2 (wordCipher message) = message :=
  keyGenSerialized_encrypt_correct (by decide) (by decide) (by decide) (by decide) keys_supported
    message (cipher_supported message)

example (left right : Bool) :
    decryptSerialized 1 6 wordKeys.2 (nandSerialized 1 6 (wordCipher left) (wordCipher right)) =
      !(left && right) :=
  keyGenSerialized_nand_correct (by decide) (by decide) (by decide) (by decide) keys_supported
    left right (cipher_supported left) (cipher_supported right)

-- Both dimensions and both entire raw words vary with the input.
example : ComputableInPolyTime
    (fun p : ℕ × ℕ × List Bool × List Bool => decryptSerialized p.1 p.2.1 p.2.2.1 p.2.2.2)
    (encProd encUnary (encProd encUnary (encProd encBits encBits))) encBool := by fun_prop

example : ComputableInPolyTime
    (fun p : ℕ × ℕ × List Bool × List Bool => nandSerialized p.1 p.2.1 p.2.2.1 p.2.2.2)
    (encProd encUnary (encProd encUnary (encProd encBits encBits))) encBits := by fun_prop

private noncomputable def completeClient (p : ℕ × ℕ × ℕ × ℕ × Bool × Bool) : ProbComp Bool := do
  let keys ← LWE.keyGenSerialized p.1 p.2.1 p.2.2.1 p.2.2.2.1
  let left ← encryptSerialized p.1 p.2.1 p.2.2.1 keys.1 p.2.2.2.2.1
  let right ← encryptSerialized p.1 p.2.1 p.2.2.1 keys.1 p.2.2.2.2.2
  return decryptSerialized p.1 p.2.2.1 keys.2 (nandSerialized p.1 p.2.2.1 left right)

example : IsPPTOn
    (encProd encUnary (encProd encUnary (encProd encUnary
      (encProd encUnary (encProd encBool encBool))))) encBool completeClient := by
  unfold completeClient
  ppt

end CslibFrontierTests.GSWEvaluation

end

section

namespace CslibFrontierTests.Crypto.GSWCircuitEvaluation

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.Crypto Cslib.Crypto.Homomorphic
open Cslib.Crypto.Homomorphic.GSW Cslib.Crypto.Homomorphic.GSW.DepthParameters
open Cslib.Probability Turing.MultiTapeTM

-- At `n = 1` and `w = 2` the constant one is the identity matrix `I_4`, row by row.
example : constSerialized 1 2 true =
    [true, false, false, false, false, true, false, false,
      false, false, true, false, false, false, false, true] ∧
    constSerialized 1 2 false = List.replicate 16 false := by decide +kernel

-- Noiseless constants decrypt correctly under every secret word of the declared width.
example : ∀ secret ∈ [[false, false], [true, false], [false, true], [true, true]],
    decryptSerialized 1 2 secret (constSerialized 1 2 true) = true ∧
      decryptSerialized 1 2 secret (constSerialized 1 2 false) = false := by decide +kernel

-- The compiled NAND circuit (an AND gate and a NOT gate, four NAND layers) maps noiseless
-- constants to the noiseless constant of their NAND, for all four input pairs.
example : ∀ a b : Bool, evaluateCircuit 1 2 ⟨2, nandCircuit⟩
    [constSerialized 1 2 a, constSerialized 1 2 b] = constSerialized 1 2 (!(a && b)) := by
  decide +kernel

/-- Key inputs with secret `5`, public rows `9` and `22`, and the nonzero error vector `(1, 0)`,
at `n = 1`, `m = 2`, `w = 6`. -/
private def keyInputs : LWE.SerializedKeyInputs :=
  { secret := [5], publicPart := [[9], [22]], error := [1, 0] }
private def publicWord : List Bool := LWE.publicMatrixSerialized 1 2 6 keyInputs
private def secretWord : List Bool := LWE.secretSerialized 1 6 keyInputs.secret
private def coinsA : SerializedCoins := List.replicate 2 (List.replicate 6 [true, false])
private def coinsB : SerializedCoins := List.replicate 2 (List.replicate 6 [true, true])
private def fresh (μ : Bool) (coins : SerializedCoins) : List Bool :=
  encryptWithCoinsSerialized 1 2 6 publicWord μ coins

-- Actual encryptions carry visible error: their selected phases are `32 + 1` and `0 + 1`.
example : [fresh true coinsA, fresh false coinsA, fresh true coinsB, fresh false coinsB].map
    (decryptResidue 1 6 secretWord) = [33, 1, 33, 1] := by decide +kernel

-- One evaluated NAND layer grows the phase error to between `5` and `7`, still inside the
-- quarter-modulus margin `16`, as `BoundedError.nandSerialized` predicts (`1 + 12 * 1 = 13`).
example : [(true, true), (true, false), (false, true), (false, false)].map (fun p =>
    (evaluateLayers 1 6 [fresh p.1 coinsA, fresh p.2 coinsB] [[.nand 0 1]]).map
      (decryptResidue 1 6 secretWord)) = [[58], [27], [25], [26]] := by decide +kernel

example : ∀ a b : Bool,
    (evaluateLayers 1 6 [fresh a coinsA, fresh b coinsB] [[.nand 0 1]]).map
      (decryptSerialized 1 6 secretWord) = [!(a && b)] := by decide +kernel

-- A depth-zero circuit has no layers: its output wire is returned unchanged, even when the
-- input word is malformed.
example : evaluateCircuit 1 2 ⟨1, Circuit.wiring signature (fun _ => 0)⟩ [[true, false, true]] =
    [true, false, true] := by decide +kernel

-- Malformed or missing NAND inputs still produce a complete square word, and long copies are
-- cut to the ciphertext width.
example : (evaluateCircuit 1 2 ⟨2, nandCircuit⟩ [[true], []]).length = 16 ∧
    (evaluateLayers 1 2 [List.replicate 20 true] [[.copy 0]]).map List.length = [16] := by
  decide +kernel

-- The NAND circuit is permitted at security parameter zero, where the budget is `1024` layers.
example : scheme.permitted 0 ⟨2, nandCircuit⟩ ∧ depthBudget 0 = 1024 := by
  refine ⟨?_, by decide +kernel⟩
  change 2 * nandCircuit.depth ≤ depthBudget 0
  decide +kernel

end CslibFrontierTests.Crypto.GSWCircuitEvaluation

end

section

namespace CslibFrontierTests.Crypto.GSWDecryptionCircuit

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.Crypto.Homomorphic
open Cslib.Crypto.Homomorphic.GSW
open Turing.MultiTapeTM

-- A shifted partial product can be prepared for the carry-save reducer through typed `(·.code)`.
example : ComputableInPolyTime
    (fun q : Σ w : ℕ, Fin w => (pairWithZero (Modular.partialProduct q.1 q.2)).code)
    (Circuit.encWithFinUnary encUnary id) encCode := by
  have hq : ComputableInPolyTime (fun q : Σ w : ℕ, Fin w => q.1)
      (Circuit.encWithFinUnary encUnary id) encNat :=
    ComputableInPolyTime.unary_to_binary.comp
      (Circuit.computableInPolyTime_withFinUnary_fst ComputableInPolyTime.id')
  fun_prop

-- The reducer charges a runtime-supplied complete leaf list and a binary input arity.
example : ComputableInPolyTime
    (fun p : (ℕ × ℕ) × List (List (Op × List ℕ) × List ℕ) =>
      sumPairsCode p.1.1 p.1.2 p.2)
    (encProd (encProd encNat encUnary) (encList encCode)) encCode :=
  computableInPolyTime_sumPairsCode
    ((ComputableInPolyTime.fst encNat encUnary).comp
      (ComputableInPolyTime.fst _ _))
    ((ComputableInPolyTime.snd encNat encUnary).comp
      (ComputableInPolyTime.fst _ _))
    (ComputableInPolyTime.snd _ _)

private def secret : List Bool := [true, false]
-- Selected row is row 1. Its words are 3 and 2; secret 1 gives phase 1 (the lower tie).
private def lowerTie : List Bool :=
  [false, false, false, false, true, true, false, true,
    false, false, false, false, false, false, false, false]
-- Words 1 and 2 give phase -1 = 3 modulo 4 (the excluded upper tie).
private def upperTie : List Bool :=
  [false, false, false, false, true, false, false, true,
    false, false, false, false, false, false, false, false]

example : (DecryptionCircuit.circuit 1 2).eval interpretation
    (BitString.ofList 18 (secret ++ lowerTie)) 0 = true := by
  rw [DecryptionCircuit.correct 1 2 secret lowerTie rfl rfl]
  decide

example : (DecryptionCircuit.circuit 1 2).eval interpretation
    (BitString.ofList 18 (secret ++ upperTie)) 0 = false := by
  rw [DecryptionCircuit.correct 1 2 secret upperTie rfl rfl]
  decide

-- Width one uses the sole phase bit, and zero width has the actual total false semantics.
example : (DecryptionCircuit.circuit 1 1).eval interpretation
    (BitString.ofList 5 ([false] ++ [true, true, false, false])) 0 = true := by
  rw [DecryptionCircuit.correct 1 1 [false] [true, true, false, false] rfl rfl]
  decide

example : (DecryptionCircuit.circuit 4 0).eval interpretation (BitString.ofList 0 []) 0 =
    false := by
  rw [show ([] : List Bool) = [] ++ [] from rfl,
    DecryptionCircuit.correct 4 0 [] [] rfl rfl]
  decide

example : (BitString.equivFin 2 ((Modular.multiply 2).eval interpretation
    (Fin.append ![true, true] ![true, true])) : ℕ) = 1 := by
  rw [Modular.val_eval_multiply]
  decide

example : (BitString.equivFin 2 ((Modular.subtract 2).eval interpretation
    (Fin.append ![true, false] ![false, true])) : ℕ) = 3 := by
  rw [Modular.val_eval_subtract]
  decide

-- Empty and zero-width arrays are included in the same arithmetic theorem.
example : (BitString.equivFin 3 ((Modular.innerProduct 0 3).eval interpretation
    (Fin.append Fin.elim0 Fin.elim0)) : ℕ) = 0 := by
  rw [Modular.val_eval_innerProduct]
  simp

example : ComputableInPolyTime (fun security =>
    DecryptionCircuit.code (Parameters.dimension security) (DepthParameters.width security))
    encUnary encCode := by
  change ComputableInPolyTime
    ((fun p : ℕ × ℕ => DecryptionCircuit.code p.1 p.2) ∘
      fun security => (Parameters.dimension security, DepthParameters.width security))
    encUnary encCode
  exact DecryptionCircuit.computableInPolyTime_code.comp
    (Parameters.computableInPolyTime_dimension.prod
      DepthParameters.computableInPolyTime_width)

example :
    DecryptionCircuit.code 1 2 = (DecryptionCircuit.circuit 1 2).code ∧
      (Layered.compile
        (DecryptionCircuit.inputWidth (Parameters.dimension 2) (DepthParameters.width 2) +
          DecryptionCircuit.inputWidth (Parameters.dimension 2) (DepthParameters.width 2))
        (augmentNand (DecryptionCircuit.circuit (Parameters.dimension 2)
          (DepthParameters.width 2))).code).1.length ≤ DepthParameters.depthBudget 2 :=
  ⟨DecryptionCircuit.code_eq_code 1 2, DecryptionCircuit.layers_augment_le_depthBudget 2⟩

example : BitString.readPositions (Layered.compile 18 (DecryptionCircuit.circuit 1 2).code).2
    (Layered.eval (secret ++ lowerTie)
      (Layered.compile 18 (DecryptionCircuit.circuit 1 2).code).1) = [true] := by
  have h := Layered.readPositions_eval_compile (DecryptionCircuit.circuit 1 2)
    (BitString.ofList 18 (secret ++ lowerTie))
  have hv : (DecryptionCircuit.circuit 1 2).eval interpretation
      (BitString.ofList 18 (secret ++ lowerTie)) 0 = true := by
    rw [DecryptionCircuit.correct 1 2 secret lowerTie rfl rfl]
    decide
  have he : List.ofFn (BitString.ofList (DecryptionCircuit.inputWidth 1 2)
      (secret ++ lowerTie)) = secret ++ lowerTie := BitString.ofFn_ofList rfl
  rw [he] at h
  simpa only [List.ofFn_succ, List.ofFn_zero, List.map_nil, List.cons_append,
    List.nil_append, hv] using h

-- The compiler's full encoded-size bound applies to the actual augmented circuit, not a
-- supplied bound field. Its depth and gate count have the independent explicit bounds above.
example :
    let D := augmentNand (DecryptionCircuit.circuit 1 2)
    let width := DecryptionCircuit.inputWidth 1 2 + DecryptionCircuit.inputWidth 1 2 + 3 * D.size
    let bits := Nat.log2 width + 1
    (Layered.encCompiled (Layered.compile
      (DecryptionCircuit.inputWidth 1 2 + DecryptionCircuit.inputWidth 1 2) D.code)).length ≤
      4 * D.depth * (2 * width * (6 * bits + 21) + 1) + (2 * bits + 1) + 1 :=
  by simpa only [one_mul] using
    Layered.length_encCompiled_compile_le (augmentNand (DecryptionCircuit.circuit 1 2))

end CslibFrontierTests.Crypto.GSWDecryptionCircuit

end

section

namespace CslibFrontierTests.GSWParameters

open Cslib Cslib.Crypto Cslib.ProbComp Cslib.Probability Cslib.Crypto.Homomorphic.GSW
open Turing.MultiTapeTM
open scoped NNReal

-- Parameter zero remains nontrivial, and a ceiling-logarithm jump changes the actual dimensions.
example : Parameters.dimension 0 = 1 ∧ Parameters.noise 0 = 1 ∧ Parameters.width 0 = 16 ∧
    Parameters.rows 0 = 32 ∧ Parameters.samples 0 = 32 ∧ Parameters.modulus 0 = 65536 := by
  decide +kernel

example : Parameters.width 1 = 24 ∧ Parameters.samples 1 = 74 ∧
    Parameters.width 2 = 32 ∧ Parameters.samples 2 = 132 := by
  decide +kernel

-- Every unary-output native premise is instantiated by the same family, including the modulus.
example : ComputableInPolyTime
    (fun security => (Parameters.dimension security, Parameters.noise security,
      Parameters.width security, Parameters.rows security, Parameters.samples security,
      Parameters.modulus security)) encUnary
    (encProd encUnary (encProd encUnary (encProd encUnary
      (encProd encUnary (encProd encUnary encUnary))))) := by
  fun_prop

-- A finite exceptional parameter does not defeat the eventual-margin theorem. The output bit
-- count here is exponential; the theorem does not require a polynomial bound on that count.
example : Negligible (fun n => (((n + 1) ^ 2 : ℕ) : ℝ≥0) * NNReal.sqrt
    ((2 : ℝ≥0) ^ (2 ^ n) / 2 ^ (if n = 0 then 0 else 2 ^ n + 2 * n))) := by
  apply negligible_mul_sqrt_pow_two_div_pow_two (count := fun n => (n + 1) ^ 2) (by fun_prop)
  filter_upwards [Filter.eventually_gt_atTop 0] with n hn
  simp only [ite_eq_right (by omega : n ≠ 0)]
  exact le_rfl

-- Without surplus entropy the error can be constantly one and hence non-negligible.
example : ¬ Negligible (fun n => NNReal.sqrt ((2 : ℝ≥0) ^ n / 2 ^ n)) := by
  simpa using not_negligible_const (by norm_num : (1 : ℝ≥0) ≠ 0)

private def keyInputs (security : ℕ) :
    LWE.KeyInputs (Parameters.dimension security) (Parameters.samples security)
      (Parameters.width security) :=
  ⟨fun _ => 5, fun _ _ => 3, fun _ => (Parameters.noise security : ℤ)⟩

private def keys (security : ℕ) :=
  (LWE.publicMatrixInt (keyInputs security).publicPart (keyInputs security).secret
    (keyInputs security).error, (keyInputs security).secret)

private def coins (security : ℕ) :
    Matrix (Fin (Parameters.dimension security + 1) × Fin (Parameters.width security))
      (Fin (Parameters.samples security)) Bool := fun _ _ => true

private def ciphertext (security : ℕ) (message : Bool) :=
  encryptWithCoins (keys security).1 message (coins security)

private theorem keyInputs_supported (security : ℕ) :
    keyInputs security ∈ (ProbComp.eval (LWE.sampleKeyInputs (Parameters.dimension security)
      (Parameters.samples security) (Parameters.width security)
        (Parameters.noise security))).support := by
  rw [LWE.mem_support_sampleKeyInputs_iff]
  simp [keyInputs]

-- Both nonzero signed endpoints occur in the actual error law at every security parameter.
example (security : ℕ) :
    (Parameters.noise security : ℤ) ∈
        (ProbComp.eval (sampleCenteredBinomial (Parameters.noise security))).support ∧
      -(Parameters.noise security : ℤ) ∈
        (ProbComp.eval (sampleCenteredBinomial (Parameters.noise security))).support ∧
      (Parameters.noise security : ℤ) ≠ 0 := by
  simp only [mem_support_sampleCenteredBinomial_iff, Int.natAbs_neg, Int.natAbs_natCast,
    le_refl, true_and]
  exact_mod_cast (Parameters.noise_pos security).ne'

private theorem keys_supported (security : ℕ) :
    keys security ∈ (ProbComp.eval (LWE.keyGen (Parameters.dimension security)
      (Parameters.samples security) (Parameters.width security)
        (Parameters.noise security))).support := by
  have hne : (keys security).1 ≠ 0 := by
    intro hzero
    let row : Fin (Parameters.samples security) :=
      ⟨0, Nat.add_pos_left (Nat.mul_pos (Nat.succ_pos _) (Parameters.width_pos security)) _⟩
    let col : Fin (Parameters.dimension security + 1) := Fin.succ ⟨0, Nat.succ_pos _⟩
    have hentry : (keys security).1 row col = 0 := by
      rw [hzero]
      rfl
    simp only [keys, keyInputs, col, LWE.publicMatrixInt, LWE.publicMatrix, Fin.cons_succ] at hentry
    have hval := congrArg ZMod.val hentry
    have hlt : 3 < 2 ^ Parameters.width security := by
      have hge := Parameters.modulus_ge security
      have h1 : 1 ≤ (security + 1) ^ 8 := Nat.one_le_pow _ _ (Nat.succ_pos _)
      unfold Parameters.modulus at hge
      omega
    rw [show (3 : ZMod (2 ^ Parameters.width security)) = ((3 : ℕ) : ZMod _) from rfl,
      ZMod.val_natCast, ZMod.val_zero, Nat.mod_eq_of_lt hlt] at hval
    omega
  simp only [keys] at hne
  simp only [LWE.keyGen, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.mem_support_bind_iff, PMF.mem_support_pure_iff]
  exact ⟨keyInputs security, keyInputs_supported security, by simp [keys, hne]⟩

private theorem ciphertext_supported (security : ℕ) (message : Bool) :
    ciphertext security message ∈ (ProbComp.eval (encrypt (keys security).1 message)).support :=
  (mem_support_encrypt_iff _ _ _).mpr ⟨coins security, rfl⟩

-- There are no uninstantiated width or noise-margin hypotheses in these growing-family clients.
example (security : ℕ) (message : Bool) :
    decrypt (keys security).2 (ciphertext security message) = message := by
  apply keyGen_encrypt_correct (η := Parameters.noise security)
    (show 0 < Parameters.dimension security from Nat.succ_pos security)
    (Parameters.width_pos security)
    ?_ (keys_supported security) message (ciphertext_supported security message)
  simpa only [Parameters.modulus, Nat.mul_assoc] using Parameters.fresh_margin security

example (security : ℕ) (left right : Bool) :
    decrypt (keys security).2 (nand (ciphertext security left) (ciphertext security right)) =
      !(left && right) := by
  apply keyGen_nand_correct (η := Parameters.noise security)
    (show 0 < Parameters.dimension security from Nat.succ_pos security)
    (Parameters.width_pos security)
    ?_ (keys_supported security) left right
    (ciphertext_supported security left) (ciphertext_supported security right)
  simpa only [Parameters.modulus, Parameters.rows, Nat.mul_assoc] using
    Parameters.nand_margin security

end CslibFrontierTests.GSWParameters

end
