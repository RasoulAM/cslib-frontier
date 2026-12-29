/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Crypto.Computational.Homomorphic.PrimeGSW.DecryptionCircuit
import Mathlib.Tactic.NormNum.Prime

/-!
# Prime-Modulus GSW and NC1 Decryption Circuit Regression Tests

Concrete Fermat-prime witnesses (`p = 17`, `p = 257`, `p = 65537`) exercising:
1. Odd-prime selected-digit decoding (`selectedDigit p = bitWidth p - 2`, where naive `2 ^ (w - 1)`
   equals `-1 mod p` on Fermat primes and fails), plus noise-boundary and `p = 1` fallback.
2. Fresh encryption/decryption, serialized round-trips, full 4-input NAND truth table, and depth-2
   circuit evaluation via `evaluateCircuit` + `decryptSerialized`.
3. Concrete `NC^1` base and budget-independent leveled decryption circuit evaluation and depth
   bounds (`DecryptionCircuit.circuit`, `DecryptionCircuit.leveledCircuit`).
-/

public section

namespace CslibFrontierTests.PrimeGSW

open Cslib.BitString Cslib.Circuits Cslib.Circuits.Boolean Cslib.Crypto Cslib.Crypto.Homomorphic
open Cslib.Crypto.Homomorphic.PrimeGSW
open scoped _root_.Matrix

/-! ### 1. Odd / Fermat prime selected-digit geometry and boundary witnesses -/

-- For Fermat primes `p = 17` and `p = 257`, `2 ^ (bitWidth p - 1) ≡ -1 (mod p)` would collapse
-- the message bit onto `-1`, whereas `selectedDigit p = bitWidth p - 2` lands at `8` and `128`.
example : bitWidth 17 = 5 ∧ selectedDigit 17 = 3 ∧ decodeLo 17 = 4 ∧ decodeHi 17 = 12 ∧
    2 ^ selectedDigit 17 = 8 := by
  decide +kernel

example : bitWidth 257 = 9 ∧ selectedDigit 257 = 7 ∧ decodeLo 257 = 64 ∧ decodeHi 257 = 192 ∧
    2 ^ selectedDigit 257 = 128 := by
  decide +kernel

-- Noise-boundary sweep modulo 17: `|e| ≤ 2` (`8 * 2 < 17`) stays outside `[4, 12)` for `μ = 0`
-- and inside `[4, 12)` around `8` for `μ = 1`, while `e = 4` crosses `decodeLo 17 = 4`.
example : ([0, 1, 2, 3, 4, 8, 11, 12, 16] : List ℕ).map (decodeResidue 17) =
    [false, false, false, false, true, true, true, false, false] := by
  decide +kernel

-- Degenerate `p = 0` and `p = 1` fallbacks (exercising the `[NeZero p]`-free API at `p = 0`).
example : decryptSerialized 1 0 [] [] = false ∧ decryptSerialized 1 1 [] [] = false := by
  decide +kernel

example (s : Fin 1 → ZMod 0) (C : GSW.Ciphertext 1 (bitWidth 0)) :
    decryptSerialized 1 0 (serializeSecret s) (GSW.serializeCiphertext C) = decrypt s C ∧
    nandSerialized 1 0 (GSW.serializeCiphertext C) (GSW.serializeCiphertext C) =
      GSW.serializeCiphertext (PrimeGSW.nand C C) :=
  ⟨decryptSerialized_serialize s C, nandSerialized_serialize C C⟩

/-! ### 2. Concrete `p = 17` fresh encryption, serialized round-trip, and decryption circuits -/

private def secret17 : Fin 1 → ZMod 17 := fun _ => 5
private def pubPart17 : Matrix (Fin 1) (Fin 1) (ZMod 17) := fun _ _ => 3
private def err17 : Fin 1 → ℤ := fun _ => 1
private def coins17 : Matrix (Fin 2 × Fin 5) (Fin 1) Bool := fun _ _ => true

private def pubMat17 : Matrix (Fin 1) (Fin 2) (ZMod 17) :=
  LWE.publicMatrix pubPart17 secret17 (fun i => (err17 i : ZMod 17))

private def pkWord17 : List Bool := serializePublicMatrix pubMat17
private def skWord17 : List Bool := serializeSecret secret17
private def coinsWord17 : GSW.SerializedCoins := GSW.serializeCoins coins17

-- Exact fresh decryption with nonzero noise `e = 1` (`8 * 1 < 17`) for both messages.
example : decrypt secret17 (encryptWithCoins pubMat17 false coins17) = false ∧
    decrypt secret17 (encryptWithCoins pubMat17 true coins17) = true := by
  have h0 := encryptWithCoins_hasError pubPart17 secret17 err17 false coins17
  have h1 := encryptWithCoins_hasError pubPart17 secret17 err17 true coins17
  refine ⟨decrypt_eq_of_hasError (by decide) secret17 _ false _ h0 ?_,
    decrypt_eq_of_hasError (by decide) secret17 _ true _ h1 ?_⟩ <;>
    decide +kernel

-- Kernel verification of the serialized encryption/decryption pipeline on `p = 17`.
example :
    decryptSerialized 1 17 skWord17 (encryptWithCoinsSerialized 1 1 17 pkWord17 false coinsWord17) =
      false ∧
    decryptSerialized 1 17 skWord17 (encryptWithCoinsSerialized 1 1 17 pkWord17 true coinsWord17) =
      true := by
  decide +kernel

-- Noise-boundary failure witness: with `err = 4` (`8 * 4 ≥ 17`), fresh encryption of `false`
-- has phase `4 ∈ [4, 12)` and misdecrypts to `true`.
example :
    let badPub : Matrix (Fin 1) (Fin 2) (ZMod 17) :=
      LWE.publicMatrix pubPart17 secret17 (fun _ => (4 : ZMod 17))
    decrypt secret17 (encryptWithCoins badPub false coins17) = true := by
  decide +kernel

-- Concrete `NC^1` base and leveled decryption circuit agreement and depth bounds (`k = 1, p = 17`).
example : (DecryptionCircuit.circuit 1 17).depth ≤
      25 + 34 * Nat.clog 2 ((1 + 1) * (bitWidth 17 + 1)) ∧
    (DecryptionCircuit.leveledCircuit 1 17).depth ≤
      (DecryptionCircuit.circuit 1 17).depth + 3 :=
  ⟨DecryptionCircuit.depth_circuit_le 1 17, DecryptionCircuit.depth_leveledCircuit_le 1 17⟩

example (μ : Bool) :
    let ct := encryptWithCoinsSerialized 1 1 17 pkWord17 μ coinsWord17
    (DecryptionCircuit.circuit 1 17).eval interpretation
        (ofList (DecryptionCircuit.inputWidth 1 17) (skWord17 ++ ct)) 0 =
      decryptSerialized 1 17 skWord17 ct :=
  DecryptionCircuit.correct 1 17 skWord17 _ (length_serializeSecret _)
    (length_encryptWithCoinsSerialized ..)

example :
    (DecryptionCircuit.circuit 1 17).eval interpretation
        (ofList (DecryptionCircuit.inputWidth 1 17)
          (skWord17 ++ encryptWithCoinsSerialized 1 1 17 pkWord17 false coinsWord17)) 0 = false ∧
    (DecryptionCircuit.circuit 1 17).eval interpretation
        (ofList (DecryptionCircuit.inputWidth 1 17)
          (skWord17 ++ encryptWithCoinsSerialized 1 1 17 pkWord17 true coinsWord17)) 0 = true := by
  rw [DecryptionCircuit.correct 1 17 skWord17 _ (length_serializeSecret _)
        (length_encryptWithCoinsSerialized ..),
      DecryptionCircuit.correct 1 17 skWord17 _ (length_serializeSecret _)
        (length_encryptWithCoinsSerialized ..)]
  decide +kernel

example (tag μ : Bool) :
    let skOther : List Bool := serializeSecret (fun _ : Fin 1 => (2 : ZMod 17))
    let ct := encryptWithCoinsSerialized 1 1 17 pkWord17 μ coinsWord17
    (DecryptionCircuit.leveledCircuit 1 17).eval interpretation
        (ofList (DecryptionCircuit.leveledInputWidth 1 17)
          (Leveled.encSecretKey (skWord17, skOther) ++ (tag :: ct))) 0 =
      if tag then decryptSerialized 1 17 skOther ct else decryptSerialized 1 17 skWord17 ct :=
  DecryptionCircuit.leveledCircuit_correct 1 17 skWord17 _ _ tag
    (length_serializeSecret _) (length_serializeSecret _)
    (length_encryptWithCoinsSerialized ..)

/-! ### 3. Fermat prime `p = 257` NAND truth table and depth-2 circuit evaluation -/

private def secret257 : Fin 1 → ZMod 257 := fun _ => 5
private def pubPart257 : Matrix (Fin 1) (Fin 1) (ZMod 257) := fun _ _ => 3
private def err257 : Fin 1 → ℤ := fun _ => 1
private def coins257 : Matrix (Fin 2 × Fin 9) (Fin 1) Bool := fun _ _ => true

private def pubMat257 : Matrix (Fin 1) (Fin 2) (ZMod 257) :=
  LWE.publicMatrix pubPart257 secret257 (fun i => (err257 i : ZMod 257))

private def skWord257 : List Bool := serializeSecret secret257
private def coinsWord257 : GSW.SerializedCoins := GSW.serializeCoins coins257

-- Full 4-input NAND truth table with nonzero noise `e = 1` (`8 * (1 + 18) * 1 = 152 < 257`).
example (μ₁ μ₂ : Bool) :
    decrypt secret257
        (PrimeGSW.nand (encryptWithCoins pubMat257 μ₁ coins257)
          (encryptWithCoins pubMat257 μ₂ coins257)) =
      !(μ₁ && μ₂) := by
  have h1 := encryptWithCoins_hasError pubPart257 secret257 err257 μ₁ coins257
  have h2 := encryptWithCoins_hasError pubPart257 secret257 err257 μ₂ coins257
  have hnand := nand_hasError secret257 _ _ μ₁ μ₂ _ _ h1 h2
  refine decrypt_eq_of_hasError (by decide) secret257 _ (!(μ₁ && μ₂)) _ hnand fun i => ?_
  have hbd : (GSW.nandError (encryptWithCoins pubMat257 μ₁ coins257).matrix μ₂
      (GSW.encryptionError coins257 err257)
      (GSW.encryptionError coins257 err257) i).natAbs ≤ 19 :=
    (GSW.nandError_natAbs_le (encryptWithCoins pubMat257 μ₁ coins257).matrix μ₂
      (GSW.encryptionError coins257 err257) (GSW.encryptionError coins257 err257)
      (bound₁ := 1) (bound₂ := 1) (by decide +kernel) (by decide +kernel) i).trans
      (by decide +kernel)
  change 8 * (GSW.nandError (encryptWithCoins pubMat257 μ₁ coins257).matrix μ₂
      (GSW.encryptionError coins257 err257)
      (GSW.encryptionError coins257 err257) i).natAbs < 257
  omega

-- Depth-2 circuit (`NAND(x, y) = NOT (AND(x, y))`) evaluated on encrypted bits over `ZMod 257`
-- via `evaluateCircuit` + `decryptSerialized`.
private def nandCircuit : Circuit signature 2 1 :=
  (Circuit.oneGate Op.not ![0]).comp (Circuit.oneGate Op.and ![0, 1])

example (a b : Bool) :
    let pkZero : List Bool :=
      serializePublicMatrix (LWE.publicMatrix pubPart257 secret257 (fun _ => (0 : ZMod 257)))
    let ctA := encryptWithCoinsSerialized 1 1 257 pkZero a coinsWord257
    let ctB := encryptWithCoinsSerialized 1 1 257 pkZero b coinsWord257
    decryptSerialized 1 257 skWord257 (evaluateCircuit 1 257 ⟨2, nandCircuit⟩ [ctA, ctB]) =
      !(a && b) := by
  revert a b
  decide +kernel

-- Nonzero-noise depth-1 (Fermat prime `p = 65537`) and depth-2 (`p = 2^31 - 1`) worst-case error
-- margin witnesses.
private def andGate : Circuit signature 2 1 := Circuit.oneGate Op.and ![0, 1]

/-- Concrete Fermat-prime (`p = 65537`) and Mersenne-prime (`p = 2^31 - 1`) worst-case error
margin witnesses for depth-1 and depth-2 homomorphic evaluation. -/
theorem concrete_error_margin_witnesses :
    8 * 1 * 1 * (rows 1 65537 + 1) ^ 2 < 65537 ∧
    Nat.Prime 65537 ∧
    8 * 1 * 1 * (rows 1 2147483647 + 1) ^ 4 < 2147483647 :=
  ⟨by decide +kernel, by norm_num, by decide +kernel⟩

example :
    8 * 1 * 1 * (rows 1 65537 + 1) ^ (2 * andGate.depth) < 65537 ∧
    8 * 1 * 1 * (rows 1 2147483647 + 1) ^ (2 * nandCircuit.depth) < 2147483647 :=
  ⟨by decide +kernel, by decide +kernel⟩

end CslibFrontierTests.PrimeGSW
