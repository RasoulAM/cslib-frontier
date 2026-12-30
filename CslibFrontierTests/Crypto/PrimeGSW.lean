/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Crypto.Computational.Homomorphic.PrimeGSW.Security
import Mathlib.NumberTheory.Bertrand
import Mathlib.Tactic.NormNum.Prime

/-!
# Prime-Modulus GSW and Leveled FHE Regression Tests

Concrete Fermat-prime witnesses (`p = 17`, `p = 257`, `p = 65537`) exercising:
1. Odd-prime selected-digit decoding (`selectedDigit p = bitWidth p - 2`, where naive `2 ^ (w - 1)`
   equals `-1 mod p` on Fermat primes and fails), plus noise-boundary and `p = 1` fallback.
2. Fresh encryption/decryption, serialized round-trips, full 4-input NAND truth table, and depth-2
   circuit evaluation via `evaluateCircuit` + `decryptSerialized`.
3. Concrete `NC^1` base and budget-independent leveled decryption circuit evaluation and depth
   bounds (`DecryptionCircuit.circuit`, `DecryptionCircuit.leveledCircuit`).
4. Universal asymptotic non-vacuity: existence of a shifted prime-modulus family `p κ`
   simultaneously satisfying `PrimeGSW`'s exact universal bootstrappability margin and
   `SubExpPrimeDecisionLWE`'s sub-exponential modulus-to-noise ratio `p κ ≤ B κ * 2 ^ ((k κ) ^ ε)`,
   plus concrete `SubExpTVErr` instantiation witnesses on `PrimeLWE.truncatedGaussianPrimeNoise`
   and `PrimeLWE.uniformBoxPrimeNoise`.
-/

public section

namespace CslibFrontierTests.PrimeGSW

open Cslib.BitString Cslib.Circuits Cslib.Circuits.Boolean Cslib.Crypto Cslib.Crypto.Homomorphic
open Cslib.Crypto.Homomorphic.PrimeGSW
open Filter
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

/-! ### 4. Universal non-vacuity: bootstrappable prime family, sub-exp ratio, and `SubExpTVErr` -/

/-- There exists a shift `K₀` and prime-modulus family `p κ` (with `k κ = κ + K₀ + 2`,
`B κ = κ + K₀ + 1`, `ε = 1 / 2`) satisfying for every `κ : ℕ` both the exact `PrimeGSW`
bootstrappability margin (matching the universal `∀ κ` quantifier of
`exists_leveled_of_subExpPrimeDecisionLWE`) and `SubExpPrimeDecisionLWE`'s sub-exponential
modulus-to-noise ratio `p κ ≤ B κ * 2 ^ ((k κ) ^ (1 / 2))`. Note: Bertrand's postulate yields a
noncomputable existence witness; `ComputableInPolyTime p encUnary encNat` is an explicit parameter
hypothesis in `PrimeDecisionLWE` and `exists_leveled_of_subExpPrimeDecisionLWE`. -/
theorem exists_primeFamily_bootstrappable_and_subExpRatio :
    ∃ (K₀ : ℕ) (p : ℕ → ℕ),
      (∀ κ, Nat.Prime (p κ)) ∧
      Cslib.PolynomiallyBounded (fun κ => bitWidth (p κ)) ∧
      (∀ κ,
        (p κ : ℝ) ≤
          ((κ + K₀ + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (((κ + K₀ + 2 : ℕ) : ℝ) ^ (1 / 2 : ℝ))) ∧
      (∀ κ,
        8 * samples (κ + K₀ + 2) (p κ) κ * (κ + K₀ + 1) *
          (rows (κ + K₀ + 2) (p κ) + 1) ^
            (2 * ((DecryptionCircuit.circuit (κ + K₀ + 2) (p κ)).depth + 2)) <
          p κ) := by
  have hex (κ : ℕ) : ∃ q : ℕ, Nat.Prime q ∧ 2 ^ (Nat.clog 2 (κ + 2) ^ 3) < q ∧
      q ≤ 2 * 2 ^ (Nat.clog 2 (κ + 2) ^ 3) :=
    Nat.exists_prime_lt_and_le_two_mul _ (Nat.ne_of_gt (by positivity))
  choose p hpPrime hpGt hpLe using hex
  have hpsize : Cslib.PolynomiallyBounded fun κ => bitWidth (p κ) := by
    have hbd (κ : ℕ) : bitWidth (p κ) ≤ Nat.clog 2 (κ + 2) ^ 3 + 2 := by
      have hlt : p κ < 2 ^ (Nat.clog 2 (κ + 2) ^ 3 + 2) := by
        calc p κ ≤ 2 * 2 ^ (Nat.clog 2 (κ + 2) ^ 3) := hpLe κ
          _ < 2 ^ 2 * 2 ^ (Nat.clog 2 (κ + 2) ^ 3) :=
              Nat.mul_lt_mul_of_pos_right (by decide) (by positivity)
          _ = 2 ^ (Nat.clog 2 (κ + 2) ^ 3 + 2) := by rw [pow_add, mul_comm]
      exact Nat.size_le.mpr hlt
    have hclog (κ : ℕ) : Nat.clog 2 (κ + 2) ≤ κ + 2 :=
      Nat.clog_le_of_le_pow (Nat.le_of_lt (Nat.lt_pow_self (by decide)))
    exact (by fun_prop : Cslib.PolynomiallyBounded fun κ => (κ + 2) ^ 3 + 2).mono
      (Eventually.of_forall fun κ =>
        (hbd κ).trans (Nat.add_le_add_right (Nat.pow_le_pow_left (hclog κ) 3) 2))
  have hboot := eventually_bootstrappable_of_quasiPoly_le
    (k := fun κ => κ + 2) (p := p) (B := fun κ => κ + 1)
    (by fun_prop) (by fun_prop) (Eventually.of_forall fun κ => (hpGt κ).le)
  have hratio : ∀ᶠ κ in atTop,
      (p κ : ℝ) ≤ ((κ + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (((κ + 2 : ℕ) : ℝ) ^ (1 / 2 : ℝ)) := by
    filter_upwards [eventually_atTop.mpr ⟨2 ^ 40, fun κ hκ => hκ⟩] with κ hκ
    set t := Nat.clog 2 (κ + 2)
    have ht40 : 40 ≤ t :=
      calc 40 = Nat.clog 2 (2 ^ 40) := (Nat.clog_pow 2 40 (by decide)).symm
        _ ≤ Nat.clog 2 (κ + 2) := Nat.clog_mono_right 2 (hκ.trans (Nat.le_add_right κ 2))
    have hsq : t ^ 6 ≤ 2 ^ (t - 1) := by
      have h4 : ∀ n : ℕ, 40 ≤ n → n ^ 6 ≤ 2 ^ (n - 1) := by
        intro n hn
        induction n, hn using Nat.le_induction with
        | base => decide +kernel
        | succ m hm ih =>
          have hstep : (m + 1) ^ 6 ≤ 2 * m ^ 6 := by
            have h2 : (m + 1) ^ 3 ≤ m ^ 3 + 4 * m ^ 2 := by nlinarith
            have h3 : ((m + 1) ^ 3) ^ 2 ≤ (m ^ 3 + 4 * m ^ 2) ^ 2 := Nat.pow_le_pow_left h2 2
            have h4 : (m ^ 3 + 4 * m ^ 2) ^ 2 = m ^ 6 + 8 * m ^ 5 + 16 * m ^ 4 := by ring
            have h5 : 8 * m ^ 5 + 16 * m ^ 4 ≤ m ^ 6 := by
              have hm4 : 16 * m ^ 4 ≤ m ^ 5 := by
                calc 16 * m ^ 4 ≤ m * m ^ 4 := Nat.mul_le_mul_right _ (by omega)
                  _ = m ^ 5 := by ring
              calc 8 * m ^ 5 + 16 * m ^ 4 ≤ 9 * m ^ 5 := by omega
                _ ≤ m * m ^ 5 := Nat.mul_le_mul_right _ (by omega)
                _ = m ^ 6 := by ring
            calc (m + 1) ^ 6 = ((m + 1) ^ 3) ^ 2 := by ring
              _ ≤ (m ^ 3 + 4 * m ^ 2) ^ 2 := h3
              _ = m ^ 6 + 8 * m ^ 5 + 16 * m ^ 4 := h4
              _ ≤ 2 * m ^ 6 := by omega
          calc (m + 1) ^ 6 ≤ 2 * m ^ 6 := hstep
            _ ≤ 2 * 2 ^ (m - 1) := Nat.mul_le_mul_left 2 ih
            _ = 2 ^ m := by rw [← pow_succ', show m - 1 + 1 = m by omega]
      exact h4 t ht40
    have hbase : 2 ^ (t - 1) < κ + 2 := by
      by_contra h
      have hle : κ + 2 ≤ 2 ^ (t - 1) := Nat.le_of_not_lt h
      have hclog : t ≤ t - 1 := Nat.clog_le_of_le_pow hle
      omega
    have ht3 : (t ^ 3 : ℝ) ≤ ((κ + 2 : ℕ) : ℝ) ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow]
      refine Real.le_sqrt_of_sq_le ?_
      have hnat : (t ^ 3) ^ 2 ≤ κ + 2 := by
        calc (t ^ 3) ^ 2 = t ^ 6 := by ring
          _ ≤ 2 ^ (t - 1) := hsq
          _ ≤ κ + 2 := hbase.le
      exact_mod_cast hnat
    have h2le : (2 : ℝ) ^ (t ^ 3) ≤ (2 : ℝ) ^ (((κ + 2 : ℕ) : ℝ) ^ (1 / 2 : ℝ)) := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by exact_mod_cast ht3)
    have hB : (2 : ℝ) ≤ ((κ + 1 : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ κ + 1 by omega)
    calc (p κ : ℝ) ≤ (2 : ℝ) * (2 : ℝ) ^ (t ^ 3) := by exact_mod_cast hpLe κ
      _ ≤ ((κ + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (((κ + 2 : ℕ) : ℝ) ^ (1 / 2 : ℝ)) :=
          mul_le_mul hB h2le (by positivity) (by positivity)
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp (hratio.and hboot)
  refine ⟨K₀, fun κ => p (κ + K₀), fun κ => hpPrime (κ + K₀),
    hpsize.comp (by fun_prop : Cslib.PolynomiallyBounded fun κ => κ + K₀),
    fun κ => (hK₀ (κ + K₀) (Nat.le_add_left K₀ κ)).1, fun κ => ?_⟩
  have hmLe : samples (κ + K₀ + 2) (p (κ + K₀)) κ ≤ samples (κ + K₀ + 2) (p (κ + K₀)) (κ + K₀) := by
    unfold samples
    omega
  exact lt_of_le_of_lt
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hmLe)))
    (hK₀ (κ + K₀) (Nat.le_add_left K₀ κ)).2

/-- Concrete `SubExpTVErr` witnesses on `PrimeLWE.truncatedGaussianPrimeNoise` (`8 / 2 ^ κ`) and
`PrimeLWE.uniformBoxPrimeNoise` (`(2 ^ κ)⁻¹`), confirming non-vacuity of the `SubExpTVErr` branch
in `exists_leveled_of_subExpPrimeDecisionLWE`. -/
theorem subExpTVErr_primeNoise_witnesses (q s B : ℕ → ℕ) [∀ κ, Fact (Nat.Prime (q κ))]
    (hq : Turing.MultiTapeTM.ComputableInPolyTime q Turing.MultiTapeTM.encUnary
      Turing.MultiTapeTM.encNat)
    (hs_pos : ∀ κ, 1 ≤ s κ)
    (hs_comp : Turing.MultiTapeTM.ComputableInPolyTime s Turing.MultiTapeTM.encUnary
      Turing.MultiTapeTM.encNat)
    (hs_poly : Cslib.PolynomiallyBounded s)
    (hB_comp : Turing.MultiTapeTM.ComputableInPolyTime B Turing.MultiTapeTM.encUnary
      Turing.MultiTapeTM.encNat)
    (hB_poly : Cslib.PolynomiallyBounded B) :
    SubExp.SubExpTVErr
      (PrimeLWE.truncatedGaussianPrimeNoise q s hq hs_pos hs_comp hs_poly).tvErr ∧
    SubExp.SubExpTVErr
      (PrimeLWE.uniformBoxPrimeNoise q B hq hB_comp hB_poly).tvErr := by
  constructor
  · rw [show (PrimeLWE.truncatedGaussianPrimeNoise q s hq hs_pos hs_comp hs_poly).tvErr =
        fun κ => ((8 : ℕ) : NNReal) / (2 : NNReal) ^ κ from funext fun κ => by
      simp [PrimeLWE.truncatedGaussianPrimeNoise_tvErr]]
    exact SubExp.subExpTVErr_const_div_two_pow 8
  · rw [show (PrimeLWE.uniformBoxPrimeNoise q B hq hB_comp hB_poly).tvErr =
        fun κ => ((2 : NNReal) ^ κ)⁻¹ from
      funext (PrimeLWE.uniformBoxPrimeNoise_tvErr q B hq hB_comp hB_poly)]
    exact SubExp.subExpTVErr_inv_two_pow

end CslibFrontierTests.PrimeGSW
