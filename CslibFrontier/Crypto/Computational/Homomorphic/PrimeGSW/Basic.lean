/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.Encoding
public import CslibFrontier.Computability.Circuit.Boolean.Layered.Compile
public import CslibFrontier.Crypto.Computational.Homomorphic.GSW.Serialized
public import CslibFrontier.Crypto.Computational.LWE.DiscreteGaussian
public import CslibFrontier.Languages.Probabilistic.Repeat
public import CslibFrontier.Languages.Probabilistic.UniformNat
import CslibFrontier.Computability.Circuit.Boolean.Encoding.PolyTime
import CslibFrontier.Computability.Circuit.Boolean.Layered.Compile.Correctness
import CslibFrontier.Computability.Circuit.Boolean.Layered.Compile.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Matrix.Binary
import CslibFrontier.Crypto.Computational.Homomorphic.GSW.CircuitEvaluation
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Foundations.Data.Nat.Radix.Digit
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Tactic.RealizePPT

/-!
# GSW homomorphic encryption generalized to arbitrary modulus `p`

Generalizes the core GSW approximate-eigenvector construction [GentrySahaiWaters2013] from
power-of-two moduli `ZMod (2 ^ w)` (in `Cslib.Crypto.Homomorphic.GSW`) to
arbitrary moduli `p ≥ 2` (in particular prime moduli `p(κ)` for `SubExpPrimeDecisionLWE`), reusing
the modulus-independent Boolean ciphertext representation `GSW.Ciphertext`, binary coin samplers
`GSW.sampleCoins` / `GSW.sampleCoinsSerialized`, integer error witnesses `GSW.encryptionError` /
`GSW.nandError`, and layered Boolean-circuit compiler `Layered.compile`.

Each residue in `ZMod p` is decomposed into `bitWidth p = p.size` least-significant-first bits
(so `2 ^ (bitWidth p - 1) ≤ p < 2 ^ bitWidth p` for `p ≥ 2`). Decryption reads row
`(0, selectedDigit p)` with `selectedDigit p = bitWidth p - 2`, whose gadget weight
`2 ^ (bitWidth p - 2)` always lies in `(p / 4, p / 2]`, and checks whether the selected phase
residue lies in `[decodeLo p, decodeHi p)`. Any integer error `e` satisfying `8 * e.natAbs < p`
decodes cleanly without requiring primality of `p`.

## Main definitions

* `Cslib.Crypto.Homomorphic.PrimeGSW.bitWidth`, `rows`, `samples`, `secretWidth`,
  `ciphertextWidth`, `selectedDigit`, `decodeLo`, `decodeHi`: modulus bit-width and decoding band.
* `Cslib.Crypto.Homomorphic.PrimeGSW.bitDecomp`, `bitCompose`, `powersOfTwo`, `decomposeMatrix`,
  `recomposeMatrix`, `flattenMatrix`: binary gadget row operations over `ZMod p`.
* `Cslib.Crypto.Homomorphic.PrimeGSW.secretVector`, `gadgetMatrix`, `encryptWithCoins`, `nand`,
  `constCiphertext`, `HasError`, `decodeResidue`, `decode`, `decryptionPhase`, `decrypt`:
  typed GSW operations and decoding over `ZMod p`.
* `Cslib.Crypto.Homomorphic.PrimeGSW.serializeSecret`, `decodeSecret`, `serializePublicMatrix`,
  `decodePublicMatrix`, `secretWord`, `publicMatrixWord`, `keyGenSerialized`, `encryptEntry`,
  `encryptWithCoinsSerialized`, `encryptSerialized`, `natSubMod`, `decryptResidue`,
  `decryptSerialized`, `nandEntry`, `nandSerialized`, `constSerialized`: serialized bit-word
  codecs and executable algorithms.
* `Cslib.Crypto.Homomorphic.PrimeGSW.BoundedError`, `evaluateNode`, `evaluateLayer`,
  `evaluateLayers`, `evaluateCircuit`: bounded-error invariant and layered Boolean-circuit
  evaluation.

## Main results

* `Cslib.Crypto.Homomorphic.PrimeGSW.bitCompose_bitDecomp`, `recomposeMatrix_decomposeMatrix`,
  `decomposeMatrix_mulVec`, `flattenMatrix_mulVec`: gadget decomposition identities over `ZMod p`.
* `Cslib.Crypto.Homomorphic.PrimeGSW.encryptWithCoins_hasError`, `nand_hasError`,
  `constCiphertext_hasError`, `decode_eq_of_error`, `decrypt_eq_of_hasError`,
  `decrypt_encryptWithCoins`, `decrypt_nand`: algebraic error invariants and exact decoding.
* `Cslib.Crypto.Homomorphic.PrimeGSW.encryptWithCoinsSerialized_eq`, `nandSerialized_eq`,
  `constSerialized_eq`, `decryptSerialized_eq`, `boundedError_encryptSerialized`,
  `boundedError_evaluateCircuit`, `evaluateCircuit_correct`: serialized bridges and homomorphic
  circuit evaluation correctness.
* `Cslib.Crypto.Homomorphic.PrimeGSW.isPPTOn_keyGenSerialized`, `isPPTOn_encryptSerialized`,
  `computableInPolyTime_decryptSerialized`, `computableInPolyTime_nandSerialized`,
  `computableInPolyTime_evaluateCircuit`: uniform strict-PPT and polynomial-time certificates.

## References

* [C. Gentry, A. Sahai and B. Waters, *Homomorphic Encryption from Learning with Errors:
  Conceptually-Simpler, Asymptotically-Faster, Attribute-Based*, Sections 3.1--3.4]
  [GentrySahaiWaters2013]
* Builds directly on `CslibFrontier.Crypto.Computational.Homomorphic.GSW` (`Basic`, `Gadget`,
  `Noise`, `Serialized`, `CircuitEvaluation`).
-/

public section

namespace Cslib.Crypto.Homomorphic.PrimeGSW

open Cslib.BitString Cslib.Circuits Cslib.Circuits.Boolean Cslib.Crypto Cslib.Probability
open Turing.MultiTapeTM
open scoped BigOperators _root_.Matrix

/-! ### Modulus bit-width, dimensions, and decoding thresholds -/

/-- Binary bit-width of residues modulo `p`: `p.size`, satisfying
`2 ^ (p.size - 1) ≤ p < 2 ^ p.size` for every `p ≥ 1`. -/
@[expose] def bitWidth (p : ℕ) : ℕ := p.size

/-- Ciphertext row and column dimension `N = (k + 1) * bitWidth p`. -/
@[expose] def rows (k p : ℕ) : ℕ := (k + 1) * bitWidth p

/-- Canonical LWE public-matrix sample count `m = rows k p + 2 * κ`, providing `2 * κ` bits of
leftover-hash entropy margin. -/
@[expose] def samples (k p κ : ℕ) : ℕ := rows k p + 2 * κ

/-- Serialized secret-key bit length `k * bitWidth p`. -/
@[expose] def secretWidth (k p : ℕ) : ℕ := k * bitWidth p

/-- Serialized ciphertext bit length `rows k p * rows k p`. -/
@[expose] def ciphertextWidth (k p : ℕ) : ℕ := rows k p * rows k p

/-- Digit index of the selected decryption row: `bitWidth p - 2`, whose power-of-two weight
`2 ^ (bitWidth p - 2)` lies in `(p / 4, p / 2]` for every `p ≥ 2`. -/
@[expose] def selectedDigit (p : ℕ) : ℕ := bitWidth p - 2

/-- Lower inclusive endpoint of the `true`-decoding residue interval modulo `p`. -/
@[expose] def decodeLo (p : ℕ) : ℕ :=
  if 3 ≤ bitWidth p then 2 ^ (bitWidth p - 3) else 1

/-- Upper exclusive endpoint of the `true`-decoding residue interval modulo `p`. -/
@[expose] def decodeHi (p : ℕ) : ℕ :=
  if 3 ≤ bitWidth p then 3 * 2 ^ (bitWidth p - 3) else 2

/-- Unfolding equation for `bitWidth`. -/
@[scoped grind =] theorem bitWidth_eq (p : ℕ) : bitWidth p = p.size := rfl
/-- Unfolding equation for `rows`. -/
@[scoped grind =] theorem rows_eq (k p : ℕ) : rows k p = (k + 1) * bitWidth p := rfl
/-- Unfolding equation for `samples`. -/
@[scoped grind =] theorem samples_eq (k p κ : ℕ) : samples k p κ = rows k p + 2 * κ := rfl
/-- Unfolding equation for `secretWidth`. -/
@[scoped grind =] theorem secretWidth_eq (k p : ℕ) : secretWidth k p = k * bitWidth p := rfl
/-- Unfolding equation for `ciphertextWidth`. -/
@[scoped grind =] theorem ciphertextWidth_eq (k p : ℕ) :
    ciphertextWidth k p = rows k p * rows k p := rfl

/-- Every modulus `p ≥ 2` has bit-width at least `2`. -/
theorem two_le_bitWidth {p : ℕ} (hp : 2 ≤ p) : 2 ≤ bitWidth p := by
  by_contra h
  have hlt : p < 2 ^ bitWidth p := Nat.lt_size_self p
  have hle : bitWidth p ≤ 1 := by omega
  have hpow : 2 ^ bitWidth p ≤ 2 := by
    calc 2 ^ bitWidth p ≤ 2 ^ 1 := Nat.pow_le_pow_right (by omega) hle
      _ = 2 := by norm_num
  omega

/-- Every natural number `p` satisfies `p < 2 ^ bitWidth p`. -/
theorem lt_pow_bitWidth (p : ℕ) : p < 2 ^ bitWidth p :=
  Nat.lt_size_self p

/-- Every positive modulus `p` satisfies `2 ^ (bitWidth p - 1) ≤ p`. -/
theorem pow_bitWidth_sub_one_le {p : ℕ} (hp : 0 < p) : 2 ^ (bitWidth p - 1) ≤ p := by
  have hpos : 0 < p.size := Nat.size_pos.mpr hp
  unfold bitWidth
  by_contra hgt
  have hlt' : p < 2 ^ (p.size - 1) := by omega
  have hsize := Nat.size_le.mpr hlt'
  omega

/-- For `p ≥ 2`, the selected decryption digit lies strictly below `bitWidth p`. -/
theorem selectedDigit_lt_bitWidth {p : ℕ} (hp : 2 ≤ p) : selectedDigit p < bitWidth p := by
  have := two_le_bitWidth hp
  unfold selectedDigit
  omega

/-- For `p ≥ 2`, the decoding band satisfies `0 < decodeLo p < decodeHi p ≤ p`. -/
theorem decodeLo_lt_decodeHi_le {p : ℕ} (hp : 2 ≤ p) :
    0 < decodeLo p ∧ decodeLo p < decodeHi p ∧ decodeHi p ≤ p := by
  have h2 := two_le_bitWidth hp
  have hlow := pow_bitWidth_sub_one_le (by omega : 0 < p)
  unfold decodeLo decodeHi
  split_ifs with h3
  · have hpos : 0 < 2 ^ (bitWidth p - 3) := Nat.pow_pos (by omega)
    have h4 : 4 * 2 ^ (bitWidth p - 3) = 2 ^ (bitWidth p - 1) := by
      rw [show (4 : ℕ) = 2 ^ 2 by rfl, ← pow_add]
      congr 1; omega
    omega
  · omega

/-! ### Binary gadget operations over `ZMod p` -/

section Gadget

variable {ι ρ κ : Type*}

/-- Least-significant-first binary digits of each `ZMod p` coordinate. -/
@[expose] def bitDecomp (p : ℕ) (v : ι → ZMod p) : ι × Fin (bitWidth p) → Bool :=
  fun j => (v j.1).val.testBit j.2.val

/-- Recompose a row of `ZMod p` coefficients using binary place values. -/
@[expose] def bitCompose (p : ℕ) (v : ι × Fin (bitWidth p) → ZMod p) : ι → ZMod p :=
  fun i => ∑ j : Fin (bitWidth p), v (i, j) * 2 ^ j.val

/-- Expand each secret coordinate over `ZMod p` by its binary place values. -/
@[expose] def powersOfTwo (p : ℕ) (s : ι → ZMod p) : ι × Fin (bitWidth p) → ZMod p :=
  fun j => 2 ^ j.2.val * s j.1

/-- Row-wise binary decomposition of a matrix over `ZMod p`. -/
@[expose] def decomposeMatrix (p : ℕ) (A : _root_.Matrix ρ ι (ZMod p)) :
    _root_.Matrix ρ (ι × Fin (bitWidth p)) Bool :=
  fun i => bitDecomp p (A i)

/-- Row-wise binary recomposition of a matrix over `ZMod p`. -/
@[expose] def recomposeMatrix (p : ℕ) (C : _root_.Matrix ρ (ι × Fin (bitWidth p)) (ZMod p)) :
    _root_.Matrix ρ ι (ZMod p) :=
  fun i => bitCompose p (C i)

/-- Flatten a modular matrix over `ZMod p` to a Boolean matrix preserving products with
`powersOfTwo p s`. -/
@[expose] def flattenMatrix (p : ℕ) (C : _root_.Matrix ρ (ι × Fin (bitWidth p)) (ZMod p)) :
    _root_.Matrix ρ (ι × Fin (bitWidth p)) Bool :=
  decomposeMatrix p (recomposeMatrix p C)

/-- Recomposition recovers every `ZMod p` vector from its binary decomposition. -/
@[simp] theorem bitCompose_bitDecomp (p : ℕ) [NeZero p] (v : ι → ZMod p) :
    bitCompose p (fun j => ((bitDecomp p v j).toNat : ZMod p)) = v := by
  funext i
  have hlt : (v i).val < 2 ^ bitWidth p := lt_trans (ZMod.val_lt (v i)) (lt_pow_bitWidth p)
  have hcast := congrArg (Nat.cast (R := ZMod p)) (Nat.sum_two_pow_mul_testBit hlt)
  simpa only [bitCompose, bitDecomp, Nat.cast_sum, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
    ZMod.natCast_zmod_val, mul_comm] using hcast

/-- Recomposition recovers every matrix over `ZMod p` from its Boolean decomposition. -/
@[simp] theorem recomposeMatrix_decomposeMatrix (p : ℕ) [NeZero p]
    (A : _root_.Matrix ρ ι (ZMod p)) :
    recomposeMatrix p (GSW.bitMatrix (ZMod p) (decomposeMatrix p A)) = A :=
  funext fun i => bitCompose_bitDecomp p (A i)

/-- Row recomposition over `ZMod p` distributes over matrix addition. -/
theorem recomposeMatrix_add (p : ℕ)
    (A B : _root_.Matrix ρ (ι × Fin (bitWidth p)) (ZMod p)) :
    recomposeMatrix p (A + B) = recomposeMatrix p A + recomposeMatrix p B := by
  funext i j
  simp [recomposeMatrix, bitCompose, add_mul, Finset.sum_add_distrib]

/-- Row recomposition over `ZMod p` distributes over matrix subtraction. -/
theorem recomposeMatrix_sub (p : ℕ)
    (A B : _root_.Matrix ρ (ι × Fin (bitWidth p)) (ZMod p)) :
    recomposeMatrix p (A - B) = recomposeMatrix p A - recomposeMatrix p B := by
  funext i j
  simp [recomposeMatrix, bitCompose, sub_mul, Finset.sum_sub_distrib]

/-- Row recomposition over `ZMod p` commutes with scalar multiplication. -/
theorem recomposeMatrix_smul (p : ℕ) (a : ZMod p)
    (C : _root_.Matrix ρ (ι × Fin (bitWidth p)) (ZMod p)) :
    recomposeMatrix p (a • C) = a • recomposeMatrix p C := by
  funext i j
  simp [recomposeMatrix, bitCompose, Finset.mul_sum, mul_assoc]

/-- Row recomposition over `ZMod p` commutes with left matrix multiplication. -/
theorem recomposeMatrix_mul [Fintype κ] (p : ℕ)
    (A : _root_.Matrix ρ κ (ZMod p))
    (B : _root_.Matrix κ (ι × Fin (bitWidth p)) (ZMod p)) :
    recomposeMatrix p (A * B) = A * recomposeMatrix p B := by
  ext i j
  simp only [recomposeMatrix, bitCompose, _root_.Matrix.mul_apply, Finset.sum_mul,
    Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

/-- Flattening preserves row recomposition over `ZMod p`. -/
@[simp] theorem recomposeMatrix_flattenMatrix (p : ℕ)
    (C : _root_.Matrix ρ (ι × Fin (bitWidth p)) (ZMod p)) :
    recomposeMatrix p (GSW.bitMatrix (ZMod p) (flattenMatrix p C)) = recomposeMatrix p C := by
  rcases eq_or_ne p 0 with rfl | hp
  · funext i j
    unfold recomposeMatrix bitCompose
    exact Finset.sum_congr rfl fun d _ => Fin.elim0 d
  · have : NeZero p := ⟨hp⟩
    exact recomposeMatrix_decomposeMatrix p (recomposeMatrix p C)

/-- Casting integer subset sums `GSW.encryptionError` to `ZMod p` agrees with modular binary
matrix-vector multiplication. -/
theorem bitMatrix_mulVec_intCast [Fintype κ] (p : ℕ)
    (R : _root_.Matrix ρ κ Bool) (error : κ → ℤ) :
    GSW.bitMatrix (ZMod p) R *ᵥ (fun j => (error j : ZMod p)) =
      fun i => (GSW.encryptionError R error i : ZMod p) := by
  ext i
  simp [GSW.encryptionError, GSW.bitMatrix, _root_.Matrix.mulVec, dotProduct, Int.cast_sum]

variable [Fintype ι]

/-- Recomposition moves the powers-of-two weights onto the secret vector. -/
theorem recomposeMatrix_mulVec (p : ℕ)
    (C : _root_.Matrix ρ (ι × Fin (bitWidth p)) (ZMod p)) (s : ι → ZMod p) :
    recomposeMatrix p C *ᵥ s = C *ᵥ powersOfTwo p s := by
  funext i
  simp only [recomposeMatrix, bitCompose, powersOfTwo, _root_.Matrix.mulVec, dotProduct,
    Fintype.sum_prod_type, Finset.sum_mul, mul_assoc]

/-- Decomposition preserves multiplication by `powersOfTwo p s`. -/
theorem decomposeMatrix_mulVec (p : ℕ) [NeZero p]
    (A : _root_.Matrix ρ ι (ZMod p)) (s : ι → ZMod p) :
    GSW.bitMatrix (ZMod p) (decomposeMatrix p A) *ᵥ powersOfTwo p s = A *ᵥ s := by
  rw [← recomposeMatrix_mulVec, recomposeMatrix_decomposeMatrix]

/-- Flattening preserves multiplication by `powersOfTwo p s`. -/
theorem flattenMatrix_mulVec (p : ℕ)
    (C : _root_.Matrix ρ (ι × Fin (bitWidth p)) (ZMod p)) (s : ι → ZMod p) :
    GSW.bitMatrix (ZMod p) (flattenMatrix p C) *ᵥ powersOfTwo p s = C *ᵥ powersOfTwo p s := by
  rw [← recomposeMatrix_mulVec, recomposeMatrix_flattenMatrix, recomposeMatrix_mulVec]

end Gadget

/-! ### Typed GSW encryption, NAND, and decryption over `ZMod p` -/

/-- Extended secret vector `(1, -t)` over `ZMod p`. -/
@[expose] def secretVector {k p : ℕ} (t : Fin k → ZMod p) : Fin (k + 1) → ZMod p :=
  Fin.cons 1 (-t)

/-- Multiplying the LWE public matrix `[B * t + e | B]` by `secretVector t` recovers `e`. -/
theorem publicMatrix_mulVec_secretVector {k m p : ℕ}
    (B : _root_.Matrix (Fin m) (Fin k) (ZMod p))
    (t : Fin k → ZMod p) (error : Fin m → ZMod p) :
    LWE.publicMatrix B t error *ᵥ secretVector t = error := by
  ext i
  simp [LWE.publicMatrix, secretVector, _root_.Matrix.mulVec, dotProduct, Fin.sum_univ_succ]

/-- The public binary gadget matrix `G` over `ZMod p`. -/
@[expose] def gadgetMatrix (k p : ℕ) :
    _root_.Matrix (Fin (k + 1) × Fin (bitWidth p)) (Fin (k + 1)) (ZMod p) :=
  recomposeMatrix p 1

/-- Entry formula for the binary gadget matrix over `ZMod p`. -/
theorem gadgetMatrix_apply {k p : ℕ} (i : Fin (k + 1)) (d : Fin (bitWidth p)) (j : Fin (k + 1)) :
    gadgetMatrix k p (i, d) j = if i = j then 2 ^ d.val else 0 := by
  classical
  simp only [gadgetMatrix, recomposeMatrix, bitCompose, _root_.Matrix.one_apply, Prod.mk.injEq]
  by_cases h : i = j <;> simp [h]

/-- Deterministic GSW encryption over `ZMod p` using explicit binary coins `R`. -/
@[expose] def encryptWithCoins {k m p : ℕ}
    (A : _root_.Matrix (Fin m) (Fin (k + 1)) (ZMod p)) (μ : Bool)
    (R : _root_.Matrix (Fin (k + 1) × Fin (bitWidth p)) (Fin m) Bool) :
    GSW.Ciphertext k (bitWidth p) :=
  ⟨flattenMatrix p ((μ.toNat : ZMod p) • 1 +
    GSW.bitMatrix (ZMod p) (decomposeMatrix p (GSW.bitMatrix (ZMod p) R * A)))⟩

/-- Fresh ciphertext decomposition identity:
`Flatten(μ · I + BitDecomp(R · A)) = BitDecomp(μ · G + R · A)`. -/
theorem encryptWithCoins_eq_decomposeMatrix {k m p : ℕ}
    (A : _root_.Matrix (Fin m) (Fin (k + 1)) (ZMod p)) (μ : Bool)
    (R : _root_.Matrix (Fin (k + 1) × Fin (bitWidth p)) (Fin m) Bool) :
    encryptWithCoins A μ R = ⟨decomposeMatrix p
      ((μ.toNat : ZMod p) • gadgetMatrix k p + GSW.bitMatrix (ZMod p) R * A)⟩ := by
  rcases eq_or_ne p 0 with rfl | hp
  · unfold encryptWithCoins
    congr 1
    funext ⟨_, d⟩
    exact Fin.elim0 d
  · have : NeZero p := ⟨hp⟩
    simp only [encryptWithCoins, flattenMatrix, recomposeMatrix_add, recomposeMatrix_smul,
      recomposeMatrix_decomposeMatrix, gadgetMatrix]

/-- Homomorphic NAND over `ZMod p`: `Flatten(I - C₁ * C₂)`. -/
@[expose] def nand {k p : ℕ} (C₁ C₂ : GSW.Ciphertext k (bitWidth p)) :
    GSW.Ciphertext k (bitWidth p) :=
  ⟨flattenMatrix p (1 - GSW.bitMatrix (ZMod p) C₁.matrix * GSW.bitMatrix (ZMod p) C₂.matrix)⟩

/-- Decomposition identity for homomorphic NAND over `ZMod p`. -/
theorem nand_eq_decomposeMatrix {k p : ℕ} (C₁ C₂ : GSW.Ciphertext k (bitWidth p)) :
    nand C₁ C₂ = ⟨decomposeMatrix p
      (gadgetMatrix k p - GSW.bitMatrix (ZMod p) C₁.matrix *
        recomposeMatrix p (GSW.bitMatrix (ZMod p) C₂.matrix))⟩ := by
  rw [nand, flattenMatrix, recomposeMatrix_sub, recomposeMatrix_mul]
  rfl

/-- Noiseless constant GSW ciphertext `Flatten(μ · I)` over `ZMod p`. -/
@[expose] def constCiphertext (k p : ℕ) (μ : Bool) : GSW.Ciphertext k (bitWidth p) :=
  ⟨flattenMatrix p ((μ.toNat : ZMod p) • 1)⟩

/-- Decomposition identity for a noiseless constant ciphertext over `ZMod p`. -/
theorem constCiphertext_eq_decomposeMatrix (k p : ℕ) (μ : Bool) :
    constCiphertext k p μ = ⟨decomposeMatrix p ((μ.toNat : ZMod p) • gadgetMatrix k p)⟩ := by
  rw [constCiphertext, flattenMatrix, recomposeMatrix_smul]
  rfl

/-- Approximate-eigenvector invariant over `ZMod p` with an explicit integer error vector. -/
@[expose] def HasError {k p : ℕ} (t : Fin k → ZMod p) (C : GSW.Ciphertext k (bitWidth p))
    (μ : Bool) (error : Fin (k + 1) × Fin (bitWidth p) → ℤ) : Prop :=
  GSW.bitMatrix (ZMod p) C.matrix *ᵥ powersOfTwo p (secretVector t) =
    (μ.toNat : ZMod p) • powersOfTwo p (secretVector t) + fun i => (error i : ZMod p)

/-- Fresh GSW encryption over `ZMod p` has integer error `GSW.encryptionError R error`. -/
theorem encryptWithCoins_hasError {k m p : ℕ}
    (B : _root_.Matrix (Fin m) (Fin k) (ZMod p)) (t : Fin k → ZMod p)
    (error : Fin m → ℤ) (μ : Bool)
    (R : _root_.Matrix (Fin (k + 1) × Fin (bitWidth p)) (Fin m) Bool) :
    HasError t (encryptWithCoins (LWE.publicMatrix B t fun i => (error i : ZMod p)) μ R) μ
      (GSW.encryptionError R error) := by
  rcases eq_or_ne p 0 with rfl | hp
  · funext ⟨_, d⟩
    exact Fin.elim0 d
  · have : NeZero p := ⟨hp⟩
    unfold HasError encryptWithCoins
    rw [flattenMatrix_mulVec, _root_.Matrix.add_mulVec, _root_.Matrix.smul_mulVec,
      _root_.Matrix.one_mulVec, decomposeMatrix_mulVec, ← _root_.Matrix.mulVec_mulVec,
      publicMatrix_mulVec_secretVector, bitMatrix_mulVec_intCast]

/-- Homomorphic NAND over `ZMod p` propagates integer errors via `GSW.nandError`. -/
theorem nand_hasError {k p : ℕ} (t : Fin k → ZMod p)
    (C₁ C₂ : GSW.Ciphertext k (bitWidth p)) (μ₁ μ₂ : Bool)
    (error₁ error₂ : Fin (k + 1) × Fin (bitWidth p) → ℤ)
    (hC₁ : HasError t C₁ μ₁ error₁) (hC₂ : HasError t C₂ μ₂ error₂) :
    HasError t (nand C₁ C₂) (!(μ₁ && μ₂)) (GSW.nandError C₁.matrix μ₂ error₁ error₂) := by
  unfold HasError at hC₁ hC₂ ⊢
  rw [nand, flattenMatrix_mulVec, _root_.Matrix.sub_mulVec, _root_.Matrix.one_mulVec,
    ← _root_.Matrix.mulVec_mulVec, hC₂, _root_.Matrix.mulVec_add, _root_.Matrix.mulVec_smul,
    hC₁, bitMatrix_mulVec_intCast]
  funext i
  cases μ₁ <;> cases μ₂ <;>
    simp only [Bool.and_false, Bool.and_true, Bool.not_false, Bool.not_true,
      Bool.toNat_false, Bool.toNat_true, Nat.cast_zero, Nat.cast_one,
      Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, zero_mul, one_mul,
      zero_add, GSW.nandError, Int.cast_sub, Int.cast_neg] <;> ring

/-- Noiseless constants satisfy `HasError` with zero error under every secret. -/
theorem constCiphertext_hasError {k p : ℕ} (t : Fin k → ZMod p) (μ : Bool) :
    HasError t (constCiphertext k p μ) μ 0 := by
  unfold HasError constCiphertext
  rw [flattenMatrix_mulVec, _root_.Matrix.smul_mulVec, _root_.Matrix.one_mulVec]
  funext i
  simp only [Pi.add_apply, Pi.zero_apply, Int.cast_zero, add_zero]

/-- Decode a natural residue modulo `p` by testing membership in `[decodeLo p, decodeHi p)`. -/
@[expose] def decodeResidue (p r : ℕ) : Bool :=
  decide (decodeLo p ≤ r % p ∧ r % p < decodeHi p)

/-- Decode a `ZMod p` phase by testing membership of `x.val` in `[decodeLo p, decodeHi p)`. -/
@[expose] def decode (p : ℕ) (x : ZMod p) : Bool :=
  decodeResidue p x.val

/-- Exact modular decryption phase for row `row` of ciphertext `C` under secret `t`. -/
@[expose] def decryptionPhase {k p : ℕ} (t : Fin k → ZMod p) (C : GSW.Ciphertext k (bitWidth p))
    (row : Fin (k + 1) × Fin (bitWidth p)) : ZMod p :=
  recomposeMatrix p (GSW.bitMatrix (ZMod p) C.matrix) row 0 -
    ∑ j : Fin k, recomposeMatrix p (GSW.bitMatrix (ZMod p) C.matrix) row j.succ * t j

/-- Row recomposition matches matrix-vector multiplication by `powersOfTwo p (secretVector t)`. -/
theorem decryptionPhase_eq_mulVec {k p : ℕ} (t : Fin k → ZMod p)
    (C : GSW.Ciphertext k (bitWidth p)) (row : Fin (k + 1) × Fin (bitWidth p)) :
    decryptionPhase t C row =
      (GSW.bitMatrix (ZMod p) C.matrix *ᵥ powersOfTwo p (secretVector t)) row := by
  rw [← recomposeMatrix_mulVec]
  simp [decryptionPhase, _root_.Matrix.mulVec, dotProduct, secretVector, Fin.sum_univ_succ,
    sub_eq_add_neg]

/-- Typed GSW decryption over `ZMod p` (returns `false` when `p < 2`). -/
@[expose] def decrypt {k p : ℕ} (t : Fin k → ZMod p) (C : GSW.Ciphertext k (bitWidth p)) : Bool :=
  if hp : 2 ≤ p then
    decode p (decryptionPhase t C (0, ⟨selectedDigit p, selectedDigit_lt_bitWidth hp⟩))
  else false

private theorem decode_false_of_error {p : ℕ} (hp : 2 ≤ p) (e : ℤ) (he : 8 * e.natAbs < p) :
    decode p (e : ZMod p) = false := by
  have : NeZero p := ⟨by omega⟩
  have hlo : e.natAbs < decodeLo p := by
    have hlt := lt_pow_bitWidth p
    unfold decodeLo
    split_ifs with h3
    · have h8 : 8 * 2 ^ (bitWidth p - 3) = 2 ^ bitWidth p := by
        rw [show (8 : ℕ) = 2 ^ 3 by rfl, ← pow_add]; congr 1; omega
      omega
    · have h2 := two_le_bitWidth hp
      have hbw : bitWidth p = 2 := by omega
      have hp4 : p < 4 := by rw [hbw] at hlt; omega
      omega
  rcases eq_or_lt_of_le hp with rfl | hp3
  · have he0 : e = 0 := by omega
    subst he0
    decide
  have hge : decodeHi p + decodeLo p ≤ p := by
    have hlow := pow_bitWidth_sub_one_le (by omega : 0 < p)
    unfold decodeLo decodeHi
    split_ifs with h3
    · have h4 : 4 * 2 ^ (bitWidth p - 3) = 2 ^ (bitWidth p - 1) := by
        rw [show (4 : ℕ) = 2 ^ 2 by rfl, ← pow_add]; congr 1; omega
      omega
    · omega
  have hv : ((e : ZMod p).val : ℤ) = e % (p : ℤ) := ZMod.val_intCast e
  simp only [decode, decodeResidue, Nat.mod_eq_of_lt (ZMod.val_lt _), decide_eq_false_iff_not]
  rcases le_or_gt 0 e with hnn | hneg
  · have ha : (e.natAbs : ℤ) = e := Int.natAbs_of_nonneg hnn
    have heq : (e : ZMod p).val = e.natAbs := by
      have : e % (p : ℤ) = (e.natAbs : ℤ) := by
        rw [Int.emod_eq_of_lt hnn (by omega), ha]
      omega
    omega
  · have ha : (e.natAbs : ℤ) = -e := Int.ofNat_natAbs_of_nonpos hneg.le
    have hmod : e % (p : ℤ) = (p : ℤ) - (e.natAbs : ℤ) :=
      calc e % (p : ℤ)
        _ = ((p : ℤ) * (-1) + ((p : ℤ) - (e.natAbs : ℤ))) % (p : ℤ) := by congr 1; omega
        _ = ((p : ℤ) - (e.natAbs : ℤ)) % (p : ℤ) := Int.mul_add_emod_self_left _ _ _
        _ = (p : ℤ) - (e.natAbs : ℤ) := Int.emod_eq_of_lt (by omega) (by omega)
    have heq : (e : ZMod p).val = p - e.natAbs := by omega
    omega

private theorem decode_true_of_error {p : ℕ} (hp : 2 ≤ p) (e : ℤ) (he : 8 * e.natAbs < p) :
    decode p ((2 : ZMod p) ^ selectedDigit p + (e : ZMod p)) = true := by
  have : NeZero p := ⟨by omega⟩
  have hlt := lt_pow_bitWidth p
  have hlow := pow_bitWidth_sub_one_le (by omega : 0 < p)
  have h2 := two_le_bitWidth hp
  have hband : decodeLo p + e.natAbs ≤ 2 ^ selectedDigit p ∧
      2 ^ selectedDigit p + e.natAbs < decodeHi p ∧ decodeHi p ≤ p := by
    have ⟨_, _, hhi⟩ := decodeLo_lt_decodeHi_le hp
    unfold selectedDigit decodeLo decodeHi
    split_ifs with h3
    · have h8 : 8 * 2 ^ (bitWidth p - 3) = 2 ^ bitWidth p := by
        rw [show (8 : ℕ) = 2 ^ 3 by rfl, ← pow_add]; congr 1; omega
      have h4 : 4 * 2 ^ (bitWidth p - 3) = 2 ^ (bitWidth p - 1) := by
        rw [show (4 : ℕ) = 2 ^ 2 by rfl, ← pow_add]; congr 1; omega
      have hsd : 2 ^ (bitWidth p - 2) = 2 * 2 ^ (bitWidth p - 3) := by
        rw [show bitWidth p - 2 = (bitWidth p - 3) + 1 by omega, pow_succ']
      omega
    · have hbw : bitWidth p = 2 := by omega
      have hp4 : p < 4 := by rw [hbw] at hlt; omega
      rw [hbw]
      omega
  let n : ℕ := ((2 ^ selectedDigit p : ℕ) + e).toNat
  have hn_cast : (n : ℤ) = (2 ^ selectedDigit p : ℕ) + e := by
    have hnn : (0 : ℤ) ≤ (2 ^ selectedDigit p : ℕ) + e := by omega
    exact Int.toNat_of_nonneg hnn
  have hcast : ((2 : ZMod p) ^ selectedDigit p + (e : ZMod p)) = (n : ZMod p) := by
    have := congrArg (Int.cast (R := ZMod p)) hn_cast
    simpa using this.symm
  rw [hcast]
  have hval : (n : ZMod p).val = n := by
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
  simp only [decode, decodeResidue, hval, Nat.mod_eq_of_lt (by omega : n < p),
    decide_eq_true_eq]
  omega

/-- Scalar decoding recovers `μ` for every `p ≥ 2` whenever `8 * e.natAbs < p`. -/
theorem decode_eq_of_error {p : ℕ} (hp : 2 ≤ p) (μ : Bool) (e : ℤ) (he : 8 * e.natAbs < p) :
    decode p ((μ.toNat : ZMod p) * (2 : ZMod p) ^ selectedDigit p + (e : ZMod p)) = μ := by
  cases μ
  · simpa using decode_false_of_error hp e he
  · simpa using decode_true_of_error hp e he

/-- Any ciphertext satisfying `HasError` with integer error below `p / 8` decrypts to `μ`. -/
theorem decrypt_eq_of_hasError {k p : ℕ} (hp : 2 ≤ p) (t : Fin k → ZMod p)
    (C : GSW.Ciphertext k (bitWidth p)) (μ : Bool)
    (error : Fin (k + 1) × Fin (bitWidth p) → ℤ)
    (hC : HasError t C μ error) (herror : ∀ i, 8 * (error i).natAbs < p) :
    decrypt t C = μ := by
  let row : Fin (k + 1) × Fin (bitWidth p) := (0, ⟨selectedDigit p, selectedDigit_lt_bitWidth hp⟩)
  simp only [decrypt, dite_eq_left hp]
  rw [decryptionPhase_eq_mulVec, hC]
  simpa [row, powersOfTwo, secretVector, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_one] using
    decode_eq_of_error hp μ (error row) (herror row)

/-- Fresh GSW encryption over `ZMod p` (`p ≥ 2`) decrypts cleanly whenever `8 * (m * B) < p`. -/
theorem decrypt_encryptWithCoins {k m p bound : ℕ} (hp : 2 ≤ p)
    (B : _root_.Matrix (Fin m) (Fin k) (ZMod p)) (t : Fin k → ZMod p) (error : Fin m → ℤ)
    (μ : Bool) (R : _root_.Matrix (Fin (k + 1) × Fin (bitWidth p)) (Fin m) Bool)
    (herror : ∀ j, (error j).natAbs ≤ bound) (hmargin : 8 * (m * bound) < p) :
    decrypt t (encryptWithCoins (LWE.publicMatrix B t fun i => (error i : ZMod p)) μ R) = μ := by
  refine decrypt_eq_of_hasError hp t _ μ _ (encryptWithCoins_hasError B t error μ R) fun i => ?_
  have hle := GSW.encryptionError_natAbs_le R error herror i
  exact (Nat.mul_le_mul_left 8 (by simpa using hle)).trans_lt hmargin

/-- Homomorphic NAND over `ZMod p` (`p ≥ 2`) decrypts cleanly under its propagated noise bound. -/
theorem decrypt_nand {k p bound₁ bound₂ : ℕ} (hp : 2 ≤ p)
    (t : Fin k → ZMod p) (C₁ C₂ : GSW.Ciphertext k (bitWidth p)) (μ₁ μ₂ : Bool)
    (error₁ error₂ : Fin (k + 1) × Fin (bitWidth p) → ℤ)
    (hC₁ : HasError t C₁ μ₁ error₁) (hC₂ : HasError t C₂ μ₂ error₂)
    (herror₁ : ∀ i, (error₁ i).natAbs ≤ bound₁) (herror₂ : ∀ i, (error₂ i).natAbs ≤ bound₂)
    (hmargin : 8 * (bound₁ + rows k p * bound₂) < p) :
    decrypt t (nand C₁ C₂) = !(μ₁ && μ₂) := by
  refine decrypt_eq_of_hasError hp t _ _ _ (nand_hasError t C₁ C₂ μ₁ μ₂ error₁ error₂ hC₁ hC₂)
    fun i => ?_
  have hle := GSW.nandError_natAbs_le C₁.matrix μ₂ error₁ error₂ herror₁ herror₂ i
  exact (Nat.mul_le_mul_left 8
    (by simpa [rows, Fintype.card_prod, Fintype.card_fin] using hle)).trans_lt hmargin

/-! ### Serialized codecs and executable algorithms -/

/-- Serialize a secret vector `t : Fin k → ZMod p` into `k * bitWidth p` LSB-first bits. -/
@[expose] def serializeSecret {k p : ℕ} (t : Fin k → ZMod p) : List Bool :=
  Cslib.Matrix.buildBinary 1 k (bitWidth p) fun _ j =>
    if hj : j < k then (t ⟨j, hj⟩).val else 0

/-- Total decoder for a `k * bitWidth p`-bit secret word into `Fin k → ZMod p`. -/
@[expose] def decodeSecret (k p : ℕ) (word : List Bool) : Fin k → ZMod p :=
  fun j => (Cslib.Matrix.binaryEntry k (bitWidth p) word 0 j.val : ZMod p)

/-- Serialize a public matrix `A : Matrix (Fin m) (Fin (k + 1)) (ZMod p)` into
`m * (k + 1) * bitWidth p` LSB-first bits. -/
@[expose] def serializePublicMatrix {k m p : ℕ}
    (A : _root_.Matrix (Fin m) (Fin (k + 1)) (ZMod p)) : List Bool :=
  Cslib.Matrix.buildBinary m (k + 1) (bitWidth p) fun i j =>
    if hi : i < m then if hj : j < k + 1 then (A ⟨i, hi⟩ ⟨j, hj⟩).val else 0 else 0

/-- Total decoder for a public-matrix bit word into `Matrix (Fin m) (Fin (k + 1)) (ZMod p)`. -/
@[expose] def decodePublicMatrix (k m p : ℕ) (word : List Bool) :
    _root_.Matrix (Fin m) (Fin (k + 1)) (ZMod p) :=
  fun i j => (Cslib.Matrix.binaryEntry (k + 1) (bitWidth p) word i.val j.val : ZMod p)

@[simp, scoped grind =] theorem length_serializeSecret {k p : ℕ} (t : Fin k → ZMod p) :
    (serializeSecret t).length = secretWidth k p := by
  simp [serializeSecret, secretWidth]

@[simp, scoped grind =] theorem length_serializePublicMatrix {k m p : ℕ}
    (A : _root_.Matrix (Fin m) (Fin (k + 1)) (ZMod p)) :
    (serializePublicMatrix A).length = m * (k + 1) * bitWidth p := by
  simp [serializePublicMatrix]

/-- Canonical serialized secret words decode identically for every `NeZero p`. -/
@[simp] theorem decode_serializeSecret {k p : ℕ} [NeZero p] (t : Fin k → ZMod p) :
    decodeSecret k p (serializeSecret t) = t := by
  funext j
  have hlt : (t j).val < 2 ^ bitWidth p := lt_trans (ZMod.val_lt (t j)) (lt_pow_bitWidth p)
  have hb := Cslib.Matrix.binaryEntry_buildBinary (rows := 1) (cols := k) (w := bitWidth p)
    (fun _ j' => if hj : j' < k then (t ⟨j', hj⟩).val else 0) ⟨0, Nat.one_pos⟩ j
    (by simpa [j.isLt] using hlt)
  simp only [decodeSecret, serializeSecret, hb, j.isLt, ↓reduceDIte, ZMod.natCast_zmod_val]

/-- Canonical serialized public matrices decode identically for every `NeZero p`. -/
@[simp] theorem decode_serializePublicMatrix {k m p : ℕ} [NeZero p]
    (A : _root_.Matrix (Fin m) (Fin (k + 1)) (ZMod p)) :
    decodePublicMatrix k m p (serializePublicMatrix A) = A := by
  ext i j
  have hlt : (A i j).val < 2 ^ bitWidth p := lt_trans (ZMod.val_lt (A i j)) (lt_pow_bitWidth p)
  have hb := Cslib.Matrix.binaryEntry_buildBinary (rows := m) (cols := k + 1) (w := bitWidth p)
    (fun i' j' => if hi : i' < m then if hj : j' < k + 1 then (A ⟨i', hi⟩ ⟨j', hj⟩).val else 0
      else 0) i j (by simpa [i.isLt, j.isLt] using hlt)
  simp only [decodePublicMatrix, serializePublicMatrix, hb, i.isLt, j.isLt, ↓reduceDIte,
    ZMod.natCast_zmod_val]

/-- Build a serialized secret word from a list of residue values. -/
@[expose] def secretWord (k p : ℕ) (secretVals : List ℕ) : List Bool :=
  Cslib.Matrix.buildBinary 1 k (bitWidth p) fun _ j => secretVals.getD j 0 % p

/-- Build a serialized LWE public matrix `[B * t + e | B]` word from raw residue lists. -/
@[expose] def publicMatrixWord (k m p : ℕ) (bRows : List (List ℕ))
    (secretVals errVals : List ℕ) : List Bool :=
  Cslib.Matrix.buildBinary m (k + 1) (bitWidth p) fun i j =>
    if j = 0 then
      let row := bRows.getD i []
      let dot := ((List.range k).map fun t => row.getD t 0 * secretVals.getD t 0).sum
      (dot + errVals.getD i 0) % p
    else
      (bRows.getD i []).getD (j - 1) 0 % p

@[simp, scoped grind =] theorem length_secretWord (k p : ℕ) (secretVals : List ℕ) :
    (secretWord k p secretVals).length = secretWidth k p := by
  simp [secretWord, secretWidth]

@[simp, scoped grind =] theorem length_publicMatrixWord (k m p : ℕ)
    (bRows : List (List ℕ)) (secretVals errVals : List ℕ) :
    (publicMatrixWord k m p bRows secretVals errVals).length = m * (k + 1) * bitWidth p := by
  simp [publicMatrixWord]

/-- Strict-PPT key generation for `PrimeGSW` using `ProbComp.sampleModNat` for uniform residues
and the supplied noise sampler `noiseSample : ProbComp (ZMod p)`. -/
@[expose] noncomputable def keyGenSerialized (k m p prec : ℕ)
    (noiseSample : ProbComp (ZMod p)) : ProbComp (List Bool × List Bool) := do
  let secretVals ← OracleComp.replicate k (ProbComp.sampleModNat (p.size + prec) p)
  let bRows ← OracleComp.replicate m
    (OracleComp.replicate k (ProbComp.sampleModNat (p.size + prec) p))
  let errVals ← OracleComp.replicate m (ZMod.val <$> noiseSample)
  return (publicMatrixWord k m p bRows secretVals errVals, secretWord k p secretVals)

/-- Modular natural subtraction `(a - b) mod p` avoiding integer division. -/
@[expose] def natSubMod (p a b : ℕ) : ℕ :=
  (a % p + (p - b % p)) % p

/-- For `0 < p`, `natSubMod p a b` equals the canonical `ZMod p` difference
`((a : ZMod p) - (b : ZMod p)).val`. -/
theorem natSubMod_eq_val {p : ℕ} [NeZero p] (a b : ℕ) :
    natSubMod p a b = ((a : ZMod p) - (b : ZMod p)).val := by
  have hp : 0 < p := NeZero.pos p
  have hlt : b % p < p := Nat.mod_lt b hp
  have hcast : ((natSubMod p a b : ℕ) : ZMod p) = (a : ZMod p) - (b : ZMod p) := by
    simp only [natSubMod, ZMod.natCast_mod, Nat.cast_add, Nat.cast_sub hlt.le,
      ZMod.natCast_self]
    ring
  have hval := congrArg ZMod.val hcast
  have hmod : natSubMod p a b < p := Nat.mod_lt _ hp
  rwa [ZMod.val_natCast, Nat.mod_eq_of_lt hmod] at hval

/-- One modular entry of `μ • G + R * A` before bit decomposition. -/
@[expose] def encryptEntry (k m p : ℕ) (publicWord : List Bool) (μ : Bool)
    (coins : GSW.SerializedCoins) (i d j : ℕ) : ℕ :=
  ((if i = j then μ.toNat * 2 ^ d else 0) +
    ((List.range m).map fun r =>
      if ((coins.getD i []).getD d []).getD r false then
        Cslib.Matrix.binaryEntry (k + 1) (bitWidth p) publicWord r j else 0).sum) % p

/-- Executable bit-word encryption given explicit binary coins. -/
@[expose] def encryptWithCoinsSerialized (k m p : ℕ) (publicWord : List Bool) (μ : Bool)
    (coins : GSW.SerializedCoins) : List Bool :=
  (List.range (k + 1)).flatMap fun i =>
    (List.range (bitWidth p)).flatMap fun d =>
      (List.range (k + 1)).flatMap fun j =>
        lowBits (bitWidth p) (encryptEntry k m p publicWord μ coins i d j)

/-- Executable probabilistic encryption sampling fresh binary coins via
`GSW.sampleCoinsSerialized`. -/
@[expose] noncomputable def encryptSerialized (k m p : ℕ) (publicWord : List Bool) (μ : Bool) :
    ProbComp (List Bool) := do
  let coins ← GSW.sampleCoinsSerialized k m (bitWidth p)
  return encryptWithCoinsSerialized k m p publicWord μ coins

/-- Compute the selected-row modular phase residue directly on serialized bit words. -/
@[expose] def decryptResidue (k p : ℕ) (secret ciphertext : List Bool) : ℕ :=
  let w := bitWidth p
  let r := selectedDigit p
  let c0 := Cslib.Matrix.binaryEntry (k + 1) w ciphertext r 0
  let dot := ((List.range k).map fun j =>
    Cslib.Matrix.binaryEntry (k + 1) w ciphertext r (j + 1) *
      Cslib.Matrix.binaryEntry k w secret 0 j).sum
  natSubMod p c0 dot

/-- Total serialized decryption over `ZMod p` (returns `false` for `p < 2`). -/
@[expose] def decryptSerialized (k p : ℕ) (secret ciphertext : List Bool) : Bool :=
  if 2 ≤ p then decodeResidue p (decryptResidue k p secret ciphertext) else false

/-- One modular entry of `G - left * recompose(right)` before bit decomposition. -/
@[expose] def nandEntry (k p : ℕ) (left right : List Bool) (i d j : ℕ) : ℕ :=
  let w := bitWidth p
  let g := if i = j then 2 ^ d else 0
  let prod := ((List.range (k + 1)).map fun r =>
    ((List.range w).map fun l =>
      if left.getD ((i * w + d) * ((k + 1) * w) + r * w + l) false then
        Cslib.Matrix.binaryEntry (k + 1) w right (r * w + l) j else 0).sum).sum
  natSubMod p g prod

/-- Total serialized homomorphic NAND over `ZMod p`. -/
@[expose] def nandSerialized (k p : ℕ) (left right : List Bool) : List Bool :=
  let w := bitWidth p
  (List.range (k + 1)).flatMap fun i =>
    (List.range w).flatMap fun d =>
      (List.range (k + 1)).flatMap fun j => lowBits w (nandEntry k p left right i d j)

/-- Total serialized noiseless constant ciphertext over `ZMod p`. -/
@[expose] def constSerialized (k p : ℕ) (μ : Bool) : List Bool :=
  let w := bitWidth p
  (List.range (k + 1)).flatMap fun i =>
    (List.range w).flatMap fun d =>
      (List.range (k + 1)).flatMap fun j =>
        lowBits w ((if μ ∧ i = j then 2 ^ d else 0) % p)

@[simp, scoped grind =] theorem length_encryptWithCoinsSerialized (k m p : ℕ)
    (publicWord : List Bool) (μ : Bool) (coins : GSW.SerializedCoins) :
    (encryptWithCoinsSerialized k m p publicWord μ coins).length = ciphertextWidth k p := by
  simp [encryptWithCoinsSerialized, ciphertextWidth, rows, List.length_flatMap, Nat.mul_assoc]

@[simp, scoped grind =] theorem length_nandSerialized (k p : ℕ) (left right : List Bool) :
    (nandSerialized k p left right).length = ciphertextWidth k p := by
  simp [nandSerialized, ciphertextWidth, rows, List.length_flatMap, Nat.mul_assoc]

@[simp, scoped grind =] theorem length_constSerialized (k p : ℕ) (μ : Bool) :
    (constSerialized k p μ).length = ciphertextWidth k p := by
  simp [constSerialized, ciphertextWidth, rows, List.length_flatMap, Nat.mul_assoc]

/-! ### Exact bridges between serialized and typed operations -/

private theorem binaryEntry_eq_recompose_decodeCiphertext (k p : ℕ) (word : List Bool)
    (i : Fin (k + 1)) (d : Fin (bitWidth p)) (j : Fin (k + 1)) :
    (Cslib.Matrix.binaryEntry (k + 1) (bitWidth p) word (i.val * bitWidth p + d.val) j.val :
      ZMod p) =
      recomposeMatrix p (GSW.bitMatrix (ZMod p) (GSW.decodeCiphertext k (bitWidth p) word).matrix)
        (i, d) j := by
  unfold Cslib.Matrix.binaryEntry
  let w := bitWidth p
  have hbound : (i.val * w + d.val) * (k + 1) + j.val < ((k + 1) * w) * (k + 1) := by
    have h1 : i.val * w + d.val < (k + 1) * w := by
      simpa [finProdFinEquiv, Nat.add_comm, Nat.mul_comm] using (finProdFinEquiv (i, d)).isLt
    have h2 : (i.val * w + d.val + 1) * (k + 1) ≤ ((k + 1) * w) * (k + 1) :=
      Nat.mul_le_mul_right _ h1
    nlinarith [j.isLt]
  rw [listRow_eq_ofFn w ⟨(i.val * w + d.val) * (k + 1) + j.val, hbound⟩,
    Nat.foldr_bit_ofFn, Nat.cast_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, GSW.bitMatrix_apply,
    GSW.decodeCiphertext_apply, block, ofList, finProdFinEquiv, Equiv.coe_fn_mk, w]
  congr 4
  ring

/-- `encryptEntry` equals the canonical `ZMod p` residue of `μ • G + R * A`. -/
private theorem encryptEntry_eq {k m p : ℕ} (publicWord : List Bool) (μ : Bool)
    (coins : GSW.SerializedCoins) (i : Fin (k + 1)) (d : Fin (bitWidth p)) (j : Fin (k + 1)) :
    encryptEntry k m p publicWord μ coins i.val d.val j.val =
      (((μ.toNat : ZMod p) • gadgetMatrix k p +
        GSW.bitMatrix (ZMod p) (GSW.decodeCoins k m (bitWidth p) coins) *
          decodePublicMatrix k m p publicWord) (i, d) j).val := by
  unfold encryptEntry
  rw [List.map_range_eq_ofFn, List.sum_ofFn, ← ZMod.val_natCast]
  congr 1
  rw [Nat.cast_add, Nat.cast_sum, _root_.Matrix.add_apply, _root_.Matrix.smul_apply,
    _root_.Matrix.mul_apply, gadgetMatrix_apply]
  congr 1
  · by_cases h : i = j <;> simp [h, Fin.val_inj]
  · refine Finset.sum_congr rfl fun r _ => ?_
    rw [GSW.bitMatrix_apply, decodePublicMatrix]
    cases h : ((coins.getD i.val []).getD d.val []).getD r.val false <;>
      simp only [GSW.decodeCoins, h, Bool.false_eq_true, ↓reduceIte,
        Bool.toNat_false, Bool.toNat_true, Nat.cast_zero, Nat.cast_one, zero_mul, one_mul]

/-- Serialized deterministic encryption matches typed `encryptWithCoins` on decoded inputs. -/
theorem encryptWithCoinsSerialized_eq {k m p : ℕ} (publicWord : List Bool) (μ : Bool)
    (coins : GSW.SerializedCoins) :
    encryptWithCoinsSerialized k m p publicWord μ coins =
      GSW.serializeCiphertext
        (encryptWithCoins (decodePublicMatrix k m p publicWord) μ
          (GSW.decodeCoins k m (bitWidth p) coins)) := by
  rw [encryptWithCoins_eq_decomposeMatrix]
  simp only [encryptWithCoinsSerialized, GSW.serializeCiphertext, List.flatMap_def,
    List.map_range_eq_ofFn, lowBits_eq_ofFn, ofFn_blocksEquiv_symm,
    encryptEntry_eq, decomposeMatrix, bitDecomp]

/-- Serialized deterministic encryption commutes with canonical serialization. -/
theorem encryptWithCoinsSerialized_serialize {k m p : ℕ}
    (A : _root_.Matrix (Fin m) (Fin (k + 1)) (ZMod p)) (μ : Bool)
    (coins : _root_.Matrix (Fin (k + 1) × Fin (bitWidth p)) (Fin m) Bool) :
    encryptWithCoinsSerialized k m p (serializePublicMatrix A) μ (GSW.serializeCoins coins) =
      GSW.serializeCiphertext (encryptWithCoins A μ coins) := by
  rcases eq_or_ne p 0 with rfl | hp
  · rw [encryptWithCoinsSerialized_eq]
    congr 1
  · have : NeZero p := ⟨hp⟩
    rw [encryptWithCoinsSerialized_eq, decode_serializePublicMatrix, GSW.decode_serializeCoins]

/-- `decryptResidue` recovers the exact selected-row modular phase for `p ≥ 2`. -/
theorem decryptResidue_eq {k p : ℕ} (hp : 2 ≤ p) (secret ciphertext : List Bool) :
    decryptResidue k p secret ciphertext =
      (decryptionPhase (decodeSecret k p secret) (GSW.decodeCiphertext k (bitWidth p) ciphertext)
        (0, ⟨selectedDigit p, selectedDigit_lt_bitWidth hp⟩)).val := by
  have : NeZero p := ⟨by omega⟩
  unfold decryptResidue
  rw [natSubMod_eq_val, List.map_range_eq_ofFn, List.sum_ofFn, Nat.cast_sum]
  congr 1
  simp only [decryptionPhase, decodeSecret]
  congr 1
  · simpa using binaryEntry_eq_recompose_decodeCiphertext k p ciphertext 0
      ⟨selectedDigit p, selectedDigit_lt_bitWidth hp⟩ 0
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [Nat.cast_mul]
    congr 1
    simpa using binaryEntry_eq_recompose_decodeCiphertext k p ciphertext 0
      ⟨selectedDigit p, selectedDigit_lt_bitWidth hp⟩ j.succ

/-- Total serialized decryption agrees with typed `decrypt` on all raw bit words. -/
theorem decryptSerialized_eq (k p : ℕ) (secret ciphertext : List Bool) :
    decryptSerialized k p secret ciphertext =
      decrypt (decodeSecret k p secret) (GSW.decodeCiphertext k (bitWidth p) ciphertext) := by
  by_cases hp : 2 ≤ p
  · simp only [decryptSerialized, decrypt, hp, ↓reduceIte, ↓reduceDIte, decode,
      decryptResidue_eq hp]
  · simp only [decryptSerialized, decrypt, hp, ↓reduceIte, ↓reduceDIte]

/-- Canonical serialized secrets and ciphertexts decrypt identically to typed `decrypt`. -/
@[simp] theorem decryptSerialized_serialize {k p : ℕ}
    (secret : Fin k → ZMod p) (C : GSW.Ciphertext k (bitWidth p)) :
    decryptSerialized k p (serializeSecret secret) (GSW.serializeCiphertext C) =
      decrypt secret C := by
  rcases eq_or_ne p 0 with rfl | hp
  · rfl
  · have : NeZero p := ⟨hp⟩
    rw [decryptSerialized_eq, decode_serializeSecret, GSW.decode_serializeCiphertext]

/-- `nandEntry` equals the canonical residue of `G - left * recompose(right)`. -/
private theorem nandEntry_eq {k p : ℕ} (left right : List Bool)
    (i : Fin (k + 1)) (d : Fin (bitWidth p)) (j : Fin (k + 1)) :
    nandEntry k p left right i.val d.val j.val =
      ((gadgetMatrix k p -
        GSW.bitMatrix (ZMod p) (GSW.decodeCiphertext k (bitWidth p) left).matrix *
        recomposeMatrix p
          (GSW.bitMatrix (ZMod p) (GSW.decodeCiphertext k (bitWidth p) right).matrix))
          (i, d) j).val := by
  rcases eq_or_ne p 0 with rfl | hp
  · exact Fin.elim0 d
  · have : NeZero p := ⟨hp⟩
    unfold nandEntry
    rw [natSubMod_eq_val, List.map_range_eq_ofFn, List.sum_ofFn]
    simp only [List.map_range_eq_ofFn, List.sum_ofFn, Nat.cast_sum]
    congr 1
    simp only [_root_.Matrix.sub_apply, _root_.Matrix.mul_apply, gadgetMatrix_apply]
    congr 1
    · by_cases h : i = j <;> simp [h, Fin.val_inj]
    · rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun l _ => ?_
      rw [GSW.bitMatrix_apply, GSW.decodeCiphertext_apply,
        ← binaryEntry_eq_recompose_decodeCiphertext]
      split_ifs with h <;> simp_all

/-- Serialized NAND matches typed `nand` on all raw bit words. -/
theorem nandSerialized_eq {k p : ℕ} (left right : List Bool) :
    nandSerialized k p left right = GSW.serializeCiphertext
      (nand (GSW.decodeCiphertext k (bitWidth p) left)
        (GSW.decodeCiphertext k (bitWidth p) right)) := by
  rw [nand_eq_decomposeMatrix]
  simp only [nandSerialized, GSW.serializeCiphertext, List.flatMap_def,
    List.map_range_eq_ofFn, lowBits_eq_ofFn, ofFn_blocksEquiv_symm,
    nandEntry_eq, decomposeMatrix, bitDecomp]

@[simp] theorem decode_nandSerialized {k p : ℕ} (left right : List Bool) :
    GSW.decodeCiphertext k (bitWidth p) (nandSerialized k p left right) =
      nand (GSW.decodeCiphertext k (bitWidth p) left)
        (GSW.decodeCiphertext k (bitWidth p) right) := by
  rw [nandSerialized_eq, GSW.decode_serializeCiphertext]

@[simp] theorem nandSerialized_serialize {k p : ℕ}
    (left right : GSW.Ciphertext k (bitWidth p)) :
    nandSerialized k p (GSW.serializeCiphertext left) (GSW.serializeCiphertext right) =
      GSW.serializeCiphertext (nand left right) := by
  rw [nandSerialized_eq, GSW.decode_serializeCiphertext, GSW.decode_serializeCiphertext]

private theorem constEntry_eq {k p : ℕ} (μ : Bool)
    (i : Fin (k + 1)) (d : Fin (bitWidth p)) (j : Fin (k + 1)) :
    (if μ = true ∧ i.val = j.val then 2 ^ d.val else 0) % p =
      (((μ.toNat : ZMod p) • gadgetMatrix k p) (i, d) j).val := by
  rw [← ZMod.val_natCast, _root_.Matrix.smul_apply, gadgetMatrix_apply, smul_eq_mul]
  congr 1
  by_cases h : i = j
  · cases μ <;> simp [h]
  · simp [h, Fin.val_ne_of_ne h]

/-- Serialized noiseless constant agrees with typed `constCiphertext`. -/
theorem constSerialized_eq {k p : ℕ} (μ : Bool) :
    constSerialized k p μ = GSW.serializeCiphertext (constCiphertext k p μ) := by
  rw [constCiphertext_eq_decomposeMatrix]
  simp only [constSerialized, GSW.serializeCiphertext, List.flatMap_def,
    List.map_range_eq_ofFn, lowBits_eq_ofFn, ofFn_blocksEquiv_symm,
    constEntry_eq, decomposeMatrix, bitDecomp]

/-! ### Bounded error and homomorphic Boolean-circuit evaluation -/

/-- A serialized ciphertext word of exact length `ciphertextWidth k p` encrypting `μ` under
`secret` with coordinatewise integer error at most `bound`. -/
@[expose] def BoundedError (k p : ℕ) (secret : List Bool) (bound : ℕ) (μ : Bool)
    (ciphertext : List Bool) : Prop :=
  ciphertext.length = ciphertextWidth k p ∧
    ∃ error, HasError (decodeSecret k p secret)
      (GSW.decodeCiphertext k (bitWidth p) ciphertext) μ error ∧
      ∀ i, (error i).natAbs ≤ bound

namespace BoundedError

variable {k p : ℕ} {secret : List Bool} {bound bound₁ bound₂ : ℕ} {μ μ₁ μ₂ : Bool}
  {ciphertext left right : List Bool}

/-- Monotonicity of the integer error cap. -/
theorem mono (h : BoundedError k p secret bound μ ciphertext) {bound' : ℕ}
    (hle : bound ≤ bound') : BoundedError k p secret bound' μ ciphertext :=
  let ⟨hl, e, he, hb⟩ := h
  ⟨hl, e, he, fun i => (hb i).trans hle⟩

/-- Any ciphertext with error strictly below `p / 8` decrypts to its plaintext bit. -/
theorem decryptSerialized_eq (h : BoundedError k p secret bound μ ciphertext) (hp : 2 ≤ p)
    (hmargin : 8 * bound < p) : decryptSerialized k p secret ciphertext = μ :=
  let ⟨_, _, he, hb⟩ := h
  (PrimeGSW.decryptSerialized_eq k p secret ciphertext).trans
    (decrypt_eq_of_hasError hp _ _ _ _ he fun i => (Nat.mul_le_mul_left 8 (hb i)).trans_lt hmargin)

/-- Homomorphic NAND of `B₁`- and `B₂`-bounded words is `B₁ + rows k p * B₂`-bounded. -/
theorem nandSerialized (hleft : BoundedError k p secret bound₁ μ₁ left)
    (hright : BoundedError k p secret bound₂ μ₂ right) :
    BoundedError k p secret (bound₁ + rows k p * bound₂) (!(μ₁ && μ₂))
      (PrimeGSW.nandSerialized k p left right) := by
  obtain ⟨_, e₁, he₁, hb₁⟩ := hleft
  obtain ⟨_, e₂, he₂, hb₂⟩ := hright
  refine ⟨length_nandSerialized k p left right,
    GSW.nandError (GSW.decodeCiphertext k (bitWidth p) left).matrix μ₂ e₁ e₂, ?_, fun i => ?_⟩
  · rw [decode_nandSerialized]
    exact nand_hasError _ _ _ _ _ _ _ he₁ he₂
  · simpa [rows, Fintype.card_prod, Fintype.card_fin] using
      GSW.nandError_natAbs_le (GSW.decodeCiphertext k (bitWidth p) left).matrix μ₂ e₁ e₂ hb₁ hb₂ i

end BoundedError

/-- A serialized noiseless constant is `0`-bounded under every secret word. -/
theorem boundedError_constSerialized {k p : ℕ} (secret : List Bool) (μ : Bool) :
    BoundedError k p secret 0 μ (constSerialized k p μ) := by
  refine ⟨length_constSerialized k p μ, 0, ?_, fun _ => by simp⟩
  rw [constSerialized_eq, GSW.decode_serializeCiphertext]
  exact constCiphertext_hasError _ μ

private theorem decode_publicMatrixWord {k m p : ℕ} [NeZero p]
    (bRows : List (List ℕ)) (secretVals errVals : List ℕ) :
    decodePublicMatrix k m p (publicMatrixWord k m p bRows secretVals errVals) =
      LWE.publicMatrix
        (fun (i : Fin m) (j : Fin k) => ((bRows.getD i.val []).getD j.val 0 : ZMod p))
        (decodeSecret k p (secretWord k p secretVals))
        (fun i : Fin m => (errVals.getD i.val 0 : ZMod p)) := by
  have hp : 0 < p := NeZero.pos p
  ext i j
  have hent : Cslib.Matrix.binaryEntry (k + 1) (bitWidth p)
      (publicMatrixWord k m p bRows secretVals errVals) i.val j.val =
      (if j.val = 0 then
        (((List.range k).map fun t => (bRows.getD i.val []).getD t 0 * secretVals.getD t 0).sum +
          errVals.getD i.val 0) % p
      else (bRows.getD i.val []).getD (j.val - 1) 0 % p) := by
    refine Cslib.Matrix.binaryEntry_buildBinary (rows := m) (cols := k + 1) (w := bitWidth p)
      _ i j ?_
    split_ifs <;> exact lt_trans (Nat.mod_lt _ hp) (lt_pow_bitWidth p)
  have hsec (t : Fin k) : decodeSecret k p (secretWord k p secretVals) t =
      (secretVals.getD t.val 0 : ZMod p) := by
    have hs := Cslib.Matrix.binaryEntry_buildBinary (rows := 1) (cols := k) (w := bitWidth p)
      (fun _ j' => secretVals.getD j' 0 % p) ⟨0, Nat.one_pos⟩ t
      (lt_trans (Nat.mod_lt _ hp) (lt_pow_bitWidth p))
    simp only [decodeSecret, secretWord, hs, ZMod.natCast_mod]
  simp only [decodePublicMatrix, hent]
  refine Fin.cases ?_ (fun c => ?_) j
  · simp only [Fin.val_zero, ↓reduceIte, ZMod.natCast_mod, Nat.cast_add, List.map_range_eq_ofFn,
      List.sum_ofFn, Nat.cast_sum, Nat.cast_mul, LWE.publicMatrix, Fin.cons_zero,
      _root_.Matrix.mulVec, dotProduct, hsec]
  · simp [LWE.publicMatrix, Fin.cons_succ]

/-- Every supported key pair from `keyGenSerialized` has exact secret-key length
`secretWidth k p`. -/
theorem secret_length_of_mem_support_keyGenSerialized {k m p prec : ℕ}
    {noiseSample : ProbComp (ZMod p)} {keys : List Bool × List Bool}
    (hkeys : keys ∈ (ProbComp.eval (keyGenSerialized k m p prec noiseSample)).support) :
    keys.2.length = secretWidth k p := by
  simp only [keyGenSerialized, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hkeys
  obtain ⟨_, _, _, _, _, _, rfl⟩ := hkeys
  exact length_secretWord k p _

/-- Every supported fresh encryption under a supported key has error bounded by `m * bound`. -/
theorem boundedError_encryptSerialized {k m p prec bound : ℕ}
    {noiseSample : ProbComp (ZMod p)}
    (hnoise : ∀ e ∈ (ProbComp.eval noiseSample).support, (ZMod.valMinAbs e).natAbs ≤ bound)
    {keys : List Bool × List Bool}
    (hkeys : keys ∈ (ProbComp.eval (keyGenSerialized k m p prec noiseSample)).support) (μ : Bool)
    {ct : List Bool}
    (hct : ct ∈ (ProbComp.eval (encryptSerialized k m p keys.1 μ)).support) :
    BoundedError k p keys.2 (m * bound) μ ct := by
  simp only [encryptSerialized, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hct
  obtain ⟨coins, _, rfl⟩ := hct
  rcases eq_or_ne p 0 with rfl | hp
  · exact ⟨length_encryptWithCoinsSerialized k m 0 _ μ coins, 0,
      funext fun ⟨_, d⟩ => Fin.elim0 d, fun ⟨_, d⟩ => Fin.elim0 d⟩
  · have : NeZero p := ⟨hp⟩
    simp only [keyGenSerialized, ProbComp.eval_bind, ProbComp.eval_pure,
      PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hkeys
    obtain ⟨sVals, _, bRows, _, errVals, herrVals, rfl⟩ := hkeys
    obtain ⟨hlen, hmem⟩ := (ProbComp.mem_support_replicate_iff m _ errVals).mp herrVals
    let errInt : Fin m → ℤ := fun i => ZMod.valMinAbs (errVals.getD i.val 0 : ZMod p)
    refine ⟨length_encryptWithCoinsSerialized k m p _ μ coins,
      GSW.encryptionError (GSW.decodeCoins k m (bitWidth p) coins) errInt, ?_, fun i => ?_⟩
    · rw [encryptWithCoinsSerialized_eq, GSW.decode_serializeCiphertext, decode_publicMatrixWord]
      have herrEq : (fun i : Fin m => (errVals.getD i.val 0 : ZMod p)) =
          fun i => (errInt i : ZMod p) := funext fun i => (ZMod.coe_valMinAbs _).symm
      rw [herrEq]
      exact encryptWithCoins_hasError _ _ errInt μ _
    · have hbound : ∀ j : Fin m, (errInt j).natAbs ≤ bound := fun j => by
        have hj : j.val < errVals.length := hlen.symm ▸ j.isLt
        have hmemj := hmem errVals[j.val] (List.getElem_mem hj)
        simp only [ProbComp.eval_map, PMF.mem_support_map_iff] at hmemj
        obtain ⟨e, he, hval⟩ := hmemj
        have heq : (errVals.getD j.val 0 : ZMod p) = e := by
          simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some,
            ← hval, ZMod.natCast_zmod_val]
        simpa only [errInt, heq] using hnoise e he
      simpa using GSW.encryptionError_natAbs_le (GSW.decodeCoins k m (bitWidth p) coins) errInt
        hbound i

/-- Evaluate one layered Boolean-circuit node on serialized `PrimeGSW` ciphertexts. -/
@[expose] def evaluateNode (k p : ℕ) (wires : List (List Bool)) : Layered.Node → List Bool
  | .const μ => constSerialized k p μ
  | .copy i => (wires.getD i []).take (ciphertextWidth k p)
  | .nand i j => nandSerialized k p (wires.getD i []) (wires.getD j [])

/-- Evaluate one layer of nodes in parallel. -/
@[expose] def evaluateLayer (k p : ℕ) (wires : List (List Bool)) (layer : List Layered.Node) :
    List (List Bool) :=
  layer.map (evaluateNode k p wires)

/-- Evaluate a sequence of layers in order. -/
@[expose] def evaluateLayers (k p : ℕ) (wires : List (List Bool))
    (layers : List (List Layered.Node)) : List (List Bool) :=
  layers.foldl (evaluateLayer k p) wires

/-- Compile a single-output Boolean circuit into NAND layers and evaluate it homomorphically. -/
@[expose] def evaluateCircuit (k p : ℕ) (C : Σ m, Circuit signature m 1)
    (inputs : List (List Bool)) : List Bool :=
  let compiled := Layered.compile C.1 C.2.code
  (evaluateLayers k p inputs compiled.1).getD (compiled.2.headD 0) []

/-- Every node output has length at most `ciphertextWidth k p`. -/
private theorem length_evaluateNode_le (k p : ℕ) (wires : List (List Bool)) (node : Layered.Node) :
    (evaluateNode k p wires node).length ≤ ciphertextWidth k p := by
  cases node with
  | const μ => exact (length_constSerialized k p μ).le
  | copy i => exact List.length_take_le _ _
  | nand i j => exact (length_nandSerialized k p _ _).le

private theorem boundedError_evaluateNode {k p bound : ℕ} {secret : List Bool}
    {bits : List Bool} {wires : List (List Bool)}
    (h : List.Forall₂ (BoundedError k p secret bound) bits wires) (node : Layered.Node)
    (hnode : node.Valid bits.length) :
    BoundedError k p secret ((rows k p + 1) * bound) (node.eval bits)
      (evaluateNode k p wires node) := by
  cases node with
  | const μ => exact (boundedError_constSerialized secret μ).mono (Nat.zero_le _)
  | copy i =>
    have hi := h.getD hnode false []
    simpa only [evaluateNode, Layered.Node.eval, List.take_of_length_le hi.1.le] using
      hi.mono (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
  | nand i j =>
    simpa only [evaluateNode, Layered.Node.eval] using
      ((h.getD hnode.1 false []).nandSerialized (h.getD hnode.2 false [])).mono
        (le_of_eq (by ring))

private theorem forall₂_evaluateLayers {k p bound : ℕ} {secret : List Bool}
    {bits : List Bool} {wires : List (List Bool)}
    (h : List.Forall₂ (BoundedError k p secret bound) bits wires)
    {layers : List (List Layered.Node)} (hlayers : Layered.WellFormed bits.length layers) :
    List.Forall₂ (BoundedError k p secret ((rows k p + 1) ^ layers.length * bound))
      (Layered.eval bits layers) (evaluateLayers k p wires layers) := by
  induction layers generalizing bits wires bound with
  | nil => simpa [evaluateLayers] using h
  | cons layer layers ih =>
    have hlayer : List.Forall₂ (BoundedError k p secret ((rows k p + 1) * bound))
        (Layered.evalLayer bits layer) (evaluateLayer k p wires layer) := by
      simp only [Layered.evalLayer, evaluateLayer, List.forall₂_map_left_iff,
        List.forall₂_map_right_iff, List.forall₂_same]
      exact fun node hnode => boundedError_evaluateNode h node (hlayers.1 node hnode)
    simpa only [Layered.eval_cons, evaluateLayers, List.foldl_cons, List.length_cons, pow_succ,
      Nat.mul_assoc] using ih hlayer (by simpa only [Layered.length_evalLayer] using hlayers.2)

/-- Evaluating a depth-`d` Boolean circuit on `bound`-bounded ciphertexts produces a
`((rows k p + 1) ^ (2 * d) * bound)`-bounded ciphertext of the circuit's output. -/
theorem boundedError_evaluateCircuit {k p bound : ℕ} {secret : List Bool}
    (C : Σ m, Circuit signature m 1) {bits : List Bool} {wires : List (List Bool)}
    (hbits : bits.length = C.1) (h : List.Forall₂ (BoundedError k p secret bound) bits wires) :
    BoundedError k p secret ((rows k p + 1) ^ (2 * C.2.depth) * bound)
      (C.2.eval interpretation (BitString.ofList C.1 bits) 0) (evaluateCircuit k p C wires) := by
  have hspec := Layered.readPositions_eval_compile C.2 (BitString.ofList C.1 bits)
  rw [BitString.ofFn_ofList hbits] at hspec
  have hlen1 : (Layered.compile C.1 C.2.code).2.length = 1 := by
    have := congrArg List.length hspec
    simpa only [BitString.length_readPositions, List.length_ofFn] using this
  obtain ⟨outIdx, houtIdx⟩ := List.length_eq_one_iff.mp hlen1
  have hlt : outIdx < (Layered.eval bits (Layered.compile C.1 C.2.code).1).length := by
    rw [Layered.length_eval, hbits]
    exact Layered.outputs_valid_compile C.2 outIdx (houtIdx ▸ List.mem_singleton_self outIdx)
  have hbit : (Layered.eval bits (Layered.compile C.1 C.2.code).1).getD outIdx false =
      C.2.eval interpretation (BitString.ofList C.1 bits) 0 := by
    rw [houtIdx] at hspec
    simpa only [BitString.readPositions, List.map_cons, List.map_nil, List.ofFn_succ,
      List.ofFn_zero, List.cons.injEq, and_true] using hspec
  have hwf : Layered.WellFormed bits.length (Layered.compile C.1 C.2.code).1 := by
    rw [hbits]; exact Layered.wellFormed_compile C.2
  have hev := forall₂_evaluateLayers h (layers := (Layered.compile C.1 C.2.code).1) hwf
  rw [Layered.length_compile] at hev
  dsimp only [evaluateCircuit]
  rw [houtIdx, List.headD_cons, ← hbit]
  exact hev.getD (i := outIdx) hlt false []

/-- End-to-end correctness of homomorphic Boolean-circuit evaluation over `ZMod p` (`p ≥ 2`)
whenever `8 * m * bound * (rows k p + 1) ^ (2 * C.2.depth) < p`. -/
theorem evaluateCircuit_correct {k m p prec bound : ℕ} (hp : 2 ≤ p)
    {noiseSample : ProbComp (ZMod p)}
    (hnoise : ∀ e ∈ (ProbComp.eval noiseSample).support, (ZMod.valMinAbs e).natAbs ≤ bound)
    {keys : List Bool × List Bool}
    (hkeys : keys ∈ (ProbComp.eval (keyGenSerialized k m p prec noiseSample)).support)
    (C : Σ r, Circuit signature r 1)
    (hmargin : 8 * m * bound * (rows k p + 1) ^ (2 * C.2.depth) < p)
    {bits : List Bool} {inputs : List (List Bool)} (hbits : bits.length = C.1)
    (hinputs : List.Forall₂
      (fun μ c => c ∈ (ProbComp.eval (encryptSerialized k m p keys.1 μ)).support) bits inputs) :
    (evaluateCircuit k p C inputs).length = ciphertextWidth k p ∧
      decryptSerialized k p keys.2 (evaluateCircuit k p C inputs) =
        C.2.eval interpretation (BitString.ofList C.1 bits) 0 := by
  have h := boundedError_evaluateCircuit C hbits
    (hinputs.imp fun μ c hc => boundedError_encryptSerialized hnoise hkeys μ hc)
  refine ⟨h.1, h.decryptSerialized_eq hp ?_⟩
  convert hmargin using 1
  ring

/-! ### Uniform polynomial-time and strict-PPT certificates -/

section PolyTime

open Turing.MultiTapeTM.ComputableInPolyTime

variable {α : Type} {input : α ↪ List Bool}

/-- `bitWidth p = p.size` is computable in polynomial time from binary `p` to unary width. -/
@[fun_prop] theorem computableInPolyTime_bitWidth {p : α → ℕ}
    (hp : ComputableInPolyTime p input encNat) :
    ComputableInPolyTime (fun a => bitWidth (p a)) input encUnary :=
  binary_size.comp hp

/-- `rows k p` is computable in unary polynomial time from unary `k` and binary `p`. -/
@[fun_prop] theorem computableInPolyTime_rows {k p : α → ℕ}
    (hk : ComputableInPolyTime k input encUnary) (hp : ComputableInPolyTime p input encNat) :
    ComputableInPolyTime (fun a => rows (k a) (p a)) input encUnary := by
  unfold rows; fun_prop

/-- `samples k p κ` is computable in unary polynomial time. -/
@[fun_prop] theorem computableInPolyTime_samples {k p κ : α → ℕ}
    (hk : ComputableInPolyTime k input encUnary) (hp : ComputableInPolyTime p input encNat)
    (hκ : ComputableInPolyTime κ input encUnary) :
    ComputableInPolyTime (fun a => samples (k a) (p a) (κ a)) input encUnary := by
  unfold samples; fun_prop

/-- `secretWidth k p` is computable in unary polynomial time. -/
@[fun_prop] theorem computableInPolyTime_secretWidth {k p : α → ℕ}
    (hk : ComputableInPolyTime k input encUnary) (hp : ComputableInPolyTime p input encNat) :
    ComputableInPolyTime (fun a => secretWidth (k a) (p a)) input encUnary := by
  unfold secretWidth; fun_prop

/-- `ciphertextWidth k p` is computable in unary polynomial time. -/
@[fun_prop] theorem computableInPolyTime_ciphertextWidth {k p : α → ℕ}
    (hk : ComputableInPolyTime k input encUnary) (hp : ComputableInPolyTime p input encNat) :
    ComputableInPolyTime (fun a => ciphertextWidth (k a) (p a)) input encUnary := by
  unfold ciphertextWidth; fun_prop

/-- `natSubMod p a b` is computable in binary polynomial time. -/
@[local fun_prop] private theorem computableInPolyTime_natSubMod {p a b : α → ℕ}
    (hp : ComputableInPolyTime p input encNat)
    (ha : ComputableInPolyTime a input encNat)
    (hb : ComputableInPolyTime b input encNat) :
    ComputableInPolyTime (fun x => natSubMod (p x) (a x) (b x)) input encNat := by
  unfold natSubMod
  exact binary_mod' (binary_add' (binary_mod' ha hp) (binary_sub' hp (binary_mod' hb hp))) hp

/-- `decodeResidue p r` is computable in polynomial time from binary `(p, r)`. -/
@[local fun_prop] private theorem computableInPolyTime_decodeResidue {p r : α → ℕ}
    (hp : ComputableInPolyTime p input encNat)
    (hr : ComputableInPolyTime r input encNat) :
    ComputableInPolyTime (fun x => decodeResidue (p x) (r x)) input encBool := by
  have hpow : ComputableInPolyTime (fun x => 2 ^ (bitWidth (p x) - 3)) input encNat :=
    binary_pow' (const 2) (unary_sub' (computableInPolyTime_bitWidth hp) (const 3))
  have hlo : ComputableInPolyTime (fun x => decodeLo (p x)) input encNat :=
    ((unary_le' (const 3) (computableInPolyTime_bitWidth hp)).ite hpow (const 1)).of_enc_eq
      fun _ => by simp [decodeLo]
  have hhi : ComputableInPolyTime (fun x => decodeHi (p x)) input encNat :=
    ((unary_le' (const 3) (computableInPolyTime_bitWidth hp)).ite
      (binary_mul' (const 3) hpow) (const 2)).of_enc_eq fun _ => by simp [decodeHi]
  have hmod := binary_mod' hr hp
  unfold decodeResidue
  exact ((binary_le' hlo hmod).ite (binary_lt' hmod hhi) (const false)).of_enc_eq fun x => by
    by_cases h1 : decodeLo (p x) ≤ r x % p x <;> simp [h1]

/-- `secretWord` is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_secretWord {k p : α → ℕ} {sVals : α → List ℕ}
    (hk : ComputableInPolyTime k input encUnary) (hp : ComputableInPolyTime p input encNat)
    (hs : ComputableInPolyTime sVals input (encList encNat)) :
    ComputableInPolyTime (fun a => secretWord (k a) (p a) (sVals a)) input encBits := by
  unfold secretWord
  exact matrixBuildBinary (const 1) hk (computableInPolyTime_bitWidth hp) (by polytime)

/-- `publicMatrixWord` is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_publicMatrixWord {k m p : α → ℕ}
    {bRows : α → List (List ℕ)} {sVals eVals : α → List ℕ}
    (hk : ComputableInPolyTime k input encUnary) (hm : ComputableInPolyTime m input encUnary)
    (hp : ComputableInPolyTime p input encNat)
    (hb : ComputableInPolyTime bRows input (encList (encList encNat)))
    (hs : ComputableInPolyTime sVals input (encList encNat))
    (he : ComputableInPolyTime eVals input (encList encNat)) :
    ComputableInPolyTime (fun a => publicMatrixWord (k a) (m a) (p a) (bRows a) (sVals a) (eVals a))
      input encBits := by
  unfold publicMatrixWord
  refine matrixBuildBinary hm (by polytime) (computableInPolyTime_bitWidth hp) ?_
  have h1 := fst (encProd input encUnary) encUnary
  have ha := (fst input encUnary).comp' h1
  have hi := (snd input encUnary).comp' h1
  have hj := snd (encProd input encUnary) encUnary
  have hrow := listGetDWithInput (hb.comp' ha) hi []
  have hdot : ComputableInPolyTime
      (fun x : (α × ℕ) × ℕ => ((List.range (k x.1.1)).map fun t =>
        ((bRows x.1.1).getD x.1.2 []).getD t 0 * (sVals x.1.1).getD t 0).sum)
      (encProd (encProd input encUnary) encUnary) encNat :=
    binary_sum.comp' (mapWithInput (unary_range' (hk.comp' ha)) (by polytime))
  exact ((unary_le' hj (const 0)).ite
    (binary_mod' (binary_add' hdot (listGetDWithInput (he.comp' ha) hi 0)) (hp.comp' ha))
    (binary_mod' (listGetDWithInput hrow (unary_sub' hj (const 1)) 0) (hp.comp' ha))).of_enc_eq
      fun x => by by_cases h0 : x.2 = 0 <;> simp [h0]

private structure KeyGenSample where
  secretVals : List ℕ
  bRows : List (List ℕ)
  errVals : List ℕ

private enc_structure encKeyGenSample : KeyGenSample where
  secretVals : (encList encNat),
  bRows : (encList (encList encNat)),
  errVals : (encList encNat)

private theorem isPPTOn_noiseVal {p : ℕ → ℕ} [∀ κ, Fact (Nat.Prime (p κ))]
    (noise : PrimeLWE.BoundedPrimeNoise p) :
    IsPPTOn encUnary encNat (fun κ => (fun z : ZMod (p κ) => z.val) <$> noise.sample κ) := by
  obtain ⟨_, _, hdecNat⟩ := Decoder.nat.computable
  have hdec : ComputableInPolyTime (fun w : List Bool => Decoder.nat.decode w.tail)
      encBits encNat :=
    hdecNat.computableInPolyTime.comp
      ((bitsDropWithInput id' (const 1)).of_enc_eq fun w => by cases w <;> rfl)
  refine (noise.sample_ppt.map hdec).congr fun κ => ?_
  simp only [ProbComp.eval_map, PMF.map_comp, Function.comp_def]
  congr 1 with z : 1
  simp only [PrimeLWE.encZMod, Function.Embedding.coeFn_mk, ZMod.cast_eq_val,
    encIntBin_apply, Int.natAbs_natCast, List.tail_cons]
  exact Decoder.nat.decode_enc z.val

private noncomputable def sampleKeyGenData (k m p prec : ℕ) (noiseSample : ProbComp (ZMod p)) :
    ProbComp KeyGenSample := do
  let secretVals ← OracleComp.replicate k (ProbComp.sampleModNat (p.size + prec) p)
  let bRows ← OracleComp.replicate m
    (OracleComp.replicate k (ProbComp.sampleModNat (p.size + prec) p))
  let errVals ← OracleComp.replicate m (ZMod.val <$> noiseSample)
  return ⟨secretVals, bRows, errVals⟩

private theorem isPPTOn_sampleKeyGenData {k m p prec : ℕ → ℕ} [∀ κ, Fact (Nat.Prime (p κ))]
    (noise : PrimeLWE.BoundedPrimeNoise p)
    (hk : ComputableInPolyTime k encUnary encUnary)
    (hm : ComputableInPolyTime m encUnary encUnary)
    (hp : ComputableInPolyTime p encUnary encNat)
    (hprec : ComputableInPolyTime prec encUnary encUnary) :
    IsPPTOn encUnary encKeyGenSample
      (fun κ => sampleKeyGenData (k κ) (m κ) (p κ) (prec κ) (noise.sample κ)) := by
  have hsamp : IsPPTOn encUnary encNat
      (fun κ => ProbComp.sampleModNat ((p κ).size + prec κ) (p κ)) :=
    isPPTOn_sampleModNat (unary_add' (binary_size.comp hp) hprec) hp
  have hsec := hsamp.replicate hk
  have hbMat := hsec.replicate hm
  have herr := (isPPTOn_noiseVal noise).replicate hm
  have hsb := hsec.keep_input.bind
    ((hbMat.preprocess (fst encUnary (encList encNat))).keep_input)
  have hsbe := hsb.bind
    ((herr.preprocess ((fst encUnary (encList encNat)).comp' (fst _ _))).keep_input)
  have hmk : ComputableInPolyTime
      (fun x : ((ℕ × List ℕ) × List (List ℕ)) × List ℕ =>
        let ((_, s), b) := x.1
        KeyGenSample.mk s b x.2)
      (encProd (encProd (encProd encUnary (encList encNat)) (encList (encList encNat)))
        (encList encNat))
      encKeyGenSample :=
    encKeyGenSample_mk_polyTime
      ((snd encUnary (encList encNat)).comp' ((fst _ _).comp' (fst _ _)))
      ((snd _ _).comp' (fst _ _))
      (snd _ _)
  refine (hsbe.map hmk).congr fun κ => ?_
  simp only [sampleKeyGenData, ProbComp.eval_map, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.bind_bind, PMF.pure_bind, PMF.map, Function.comp_def]

/-- `keyGenSerialized` is uniformly strict PPT for polynomially computable `(k, m, p, prec)` and
any `PrimeLWE.BoundedPrimeNoise p`. -/
theorem isPPTOn_keyGenSerialized {k m p prec : ℕ → ℕ} [∀ κ, Fact (Nat.Prime (p κ))]
    (noise : PrimeLWE.BoundedPrimeNoise p)
    (hk : ComputableInPolyTime k encUnary encUnary)
    (hm : ComputableInPolyTime m encUnary encUnary)
    (hp : ComputableInPolyTime p encUnary encNat)
    (hprec : ComputableInPolyTime prec encUnary encUnary) :
    IsPPTOn encUnary (encProd encBits encBits)
      (fun κ => keyGenSerialized (k κ) (m κ) (p κ) (prec κ) (noise.sample κ)) := by
  have hdata := isPPTOn_sampleKeyGenData noise hk hm hp hprec
  have hκ := fst encUnary encKeyGenSample
  have hsamp := snd encUnary encKeyGenSample
  have hpost : ComputableInPolyTime
      (fun x : ℕ × KeyGenSample =>
        (publicMatrixWord (k x.1) (m x.1) (p x.1) x.2.bRows x.2.secretVals x.2.errVals,
          secretWord (k x.1) (p x.1) x.2.secretVals))
      (encProd encUnary encKeyGenSample) (encProd encBits encBits) :=
    (computableInPolyTime_publicMatrixWord (hk.comp' hκ) (hm.comp' hκ) (hp.comp' hκ)
      (encKeyGenSample_bRows_polyTime hsamp) (encKeyGenSample_secretVals_polyTime hsamp)
      (encKeyGenSample_errVals_polyTime hsamp)).prod
      (computableInPolyTime_secretWord (hk.comp' hκ) (hp.comp' hκ)
        (encKeyGenSample_secretVals_polyTime hsamp))
  refine (hdata.keep_input.map hpost).congr fun κ => ?_
  simp only [keyGenSerialized, sampleKeyGenData, ProbComp.eval_map, ProbComp.eval_bind,
    ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind, PMF.map, Function.comp_def]

/-- `encryptEntry` is computable in polynomial time. -/
@[local fun_prop] private theorem computableInPolyTime_encryptEntry {k m p i d j : α → ℕ}
    {pk : α → List Bool} {μ : α → Bool} {coins : α → GSW.SerializedCoins}
    (hk : ComputableInPolyTime k input encUnary) (hm : ComputableInPolyTime m input encUnary)
    (hp : ComputableInPolyTime p input encNat) (hpk : ComputableInPolyTime pk input encBits)
    (hμ : ComputableInPolyTime μ input encBool)
    (hcoins : ComputableInPolyTime coins input GSW.encSerializedCoins)
    (hi : ComputableInPolyTime i input encUnary) (hd : ComputableInPolyTime d input encUnary)
    (hj : ComputableInPolyTime j input encUnary) :
    ComputableInPolyTime
      (fun a => encryptEntry (k a) (m a) (p a) (pk a) (μ a) (coins a) (i a) (d a) (j a))
      input encNat := by
  have _ := computableInPolyTime_bitWidth hp
  realize_ppt [encryptEntry]

attribute [local fun_prop] flatMapToBitsWithInput in
/-- `encryptWithCoinsSerialized` is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_encryptWithCoinsSerialized {k m p : α → ℕ}
    {pk : α → List Bool} {μ : α → Bool} {coins : α → GSW.SerializedCoins}
    (hk : ComputableInPolyTime k input encUnary) (hm : ComputableInPolyTime m input encUnary)
    (hp : ComputableInPolyTime p input encNat) (hpk : ComputableInPolyTime pk input encBits)
    (hμ : ComputableInPolyTime μ input encBool)
    (hcoins : ComputableInPolyTime coins input GSW.encSerializedCoins) :
    ComputableInPolyTime
      (fun a => encryptWithCoinsSerialized (k a) (m a) (p a) (pk a) (μ a) (coins a))
      input encBits := by
  have _ := computableInPolyTime_bitWidth hp
  realize_ppt [encryptWithCoinsSerialized]

/-- `encryptSerialized` is uniformly strict PPT on arbitrary public words and message bits. -/
@[fun_prop] theorem isPPTOn_encryptSerialized {k m p : α → ℕ}
    {pk : α → List Bool} {μ : α → Bool}
    (hk : ComputableInPolyTime k input encUnary) (hm : ComputableInPolyTime m input encUnary)
    (hp : ComputableInPolyTime p input encNat) (hpk : ComputableInPolyTime pk input encBits)
    (hμ : ComputableInPolyTime μ input encBool) :
    IsPPTOn input encBits
      (fun a => encryptSerialized (k a) (m a) (p a) (pk a) (μ a)) := by
  have _ := computableInPolyTime_bitWidth hp
  realize_ppt [encryptSerialized]

/-- `decryptResidue` is computable in polynomial time. -/
@[local fun_prop] private theorem computableInPolyTime_decryptResidue {k p : α → ℕ}
    {sk ct : α → List Bool}
    (hk : ComputableInPolyTime k input encUnary) (hp : ComputableInPolyTime p input encNat)
    (hsk : ComputableInPolyTime sk input encBits) (hct : ComputableInPolyTime ct input encBits) :
    ComputableInPolyTime (fun a => decryptResidue (k a) (p a) (sk a) (ct a)) input encNat := by
  have _ := computableInPolyTime_bitWidth hp
  unfold decryptResidue selectedDigit
  have hdot : ComputableInPolyTime
      (fun a => ((List.range (k a)).map fun j =>
        Cslib.Matrix.binaryEntry (k a + 1) (bitWidth (p a)) (ct a) (bitWidth (p a) - 2) (j + 1) *
          Cslib.Matrix.binaryEntry (k a) (bitWidth (p a)) (sk a) 0 j).sum)
      input encNat :=
    binary_sum.comp' (mapWithInput (unary_range' hk) (by polytime))
  exact computableInPolyTime_natSubMod hp (by polytime) hdot

/-- `decryptSerialized` is computable in polynomial time on arbitrary secret and ciphertext
words. -/
@[fun_prop] theorem computableInPolyTime_decryptSerialized {k p : α → ℕ}
    {sk ct : α → List Bool}
    (hk : ComputableInPolyTime k input encUnary) (hp : ComputableInPolyTime p input encNat)
    (hsk : ComputableInPolyTime sk input encBits) (hct : ComputableInPolyTime ct input encBits) :
    ComputableInPolyTime (fun a => decryptSerialized (k a) (p a) (sk a) (ct a)) input encBool := by
  unfold decryptSerialized
  exact ((binary_le' (const 2) hp).ite
    (computableInPolyTime_decodeResidue hp (computableInPolyTime_decryptResidue hk hp hsk hct))
    (const false)).of_enc_eq fun _ => by simp

/-- `nandEntry` is computable in polynomial time. -/
@[local fun_prop] private theorem computableInPolyTime_nandEntry {k p i d j : α → ℕ}
    {left right : α → List Bool}
    (hk : ComputableInPolyTime k input encUnary) (hp : ComputableInPolyTime p input encNat)
    (hleft : ComputableInPolyTime left input encBits)
    (hright : ComputableInPolyTime right input encBits)
    (hi : ComputableInPolyTime i input encUnary) (hd : ComputableInPolyTime d input encUnary)
    (hj : ComputableInPolyTime j input encUnary) :
    ComputableInPolyTime
      (fun a => nandEntry (k a) (p a) (left a) (right a) (i a) (d a) (j a)) input encNat := by
  have _ := computableInPolyTime_bitWidth hp
  realize_ppt [nandEntry]

attribute [local fun_prop] flatMapToBitsWithInput in
/-- `nandSerialized` is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_nandSerialized {k p : α → ℕ}
    {left right : α → List Bool}
    (hk : ComputableInPolyTime k input encUnary) (hp : ComputableInPolyTime p input encNat)
    (hleft : ComputableInPolyTime left input encBits)
    (hright : ComputableInPolyTime right input encBits) :
    ComputableInPolyTime (fun a => nandSerialized (k a) (p a) (left a) (right a))
      input encBits := by
  have _ := computableInPolyTime_bitWidth hp
  realize_ppt [nandSerialized]

attribute [local fun_prop] flatMapToBitsWithInput in
/-- `constSerialized` is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_constSerialized {k p : α → ℕ} {μ : α → Bool}
    (hk : ComputableInPolyTime k input encUnary) (hp : ComputableInPolyTime p input encNat)
    (hμ : ComputableInPolyTime μ input encBool) :
    ComputableInPolyTime (fun a => constSerialized (k a) (p a) (μ a)) input encBits := by
  have _ := computableInPolyTime_bitWidth hp
  realize_ppt [constSerialized]

/-- `evaluateNode` is computable in polynomial time. -/
@[local fun_prop] private theorem computableInPolyTime_evaluateNode {k p : α → ℕ}
    {wires : α → List (List Bool)} {node : α → Layered.Node}
    (hk : ComputableInPolyTime k input encUnary) (hp : ComputableInPolyTime p input encNat)
    (hwires : ComputableInPolyTime wires input (encList encBits))
    (hnode : ComputableInPolyTime node input Layered.encNode) :
    ComputableInPolyTime (fun a => evaluateNode (k a) (p a) (wires a) (node a)) input encBits := by
  have _ : ComputableInPolyTime (fun a => (wires a).getD (node a).code.2.1 []) input encBits :=
    listGetD_binary [] hwires (by realize_ppt)
  have _ : ComputableInPolyTime (fun a => (wires a).getD (node a).code.2.2 []) input encBits :=
    listGetD_binary [] hwires (by realize_ppt)
  refine (show ComputableInPolyTime (fun a =>
      if (node a).code.1.1 then
        if (node a).code.1.2 then
          nandSerialized (k a) (p a) ((wires a).getD (node a).code.2.1 [])
            ((wires a).getD (node a).code.2.2 [])
        else ((wires a).getD (node a).code.2.1 []).take (ciphertextWidth (k a) (p a))
      else constSerialized (k a) (p a) (node a).code.1.2) input encBits by realize_ppt).of_enc_eq
    fun a => by cases node a <;> rfl

/-- `evaluateLayer` is computable in polynomial time. -/
@[local fun_prop] private theorem computableInPolyTime_evaluateLayer {k p : α → ℕ}
    {wires : α → List (List Bool)} {layer : α → List Layered.Node}
    (hk : ComputableInPolyTime k input encUnary) (hp : ComputableInPolyTime p input encNat)
    (hwires : ComputableInPolyTime wires input (encList encBits))
    (hlayer : ComputableInPolyTime layer input (encList Layered.encNode)) :
    ComputableInPolyTime (fun a => evaluateLayer (k a) (p a) (wires a) (layer a))
      input (encList encBits) := by
  realize_ppt [evaluateLayer]

private theorem length_encList_evaluateLayer_le (k p : ℕ) (state : List (List Bool))
    (layer : List Layered.Node) :
    (encList encBits (evaluateLayer k p state layer)).length ≤
      layer.length * (2 * ciphertextWidth k p + 1) := by
  have hmem : ∀ c ∈ evaluateLayer k p state layer, (encBits c).length ≤ ciphertextWidth k p := by
    intro c hc
    obtain ⟨node, _, rfl⟩ := List.mem_map.mp hc
    exact length_evaluateNode_le k p state node
  simpa only [evaluateLayer, List.length_map] using length_encList_le encBits _ hmem

/-- `evaluateLayers` is computable in polynomial time on arbitrary layered schedules. -/
@[local fun_prop] private theorem computableInPolyTime_evaluateLayers {k p : α → ℕ}
    {wires : α → List (List Bool)} {layers : α → List (List Layered.Node)}
    (hk : ComputableInPolyTime k input encUnary) (hp : ComputableInPolyTime p input encNat)
    (hwires : ComputableInPolyTime wires input (encList encBits))
    (hlayers : ComputableInPolyTime layers input (encList (encList Layered.encNode))) :
    ComputableInPolyTime (fun a => evaluateLayers (k a) (p a) (wires a) (layers a))
      input (encList encBits) := by
  let cap (a : α) : ℕ :=
    (encList (encList Layered.encNode) (layers a)).length * (2 * ciphertextWidth (k a) (p a) + 1)
  have hcap : PolyBounded (fun a => (input a).length) cap :=
    (show ComputableInPolyTime cap input encUnary by
      dsimp only [cap]; fun_prop).polyBounded_length.mono fun _ => by simp [encUnary_apply]
  refine foldlWithInput_of_bounded_growth (encA := encList Layered.encNode)
    (step := fun a => evaluateLayer (k a) (p a)) hwires
    ⟨hlayers, by fun_prop, inferInstance, inferInstance⟩ ⟨hcap, fun a state layer hlayer => ?_⟩
  have hlayerLen : layer.length ≤ (encList (encList Layered.encNode) (layers a)).length :=
    (length_le_length_encList Layered.encNode layer).trans
      (length_le_encList_of_mem (encList Layered.encNode) hlayer)
  calc (encList encBits (evaluateLayer (k a) (p a) state layer)).length
      ≤ layer.length * (2 * ciphertextWidth (k a) (p a) + 1) :=
        length_encList_evaluateLayer_le (k a) (p a) state layer
    _ ≤ cap a := Nat.mul_le_mul_right _ hlayerLen
    _ ≤ (encList encBits state).length + cap a := Nat.le_add_left _ _

/-- `evaluateCircuit` is computable in polynomial time on arbitrary Boolean circuits and inputs. -/
@[fun_prop] theorem computableInPolyTime_evaluateCircuit {k p : α → ℕ}
    {C : α → Σ m, Circuit signature m 1} {inputs : α → List (List Bool)}
    (hk : ComputableInPolyTime k input encUnary) (hp : ComputableInPolyTime p input encNat)
    (hC : ComputableInPolyTime C input (encCircuit 1))
    (hinputs : ComputableInPolyTime inputs input (encList encBits)) :
    ComputableInPolyTime (fun a => evaluateCircuit (k a) (p a) (C a) (inputs a))
      input encBits := by
  have _ := (Boolean.computableInPolyTime_arity_code 1).fst'
  have _ := (Boolean.computableInPolyTime_arity_code 1).snd'
  unfold evaluateCircuit
  exact listGetD_binary [] (by realize_ppt) (by realize_ppt)

end PolyTime

end Cslib.Crypto.Homomorphic.PrimeGSW
