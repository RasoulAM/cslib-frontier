/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.Encoding
public import CslibFrontier.Computability.Circuit.Boolean.Layered.Compile
public import CslibFrontier.Crypto.Computational.Homomorphic.GSW.Serialized
import CslibFrontier.Computability.Circuit.Boolean.Encoding.PolyTime
import CslibFrontier.Computability.Circuit.Boolean.Layered.Compile.Correctness
import CslibFrontier.Computability.Circuit.Boolean.Layered.Compile.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Matrix.Binary
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Decryption, serialized NAND, and homomorphic Boolean-circuit evaluation for GSW

This module provides exact row arithmetic for GSW decryption, total serialized decryption and
NAND operations with bridges to the typed modular formulas, layered homomorphic evaluation of
Boolean circuits with explicit `BoundedError` noise propagation, and uniform native
polynomial-time certificates for decryption, NAND, and circuit evaluation.

A circuit is compiled into consecutive NAND layers by `Layered.compile`, and every layer is
evaluated on serialized GSW ciphertexts. Constants are the noiseless public ciphertexts
`Flatten(μ · I_N)`, copies forward a wire, and NAND is the serialized `Flatten(I_N - C₁ C₂)`.
The evaluator is deterministic and uses only the dimensions, not the public key.

`BoundedError` is GSW's "B-bounded error" on complete serialized words. A NAND layer multiplies
the bound by at most `N + 1`, where `N = (n + 1) * w`, so a circuit of depth `d`, compiled into
`2 * d` layers, returns a `(N + 1) ^ (2 * d) * B`-bounded ciphertext of its output on
`B`-bounded inputs [GentrySahaiWaters2013, Section 3.3]. Under the strict margin
`4 * m * η * (N + 1) ^ (2 * d) < 2 ^ w` this decrypts correctly for every supported key and
fresh encryption. The margin constant `4` comes from this library's middle-half decoder; it is
not the paper's `q / B > 8 (N + 1) ^ L` [GentrySahaiWaters2013, Section 3.4].

## Main definitions

* `Cslib.Crypto.Homomorphic.GSW.decryptionPhase`: the recomposed row's modular inner product
  with the secret vector.
* `Cslib.Crypto.Homomorphic.GSW.decryptResidue`, `.decryptSerialized`: serialized decryption.
* `Cslib.Crypto.Homomorphic.GSW.nandEntry`, `.nandSerialized`: serialized NAND computation.
* `Cslib.Crypto.Homomorphic.GSW.constCiphertext`, `.constSerialized`: noiseless constants.
* `Cslib.Crypto.Homomorphic.GSW.BoundedError`: a complete word with a bounded integer error.
* `Cslib.Crypto.Homomorphic.GSW.evaluateNode`, `.evaluateLayer`, `.evaluateLayers`,
  `.evaluateCircuit`: layered circuit evaluation on serialized ciphertexts.

## Main results

* `Cslib.Crypto.Homomorphic.GSW.decryptionPhase_eq_mulVec`,
  `.decrypt_eq_decode_decryptionPhase`, `.decrypt_eq_xor_highBits`: exact decryption identities.
* `Cslib.Crypto.Homomorphic.GSW.decryptSerialized_eq`, `.nandSerialized_eq`,
  `.length_nandSerialized`, `.decryptSerialized_nand`, `.keyGenSerialized_encrypt_correct`,
  `.keyGenSerialized_nand_correct`: bridges and correctness for serialized decryption and NAND.
* `Cslib.Crypto.Homomorphic.GSW.computableInPolyTime_decryptSerialized`,
  `.computableInPolyTime_nandSerialized`: uniform native decryption and NAND.
* `Cslib.Crypto.Homomorphic.GSW.boundedError_encryptSerialized`,
  `.BoundedError.nandSerialized`, `.boundedError_evaluateCircuit`, `.evaluateCircuit_correct`:
  error propagation and correctness of homomorphic circuit evaluation.
* `Cslib.Crypto.Homomorphic.GSW.computableInPolyTime_constSerialized`,
  `.computableInPolyTime_evaluateNode`, `.computableInPolyTime_evaluateLayer`,
  `.computableInPolyTime_evaluateLayers`, `.computableInPolyTime_evaluateCircuit`:
  uniform native polynomial-time circuit evaluation.

## References

* [C. Gentry, A. Sahai and B. Waters, *Homomorphic Encryption from Learning with Errors:
  Conceptually-Simpler, Asymptotically-Faster, Attribute-Based*, Sections 3.1, 3.3 and 3.4]
  [GentrySahaiWaters2013]
-/

/-! ### Exact row arithmetic for decryption -/

@[expose] public section

namespace Cslib.Crypto.Homomorphic.GSW

open _root_.Matrix
open scoped _root_.Matrix

/-- Recompose one ciphertext row, then take its inner product with `(1,-t)`. -/
def decryptionPhase {n w : ℕ} (t : Fin n → ZMod (2 ^ w)) (C : Ciphertext n w)
    (row : Fin (n + 1) × Fin w) : ZMod (2 ^ w) :=
  recomposeMatrix w (bitMatrix (ZMod (2 ^ w)) C.matrix) row 0 -
    ∑ j : Fin n, recomposeMatrix w (bitMatrix (ZMod (2 ^ w)) C.matrix) row j.succ * t j

/-- Row recomposition preserves the original multiplication by the expanded secret. -/
theorem decryptionPhase_eq_mulVec {n w : ℕ} (t : Fin n → ZMod (2 ^ w))
    (C : Ciphertext n w) (row : Fin (n + 1) × Fin w) :
    decryptionPhase t C row =
      (bitMatrix (ZMod (2 ^ w)) C.matrix *ᵥ powersOfTwo w (LWE.secretVector t)) row := by
  rw [← recomposeMatrix_mulVec]
  simp [decryptionPhase, Matrix.mulVec, dotProduct, LWE.secretVector, Fin.sum_univ_succ,
    sub_eq_add_neg]

/-- The total width-zero decryption routine returns `false`. -/
@[simp] theorem decrypt_zero {n : ℕ} (t : Fin n → ZMod (2 ^ 0)) (C : Ciphertext n 0) :
    decrypt t C = false := by
  simp [decrypt]

/-- At positive width, decryption reads the highest digit of the leading coordinate. -/
theorem decrypt_eq_decode_decryptionPhase {n w : ℕ} (hw : 0 < w)
    (t : Fin n → ZMod (2 ^ w)) (C : Ciphertext n w) :
    decrypt t C = LWE.decode w (decryptionPhase t C (0, ⟨w - 1, by omega⟩)) := by
  rw [decryptionPhase_eq_mulVec]
  simp [decrypt, hw]

/-- At width one, decryption is the sole bit of the selected row's phase. -/
theorem decrypt_one {n : ℕ} (t : Fin n → ZMod (2 ^ 1)) (C : Ciphertext n 1) :
    decrypt t C = (decryptionPhase t C (0, 0)).val.testBit 0 := by
  rw [decrypt_eq_decode_decryptionPhase (by decide), LWE.decode_one]
  rfl

/-- At width at least two, all raw ciphertexts decrypt by exclusive-or of two phase bits. -/
theorem decrypt_eq_xor_highBits {n w : ℕ} (hw : 2 ≤ w)
    (t : Fin n → ZMod (2 ^ w)) (C : Ciphertext n w) :
    decrypt t C =
      ((decryptionPhase t C (0, ⟨w - 1, by omega⟩)).val.testBit (w - 1) ^^
        (decryptionPhase t C (0, ⟨w - 1, by omega⟩)).val.testBit (w - 2)) := by
  rw [decrypt_eq_decode_decryptionPhase (by omega), LWE.decode_eq_xor_highBits hw]

end Cslib.Crypto.Homomorphic.GSW

end

/-! ### Total serialized decryption and NAND -/

@[expose] public section

namespace Cslib.Crypto.Homomorphic.GSW

open Probability BitString
open scoped BigOperators _root_.Matrix

/-- The selected row multiplied by `(1,-secret)`, reduced only after signed subtraction. -/
def decryptResidue (n w : ℕ) (secret ciphertext : List Bool) : ℕ :=
  LWE.secretProductResidue n w (w - 1) secret ciphertext

/-- At width zero, the selected residue is zero. -/
@[simp] theorem decryptResidue_zero (n : ℕ) (secret ciphertext : List Bool) :
    decryptResidue n 0 secret ciphertext = 0 := by
  simp [decryptResidue]

/-- Decode the selected residue. Width zero returns `false`; every positive width uses the
same half-open middle-half test as the typed decoder, including width one. -/
def decryptSerialized (n w : ℕ) (secret ciphertext : List Bool) : Bool :=
  LWE.decodeResidue w (decryptResidue n w secret ciphertext)

/-- One recomposed NAND entry: its gadget value minus the exact selected row product. -/
def nandEntry (n w : ℕ) (left right : List Bool) (i k j : ℕ) : ℕ :=
  ((((if i = j then 2 ^ k else 0 : ℕ) : ℤ) -
    (((List.range ((n + 1) * w)).map fun r =>
      if left.getD ((i * w + k) * ((n + 1) * w) + r) false then
        Cslib.Matrix.binaryEntry (n + 1) w right r j else 0).sum : ℕ)) % (2 ^ w : ℤ)).toNat

/-- Write all bits of `Flatten(I - left * right)` using the existing ciphertext order. -/
def nandSerialized (n w : ℕ) (left right : List Bool) : List Bool :=
  (List.range (n + 1)).flatMap fun i =>
    (List.range w).flatMap fun k =>
      (List.range (n + 1)).flatMap fun j => lowBits w (nandEntry n w left right i k j)

/-- Raw ciphertext lookup agrees with its finite row/column view on every input word. -/
theorem decodeCiphertext_apply (n w : ℕ) (word : List Bool)
    (i j : Fin (n + 1)) (k l : Fin w) :
    decodeCiphertext n w word (i, k) (j, l) =
      word.getD ((i.val * w + k.val) * ((n + 1) * w) + j.val * w + l.val) false := by
  simp only [decodeCiphertext, block, ofList, finProdFinEquiv, Equiv.coe_fn_mk]
  congr 1
  ring

/-- A raw residue word is exactly the recomposition of the decoded ciphertext bits. -/
theorem binaryEntry_eq_recompose_decodeCiphertext (n w : ℕ) (word : List Bool)
    (i : Fin (n + 1)) (k : Fin w) (j : Fin (n + 1)) :
    (Cslib.Matrix.binaryEntry (n + 1) w word (i.val * w + k.val) j.val : ZMod (2 ^ w)) =
      recomposeMatrix w (bitMatrix (ZMod (2 ^ w)) (decodeCiphertext n w word).matrix) (i, k) j := by
  unfold Cslib.Matrix.binaryEntry
  have hbound : (i.val * w + k.val) * (n + 1) + j.val < ((n + 1) * w) * (n + 1) := by
    simpa [finProdFinEquiv, Nat.add_comm, Nat.mul_comm] using
      (finProdFinEquiv (finProdFinEquiv (i, k), j)).isLt
  rw [listRow_eq_ofFn w ⟨(i.val * w + k.val) * (n + 1) + j.val, hbound⟩,
    Nat.foldr_bit_ofFn, Nat.cast_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, bitMatrix_apply,
    decodeCiphertext_apply, block, ofList, finProdFinEquiv, Equiv.coe_fn_mk]
  congr 4
  ring

/-- Signed word arithmetic returns exactly the selected modular phase of the decoded inputs. -/
theorem decryptResidue_eq {n w : ℕ} (hw : 0 < w) (secret ciphertext : List Bool) :
    decryptResidue n w secret ciphertext =
      (decryptionPhase (LWE.decodeSecret n w secret) (decodeCiphertext n w ciphertext)
        (0, ⟨w - 1, by omega⟩)).val := by
  rw [decryptResidue, LWE.secretProductResidue_eq]
  congr 1
  simp only [decryptionPhase, ← binaryEntry_eq_recompose_decodeCiphertext, Fin.val_zero,
    Fin.val_succ, Nat.zero_mul, Nat.zero_add]

/-- The total word algorithm is the original decryption of the total decoded inputs. -/
theorem decryptSerialized_eq (n w : ℕ) (secret ciphertext : List Bool) :
    decryptSerialized n w secret ciphertext =
      decrypt (LWE.decodeSecret n w secret) (decodeCiphertext n w ciphertext) := by
  by_cases hw : w = 0
  · subst w
    simp [decryptSerialized, decryptResidue]
  · have hpos : 0 < w := by omega
    rw [decrypt_eq_decode_decryptionPhase hpos]
    simp only [decryptSerialized, LWE.decode, decryptResidue_eq hpos]

/-- Canonical words decrypt exactly as their typed secret and ciphertext. -/
@[simp] theorem decryptSerialized_serialize {n w : ℕ} (secret : Fin n → ZMod (2 ^ w))
    (ciphertext : Ciphertext n w) :
    decryptSerialized n w (LWE.serializeSecret secret) (serializeCiphertext ciphertext) =
      decrypt secret ciphertext := by
  rw [decryptSerialized_eq, LWE.decode_serializeSecret, decode_serializeCiphertext]

private theorem nand_eq_decomposeMatrix {n w : ℕ} (left right : Ciphertext n w) :
    nand left right = ⟨decomposeMatrix w
      (gadgetMatrix n w - bitMatrix (ZMod (2 ^ w)) left.matrix *
        recomposeMatrix w (bitMatrix (ZMod (2 ^ w)) right.matrix))⟩ := by
  rw [nand, flattenMatrix, recomposeMatrix_sub, recomposeMatrix_mul]
  rfl

/-- A computed NAND word is the canonical residue of the typed row product. -/
theorem nandEntry_eq (n w : ℕ) (left right : List Bool)
    (i : Fin (n + 1)) (k : Fin w) (j : Fin (n + 1)) :
    nandEntry n w left right i.val k.val j.val =
      ((gadgetMatrix n w - bitMatrix (ZMod (2 ^ w)) (decodeCiphertext n w left).matrix *
        recomposeMatrix w (bitMatrix (ZMod (2 ^ w)) (decodeCiphertext n w right).matrix))
          (i, k) j).val := by
  let value : ℤ := ((if i.val = j.val then 2 ^ k.val else 0 : ℕ) : ℤ) -
    ((∑ r : Fin ((n + 1) * w),
      if left.getD ((i.val * w + k.val) * ((n + 1) * w) + r.val) false then
        Cslib.Matrix.binaryEntry (n + 1) w right r.val j.val else 0 : ℕ) : ℤ)
  have hcast : (value : ZMod (2 ^ w)) =
      (gadgetMatrix n w - bitMatrix (ZMod (2 ^ w)) (decodeCiphertext n w left).matrix *
        recomposeMatrix w (bitMatrix (ZMod (2 ^ w)) (decodeCiphertext n w right).matrix))
          (i, k) j := by
    simp only [value, Int.cast_sub, Int.cast_sum, Int.cast_natCast, Nat.cast_sum,
      _root_.Matrix.sub_apply, _root_.Matrix.mul_apply, gadgetMatrix_apply]
    congr 1
    · by_cases h : i = j <;> simp [h, Fin.val_inj]
    · rw [← (finProdFinEquiv : Fin (n + 1) × Fin w ≃ Fin ((n + 1) * w)).sum_comp]
      refine Finset.sum_congr rfl fun ⟨r, l⟩ _ => ?_
      rw [bitMatrix_apply, decodeCiphertext_apply, ← binaryEntry_eq_recompose_decodeCiphertext]
      simp only [finProdFinEquiv, Equiv.coe_fn_mk, Nat.add_assoc, Nat.mul_comm, Nat.add_comm]
      split_ifs with h <;> simp_all
  unfold nandEntry
  rw [List.map_range_eq_ofFn, List.sum_ofFn]
  exact (congrArg Int.toNat (ZMod.val_intCast (n := 2 ^ w) value)).symm.trans
    (congrArg ZMod.val hcast)

/-- The actual NAND program agrees with the typed operation for every pair of raw words. -/
theorem nandSerialized_eq (n w : ℕ) (left right : List Bool) :
    nandSerialized n w left right = serializeCiphertext
      (nand (decodeCiphertext n w left) (decodeCiphertext n w right)) := by
  rw [nand_eq_decomposeMatrix]
  simp only [nandSerialized, serializeCiphertext, List.flatMap_def,
    List.map_range_eq_ofFn, lowBits_eq_ofFn, ofFn_blocksEquiv_symm,
    nandEntry_eq, decomposeMatrix, bitDecomp]

/-- Decoding a raw NAND result recovers the typed operation on the decoded inputs. -/
@[simp] theorem decode_nandSerialized (n w : ℕ) (left right : List Bool) :
    decodeCiphertext n w (nandSerialized n w left right) =
      nand (decodeCiphertext n w left) (decodeCiphertext n w right) := by
  rw [nandSerialized_eq, decode_serializeCiphertext]

/-- Canonical input words produce the canonical word of their actual typed NAND. -/
@[simp] theorem nandSerialized_serialize {n w : ℕ} (left right : Ciphertext n w) :
    nandSerialized n w (serializeCiphertext left) (serializeCiphertext right) =
      serializeCiphertext (nand left right) := by
  rw [nandSerialized_eq, decode_serializeCiphertext, decode_serializeCiphertext]

/-- Every raw pair produces the complete declared ciphertext word. -/
@[simp] theorem length_nandSerialized (n w : ℕ) (left right : List Bool) :
    (nandSerialized n w left right).length = ((n + 1) * w) ^ 2 := by
  simp [nandSerialized, List.length_flatMap, pow_two, Nat.mul_assoc]

/-- The actual serialized NAND retains the exact propagated integer error equation. -/
theorem nandSerialized_hasError {n w : ℕ} (secret left right : List Bool) (μ₁ μ₂ : Bool)
    (error₁ error₂ : Fin (n + 1) × Fin w → ℤ)
    (hleft : HasError (LWE.decodeSecret n w secret) (decodeCiphertext n w left) μ₁ error₁)
    (hright : HasError (LWE.decodeSecret n w secret) (decodeCiphertext n w right) μ₂ error₂) :
    HasError (LWE.decodeSecret n w secret) (decodeCiphertext n w (nandSerialized n w left right))
      (!(μ₁ && μ₂)) (nandError (decodeCiphertext n w left).matrix μ₂ error₁ error₂) := by
  rw [decode_nandSerialized]
  exact nand_hasError _ _ _ _ _ _ _ hleft hright

/-- Any raw ciphertext satisfying the modular equation decrypts under the original strict
noise margin. The ciphertext may be an output of previous homomorphic operations. -/
theorem decryptSerialized_eq_of_hasError {n w : ℕ} (hw : 0 < w)
    (secret ciphertext : List Bool) (μ : Bool) (error : Fin (n + 1) × Fin w → ℤ)
    (hC : HasError (LWE.decodeSecret n w secret) (decodeCiphertext n w ciphertext) μ error)
    (herror : ∀ i, 4 * (error i).natAbs < 2 ^ w) :
    decryptSerialized n w secret ciphertext = μ := by
  rw [decryptSerialized_eq]
  exact decrypt_eq_of_hasError hw _ _ _ _ hC herror

/-- Canonical actual encryption words decrypt under exactly the typed fresh-noise hypotheses. -/
theorem decryptSerialized_encryptWithCoins {n m w bound : ℕ}
    (B : _root_.Matrix (Fin m) (Fin n) (ZMod (2 ^ w))) (secret : Fin n → ZMod (2 ^ w))
    (error : Fin m → ℤ) (μ : Bool) (coins : _root_.Matrix (Fin (n + 1) × Fin w) (Fin m) Bool)
    (hw : 0 < w) (herror : ∀ j, (error j).natAbs ≤ bound)
    (hmargin : 4 * (m * bound) < 2 ^ w) :
    decryptSerialized n w (LWE.serializeSecret secret)
      (encryptWithCoinsSerialized n m w
        (LWE.serializePublicMatrix (LWE.publicMatrixInt B secret error))
        μ (serializeCoins coins)) = μ := by
  rw [encryptWithCoinsSerialized_serialize, decryptSerialized_serialize]
  exact decrypt_encryptWithCoins B secret error μ coins hw herror hmargin

/-- NAND on arbitrary raw ciphertext words is correct under the original propagated-noise
margin. No freshness, support, or canonical-length premise is added. -/
theorem decryptSerialized_nand {n w bound₁ bound₂ : ℕ}
    (secret left right : List Bool) (μ₁ μ₂ : Bool)
    (error₁ error₂ : Fin (n + 1) × Fin w → ℤ)
    (hleft : HasError (LWE.decodeSecret n w secret) (decodeCiphertext n w left) μ₁ error₁)
    (hright : HasError (LWE.decodeSecret n w secret) (decodeCiphertext n w right) μ₂ error₂)
    (hw : 0 < w)
    (herror₁ : ∀ i, (error₁ i).natAbs ≤ bound₁)
    (herror₂ : ∀ i, (error₂ i).natAbs ≤ bound₂)
    (hmargin : 4 * (bound₁ + ((n + 1) * w) * bound₂) < 2 ^ w) :
    decryptSerialized n w secret (nandSerialized n w left right) = !(μ₁ && μ₂) := by
  rw [decryptSerialized_eq, decode_nandSerialized]
  exact decrypt_nand _ _ _ _ _ _ _ hleft hright hw herror₁ herror₂ hmargin

/-- Every supported actual key and encryption word is correct under the existing fresh margin
when `0 < n`, `0 < m`, and `0 < w`. -/
theorem keyGenSerialized_encrypt_correct {n m w η : ℕ} (hn : 0 < n) (hm : 0 < m) (hw : 0 < w)
    (hmargin : 4 * (m * η) < 2 ^ w) {keys : List Bool × List Bool}
    (hkeys : keys ∈ (ProbComp.eval (LWE.keyGenSerialized n m w η)).support) (μ : Bool)
    {ciphertext : List Bool}
    (hciphertext : ciphertext ∈ (ProbComp.eval (encryptSerialized n m w keys.1 μ)).support) :
    decryptSerialized n w keys.2 ciphertext = μ := by
  have hvalid := LWE.validPublicWord_of_mem_support_keyGenSerialized hm hw hkeys
  rw [LWE.eval_keyGenSerialized, PMF.mem_support_map_iff] at hkeys
  obtain ⟨_, hk, rfl⟩ := hkeys
  simp only [eval_encryptSerialized, hvalid, ↓reduceIte, PMF.mem_support_map_iff] at hciphertext
  simp only [LWE.serializePublicMatrix, Cslib.Matrix.ofBinary_toBinary] at hciphertext
  obtain ⟨_, hc, rfl⟩ := hciphertext
  simpa only [decryptSerialized_serialize] using keyGen_encrypt_correct hn hw hmargin hk μ hc

/-- Every pair of supported fresh actual encryption words has a correct actual NAND under the
same strict fresh-NAND margin as the typed sampler theorem when `0 < n`, `0 < m`, and `0 < w`. -/
theorem keyGenSerialized_nand_correct {n m w η : ℕ} (hn : 0 < n) (hm : 0 < m) (hw : 0 < w)
    (hmargin : 4 * ((1 + (n + 1) * w) * (m * η)) < 2 ^ w) {keys : List Bool × List Bool}
    (hkeys : keys ∈ (ProbComp.eval (LWE.keyGenSerialized n m w η)).support) (μ₁ μ₂ : Bool)
    {left right : List Bool}
    (hleft : left ∈ (ProbComp.eval (encryptSerialized n m w keys.1 μ₁)).support)
    (hright : right ∈ (ProbComp.eval (encryptSerialized n m w keys.1 μ₂)).support) :
    decryptSerialized n w keys.2 (nandSerialized n w left right) = !(μ₁ && μ₂) := by
  have hvalid := LWE.validPublicWord_of_mem_support_keyGenSerialized hm hw hkeys
  rw [LWE.eval_keyGenSerialized, PMF.mem_support_map_iff] at hkeys
  obtain ⟨_, hk, rfl⟩ := hkeys
  simp only [eval_encryptSerialized, hvalid, ↓reduceIte, PMF.mem_support_map_iff] at hleft hright
  simp only [LWE.serializePublicMatrix, Cslib.Matrix.ofBinary_toBinary] at hleft hright
  obtain ⟨⟨_, hl, rfl⟩, ⟨_, hr, rfl⟩⟩ := And.intro hleft hright
  simpa only [nandSerialized_serialize, decryptSerialized_serialize] using
    keyGen_nand_correct hn hw hmargin hk μ₁ μ₂ hl hr

end Cslib.Crypto.Homomorphic.GSW

end

/-! ### Uniform native decryption and NAND -/

public section

namespace Cslib.Crypto.Homomorphic.GSW

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

variable {α : Type} {input : α ↪ List Bool} {n w i k j : α → ℕ}

/-- Compute the selected phase uniformly from every pair of raw secret and ciphertext words. -/
@[fun_prop]
theorem computableInPolyTime_decryptResidue {secret ciphertext : α → List Bool}
    (hn : ComputableInPolyTime n input encUnary)
    (hw : ComputableInPolyTime w input encUnary)
    (hsecret : ComputableInPolyTime secret input encBits)
    (hciphertext : ComputableInPolyTime ciphertext input encBits) :
    ComputableInPolyTime
      (fun a => decryptResidue (n a) (w a) (secret a) (ciphertext a)) input encNat := by
  fun_prop [decryptResidue]

/-- The total decoder is polynomial-time on the complete inputs, including malformed words. -/
@[fun_prop]
theorem computableInPolyTime_decryptSerialized {secret ciphertext : α → List Bool}
    (hn : ComputableInPolyTime n input encUnary)
    (hw : ComputableInPolyTime w input encUnary)
    (hsecret : ComputableInPolyTime secret input encBits)
    (hciphertext : ComputableInPolyTime ciphertext input encBits) :
    ComputableInPolyTime
      (fun a => decryptSerialized (n a) (w a) (secret a) (ciphertext a)) input encBool := by
  fun_prop [decryptSerialized]

/-- Compute one actual NAND residue, keeping the complete binary sum before signed reduction. -/
@[fun_prop]
theorem computableInPolyTime_nandEntry {left right : α → List Bool}
    (hn : ComputableInPolyTime n input encUnary)
    (hw : ComputableInPolyTime w input encUnary)
    (hleft : ComputableInPolyTime left input encBits)
    (hright : ComputableInPolyTime right input encBits)
    (hi : ComputableInPolyTime i input encUnary)
    (hk : ComputableInPolyTime k input encUnary)
    (hj : ComputableInPolyTime j input encUnary) :
    ComputableInPolyTime
      (fun a => nandEntry (n a) (w a) (left a) (right a) (i a) (k a) (j a)) input encNat := by
  fun_prop [nandEntry]

attribute [local fun_prop] flatMapToBitsWithInput in
/-- Compute the full square ciphertext with a single uniform native polynomial clock. -/
@[fun_prop]
theorem computableInPolyTime_nandSerialized {left right : α → List Bool}
    (hn : ComputableInPolyTime n input encUnary)
    (hw : ComputableInPolyTime w input encUnary)
    (hleft : ComputableInPolyTime left input encBits)
    (hright : ComputableInPolyTime right input encBits) :
    ComputableInPolyTime
      (fun a => nandSerialized (n a) (w a) (left a) (right a)) input encBits := by
  fun_prop [nandSerialized]

end Cslib.Crypto.Homomorphic.GSW

end

/-! ### Homomorphic evaluation of Boolean circuits -/

@[expose] public section

namespace Cslib.Crypto.Homomorphic.GSW

open Circuits Circuits.Boolean BitString

/-- The noiseless ciphertext `Flatten(μ · I_N)` of a public bit. -/
def constCiphertext (n w : ℕ) (μ : Bool) : Ciphertext n w :=
  ⟨flattenMatrix w ((μ.toNat : ZMod (2 ^ w)) • 1)⟩

/-- A noiseless constant satisfies the GSW equation with zero error, under every secret. -/
theorem constCiphertext_hasError {n w : ℕ} (t : Fin n → ZMod (2 ^ w)) (μ : Bool) :
    HasError t (constCiphertext n w μ) μ 0 := by
  unfold HasError constCiphertext
  rw [flattenMatrix_mulVec, _root_.Matrix.smul_mulVec, _root_.Matrix.one_mulVec]
  funext i
  simp

/-- The constant is the bit decomposition of `μ • G`. -/
theorem constCiphertext_eq_decomposeMatrix (n w : ℕ) (μ : Bool) :
    constCiphertext n w μ = ⟨decomposeMatrix w ((μ.toNat : ZMod (2 ^ w)) • gadgetMatrix n w)⟩ := by
  rw [constCiphertext, flattenMatrix, recomposeMatrix_smul]; rfl

/-- Write all bits of `Flatten(μ · I_N)` in the ciphertext order of `serializeCiphertext`. -/
def constSerialized (n w : ℕ) (μ : Bool) : List Bool :=
  (List.range (n + 1)).flatMap fun i =>
    (List.range w).flatMap fun k =>
      (List.range (n + 1)).flatMap fun j =>
        lowBits w (if μ ∧ i = j then 2 ^ k else 0)

private theorem constEntry_eq (n w : ℕ) (μ : Bool)
    (i : Fin (n + 1)) (k : Fin w) (j : Fin (n + 1)) :
    (if μ = true ∧ i.val = j.val then 2 ^ k.val else 0) =
      (((μ.toNat : ZMod (2 ^ w)) • gadgetMatrix n w) (i, k) j).val := by
  have hval : ((2 : ZMod (2 ^ w)) ^ k.val).val = 2 ^ k.val := by
    rw [show (2 : ZMod (2 ^ w)) ^ k.val = ((2 ^ k.val : ℕ) : ZMod (2 ^ w)) by simp,
      ZMod.val_natCast, Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) k.isLt)]
  rw [_root_.Matrix.smul_apply, gadgetMatrix_apply, smul_eq_mul]
  by_cases h : i = j
  · cases μ <;> simp [h, hval]
  · simp [h, Fin.val_ne_of_ne h]

/-- The computed word is the canonical serialization of the typed constant. -/
theorem constSerialized_eq (n w : ℕ) (μ : Bool) :
    constSerialized n w μ = serializeCiphertext (constCiphertext n w μ) := by
  rw [constCiphertext_eq_decomposeMatrix]
  simp only [constSerialized, serializeCiphertext, List.flatMap_def,
    List.map_range_eq_ofFn, lowBits_eq_ofFn, ofFn_blocksEquiv_symm,
    constEntry_eq, decomposeMatrix, bitDecomp]

/-- A constant word has the complete square ciphertext width. -/
@[simp] theorem length_constSerialized (n w : ℕ) (μ : Bool) :
    (constSerialized n w μ).length = ((n + 1) * w) ^ 2 := by
  rw [constSerialized_eq, length_serializeCiphertext]

/-- `ciphertext` is a complete square ciphertext word encrypting `μ` under `secret` whose
integer error has every coordinate bounded by `bound`. This is GSW's "B-bounded error"
[GentrySahaiWaters2013, Section 3.4] for serialized words. It makes no freshness claim. -/
def BoundedError (n w : ℕ) (secret : List Bool) (bound : ℕ) (μ : Bool)
    (ciphertext : List Bool) : Prop :=
  ciphertext.length = ((n + 1) * w) ^ 2 ∧
    ∃ error, HasError (LWE.decodeSecret n w secret) (decodeCiphertext n w ciphertext) μ error ∧
      ∀ i, (error i).natAbs ≤ bound

namespace BoundedError

variable {n w : ℕ} {secret : List Bool} {bound bound₁ bound₂ : ℕ} {μ μ₁ μ₂ : Bool}
  {ciphertext left right : List Bool}

/-- A bound may be weakened. -/
theorem mono (h : BoundedError n w secret bound μ ciphertext) {bound' : ℕ}
    (hle : bound ≤ bound') : BoundedError n w secret bound' μ ciphertext :=
  let ⟨hl, e, he, hb⟩ := h
  ⟨hl, e, he, fun i => (hb i).trans hle⟩

/-- A word with error strictly below a quarter of the modulus decrypts to its plaintext. -/
theorem decryptSerialized_eq (h : BoundedError n w secret bound μ ciphertext) (hw : 0 < w)
    (hmargin : 4 * bound < 2 ^ w) : decryptSerialized n w secret ciphertext = μ :=
  let ⟨_, e, he, hb⟩ := h
  decryptSerialized_eq_of_hasError hw secret ciphertext μ e he
    fun i => (Nat.mul_le_mul_left 4 (hb i)).trans_lt hmargin

/-- NAND of `B₁`- and `B₂`-bounded words is `B₁ + N * B₂`-bounded, with `N = (n + 1) * w`
[GentrySahaiWaters2013, Section 3.3]. -/
theorem nandSerialized (hleft : BoundedError n w secret bound₁ μ₁ left)
    (hright : BoundedError n w secret bound₂ μ₂ right) :
    BoundedError n w secret (bound₁ + (n + 1) * w * bound₂) (!(μ₁ && μ₂))
      (GSW.nandSerialized n w left right) := by
  obtain ⟨_, error₁, herror₁, hbound₁⟩ := hleft
  obtain ⟨_, error₂, herror₂, hbound₂⟩ := hright
  refine ⟨length_nandSerialized n w left right, _,
    nandSerialized_hasError secret left right μ₁ μ₂ error₁ error₂ herror₁ herror₂, fun i => ?_⟩
  simpa using nandError_natAbs_le _ μ₂ error₁ error₂ hbound₁ hbound₂ i

end BoundedError

/-- A noiseless constant is `0`-bounded under every secret word. -/
theorem boundedError_constSerialized (n w : ℕ) (secret : List Bool) (μ : Bool) :
    BoundedError n w secret 0 μ (constSerialized n w μ) := by
  refine ⟨length_constSerialized n w μ, 0, ?_, fun _ => by simp⟩
  rw [constSerialized_eq, decode_serializeCiphertext]
  exact constCiphertext_hasError _ μ

/-- Every supported fresh encryption under a supported key has error bounded by `m * η` when
`0 < n` and `0 < m`. -/
theorem boundedError_encryptSerialized {n m w η : ℕ} (hn : 0 < n) (hm : 0 < m)
    {keys : List Bool × List Bool}
    (hkeys : keys ∈ (ProbComp.eval (LWE.keyGenSerialized n m w η)).support) (μ : Bool)
    {ciphertext : List Bool}
    (hciphertext : ciphertext ∈ (ProbComp.eval (encryptSerialized n m w keys.1 μ)).support) :
    BoundedError n w keys.2 (m * η) μ ciphertext := by
  rcases Nat.eq_zero_or_pos w with rfl | hw
  · have hinv : LWE.validPublicWord n m 0 keys.1 = false := by
      unfold LWE.validPublicWord
      cases keys.1 <;> rfl
    simp only [eval_encryptSerialized, hinv, Bool.false_eq_true, ↓reduceIte,
      PMF.mem_support_pure_iff] at hciphertext
    subst hciphertext
    exact ⟨by simp, fun i => i.2.elim0, funext fun i => i.2.elim0, fun i => i.2.elim0⟩
  · have hvalid := LWE.validPublicWord_of_mem_support_keyGenSerialized hm hw hkeys
    supp_cases hkeys [LWE.eval_keyGenSerialized] with ⟨typedKeys, htypedKeys, rfl⟩
    simp only [eval_encryptSerialized, hvalid, ↓reduceIte, PMF.mem_support_map_iff] at hciphertext
    simp only [LWE.serializePublicMatrix, Cslib.Matrix.ofBinary_toBinary] at hciphertext
    obtain ⟨_, htypedCiphertext, rfl⟩ := hciphertext
    obtain ⟨inputs, hinputs, rfl⟩ := LWE.exists_keyInputs_of_mem_support_keyGen hn htypedKeys
    obtain ⟨coins, rfl⟩ := (mem_support_encrypt_iff _ _ _).mp htypedCiphertext
    refine ⟨length_serializeCiphertext _, encryptionError coins inputs.error, ?_, fun i => ?_⟩
    · rw [LWE.decode_serializeSecret, decode_serializeCiphertext]
      exact encryptWithCoins_hasError inputs.publicPart inputs.secret inputs.error μ coins
    · simpa using encryptionError_natAbs_le coins inputs.error
        ((LWE.mem_support_sampleKeyInputs_iff _ _ _ _ _).mp hinputs) i

/-- Evaluate one layered node on serialized ciphertexts. Copies are cut to the ciphertext width,
which leaves every complete ciphertext unchanged and bounds malformed wires. -/
def evaluateNode (n w : ℕ) (wires : List (List Bool)) : Layered.Node → List Bool
  | .const μ => constSerialized n w μ
  | .copy i => (wires.getD i []).take (((n + 1) * w) ^ 2)
  | .nand i j => nandSerialized n w (wires.getD i []) (wires.getD j [])

/-- Evaluate every node of a layer on the preceding wires. -/
def evaluateLayer (n w : ℕ) (wires : List (List Bool)) (layer : List Layered.Node) :
    List (List Bool) :=
  layer.map (evaluateNode n w wires)

/-- Evaluate the layers in order, starting from the input ciphertexts. -/
def evaluateLayers (n w : ℕ) (wires : List (List Bool)) (layers : List (List Layered.Node)) :
    List (List Bool) :=
  layers.foldl (evaluateLayer n w) wires

/-- Compile the circuit into NAND layers, evaluate them, and return designated output `0`.
Evaluation needs only the dimensions; no public key or evaluation key is read. -/
def evaluateCircuit (n w : ℕ) (C : Σ k, Circuit signature k 1) (inputs : List (List Bool)) :
    List Bool :=
  let compiled := Layered.compile C.1 C.2.code
  (evaluateLayers n w inputs compiled.1).getD (compiled.2.headD 0) []

@[simp] theorem evaluateLayers_nil (n w : ℕ) (wires : List (List Bool)) :
    evaluateLayers n w wires [] = wires := rfl

@[simp] theorem evaluateLayers_cons (n w : ℕ) (wires : List (List Bool))
    (layer : List Layered.Node) (layers : List (List Layered.Node)) :
    evaluateLayers n w wires (layer :: layers) =
      evaluateLayers n w (evaluateLayer n w wires layer) layers := rfl

variable {n w : ℕ} {secret : List Bool} {bound : ℕ}

/-- One valid node multiplies the error bound by at most `N + 1`. -/
theorem boundedError_evaluateNode {bits : List Bool} {wires : List (List Bool)}
    (h : List.Forall₂ (BoundedError n w secret bound) bits wires) (node : Layered.Node)
    (hnode : node.Valid bits.length) :
    BoundedError n w secret (((n + 1) * w + 1) * bound) (node.eval bits)
      (evaluateNode n w wires node) := by
  cases node with
  | const μ => exact (boundedError_constSerialized n w secret μ).mono (Nat.zero_le _)
  | copy i =>
    have hi := h.getD hnode false []
    simpa only [evaluateNode, Layered.Node.eval, List.take_of_length_le hi.1.le] using
      hi.mono (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
  | nand i j =>
    simpa only [evaluateNode, Layered.Node.eval] using
      ((h.getD hnode.1 false []).nandSerialized (h.getD hnode.2 false [])).mono
        (le_of_eq (by ring))

/-- A valid layer multiplies the error bound by at most `N + 1`. -/
theorem forall₂_evaluateLayer {bits : List Bool} {wires : List (List Bool)}
    (h : List.Forall₂ (BoundedError n w secret bound) bits wires)
    {layer : List Layered.Node} (hlayer : ∀ node ∈ layer, node.Valid bits.length) :
    List.Forall₂ (BoundedError n w secret (((n + 1) * w + 1) * bound))
      (Layered.evalLayer bits layer) (evaluateLayer n w wires layer) := by
  simp only [Layered.evalLayer, evaluateLayer, List.forall₂_map_left_iff,
    List.forall₂_map_right_iff, List.forall₂_same]
  exact fun node hnode => boundedError_evaluateNode h node (hlayer node hnode)

/-- A well-formed schedule of `L` layers multiplies the error bound by at most `(N + 1) ^ L`
[GentrySahaiWaters2013, Section 3.3]. Copy layers are counted although they add no error. -/
theorem forall₂_evaluateLayers {bits : List Bool} {wires : List (List Bool)}
    (h : List.Forall₂ (BoundedError n w secret bound) bits wires)
    {layers : List (List Layered.Node)} (hlayers : Layered.WellFormed bits.length layers) :
    List.Forall₂ (BoundedError n w secret (((n + 1) * w + 1) ^ layers.length * bound))
      (Layered.eval bits layers) (evaluateLayers n w wires layers) := by
  induction layers generalizing bits wires bound with
  | nil => simpa using h
  | cons layer layers ih =>
    simpa only [Layered.eval_cons, evaluateLayers_cons, List.length_cons, pow_succ,
      Nat.mul_assoc] using ih (forall₂_evaluateLayer h hlayers.1)
        (by simpa only [Layered.length_evalLayer] using hlayers.2)

/-- A circuit of depth `d` evaluated on `B`-bounded inputs returns a
`(N + 1) ^ (2 * d) * B`-bounded ciphertext of its output, with `N = (n + 1) * w`. The inputs may
themselves be outputs of earlier evaluations. -/
theorem boundedError_evaluateCircuit (C : Σ k, Circuit signature k 1) {bits : List Bool}
    {wires : List (List Bool)} (hbits : bits.length = C.1)
    (h : List.Forall₂ (BoundedError n w secret bound) bits wires) :
    BoundedError n w secret (((n + 1) * w + 1) ^ (2 * C.2.depth) * bound)
      (C.2.eval interpretation (BitString.ofList C.1 bits) 0) (evaluateCircuit n w C wires) := by
  have hlayers := forall₂_evaluateLayers h (layers := (Layered.compile C.1 C.2.code).1)
    (by simpa only [hbits] using Layered.wellFormed_compile C.2)
  rw [Layered.length_compile] at hlayers
  have hselect := Layered.readPositions_eval_compile C.2 (BitString.ofList C.1 bits)
  rw [BitString.ofFn_ofList hbits] at hselect
  obtain ⟨index, hindex⟩ := List.length_eq_one_iff.mp
    (by simpa only [BitString.length_readPositions, List.length_ofFn] using
      congrArg List.length hselect)
  have hvalid := Layered.outputs_valid_compile C.2 index (hindex ▸ List.mem_singleton_self index)
  rw [hindex] at hselect
  simp only [BitString.readPositions, List.map_cons, List.map_nil, List.ofFn_succ, List.ofFn_zero,
    List.cons.injEq, and_true] at hselect
  simpa only [evaluateCircuit, hindex, List.headD_cons, ← hselect] using
    hlayers.getD (i := index) (by simpa only [Layered.length_eval, hbits] using hvalid) false []

/-- GSW circuit evaluation is correct on supported fresh encryptions under a supported key when
`0 < n`, `0 < m`, `0 < w`, and `4 * m * η * (N + 1) ^ (2 * d) < 2 ^ w` for the circuit's depth
`d`. The output also has the exact square ciphertext width. This is the bounded-depth correctness
of [GentrySahaiWaters2013, Sections 3.3 and 3.4] for the library's decoder. -/
theorem evaluateCircuit_correct {m η : ℕ} (hn : 0 < n) (hm : 0 < m) (hw : 0 < w)
    {keys : List Bool × List Bool}
    (hkeys : keys ∈ (ProbComp.eval (LWE.keyGenSerialized n m w η)).support)
    (C : Σ k, Circuit signature k 1)
    (hmargin : 4 * m * η * ((n + 1) * w + 1) ^ (2 * C.2.depth) < 2 ^ w)
    {bits : List Bool} {inputs : List (List Bool)} (hbits : bits.length = C.1)
    (hinputs : List.Forall₂
      (fun μ c => c ∈ (ProbComp.eval (encryptSerialized n m w keys.1 μ)).support) bits inputs) :
    (evaluateCircuit n w C inputs).length = ((n + 1) * w) ^ 2 ∧
      decryptSerialized n w keys.2 (evaluateCircuit n w C inputs) =
        C.2.eval interpretation (BitString.ofList C.1 bits) 0 := by
  have h := boundedError_evaluateCircuit C hbits
    (hinputs.imp fun μ c hc => boundedError_encryptSerialized hn hm hkeys μ hc)
  refine ⟨h.1, h.decryptSerialized_eq hw ?_⟩
  convert hmargin using 1
  ring

end Cslib.Crypto.Homomorphic.GSW

end

/-! ### Uniform native circuit evaluation -/

public section

namespace Cslib.Crypto.Homomorphic.GSW

open Circuits Circuits.Boolean Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

variable {α : Type} {input : α ↪ List Bool} {n w : α → ℕ}

attribute [local fun_prop] flatMapToBitsWithInput

@[local fun_prop]
private theorem listGetD_binary_bits {wires : α → List (List Bool)} {idx : α → ℕ}
    (hwires : ComputableInPolyTime wires input (encList encBits))
    (hidx : ComputableInPolyTime idx input encNat) :
    ComputableInPolyTime (fun a => (wires a).getD (idx a) []) input encBits :=
  listGetD_binary [] hwires hidx

/-- Write a noiseless constant ciphertext, charging every output bit. -/
@[fun_prop]
theorem computableInPolyTime_constSerialized {μ : α → Bool}
    (hn : ComputableInPolyTime n input encUnary)
    (hw : ComputableInPolyTime w input encUnary)
    (hμ : ComputableInPolyTime μ input encBool) :
    ComputableInPolyTime (fun a => constSerialized (n a) (w a) (μ a)) input encBits := by
  realize_ppt [constSerialized]

/-- Evaluate one node on arbitrary wires, including invalid binary references. -/
@[fun_prop]
theorem computableInPolyTime_evaluateNode {wires : α → List (List Bool)}
    {node : α → Layered.Node}
    (hn : ComputableInPolyTime n input encUnary)
    (hw : ComputableInPolyTime w input encUnary)
    (hwires : ComputableInPolyTime wires input (encList encBits))
    (hnode : ComputableInPolyTime node input Layered.encNode) :
    ComputableInPolyTime (fun a => evaluateNode (n a) (w a) (wires a) (node a))
      input encBits := by
  refine (show ComputableInPolyTime (fun a =>
      if (node a).code.1.1 then
        if (node a).code.1.2 then
          nandSerialized (n a) (w a) ((wires a).getD (node a).code.2.1 [])
            ((wires a).getD (node a).code.2.2 [])
        else ((wires a).getD (node a).code.2.1 []).take (((n a + 1) * w a) ^ 2)
      else constSerialized (n a) (w a) (node a).code.1.2) input encBits by realize_ppt).of_enc_eq
    fun a => by cases node a <;> rfl

/-- Evaluate every node of a computed layer, charging the complete output list. -/
@[fun_prop]
theorem computableInPolyTime_evaluateLayer {wires : α → List (List Bool)}
    {layer : α → List Layered.Node}
    (hn : ComputableInPolyTime n input encUnary)
    (hw : ComputableInPolyTime w input encUnary)
    (hwires : ComputableInPolyTime wires input (encList encBits))
    (hlayer : ComputableInPolyTime layer input (encList Layered.encNode)) :
    ComputableInPolyTime (fun a => evaluateLayer (n a) (w a) (wires a) (layer a))
      input (encList encBits) := by
  realize_ppt [evaluateLayer]

/-- Every node output has at most the square ciphertext width, on arbitrary wires. -/
theorem length_evaluateNode_le (n w : ℕ) (wires : List (List Bool)) (node : Layered.Node) :
    (evaluateNode n w wires node).length ≤ ((n + 1) * w) ^ 2 := by
  cases node with
  | const μ => exact (length_constSerialized n w μ).le
  | copy i => exact List.length_take_le _ _
  | nand i j => exact (length_nandSerialized n w _ _).le

/-- Evaluate all layers in order, with a uniform polynomial clock on arbitrary inputs. Each layer
adds at most its node count times the encoded ciphertext width. -/
@[fun_prop]
theorem computableInPolyTime_evaluateLayers {wires : α → List (List Bool)}
    {layers : α → List (List Layered.Node)}
    (hn : ComputableInPolyTime n input encUnary)
    (hw : ComputableInPolyTime w input encUnary)
    (hwires : ComputableInPolyTime wires input (encList encBits))
    (hlayers : ComputableInPolyTime layers input (encList (encList Layered.encNode))) :
    ComputableInPolyTime (fun a => evaluateLayers (n a) (w a) (wires a) (layers a))
      input (encList encBits) := by
  let growth (a : α) :=
    (encList (encList Layered.encNode) (layers a)).length * (2 * ((n a + 1) * w a) ^ 2 + 1)
  have hpoly : PolyBounded (fun a => (input a).length) growth :=
    (show ComputableInPolyTime growth input encUnary by
      dsimp only [growth]
      fun_prop).polyBounded_length.mono fun _ => by simp [encUnary_apply]
  unfold evaluateLayers
  refine foldlWithInput_of_bounded_growth (encA := encList Layered.encNode)
    (step := fun a => evaluateLayer (n a) (w a)) hwires
    ⟨hlayers, by fun_prop, inferInstance, inferInstance⟩ ⟨hpoly, fun a state layer hlayer => ?_⟩
  have hrow : (encList encBits (evaluateLayer (n a) (w a) state layer)).length ≤
      layer.length * (2 * ((n a + 1) * w a) ^ 2 + 1) := by
    simpa only [evaluateLayer, List.length_map] using
      length_encList_le encBits (evaluateLayer (n a) (w a) state layer) fun c hc => by
        obtain ⟨node, _, rfl⟩ := List.mem_map.mp hc
        simpa only [encBits_apply] using length_evaluateNode_le (n a) (w a) state node
  have hle : layer.length ≤ (encList (encList Layered.encNode) (layers a)).length :=
    (length_le_length_encList Layered.encNode _).trans
      (length_le_encList_of_mem (encList Layered.encNode) hlayer)
  exact hrow.trans (Nat.le_add_left_of_le (Nat.mul_le_mul_right _ hle))

/-- Compile a circuit given by its unary arity and code, evaluate it on arbitrary ciphertext
words and select its first designated output, in native polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_evaluateCircuit {C : α → Σ k, Circuit signature k 1}
    {inputs : α → List (List Bool)}
    (hn : ComputableInPolyTime n input encUnary)
    (hw : ComputableInPolyTime w input encUnary)
    (hC : ComputableInPolyTime C input (encCircuit 1))
    (hinputs : ComputableInPolyTime inputs input (encList encBits)) :
    ComputableInPolyTime (fun a => evaluateCircuit (n a) (w a) (C a) (inputs a))
      input encBits := by
  have _ := (Boolean.computableInPolyTime_arity_code 1).comp hC
  realize_ppt [evaluateCircuit]

end Cslib.Crypto.Homomorphic.GSW

end
