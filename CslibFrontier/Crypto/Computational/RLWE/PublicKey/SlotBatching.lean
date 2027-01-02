/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Encryption.KeyRecovery
public import CslibFrontier.Crypto.Computational.RLWE.PublicKey.Decrypt
public import CslibFrontier.Crypto.Computational.RLWE.PublicKey.EvalKeys
public import CslibFrontier.Crypto.Computational.RLWE.SlotBatching.Native
public import CslibFrontier.Init

import CslibFrontier.Computability.PolyTime.Int.ExactDiv
import CslibFrontier.Crypto.Game.CloseTo
import CslibFrontier.Tactic.RealizePPT

/-!
# SIMD-Packed BFV/BGV Public-Key Encryption and Key-Recovery Security

Connects the native `2 × (2 ^ m / 2)` SIMD slot encoding and decoding operations of
`CslibFrontier/Crypto/Computational/RLWE/SlotBatching/Native.lean` to the word-level BFV/BGV
public-key encryption, evaluation-key generation, and decryption layer of
`CslibFrontier/Crypto/Computational/RLWE/PublicKey/Decrypt.lean` and
`CslibFrontier/Crypto/Computational/RLWE/PublicKey/EvalKeys.lean` (background:
[BrakerskiGentryVaikuntanathan2014], [FanVercauteren2012], [LyubashevskyPeikertRegev2010],
[SmartVercauteren2014]):

1. **Dimension-validated packed plaintext encoding and slot decryption words**
   (`isValidSlotMatrix`, `bfvSlotEncodeWord`, `bgvSlotEncodeWord`, `bfvSlotDecryptWord`,
   `bgvSlotDecryptWord`, `encryptSlotWord`): validates that ring degree `d` is a power of two at
   least `2` and that both slot rows have length `d / 2` (returning `none` on empty/mismatched rows,
   wrong row widths, or non-power-of-two dimensions), scales encoded slot polynomials by
   `BFV.delta q t` for BFV or applies centered lifts via `valMinAbsResidue` modulo `q` for BGV,
   and decodes `bfvDecryptWord` / `bgvDecryptWord` outputs into slot rows, with exact algebraic
   bridges (`bfvSlotEncodeWord_eq`, `bgvSlotEncodeWord_eq`, `bfvSlotDecryptWord_eq`,
   `bgvSlotDecryptWord_eq`).
2. **Chosen-message security for SIMD-packed plaintexts**: derives
   `Encryption.INDCPAOn (validSlotChallenge F.d) encSlotMatrixResidues` for plain BFV/BGV (under
   `DecisionModuleLWEWith` only) and conditionally for BFV with a public relinearization key
   (`RLWE.BFV.CircularSecure`) and BGV with public evaluation keys (`RLWE.BGV.CircularSecure`),
   consuming `computableInPolyTime_slotEncodeResidues`.
3. **Key-recovery hardness from SIMD-packed `IND-CPA`**: lifts
   `Encryption.INDCPAOn (validSlotChallenge F.d)` to `Encryption.INDCPAOf.keyRecovery_negligible`
   from `CslibFrontier/Crypto/Computational/Encryption/KeyRecovery.lean` for both BFV and BGV,
   directly composable with `bfvSlot_indCPAOn_of_decisionModuleLWEWith` and
   `bgvSlot_indCPAOn_of_decisionModuleLWEWith`, consuming `computableInPolyTime_slotDecodeResidues`,
   `computableInPolyTime_bfvDecryptWord`, and `computableInPolyTime_bgvDecryptWord`.

## Scope

* All local `ComputableInPolyTime` helper lemmas are kept `private`; every public theorem is a
  semantic bridge or cryptographic security guarantee.
* The `INDCPAOn` theorems enforce `validSlotChallenge F.d` (power-of-two dimension `d ≥ 2` and
  both rows of length `d / 2` on both challenge matrices) and hold for arbitrary
  `ComputableInPolyTime` parameter sequences `(t, ζ)` without requiring `t` to be prime or `ζ` to
  be a primitive root; semantic faithfulness of the packed encode and decode words to `batchEquiv`
  requires `[Fact t.Prime]`, `1 ≤ m`, and `IsPrimitiveRoot ζ (2 * 2 ^ m)`.
* Homomorphic ciphertext Galois rotation words and key-switching back to `s` are deferred until a
  key-switching consumer lands. No new hardness assumption is introduced.

No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.PublicKey.isValidSlotMatrix`,
  `Cslib.Crypto.RLWE.PublicKey.validSlotChallenge`: power-of-two dimension (`d ≥ 2`) and
  `2 × (d / 2)` row-width shape check and challenge-pair admissibility predicate.
* `Cslib.Crypto.RLWE.PublicKey.bfvSlotEncodeWord`,
  `Cslib.Crypto.RLWE.PublicKey.bgvSlotEncodeWord`,
  `Cslib.Crypto.RLWE.PublicKey.encryptSlotWord`: fail-closed native packed BFV (`Δ = q / t`) and
  BGV (centered-lift) plaintext encoders (parameterized by ring degree `d`) and slot-encryption
  combinator.
* `Cslib.Crypto.RLWE.PublicKey.bfvSlotDecryptWord`,
  `Cslib.Crypto.RLWE.PublicKey.bgvSlotDecryptWord`: native word-level BFV and BGV decryption into
  `2 × (d / 2)` slot residue rows.

## Main results

* `Cslib.Crypto.RLWE.PublicKey.bfvSlotEncodeWord_eq`,
  `Cslib.Crypto.RLWE.PublicKey.bgvSlotEncodeWord_eq`,
  `Cslib.Crypto.RLWE.PublicKey.bfvSlotDecryptWord_eq`,
  `Cslib.Crypto.RLWE.PublicKey.bgvSlotDecryptWord_eq`: exact semantic bridges to `batchEquiv`,
  `BFV.decrypt`, and `BGV.decrypt`.
* `Cslib.Crypto.RLWE.PublicKey.bfvSlot_indCPAOn_of_decisionModuleLWEWith`,
  `Cslib.Crypto.RLWE.PublicKey.bgvSlot_indCPAOn_of_decisionModuleLWEWith`: chosen-message security
  for plain SIMD-packed BFV and BGV under `validSlotChallenge` from `DecisionModuleLWEWith` only.
* `Cslib.Crypto.RLWE.PublicKey.bfvSlot_indCPAOn_withRelin_of_circularSecure`,
  `Cslib.Crypto.RLWE.PublicKey.bgvSlot_indCPAOn_withEvalKeys_of_circularSecure`: conditional steps
  deriving chosen-message security for SIMD-packed BFV with a public relinearization key and BGV
  with public evaluation keys from `RLWE.BFV.CircularSecure` / `RLWE.BGV.CircularSecure` and
  `DecisionModuleLWEWith`.
* `Cslib.Crypto.RLWE.PublicKey.bfvSlot_keyRecovery_negligible`,
  `Cslib.Crypto.RLWE.PublicKey.bgvSlot_keyRecovery_negligible`: negligible exact secret-key
  recovery probability from SIMD-packed `IND-CPA` and negligible decryption-error probability.

## References

Background references only.

* [Z. Brakerski, C. Gentry, and V. Vaikuntanathan, *(Leveled) Fully Homomorphic Encryption without
  Bootstrapping*][BrakerskiGentryVaikuntanathan2014], ACM Trans. Comput. Theory 6(3), pp. 1--36,
  2014 (ITCS 2012; IACR ePrint 2011/277).
* [J. Fan and F. Vercauteren, *Somewhat Practical Fully Homomorphic
  Encryption*][FanVercauteren2012], IACR ePrint 2012/144, 2012.
* [V. Lyubashevsky, C. Peikert, and O. Regev, *On Ideal Lattices and Learning with Errors over
  Rings*][LyubashevskyPeikertRegev2010], EUROCRYPT 2010.
* [N. P. Smart and F. Vercauteren, *Fully Homomorphic SIMD Operations*][SmartVercauteren2014],
  Designs, Codes and Cryptography 71(1), pp. 57--81, 2014.
-/

public section

namespace Cslib.Crypto.RLWE.PublicKey

open Cslib Cslib.Crypto Cslib.Crypto.RLWE.SlotBatching Cslib.Negacyclic Probability
open Turing.MultiTapeTM
open scoped NNReal ENNReal

/-! ### 1. Dimension-Validated Packed Plaintext Words and Slot Decryptors -/

/-- Decidable shape check for `2 × (d / 2)` power-of-two SIMD slot residue matrices: `d` is a power
of two at least `2` (`2 ≤ d ∧ d = 2 ^ (d.size - 1)`) and both slot rows have length `d / 2`. -/
@[expose] def isValidSlotMatrix (d : ℕ) (slots : List ℕ × List ℕ) : Bool :=
  decide (2 ≤ d ∧ d = 2 ^ (d.size - 1) ∧ slots.1.length = d / 2 ∧ slots.2.length = d / 2)

/-- Challenge-pair admissibility predicate for `2 × (d κ / 2)` SIMD slot encryption: both challenge
slot matrices must satisfy `isValidSlotMatrix (d κ)`. -/
@[expose] def validSlotChallenge (d : ℕ → ℕ) (κ : ℕ) (_pk : List Bool)
    (u₀ u₁ : List ℕ × List ℕ) : Bool :=
  isValidSlotMatrix (d κ) u₀ && isValidSlotMatrix (d κ) u₁

private theorem isValidSlotMatrix_two_pow {m : ℕ} (hm : 1 ≤ m) {slots : List ℕ × List ℕ}
    (h1 : slots.1.length = 2 ^ m / 2) (h2 : slots.2.length = 2 ^ m / 2) :
    isValidSlotMatrix (2 ^ m) slots = true := by
  have h2le : 2 ≤ 2 ^ m := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) hm
  simp [isValidSlotMatrix, Nat.size_pow, h2le, h1, h2]

/-- Fail-closed native SIMD-packed BFV plaintext encoder for ring dimension `d`: returns `some`
scaled (`BFV.delta q t = q / t` modulo `q`) framed length-`d` residue word when
`isValidSlotMatrix d slots` holds, and `none` on invalid dimensions or mismatched/wrong-width
rows. -/
@[expose] def bfvSlotEncodeWord (d q t ζ : ℕ) (slots : List ℕ × List ℕ) : Option (List Bool) :=
  if isValidSlotMatrix d slots then
    some (encList encNat
      (padResidues d q (scaleResidues q (BFV.delta q t) (slotEncodeResidues t ζ slots))))
  else
    none

/-- Fail-closed native SIMD-packed BGV plaintext encoder for ring dimension `d`: returns `some`
centered-lift (`valMinAbsResidue t` modulo `q`) framed length-`d` residue word when
`isValidSlotMatrix d slots` holds, and `none` on invalid dimensions or mismatched/wrong-width
rows. -/
@[expose] def bgvSlotEncodeWord (d q t ζ : ℕ) (slots : List ℕ × List ℕ) : Option (List Bool) :=
  if isValidSlotMatrix d slots then
    some (encList encNat (padResidues d q
      ((slotEncodeResidues t ζ slots).map fun r => (valMinAbsResidue t r % (q : ℤ)).toNat)))
  else
    none

/-- Run a word-level encryption algorithm `encF` on the plaintext word produced by an
`Option`-valued slot encoder `encMsg`, rejecting invalid slot matrices (`none`) with `pure []`
(which is disjoint from framed `encodeCiphertext` outputs and is rejected with `none` by
`bfvSlotDecryptWord` / `bgvSlotDecryptWord`). -/
@[expose] noncomputable def encryptSlotWord
    (encF : ℕ → List Bool → List Bool → ProbComp (List Bool))
    (encMsg : ℕ → List ℕ × List ℕ → Option (List Bool))
    (κ : ℕ) (pk : List Bool) (u : List ℕ × List ℕ) : ProbComp (List Bool) :=
  match encMsg κ u with
  | some msg => encF κ pk msg
  | none => pure []

/-- Fail-closed native word-level BFV decryption into `2 × (d / 2)` slot residue rows: returns
`none` whenever `bfvDecryptWord` rejects malformed or non-canonical secret-key or ciphertext
encodings. -/
@[expose] def bfvSlotDecryptWord (d t q ζ : ℕ) (sk ct : List Bool) : Option (List ℕ × List ℕ) :=
  (bfvDecryptWord d t q sk ct).map fun w =>
    slotDecodeResidues t ζ ((Decoder.list Decoder.nat).decode w)

/-- `bfvSlotDecryptWord` returns `none` iff either the secret-key word or the ciphertext word fails
canonical wire validation. -/
@[simp] theorem bfvSlotDecryptWord_eq_none_iff (d t q ζ : ℕ) (sk ct : List Bool) :
    bfvSlotDecryptWord d t q ζ sk ct = none ↔
      validMsgWord d q sk = false ∨ validPKWord d q ct = false := by
  rw [bfvSlotDecryptWord, Option.map_eq_none_iff, bfvDecryptWord_eq_none_iff]

/-- Fail-closed native word-level BGV decryption into `2 × (d / 2)` slot residue rows: returns
`none` whenever `bgvDecryptWord` rejects malformed or non-canonical secret-key or ciphertext
encodings. -/
@[expose] def bgvSlotDecryptWord (d t q ζ : ℕ) (sk ct : List Bool) : Option (List ℕ × List ℕ) :=
  (bgvDecryptWord d t q sk ct).map fun w =>
    slotDecodeResidues t ζ ((Decoder.list Decoder.nat).decode w)

/-- `bgvSlotDecryptWord` returns `none` iff either the secret-key word or the ciphertext word fails
canonical wire validation. -/
@[simp] theorem bgvSlotDecryptWord_eq_none_iff (d t q ζ : ℕ) (sk ct : List Bool) :
    bgvSlotDecryptWord d t q ζ sk ct = none ↔
      validMsgWord d q sk = false ∨ validPKWord d q ct = false := by
  rw [bgvSlotDecryptWord, Option.map_eq_none_iff, bgvDecryptWord_eq_none_iff]

/-! ### 2. Semantic Bridges -/

private theorem padResidues_map_polyResidues {d q t : ℕ} (f : ℕ → ℕ)
    (v : Fin d → ZMod t) (w : Fin d → ZMod q)
    (h : ∀ i : Fin d, f (v i).val % q = (w i).val) :
    padResidues d q ((polyResidues v).map f) = polyResidues w := by
  refine List.ext_getElem (by simp [padResidues, polyResidues]) fun i hi _ => ?_
  have hi' : i < d := by simpa [padResidues] using hi
  simp only [padResidues, polyResidues, List.getElem_map, List.getElem_range,
    List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_ofFn, hi', ↓reduceDIte,
    Option.map_some, Option.getD_some, List.getElem_ofFn]
  exact h ⟨i, hi'⟩

/-- `bfvSlotEncodeWord` at dimension `2 ^ m` (`1 ≤ m`) encodes `slotMatrixResidues u` as `some`
scaled `BFV.plainLift` of `(batchEquiv hm ζ hprim).symm u`. -/
theorem bfvSlotEncodeWord_eq {m q t : ℕ} [Fact t.Prime] (hm : 1 ≤ m) (ζ : ZMod t)
    (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m)) (u : Fin 2 → Fin (2 ^ m / 2) → ZMod t) :
    bfvSlotEncodeWord (2 ^ m) q t ζ.val (slotMatrixResidues u) =
      some (encList encNat (coeffResidues (castPoly (q := q)
        ((BFV.delta q t : ℤ) • BFV.plainLift ((batchEquiv hm ζ hprim).symm u))))) := by
  rw [bfvSlotEncodeWord, ite_eq_left (isValidSlotMatrix_two_pow hm (by simp [slotMatrixResidues])
    (by simp [slotMatrixResidues])), slotEncodeResidues_eq hm ζ hprim,
    coeffResidues_eq_polyResidues, scaleResidues]
  congr 2
  refine padResidues_map_polyResidues _ _ _ fun i => ?_
  simp only [castPoly, coeffs_mapPoly, Int.coe_castRingHom, coeffs_smul, BFV.coeffs_plainLift,
    Int.cast_mul, Int.cast_natCast, Pi.smul_apply, smul_eq_mul, Nat.mod_mod]
  by_cases hq : q = 0
  · subst hq
    simp
  · rw [← Nat.cast_mul (BFV.delta q t), ZMod.val_natCast]

/-- `bgvSlotEncodeWord` at dimension `2 ^ m` (`1 ≤ m`) encodes `slotMatrixResidues u` as `some`
centered integer lift of `(batchEquiv hm ζ hprim).symm u` reduced modulo `q`. -/
theorem bgvSlotEncodeWord_eq {m q t : ℕ} [NeZero q] [Fact t.Prime] (hm : 1 ≤ m) (ζ : ZMod t)
    (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m)) (u : Fin 2 → Fin (2 ^ m / 2) → ZMod t) :
    bgvSlotEncodeWord (2 ^ m) q t ζ.val (slotMatrixResidues u) =
      some (encList encNat (coeffResidues (castPoly (q := q)
        (centerLiftPoly ((batchEquiv hm ζ hprim).symm u))))) := by
  rw [bgvSlotEncodeWord, ite_eq_left (isValidSlotMatrix_two_pow hm (by simp [slotMatrixResidues])
    (by simp [slotMatrixResidues])), slotEncodeResidues_eq hm ζ hprim,
    coeffResidues_eq_polyResidues]
  congr 2
  refine padResidues_map_polyResidues _ _ _ fun i => ?_
  simp only [castPoly, coeffs_mapPoly, Int.coe_castRingHom, coeffs_centerLiftPoly]
  rw [valMinAbsResidue_val, ← ZMod.val_intCast, Int.toNat_natCast,
    Nat.mod_eq_of_lt (ZMod.val_lt _)]

/-- `bfvSlotDecryptWord` agrees with `some ∘ slotMatrixResidues ∘ batchEquiv ∘ BFV.decrypt` on
canonical secret-key residue words and canonically encoded ciphertexts. -/
theorem bfvSlotDecryptWord_eq {m t q : ℕ} [NeZero q] [Fact t.Prime] (hm : 1 ≤ m) (ζ : ZMod t)
    (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m)) (sk : List ℕ)
    (hsk : validMsgWord (2 ^ m) q (encList encNat sk) = true) (ct : Ciphertext (2 ^ m) q) :
    bfvSlotDecryptWord (2 ^ m) t q ζ.val (encList encNat sk) (encodeCiphertext ct) =
      some (slotMatrixResidues
        (batchEquiv hm ζ hprim (BFV.decrypt t (decodePolyResidues (2 ^ m) q sk) ct))) := by
  rw [bfvSlotDecryptWord, bfvDecryptWord_eq sk hsk ct, Option.map_some, Decoder.decode_enc,
    coeffResidues_eq_polyResidues, slotDecodeResidues_eq hm ζ hprim]

/-- `bgvSlotDecryptWord` agrees with `some ∘ slotMatrixResidues ∘ batchEquiv ∘ BGV.decrypt` on
canonical secret-key residue words and canonically encoded ciphertexts. -/
theorem bgvSlotDecryptWord_eq {m t q : ℕ} [NeZero q] [Fact t.Prime] (hm : 1 ≤ m) (ζ : ZMod t)
    (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m)) (sk : List ℕ)
    (hsk : validMsgWord (2 ^ m) q (encList encNat sk) = true) (ct : Ciphertext (2 ^ m) q) :
    bgvSlotDecryptWord (2 ^ m) t q ζ.val (encList encNat sk) (encodeCiphertext ct) =
      some (slotMatrixResidues
        (batchEquiv hm ζ hprim (BGV.decrypt t (decodePolyResidues (2 ^ m) q sk) ct))) := by
  rw [bgvSlotDecryptWord, bgvDecryptWord_eq sk hsk ct, Option.map_some, Decoder.decode_enc,
    coeffResidues_eq_polyResidues, slotDecodeResidues_eq hm ζ hprim]

/-! ### 3. Private Polytime Helpers -/

private theorem computableInPolyTime_isValidSlotMatrix {α : Type} {enc : α ↪ List Bool}
    (d : α → ℕ) (slots : α → List ℕ × List ℕ)
    (hd : ComputableInPolyTime d enc encUnary)
    (hslots : ComputableInPolyTime slots enc encSlotMatrixResidues) :
    ComputableInPolyTime (fun x => isValidSlotMatrix (d x) (slots x)) enc encBool := by
  have hd_bin : ComputableInPolyTime d enc encNat :=
    ComputableInPolyTime.unary_to_binary.comp hd
  have hsz : ComputableInPolyTime (fun x => (d x).size) enc encUnary :=
    ComputableInPolyTime.binary_size.comp hd_bin
  have hpow : ComputableInPolyTime (fun x => 2 ^ ((d x).size - 1)) enc encNat :=
    ComputableInPolyTime.binary_two_pow.comp (by realize_ppt)
  realize_ppt [isValidSlotMatrix]

private theorem computableInPolyTime_validSlotChallenge {d : ℕ → ℕ}
    (hd : ComputableInPolyTime d encUnary encUnary) :
    ComputableInPolyTime
      (fun p : ℕ × List Bool × (List ℕ × List ℕ) × (List ℕ × List ℕ) =>
        validSlotChallenge d p.1 p.2.1 p.2.2.1 p.2.2.2)
      (Encryption.encChallengePairInput encSlotMatrixResidues) encBool := by
  have hd' : ComputableInPolyTime
      (fun p : ℕ × List Bool × (List ℕ × List ℕ) × (List ℕ × List ℕ) => d p.1)
      (Encryption.encChallengePairInput encSlotMatrixResidues) encUnary :=
    hd.comp (by realize_ppt)
  have _ := computableInPolyTime_isValidSlotMatrix
    (fun p : ℕ × List Bool × (List ℕ × List ℕ) × (List ℕ × List ℕ) => d p.1)
    (fun p => p.2.2.1) hd' (by realize_ppt)
  have _ := computableInPolyTime_isValidSlotMatrix
    (fun p : ℕ × List Bool × (List ℕ × List ℕ) × (List ℕ × List ℕ) => d p.1)
    (fun p => p.2.2.2) hd' (by realize_ppt)
  realize_ppt [validSlotChallenge]

private theorem computableInPolyTime_bfvSlotEncodeWord {d q t ζ : ℕ → ℕ}
    (hd : ComputableInPolyTime d encUnary encUnary)
    (hq : ComputableInPolyTime q encUnary encNat)
    (ht : ComputableInPolyTime t encUnary encNat)
    (hζ : ComputableInPolyTime ζ encUnary encNat) :
    ComputableInPolyTime
      (fun p : ℕ × List ℕ × List ℕ => bfvSlotEncodeWord (d p.1) (q p.1) (t p.1) (ζ p.1) p.2)
      (encProd encUnary encSlotMatrixResidues) (encOption encBits) := by
  have hd' : ComputableInPolyTime (fun p : ℕ × List ℕ × List ℕ => d p.1)
      (encProd encUnary encSlotMatrixResidues) encUnary := hd.comp (by realize_ppt)
  have _ := computableInPolyTime_isValidSlotMatrix (fun p => d p.1) Prod.snd hd' (by realize_ppt)
  realize_ppt [bfvSlotEncodeWord, BFV.delta]

private theorem computableInPolyTime_bgvSlotEncodeWord {d q t ζ : ℕ → ℕ}
    (hd : ComputableInPolyTime d encUnary encUnary)
    (hq : ComputableInPolyTime q encUnary encNat)
    (ht : ComputableInPolyTime t encUnary encNat)
    (hζ : ComputableInPolyTime ζ encUnary encNat) :
    ComputableInPolyTime
      (fun p : ℕ × List ℕ × List ℕ => bgvSlotEncodeWord (d p.1) (q p.1) (t p.1) (ζ p.1) p.2)
      (encProd encUnary encSlotMatrixResidues) (encOption encBits) := by
  have hd' : ComputableInPolyTime (fun p : ℕ × List ℕ × List ℕ => d p.1)
      (encProd encUnary encSlotMatrixResidues) encUnary := hd.comp (by realize_ppt)
  have _ := computableInPolyTime_isValidSlotMatrix (fun p => d p.1) Prod.snd hd' (by realize_ppt)
  realize_ppt [bgvSlotEncodeWord]

private theorem computableInPolyTime_bfvSlotDecryptWord {d t q ζ : ℕ → ℕ}
    (hd : ComputableInPolyTime d encUnary encUnary)
    (ht : ComputableInPolyTime t encUnary encNat)
    (hq : ComputableInPolyTime q encUnary encNat)
    (hζ : ComputableInPolyTime ζ encUnary encNat) :
    ComputableInPolyTime
      (fun p : ℕ × List Bool × List Bool =>
        bfvSlotDecryptWord (d p.1) (t p.1) (q p.1) (ζ p.1) p.2.1 p.2.2)
      (encKeyedInput encBits) (encOption encSlotMatrixResidues) := by
  have hdec := computableInPolyTime_bfvDecryptWord hd ht hq
  realize_ppt [bfvSlotDecryptWord]

private theorem computableInPolyTime_bgvSlotDecryptWord {d t q ζ : ℕ → ℕ}
    (hd : ComputableInPolyTime d encUnary encUnary)
    (ht : ComputableInPolyTime t encUnary encNat)
    (hq : ComputableInPolyTime q encUnary encNat)
    (hζ : ComputableInPolyTime ζ encUnary encNat) :
    ComputableInPolyTime
      (fun p : ℕ × List Bool × List Bool =>
        bgvSlotDecryptWord (d p.1) (t p.1) (q p.1) (ζ p.1) p.2.1 p.2.2)
      (encKeyedInput encBits) (encOption encSlotMatrixResidues) := by
  have hdec := computableInPolyTime_bgvDecryptWord hd ht hq
  realize_ppt [bgvSlotDecryptWord]

private theorem validMsgWord_padResidues {d q : ℕ} [NeZero q] (l : List ℕ) :
    validMsgWord d q (encList encNat (padResidues d q l)) = true := by
  rw [padResidues_eq_polyResidues]
  exact validMsgWord_polyResidues _

private theorem isPPT_choose_lift {M : Type} {encM : M ↪ List Bool}
    {adv : Encryption.AdversaryOf (List ℕ × List ℕ)}
    (hadv : adv.IsPPT encSlotMatrixResidues)
    {g : ℕ → List ℕ × List ℕ → M}
    (hg : ComputableInPolyTime (fun p : ℕ × List ℕ × List ℕ => g p.1 p.2)
      (encProd encUnary encSlotMatrixResidues) encM)
    {hSt : ℕ → List Bool → List ℕ × List ℕ → List ℕ × List ℕ → List Bool → List Bool}
    (hSt_ppt : ComputableInPolyTime
      (fun x : (ℕ × List Bool) × (((List ℕ × List ℕ) × (List ℕ × List ℕ)) × List Bool) =>
        hSt x.1.1 x.1.2 x.2.1.1 x.2.1.2 x.2.2)
      (encProd (encProd encUnary encBits)
        (encProd (encProd encSlotMatrixResidues encSlotMatrixResidues) encBits)) encBits) :
    IsPPT (Encryption.encChoiceOut encM) (fun κ pk => do
      let c ← adv.choose κ pk
      return ⟨⟨g κ c.msg₀, g κ c.msg₁⟩, hSt κ pk c.msg₀ c.msg₁ c.state⟩) := by
  let E := encProd (encProd encUnary encBits) (Encryption.encChoiceOut encSlotMatrixResidues)
  have hdecC : ComputableInPolyTime
      (fun c : Encryption.ChoiceOut (List ℕ × List ℕ) => (c.toMessagePair, c.state))
      (Encryption.encChoiceOut encSlotMatrixResidues)
      (encProd (encMessagePair encSlotMatrixResidues) encBits) := .of_eq fun _ => rfl
  have htoM : ComputableInPolyTime
      (fun p : (ℕ × List Bool) × Encryption.ChoiceOut (List ℕ × List ℕ) => p.2.toMessagePair)
      E (encMessagePair encSlotMatrixResidues) :=
    (ComputableInPolyTime.fst' hdecC).comp (ComputableInPolyTime.snd' .id')
  have hst : ComputableInPolyTime
      (fun p : (ℕ × List Bool) × Encryption.ChoiceOut (List ℕ × List ℕ) => p.2.state)
      E encBits :=
    (ComputableInPolyTime.snd' hdecC).comp (ComputableInPolyTime.snd' .id')
  have hm0 := encMessagePair_msg₀_polyTime htoM
  have hm1 := encMessagePair_msg₁_polyTime htoM
  have hst' : ComputableInPolyTime
      (fun p : (ℕ × List Bool) × Encryption.ChoiceOut (List ℕ × List ℕ) =>
        hSt p.1.1 p.1.2 p.2.msg₀ p.2.msg₁ p.2.state) E encBits :=
    hSt_ppt.comp ((ComputableInPolyTime.fst' .id').prod ((hm0.prod hm1).prod hst))
  exact (hadv.choose.on.map_with (f := fun p (c : Encryption.ChoiceOut (List ℕ × List ℕ)) =>
      Encryption.ChoiceOut.mk ⟨g p.1 c.msg₀, g p.1 c.msg₁⟩ (hSt p.1 p.2 c.msg₀ c.msg₁ c.state))
    (Encryption.encChoiceOut_mk_polyTime encM (by realize_ppt) hst')).congr
    (fun _ => by simp only [bind_pure_comp])

private theorem slotEncrypt_indCPAOn {F : Family}
    {keyGen : ℕ → ProbComp (List Bool × List Bool)}
    {encF : ℕ → List Bool → List Bool → ProbComp (List Bool)}
    {encMsg : ℕ → List ℕ × List ℕ → Option (List Bool)}
    (hd : ComputableInPolyTime F.d encUnary encUnary)
    (hpre : ComputableInPolyTime (fun p : ℕ × List ℕ × List ℕ => encMsg p.1 p.2)
      (encProd encUnary encSlotMatrixResidues) (encOption encBits))
    (hsome : ∀ κ u, isValidSlotMatrix (F.d κ) u = true →
      ∃ msg, encMsg κ u = some msg ∧ validMsgWord (F.d κ) (F.q κ) msg = true)
    (hind : Encryption.INDCPAOn F.validMessages encBits keyGen encF) :
    Encryption.INDCPAOn (validSlotChallenge F.d) encSlotMatrixResidues keyGen
      (encryptSlotWord encF encMsg) := by
  have hraw : ComputableInPolyTime (fun p : ℕ × List ℕ × List ℕ => (encMsg p.1 p.2).getD [])
      (encProd encUnary encSlotMatrixResidues) encBits := by realize_ppt
  have hvalS := computableInPolyTime_validSlotChallenge hd
  intro adv hadv
  let adv' : Encryption.AdversaryOf (List Bool) :=
    { choose := fun κ pk => do
        let c ← adv.choose κ pk
        return ⟨⟨(encMsg κ c.msg₀).getD [], (encMsg κ c.msg₁).getD []⟩,
          validSlotChallenge F.d κ pk c.msg₀ c.msg₁ :: c.state⟩
      guess := fun κ st ct =>
        if st.headD false then adv.guess κ st.tail ct else pure false }
  have hadv' : adv'.IsPPT encBits :=
    ⟨isPPT_choose_lift (g := fun κ u => (encMsg κ u).getD []) hadv hraw
      (hSt := fun κ pk m₀ m₁ st => validSlotChallenge F.d κ pk m₀ m₁ :: st) (by realize_ppt),
      by
        have _ := hadv.guess
        realize_ppt [adv']⟩
  have heq (bit : Bool) (κ : ℕ) :
      ProbComp.eval (Encryption.gameOn (validSlotChallenge F.d) keyGen
          (encryptSlotWord encF encMsg) adv bit κ) =
        ProbComp.eval (Encryption.gameOn F.validMessages keyGen encF adv' bit κ) := by
    simp only [Encryption.eval_gameOn, adv', pmf_norm]
    refine congrArg _ (funext fun kp => congrArg _ (funext fun c => ?_))
    by_cases hv : validSlotChallenge F.d κ kp.1 c.msg₀ c.msg₁ = true
    · obtain ⟨h0, h1⟩ := (Bool.and_eq_true _ _).mp hv
      obtain ⟨m0, hm0, hvm0⟩ := hsome κ c.msg₀ h0
      obtain ⟨m1, hm1, hvm1⟩ := hsome κ c.msg₁ h1
      have hvm : F.validMessages κ kp.1 m0 m1 = true := by
        simp [Family.validMessages, hvm0, hvm1]
      cases bit <;> simp [hv, encryptSlotWord, hm0, hm1, hvm]
    · simp only [hv, Bool.false_eq_true, ↓reduceIte, List.headD_cons]
      split_ifs <;> simp [PMF.bind_const]
  simpa only [heq] using hind adv' hadv'

/-! ### 4. SIMD-Packed BFV and BGV `IND-CPA` Security Theorems -/

/-- Chosen-message security for plain SIMD-packed BFV public-key encryption (`F.η κ = 1`) under
`validSlotChallenge F.d` from standard rank-1 `DecisionModuleLWEWith` only. -/
theorem bfvSlot_indCPAOn_of_decisionModuleLWEWith {F : Family} {t ζ : ℕ → ℕ}
    (hη1 : ∀ κ, F.η κ = 1)
    (hd : ComputableInPolyTime F.d encUnary encUnary)
    (hq : ComputableInPolyTime F.q encUnary encNat)
    (ht : ComputableInPolyTime t encUnary encNat)
    (hζ : ComputableInPolyTime ζ encUnary encNat)
    (hU : IsPPTOn encUnary (encList encNat) F.sampleU)
    (hE0 : IsPPTOn encUnary (encList encNat) F.sampleE0)
    (hE1 : IsPPTOn encUnary (encList encNat) F.sampleE1)
    (hpk : DecisionModuleLWEWith (fun _ => 1) (fun _ => 1) F.d F.q F.secretLaw F.pkErrorLaw)
    (henc : DecisionModuleLWEWith (fun _ => 2) (fun _ => 1) F.d F.q F.ephemLaw F.encErrorLaw) :
    Encryption.INDCPAOn (validSlotChallenge F.d) encSlotMatrixResidues F.keyGen
      (encryptSlotWord F.encrypt fun κ => bfvSlotEncodeWord (F.d κ) (F.q κ) (t κ) (ζ κ)) :=
  have hη : ComputableInPolyTime F.η encUnary encNat :=
    (ComputableInPolyTime.const 1).of_enc_eq fun κ => congrArg encNat (hη1 κ)
  slotEncrypt_indCPAOn hd (computableInPolyTime_bfvSlotEncodeWord hd hq ht hζ)
    (fun κ u hv => ⟨_, by rw [bfvSlotEncodeWord, ite_eq_left hv], validMsgWord_padResidues _⟩)
    (Family.indCPAOn_of_decisionModuleLWEWith hd hq hη hU hE0 hE1
      (fun κ => (hη1 κ).symm ▸ Nat.coprime_one_left _) hpk henc)

/-- Chosen-message security for plain SIMD-packed BGV public-key encryption under
`validSlotChallenge F.d` from standard rank-1 `DecisionModuleLWEWith` only. -/
theorem bgvSlot_indCPAOn_of_decisionModuleLWEWith {F : Family} {t ζ : ℕ → ℕ}
    (hd : ComputableInPolyTime F.d encUnary encUnary)
    (hq : ComputableInPolyTime F.q encUnary encNat)
    (hη : ComputableInPolyTime F.η encUnary encNat)
    (ht : ComputableInPolyTime t encUnary encNat)
    (hζ : ComputableInPolyTime ζ encUnary encNat)
    (hU : IsPPTOn encUnary (encList encNat) F.sampleU)
    (hE0 : IsPPTOn encUnary (encList encNat) F.sampleE0)
    (hE1 : IsPPTOn encUnary (encList encNat) F.sampleE1)
    (hcop : ∀ κ, Nat.Coprime (F.η κ) (F.q κ))
    (hpk : DecisionModuleLWEWith (fun _ => 1) (fun _ => 1) F.d F.q F.secretLaw F.pkErrorLaw)
    (henc : DecisionModuleLWEWith (fun _ => 2) (fun _ => 1) F.d F.q F.ephemLaw F.encErrorLaw) :
    Encryption.INDCPAOn (validSlotChallenge F.d) encSlotMatrixResidues F.keyGen
      (encryptSlotWord F.encrypt fun κ => bgvSlotEncodeWord (F.d κ) (F.q κ) (t κ) (ζ κ)) :=
  slotEncrypt_indCPAOn hd (computableInPolyTime_bgvSlotEncodeWord hd hq ht hζ)
    (fun κ u hv => ⟨_, by rw [bgvSlotEncodeWord, ite_eq_left hv], validMsgWord_padResidues _⟩)
    (Family.indCPAOn_of_decisionModuleLWEWith hd hq hη hU hE0 hE1 hcop hpk henc)

/-- Conditional step deriving chosen-message security for SIMD-packed BFV encryption with a public
relinearization key under `validSlotChallenge F.d`: follows from `RLWE.BFV.CircularSecure` and
rank-1 two-sample `DecisionModuleLWEWith`. -/
theorem bfvSlot_indCPAOn_withRelin_of_circularSecure {F : Family} {b ℓ t ζ : ℕ → ℕ}
    (hη1 : ∀ κ, F.η κ = 1)
    (hd : ComputableInPolyTime F.d encUnary encUnary)
    (hq : ComputableInPolyTime F.q encUnary encNat)
    (hℓ : ComputableInPolyTime ℓ encUnary encUnary)
    (ht : ComputableInPolyTime t encUnary encNat)
    (hζ : ComputableInPolyTime ζ encUnary encNat)
    (hU : IsPPTOn encUnary (encList encNat) F.sampleU)
    (hE0 : IsPPTOn encUnary (encList encNat) F.sampleE0)
    (hE1 : IsPPTOn encUnary (encList encNat) F.sampleE1)
    (hcirc : BFV.CircularSecure F.d F.q b ℓ F.secretLaw F.pkErrorLaw)
    (henc : DecisionModuleLWEWith (fun _ => 2) (fun _ => 1) F.d F.q F.ephemLaw F.encErrorLaw) :
    Encryption.INDCPAOn (validSlotChallenge F.d) encSlotMatrixResidues (bfvKeyGenWithRelin F b ℓ)
      (encryptSlotWord (encryptWithAuxKey F)
        fun κ => bfvSlotEncodeWord (F.d κ) (F.q κ) (t κ) (ζ κ)) :=
  slotEncrypt_indCPAOn hd (computableInPolyTime_bfvSlotEncodeWord hd hq ht hζ)
    (fun κ u hv => ⟨_, by rw [bfvSlotEncodeWord, ite_eq_left hv], validMsgWord_padResidues _⟩)
    (bfv_indCPAOn_withRelin_of_circularSecure hη1 hd hq hℓ hU hE0 hE1 hcirc henc)

/-- Conditional step deriving chosen-message security for SIMD-packed BGV encryption with public
relinearization and substitution keys under `validSlotChallenge F.d`: follows from
`RLWE.BGV.CircularSecure` and rank-1 two-sample `DecisionModuleLWEWith`. -/
theorem bgvSlot_indCPAOn_withEvalKeys_of_circularSecure {F : Family} {b ℓ k t ζ : ℕ → ℕ}
    (hk_odd : ∀ κ, Odd (k κ))
    (hd : ComputableInPolyTime F.d encUnary encUnary)
    (hq : ComputableInPolyTime F.q encUnary encNat)
    (hη : ComputableInPolyTime F.η encUnary encNat)
    (hℓ : ComputableInPolyTime ℓ encUnary encUnary)
    (ht : ComputableInPolyTime t encUnary encNat)
    (hζ : ComputableInPolyTime ζ encUnary encNat)
    (hU : IsPPTOn encUnary (encList encNat) F.sampleU)
    (hE0 : IsPPTOn encUnary (encList encNat) F.sampleE0)
    (hE1 : IsPPTOn encUnary (encList encNat) F.sampleE1)
    (hcop : ∀ κ, Nat.Coprime (F.η κ) (F.q κ))
    (hcirc : BGV.CircularSecure F.d F.q F.η b ℓ k hk_odd F.secretLaw F.pkErrorLaw)
    (henc : DecisionModuleLWEWith (fun _ => 2) (fun _ => 1) F.d F.q F.ephemLaw F.encErrorLaw) :
    Encryption.INDCPAOn (validSlotChallenge F.d) encSlotMatrixResidues
      (bgvKeyGenWithEvalKeys F b ℓ k)
      (encryptSlotWord (encryptWithAuxKey F)
        fun κ => bgvSlotEncodeWord (F.d κ) (F.q κ) (t κ) (ζ κ)) :=
  slotEncrypt_indCPAOn hd (computableInPolyTime_bgvSlotEncodeWord hd hq ht hζ)
    (fun κ u hv => ⟨_, by rw [bgvSlotEncodeWord, ite_eq_left hv], validMsgWord_padResidues _⟩)
    (bgv_indCPAOn_withEvalKeys_of_circularSecure hk_odd hd hq hη hℓ hU hE0 hE1 hcop hcirc henc)

/-! ### 5. Key-Recovery Hardness from SIMD-Packed `IND-CPA` -/

private def bitsToBoolSlots (n : ℕ) (raw : List Bool) : List ℕ × List ℕ :=
  let half := n / 2
  ((List.range half).map fun i => (raw.getD i false).toNat,
   (List.range half).map fun i => (raw.getD (half + i) false).toNat)

private theorem bitsToBoolSlots_inj {n : ℕ} (heven : 2 * (n / 2) = n) {r₁ r₂ : List Bool}
    (h₁ : r₁.length = n) (h₂ : r₂.length = n)
    (heq : bitsToBoolSlots n r₁ = bitsToBoolSlots n r₂) : r₁ = r₂ := by
  refine List.ext_getElem (h₁.trans h₂.symm) fun i hi _ => ?_
  have hi₂ : i < r₂.length := by omega
  have hbit : r₁[i].toNat = r₂[i].toNat := by
    by_cases hlt : i < n / 2
    · simpa [bitsToBoolSlots, List.getD_eq_getElem?_getD, List.getElem?_range hlt, hi, hi₂] using
        congrArg (fun p => p.1.getD i 0) heq
    · have hk : i - n / 2 < n / 2 := by omega
      simpa [bitsToBoolSlots, List.getD_eq_getElem?_getD, List.getElem?_range hk,
        show n / 2 + (i - n / 2) = i by omega, hi, hi₂] using
        congrArg (fun p => p.2.getD (i - n / 2) 0) heq
  cases h1 : r₁[i] <;> cases h2 : r₂[i] <;> simp [h1, h2] at hbit ⊢

private def normSlotMatrix (d : ℕ) (u : List ℕ × List ℕ) : List ℕ × List ℕ :=
  if isValidSlotMatrix d u then u else bitsToBoolSlots d []

private theorem isValidSlotMatrix_bitsToBoolSlots {m : ℕ} (hm : 1 ≤ m) (raw : List Bool) :
    isValidSlotMatrix (2 ^ m) (bitsToBoolSlots (2 ^ m) raw) = true :=
  isValidSlotMatrix_two_pow hm (by simp [bitsToBoolSlots]) (by simp [bitsToBoolSlots])

private theorem indCPAOf_normSlotMatrix {F : Family} {m : ℕ → ℕ}
    (hm : ∀ κ, 1 ≤ m κ) (hd_eq : ∀ κ, F.d κ = 2 ^ m κ)
    (hd : ComputableInPolyTime F.d encUnary encUnary)
    {enc : ℕ → List Bool → List ℕ × List ℕ → ProbComp (List Bool)}
    (hind : Encryption.INDCPAOn (validSlotChallenge F.d) encSlotMatrixResidues F.keyGen enc) :
    Encryption.INDCPAOf encSlotMatrixResidues F.keyGen
      (fun κ pk u => enc κ pk (normSlotMatrix (F.d κ) u)) := by
  have hvalid (κ : ℕ) (u : List ℕ × List ℕ) :
      isValidSlotMatrix (F.d κ) (normSlotMatrix (F.d κ) u) = true := by
    by_cases hv : isValidSlotMatrix (F.d κ) u = true
    · simp [normSlotMatrix, hv]
    · rw [normSlotMatrix, ite_eq_right hv, hd_eq κ]
      exact isValidSlotMatrix_bitsToBoolSlots (hm κ) []
  have hnorm_ppt : ComputableInPolyTime
      (fun p : ℕ × List ℕ × List ℕ => normSlotMatrix (F.d p.1) p.2)
      (encProd encUnary encSlotMatrixResidues) encSlotMatrixResidues := by
    have hd' : ComputableInPolyTime (fun p : ℕ × List ℕ × List ℕ => F.d p.1)
        (encProd encUnary encSlotMatrixResidues) encUnary := hd.comp (by realize_ppt)
    have _ := computableInPolyTime_isValidSlotMatrix (fun p => F.d p.1) Prod.snd hd'
      (by realize_ppt)
    realize_ppt [normSlotMatrix, bitsToBoolSlots]
  intro adv hadv
  let adv' : Encryption.AdversaryOf (List ℕ × List ℕ) :=
    { choose := fun κ pk => do
        let c ← adv.choose κ pk
        return ⟨⟨normSlotMatrix (F.d κ) c.msg₀, normSlotMatrix (F.d κ) c.msg₁⟩, c.state⟩
      guess := adv.guess }
  have hadv' : adv'.IsPPT encSlotMatrixResidues :=
    ⟨isPPT_choose_lift (g := fun κ u => normSlotMatrix (F.d κ) u) hadv hnorm_ppt
      (hSt := fun _ _ _ _ st => st) (by realize_ppt), hadv.guess⟩
  have heq (bit : Bool) (κ : ℕ) :
      ProbComp.eval (Encryption.game F.keyGen
          (fun κ pk u => enc κ pk (normSlotMatrix (F.d κ) u)) adv bit κ) =
        ProbComp.eval (Encryption.gameOn (validSlotChallenge F.d) F.keyGen enc adv' bit κ) := by
    cases bit <;>
      simp [Encryption.game, Encryption.gameOn, adv', validSlotChallenge, hvalid, pmf_norm]
  simpa only [heq] using hind adv' hadv'

private theorem slot_decErr_of_pkDecryptError {F : Family} {m t ζ : ℕ → ℕ}
    [∀ κ, Fact (t κ).Prime] (hm : ∀ κ, 1 ≤ m κ) (hd_eq : ∀ κ, F.d κ = 2 ^ m κ)
    (hprim : ∀ κ, IsPrimitiveRoot (ζ κ : ZMod (t κ)) (2 * 2 ^ m κ))
    (encPlain : ℕ → List ℕ × List ℕ → Option (List Bool))
    (decPoly : ℕ → List Bool → List Bool → Option (List Bool))
    (decWord : ℕ → List Bool → List Bool → Option (List ℕ × List ℕ))
    (hsome : ∀ κ u, isValidSlotMatrix (F.d κ) u = true → ∃ msg, encPlain κ u = some msg)
    (hdec_eq : ∀ κ sk ct,
      decWord κ sk ct =
        (decPoly κ sk ct).map fun w =>
          slotDecodeResidues (t κ) (ζ κ : ZMod (t κ)).val ((Decoder.list Decoder.nat).decode w))
    (κ : ℕ) (raw : List Bool) (_hlen : raw.length = F.d κ)
    {ε : ℝ≥0}
    (hdec : ∀ u : Fin 2 → Fin (2 ^ m κ / 2) → ZMod (t κ),
      (pkDecryptErrorGame F (decPoly κ) ((encPlain κ (slotMatrixResidues u)).getD [])
        (encList encNat (coeffResidues ((batchEquiv (hm κ) (ζ κ : ZMod (t κ))
          (hprim κ)).symm u))) κ).succProbability ≤ ε) :
    Game.succProbability (ProbComp.eval do
      let (pk, sk) ← F.keyGen κ
      let ct ← encryptSlotWord F.encrypt encPlain κ pk
        (normSlotMatrix (F.d κ) (bitsToBoolSlots (F.d κ) raw))
      return decide ((decWord κ sk ct).getD ([], []) ≠ bitsToBoolSlots (F.d κ) raw)) ≤ ε := by
  let u : Fin 2 → Fin (2 ^ m κ / 2) → ZMod (t κ) := fun row col =>
    (((raw.getD (row.val * (2 ^ m κ / 2) + col.val) false).toNat : ℕ) : ZMod (t κ))
  have hval (i : ℕ) :
      (((raw.getD i false).toNat : ℕ) : ZMod (t κ)).val = (raw.getD i false).toNat :=
    ZMod.val_natCast_of_lt
      (lt_of_lt_of_le (by cases raw.getD i false <;> decide) (Fact.out : (t κ).Prime).two_le)
  have hu : slotMatrixResidues u = bitsToBoolSlots (F.d κ) raw := by
    simp only [slotMatrixResidues, bitsToBoolSlots, hd_eq]
    exact Prod.ext
      (List.ext_getElem (by simp) fun i hi _ => by simpa [u] using hval i)
      (List.ext_getElem (by simp) fun i hi _ => by simpa [u] using hval (2 ^ m κ / 2 + i))
  have hv : isValidSlotMatrix (F.d κ) (bitsToBoolSlots (F.d κ) raw) = true :=
    hd_eq κ ▸ isValidSlotMatrix_bitsToBoolSlots (hm κ) raw
  obtain ⟨msg, hmsg⟩ := hsome κ (slotMatrixResidues u) (hu.symm ▸ hv)
  rw [normSlotMatrix, ite_eq_left hv, ← hu]
  refine le_trans ?_ (hdec u)
  rw [← ENNReal.coe_le_coe, Game.coe_succProbability_ennreal, Game.coe_succProbability_ennreal,
    ← PMF.toOuterMeasure_apply_singleton, ← PMF.toOuterMeasure_apply_singleton]
  simp only [pkDecryptErrorGame, encryptSlotWord, hmsg, Option.getD_some, pmf_norm,
    PMF.toOuterMeasure_apply_singleton]
  refine tsum_le_tsum fun keys => mul_le_mul_of_nonneg_left
    (tsum_le_tsum fun ct => mul_le_mul_of_nonneg_left ?_ (by positivity)) (by positivity)
  by_cases hok : decPoly κ keys.2 ct =
      some (encList encNat (coeffResidues
        ((batchEquiv (hm κ) (ζ κ : ZMod (t κ)) (hprim κ)).symm u)))
  · have hsl : (decWord κ keys.2 ct).getD ([], []) = slotMatrixResidues u := by
      rw [hdec_eq, hok, Option.map_some, Option.getD_some, Decoder.decode_enc,
        coeffResidues_eq_polyResidues, slotDecodeResidues_eq (hm κ) _ (hprim κ),
        RingEquiv.apply_symm_apply]
    simp [hsl]
  · simp only [PMF.pure_apply, hok, ne_eq, not_false_eq_true, decide_true, ↓reduceIte]
    split_ifs <;> norm_num

private theorem slot_keyRecovery_negligible {F : Family} {m t ζ : ℕ → ℕ}
    [∀ κ, Fact (t κ).Prime] (hm : ∀ κ, 1 ≤ m κ) (hd_eq : ∀ κ, F.d κ = 2 ^ m κ)
    (hprim : ∀ κ, IsPrimitiveRoot (ζ κ : ZMod (t κ)) (2 * 2 ^ m κ))
    (encP : ℕ → List ℕ × List ℕ → Option (List Bool))
    (decP : ℕ → List Bool → List Bool → Option (List Bool))
    (decW : ℕ → List Bool → List Bool → Option (List ℕ × List ℕ))
    (hsome : ∀ κ u, isValidSlotMatrix (F.d κ) u = true → ∃ msg, encP κ u = some msg)
    (hdec_eq : ∀ κ sk ct, decW κ sk ct =
      (decP κ sk ct).map fun w =>
        slotDecodeResidues (t κ) (ζ κ : ZMod (t κ)).val ((Decoder.list Decoder.nat).decode w))
    (hd : ComputableInPolyTime F.d encUnary encUnary)
    (hdecW : ComputableInPolyTime (fun p : ℕ × List Bool × List Bool => decW p.1 p.2.1 p.2.2)
      (encKeyedInput encBits) (encOption encSlotMatrixResidues))
    (hd_ge : ∀ κ, κ ≤ F.d κ)
    (hfail : ∃ ε : ℕ → ℝ≥0, Negligible ε ∧ ∀ κ (u : Fin 2 → Fin (2 ^ m κ / 2) → ZMod (t κ)),
      (pkDecryptErrorGame F (decP κ) ((encP κ (slotMatrixResidues u)).getD [])
        (encList encNat (coeffResidues ((batchEquiv (hm κ) (ζ κ : ZMod (t κ))
          (hprim κ)).symm u))) κ).succProbability ≤ ε κ)
    (hindOf : Encryption.INDCPAOf encSlotMatrixResidues F.keyGen
      (fun κ pk u => encryptSlotWord F.encrypt encP κ pk (normSlotMatrix (F.d κ) u)))
    (K : ℕ → List Bool → ProbComp (List Bool))
    (hK : IsPPTOn (encProd encUnary encBits) encBits (fun p => K p.1 p.2)) :
    Negligible fun κ => (Encryption.keyRecoveryGame F.keyGen K κ).succProbability := by
  obtain ⟨ε, hε, hdec⟩ := hfail
  have heven (κ : ℕ) : 2 * (F.d κ / 2) = F.d κ := by
    rw [hd_eq κ]
    exact Nat.mul_div_cancel' (dvd_pow_self 2 (Nat.pos_iff_ne_zero.mp (hm κ)))
  have hdecTot : ComputableInPolyTime
      (fun p : ℕ × List Bool × List Bool => (decW p.1 p.2.1 p.2.2).getD ([], []))
      (encKeyedInput encBits) encSlotMatrixResidues := by realize_ppt
  exact hindOf.keyRecovery_negligible F.d
    (fun κ raw => bitsToBoolSlots (F.d κ) raw) (fun κ sk ct => (decW κ sk ct).getD ([], []))
    hd (by realize_ppt [bitsToBoolSlots]) hdecTot
    hd_ge (fun κ _ _ => bitsToBoolSlots_inj (heven κ))
    ⟨ε, hε, fun κ raw hlen =>
      slot_decErr_of_pkDecryptError hm hd_eq hprim encP decP decW hsome hdec_eq κ raw hlen (hdec κ)⟩
    K hK

/-- Exact secret-key recovery against a SIMD-packed BFV public-key scheme has negligible
probability under packed `IND-CPA` (`INDCPAOn (validSlotChallenge F.d)`) and a fresh-encryption
decryption-error bound uniform over slot plaintexts. Directly composable with
`bfvSlot_indCPAOn_of_decisionModuleLWEWith`. -/
theorem bfvSlot_keyRecovery_negligible {F : Family} {m t ζ : ℕ → ℕ}
    [∀ κ, Fact (t κ).Prime] (hm : ∀ κ, 1 ≤ m κ) (hd_eq : ∀ κ, F.d κ = 2 ^ m κ)
    (hprim : ∀ κ, IsPrimitiveRoot (ζ κ : ZMod (t κ)) (2 * 2 ^ m κ))
    (hd : ComputableInPolyTime F.d encUnary encUnary)
    (ht : ComputableInPolyTime t encUnary encNat)
    (hq : ComputableInPolyTime F.q encUnary encNat)
    (hζ : ComputableInPolyTime (fun κ => (ζ κ : ZMod (t κ)).val) encUnary encNat)
    (hd_ge : ∀ κ, κ ≤ F.d κ)
    (hfail : ∃ ε : ℕ → ℝ≥0, Negligible ε ∧ ∀ κ (u : Fin 2 → Fin (2 ^ m κ / 2) → ZMod (t κ)),
      (pkDecryptErrorGame F (bfvDecryptWord (F.d κ) (t κ) (F.q κ))
        ((bfvSlotEncodeWord (F.d κ) (F.q κ) (t κ) (ζ κ : ZMod (t κ)).val
          (slotMatrixResidues u)).getD [])
        (encList encNat (coeffResidues ((batchEquiv (hm κ) (ζ κ : ZMod (t κ))
          (hprim κ)).symm u))) κ).succProbability ≤ ε κ)
    (hind : Encryption.INDCPAOn (validSlotChallenge F.d) encSlotMatrixResidues F.keyGen
      (encryptSlotWord F.encrypt
        fun κ => bfvSlotEncodeWord (F.d κ) (F.q κ) (t κ) (ζ κ : ZMod (t κ)).val))
    (K : ℕ → List Bool → ProbComp (List Bool))
    (hK : IsPPTOn (encProd encUnary encBits) encBits (fun p => K p.1 p.2)) :
    Negligible fun κ => (Encryption.keyRecoveryGame F.keyGen K κ).succProbability :=
  slot_keyRecovery_negligible hm hd_eq hprim _ _
    (fun κ => bfvSlotDecryptWord (F.d κ) (t κ) (F.q κ) (ζ κ : ZMod (t κ)).val)
    (fun κ u hv => ⟨_, by rw [bfvSlotEncodeWord, ite_eq_left hv]⟩) (fun _ _ _ => rfl) hd
    (computableInPolyTime_bfvSlotDecryptWord hd ht hq hζ) hd_ge hfail
    (indCPAOf_normSlotMatrix hm hd_eq hd hind) K hK

/-- Exact secret-key recovery against a SIMD-packed BGV public-key scheme has negligible
probability under packed `IND-CPA` (`INDCPAOn (validSlotChallenge F.d)`) and a fresh-encryption
decryption-error bound uniform over slot plaintexts. Directly composable with
`bgvSlot_indCPAOn_of_decisionModuleLWEWith`. -/
theorem bgvSlot_keyRecovery_negligible {F : Family} {m t ζ : ℕ → ℕ}
    [∀ κ, Fact (t κ).Prime] (hm : ∀ κ, 1 ≤ m κ) (hd_eq : ∀ κ, F.d κ = 2 ^ m κ)
    (hprim : ∀ κ, IsPrimitiveRoot (ζ κ : ZMod (t κ)) (2 * 2 ^ m κ))
    (hd : ComputableInPolyTime F.d encUnary encUnary)
    (ht : ComputableInPolyTime t encUnary encNat)
    (hq : ComputableInPolyTime F.q encUnary encNat)
    (hζ : ComputableInPolyTime (fun κ => (ζ κ : ZMod (t κ)).val) encUnary encNat)
    (hd_ge : ∀ κ, κ ≤ F.d κ)
    (hfail : ∃ ε : ℕ → ℝ≥0, Negligible ε ∧ ∀ κ (u : Fin 2 → Fin (2 ^ m κ / 2) → ZMod (t κ)),
      (pkDecryptErrorGame F (bgvDecryptWord (F.d κ) (t κ) (F.q κ))
        ((bgvSlotEncodeWord (F.d κ) (F.q κ) (t κ) (ζ κ : ZMod (t κ)).val
          (slotMatrixResidues u)).getD [])
        (encList encNat (coeffResidues ((batchEquiv (hm κ) (ζ κ : ZMod (t κ))
          (hprim κ)).symm u))) κ).succProbability ≤ ε κ)
    (hind : Encryption.INDCPAOn (validSlotChallenge F.d) encSlotMatrixResidues F.keyGen
      (encryptSlotWord F.encrypt
        fun κ => bgvSlotEncodeWord (F.d κ) (F.q κ) (t κ) (ζ κ : ZMod (t κ)).val))
    (K : ℕ → List Bool → ProbComp (List Bool))
    (hK : IsPPTOn (encProd encUnary encBits) encBits (fun p => K p.1 p.2)) :
    Negligible fun κ => (Encryption.keyRecoveryGame F.keyGen K κ).succProbability :=
  slot_keyRecovery_negligible hm hd_eq hprim _ _
    (fun κ => bgvSlotDecryptWord (F.d κ) (t κ) (F.q κ) (ζ κ : ZMod (t κ)).val)
    (fun κ u hv => ⟨_, by rw [bgvSlotEncodeWord, ite_eq_left hv]⟩) (fun _ _ _ => rfl) hd
    (computableInPolyTime_bgvSlotDecryptWord hd ht hq hζ) hd_ge hfail
    (indCPAOf_normSlotMatrix hm hd_eq hd hind) K hK

/-! ### 6. Concrete Non-Degenerate and Boundary Witnesses -/

-- Direct end-to-end composition from `DecisionModuleLWEWith` through
-- `bfvSlot_indCPAOn_of_decisionModuleLWEWith` to `bfvSlot_keyRecovery_negligible`.
private example {F : Family} {m t ζ : ℕ → ℕ} [∀ κ, Fact (t κ).Prime]
    (hη1 : ∀ κ, F.η κ = 1) (hm : ∀ κ, 1 ≤ m κ) (hd_eq : ∀ κ, F.d κ = 2 ^ m κ)
    (hprim : ∀ κ, IsPrimitiveRoot (ζ κ : ZMod (t κ)) (2 * 2 ^ m κ))
    (hd : ComputableInPolyTime F.d encUnary encUnary)
    (hq : ComputableInPolyTime F.q encUnary encNat)
    (ht : ComputableInPolyTime t encUnary encNat)
    (hζ : ComputableInPolyTime (fun κ => (ζ κ : ZMod (t κ)).val) encUnary encNat)
    (hU : IsPPTOn encUnary (encList encNat) F.sampleU)
    (hE0 : IsPPTOn encUnary (encList encNat) F.sampleE0)
    (hE1 : IsPPTOn encUnary (encList encNat) F.sampleE1)
    (hd_ge : ∀ κ, κ ≤ F.d κ)
    (hpk : DecisionModuleLWEWith (fun _ => 1) (fun _ => 1) F.d F.q F.secretLaw F.pkErrorLaw)
    (henc : DecisionModuleLWEWith (fun _ => 2) (fun _ => 1) F.d F.q F.ephemLaw F.encErrorLaw)
    (hfail : ∃ ε : ℕ → ℝ≥0, Negligible ε ∧ ∀ κ (u : Fin 2 → Fin (2 ^ m κ / 2) → ZMod (t κ)),
      (pkDecryptErrorGame F (bfvDecryptWord (F.d κ) (t κ) (F.q κ))
        ((bfvSlotEncodeWord (F.d κ) (F.q κ) (t κ) (ζ κ : ZMod (t κ)).val
          (slotMatrixResidues u)).getD [])
        (encList encNat (coeffResidues ((batchEquiv (hm κ) (ζ κ : ZMod (t κ))
          (hprim κ)).symm u))) κ).succProbability ≤ ε κ)
    (K : ℕ → List Bool → ProbComp (List Bool))
    (hK : IsPPTOn (encProd encUnary encBits) encBits (fun p => K p.1 p.2)) :
    Negligible fun κ => (Encryption.keyRecoveryGame F.keyGen K κ).succProbability :=
  bfvSlot_keyRecovery_negligible hm hd_eq hprim hd ht hq hζ hd_ge hfail
    (bfvSlot_indCPAOn_of_decisionModuleLWEWith hη1 hd hq ht hζ hU hE0 hE1 hpk henc) K hK

-- Positive witness at `d = 4, t = 17, q = 2003, ζ = 2`: `bfvSlotEncodeWord` and
-- `bgvSlotEncodeWord` succeed with `some` on `([15, 11], [16, 13])`, and round-trip cleanly
-- through `bfvSlotDecryptWord` and `bgvSlotDecryptWord`.
private example :
    let u : Fin 2 → Fin (2 ^ 2 / 2) → ZMod 17 := ![![15, 11], ![16, 13]]
    let s : Negacyclic ℤ (2 ^ 2) := ofCoeffs ![1, -1, 1, 0]
    let a : Negacyclic (ZMod 2003) (2 ^ 2) := ofCoeffs ![3, 5, 7, 11]
    let e : Negacyclic ℤ (2 ^ 2) := ofCoeffs ![1, 0, -1, 0]
    haveI : Fact (Nat.Prime 17) := ⟨by decide⟩
    let hprim : IsPrimitiveRoot (2 : ZMod 17) (2 * 2 ^ 2) :=
      negacyclicCRT_isPrimitiveRoot_of_pow_eq_neg_one (by decide) (by rfl)
    let m := (batchEquiv (m := 2) (by decide) (2 : ZMod 17) hprim).symm u
    let ctBfv := encryptDet 1 (keyGenDet 1 (castPoly s) a (castPoly e))
      (castPoly e) (castPoly e) (castPoly e)
      (castPoly ((BFV.delta 2003 17 : ℤ) • BFV.plainLift m))
    let ctBgv := encryptDet 17 (keyGenDet 17 (castPoly s) a (castPoly e))
      (castPoly e) (castPoly e) (castPoly e) (castPoly (centerLiftPoly m))
    (bfvSlotEncodeWord 4 2003 17 2 ([15, 11], [16, 13])).isSome = true ∧
    (bgvSlotEncodeWord 4 2003 17 2 ([15, 11], [16, 13])).isSome = true ∧
    bfvSlotDecryptWord 4 17 2003 2 (encList encNat (polyResidues (castPoly (q := 2003) s).coeffs))
        (encodeCiphertext ctBfv) = some ([15, 11], [16, 13]) ∧
    bgvSlotDecryptWord 4 17 2003 2 (encList encNat (polyResidues (castPoly (q := 2003) s).coeffs))
        (encodeCiphertext ctBgv) = some ([15, 11], [16, 13]) := by
  have : Fact (Nat.Prime 17) := ⟨by decide⟩
  intro u s a e hprim m ctBfv ctBgv
  have hs : ∀ i, |s.coeffs i| ≤ 1 := fun i => by fin_cases i <;> decide
  have he : ∀ i, |e.coeffs i| ≤ 1 := fun i => by fin_cases i <;> decide
  have hbfv := bfv_decrypt_encryptDet s e e e e a m hs he he he he (by norm_num [pkNoiseBound])
  have hbgv := bgv_decrypt_encryptDet s e e e e a m hs he he he he (by norm_num [pkNoiseBound])
  have hsl : slotMatrixResidues u = ([15, 11], [16, 13]) := by decide
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← hsl]
    change (bfvSlotEncodeWord (2 ^ 2) 2003 17 (2 : ZMod 17).val (slotMatrixResidues u)).isSome = _
    rw [bfvSlotEncodeWord_eq (m := 2) (by decide) (2 : ZMod 17) hprim]
    rfl
  · rw [← hsl]
    change (bgvSlotEncodeWord (2 ^ 2) 2003 17 (2 : ZMod 17).val (slotMatrixResidues u)).isSome = _
    rw [bgvSlotEncodeWord_eq (m := 2) (by decide) (2 : ZMod 17) hprim]
    rfl
  · change bfvSlotDecryptWord (2 ^ 2) 17 2003 (2 : ZMod 17).val
      (encList encNat (polyResidues (castPoly (q := 2003) s).coeffs)) (encodeCiphertext ctBfv) = _
    rw [bfvSlotDecryptWord_eq (m := 2) (by decide) (2 : ZMod 17) hprim _
        (validMsgWord_polyResidues _),
      decodePolyResidues_polyResidues, show ofCoeffs (castPoly (q := 2003) s).coeffs = castPoly s
        from rfl, hbfv, RingEquiv.apply_symm_apply, hsl]
  · change bgvSlotDecryptWord (2 ^ 2) 17 2003 (2 : ZMod 17).val
      (encList encNat (polyResidues (castPoly (q := 2003) s).coeffs)) (encodeCiphertext ctBgv) = _
    rw [bgvSlotDecryptWord_eq (m := 2) (by decide) (2 : ZMod 17) hprim _
        (validMsgWord_polyResidues _),
      decodePolyResidues_polyResidues, show ofCoeffs (castPoly (q := 2003) s).coeffs = castPoly s
        from rfl, hbgv, RingEquiv.apply_symm_apply, hsl]

-- Negative/boundary witnesses for fail-closed dimension and shape validation:
-- empty row 0 (preventing row-1 erasure), mismatched row lengths, wrong row width (`2 ≠ 4`),
-- non-power-of-two `d = 6` (preventing CRT column collision), and `d < 2` are all rejected with
-- `none`.
private example (q : ℕ) :
    bfvSlotEncodeWord 4 2003 17 2 ([], [15, 11]) = none ∧
    bgvSlotEncodeWord 4 2003 17 2 ([], [15, 11]) = none ∧
    bfvSlotEncodeWord 4 2003 17 2 ([15], [16]) = none ∧
    bgvSlotEncodeWord 4 2003 17 2 ([15, 11], [16, 13, 1]) = none ∧
    bfvSlotEncodeWord 6 q 17 2 ([1, 0, 2], [0, 0, 0]) = none ∧
    bgvSlotEncodeWord 6 q 17 2 ([3, 0, 0], [0, 0, 0]) = none ∧
    bfvSlotEncodeWord 1 q 17 2 ([], []) = none ∧
    bgvSlotEncodeWord 0 q 17 2 ([], []) = none := by
  have h1 : isValidSlotMatrix 4 ([], [15, 11]) = false := by decide
  have h2 : isValidSlotMatrix 4 ([15], [16]) = false := by decide
  have h3 : isValidSlotMatrix 4 ([15, 11], [16, 13, 1]) = false := by decide
  have h4 : isValidSlotMatrix 6 ([1, 0, 2], [0, 0, 0]) = false := by decide
  have h5 : isValidSlotMatrix 6 ([3, 0, 0], [0, 0, 0]) = false := by decide
  have h6 : isValidSlotMatrix 1 ([], []) = false := by decide
  have h7 : isValidSlotMatrix 0 ([], []) = false := by decide
  simp only [bfvSlotEncodeWord, bgvSlotEncodeWord, h1, h2, h3, h4, h5, h6, h7,
    Bool.false_eq_true, ↓reduceIte, and_self]

end Cslib.Crypto.RLWE.PublicKey
