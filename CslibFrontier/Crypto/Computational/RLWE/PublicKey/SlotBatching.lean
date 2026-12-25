/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.PublicKey.Decrypt
public import CslibFrontier.Crypto.Computational.RLWE.PublicKey.EvalKeys
public import CslibFrontier.Crypto.Computational.RLWE.SlotBatching.Native
public import CslibFrontier.Init

import CslibFrontier.Computability.PolyTime.Int.ExactDiv
import CslibFrontier.Computability.Probabilistic.UniformNat
import CslibFrontier.Crypto.Game.CloseTo
import CslibFrontier.Crypto.Game.Linear
import CslibFrontier.Crypto.Game.Order
import CslibFrontier.Probability.PMF.BindFailure
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# SIMD-Packed BFV/BGV Public-Key Encryption, Galois Rotations, and Key-Recovery Security

Connects the native `2 × (2 ^ m / 2)` SIMD slot encoding, decoding, and Galois-automorphism
operations of `CslibFrontier.Crypto.Computational.RLWE.SlotBatching.Native` to the word-level
BFV/BGV public-key encryption, evaluation-key generation, and decryption layer of
`CslibFrontier.Crypto.Computational.RLWE.PublicKey.{Decrypt,EvalKeys}` (background:
[BrakerskiGentryVaikuntanathan2014], [FanVercauteren2012], [LyubashevskyPeikertRegev2010],
[SmartVercauteren2014]):

1. **Packed plaintext encoding, decryption, and ciphertext Galois words** (`bfvSlotEncodeWord`,
   `bgvSlotEncodeWord`, `bfvSlotDecryptWord`, `bgvSlotDecryptWord`, `ctRotateColWord`,
   `ctSwapRowsWord`): scales encoded slot polynomials by `BFV.delta q t` for BFV or applies
   centered lifts via `valMinAbsResidue` modulo `q` for BGV; decodes `bfvDecryptWord` /
   `bgvDecryptWord` outputs into slot rows; and applies `slotRotateColResidues` /
   `slotSwapRowsResidues` componentwise to encoded RLWE ciphertexts, with exact algebraic bridges
   (`bfvSlotEncodeWord_eq`, `bgvSlotEncodeWord_eq`, `bfvSlotDecryptWord_eq`,
   `bgvSlotDecryptWord_eq`, `ctRotateColWord_eq`, `ctSwapRowsWord_eq`).
2. **Chosen-message security with packed slots and rotations**: proves `Encryption.INDCPAOf
   encSlotMatrixResidues` for BFV (with public relinearization key) and BGV (with public
   relinearization and substitution keys) under packed encoding, pre-encryption plain slot rotation
   (`slotRotatePlainResidues`), post-encryption ciphertext column rotation (`ctRotateColWord`), and
   post-encryption ciphertext row swap (`ctSwapRowsWord`), consuming
   `computableInPolyTime_slotEncodeResidues`, `computableInPolyTime_slotRotatePlainResidues`,
   `computableInPolyTime_slotRotateColResidues`, and `computableInPolyTime_slotSwapRowsResidues`.
3. **Key-recovery hardness from `IND-CPA`** (`slotKeyRecoveryGame`,
   `bfvSlot_keyRecovery_negligible`, `bgvSlot_keyRecovery_negligible`): reduces exact secret-key
   recovery for any PPT adversary to `Encryption.INDCPAOf encSlotMatrixResidues` by choosing the
   zero slot matrix against a uniformly sampled binary slot matrix (false-side probability at most
   `1 / 2 ^ F.d κ`), consuming `computableInPolyTime_slotDecodeResidues`,
   `computableInPolyTime_bfvDecryptWord`, and `computableInPolyTime_bgvDecryptWord`.

## Scope

* `ctRotateColWord` and `ctSwapRowsWord` apply the Galois automorphism `(a, b) ↦ (τ_k(a), τ_k(b))`
  directly to the ciphertext word (which decrypts under `τ_k(s)`); key-switching back to `s` via an
  automorphism key is out of scope here.
* The `INDCPAOf` theorems hold for arbitrary `ComputableInPolyTime` parameter sequences `(t, ζ, r)`
  without requiring `t` to be prime or `ζ` to be a primitive root; semantic faithfulness of
  `bfvSlotEncodeWord`, `bgvSlotEncodeWord`, `bfvSlotDecryptWord`, and `bgvSlotDecryptWord` to
  `batchEquiv` requires `[Fact t.Prime]`, `1 ≤ m`, and `IsPrimitiveRoot ζ (2 * 2 ^ m)`.
* All local `ComputableInPolyTime` and `IsPPTOn` helper lemmas are kept `private`; every public
  theorem is a semantic bridge or cryptographic security guarantee. No new hardness assumption is
  introduced.

No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.PublicKey.bfvSlotEncodeWord`,
  `Cslib.Crypto.RLWE.PublicKey.bgvSlotEncodeWord`: native packed BFV (`Δ = q / t`) and BGV
  (centered-lift) plaintext words.
* `Cslib.Crypto.RLWE.PublicKey.bfvSlotDecryptWord`,
  `Cslib.Crypto.RLWE.PublicKey.bgvSlotDecryptWord`: native word-level BFV and BGV decryption into
  `2 × (d / 2)` slot residue rows.
* `Cslib.Crypto.RLWE.PublicKey.ctRotateColWord`,
  `Cslib.Crypto.RLWE.PublicKey.ctSwapRowsWord`: native componentwise Galois column rotation
  (`τ_{5 ^ r}`, binary shift `r`) and row swap (`τ_{2 * d - 1}`) on encoded RLWE ciphertexts.
* `Cslib.Crypto.RLWE.PublicKey.slotKeyRecoveryGame`: exact secret-key recovery experiment for a
  word-level public-key scheme.

## Main results

* `Cslib.Crypto.RLWE.PublicKey.bfvSlotEncodeWord_eq`,
  `Cslib.Crypto.RLWE.PublicKey.bgvSlotEncodeWord_eq`,
  `Cslib.Crypto.RLWE.PublicKey.bfvSlotDecryptWord_eq`,
  `Cslib.Crypto.RLWE.PublicKey.bgvSlotDecryptWord_eq`,
  `Cslib.Crypto.RLWE.PublicKey.ctRotateColWord_eq`,
  `Cslib.Crypto.RLWE.PublicKey.ctSwapRowsWord_eq`: exact semantic bridges to `batchEquiv`,
  `BFV.decrypt`, `BGV.decrypt`, and `galoisAutomorph`.
* `Cslib.Crypto.RLWE.PublicKey.bfvSlot_indCPAOf_withRelin_of_circularSecure`,
  `Cslib.Crypto.RLWE.PublicKey.bfvSlot_rotatePlain_indCPAOf_withRelin_of_circularSecure`,
  `Cslib.Crypto.RLWE.PublicKey.bfvSlot_ctRotateCol_indCPAOf_withRelin_of_circularSecure`,
  `Cslib.Crypto.RLWE.PublicKey.bfvSlot_ctSwapRows_indCPAOf_withRelin_of_circularSecure`: conditional
  steps deriving chosen-message security for SIMD-packed BFV with a public relinearization key and
  plain/ciphertext rotations from `RLWE.BFV.CircularSecure` and `DecisionModuleLWEWith`.
* `Cslib.Crypto.RLWE.PublicKey.bgvSlot_indCPAOf_withEvalKeys_of_circularSecure`,
  `Cslib.Crypto.RLWE.PublicKey.bgvSlot_rotatePlain_indCPAOf_withEvalKeys_of_circularSecure`,
  `Cslib.Crypto.RLWE.PublicKey.bgvSlot_ctRotateCol_indCPAOf_withEvalKeys_of_circularSecure`,
  `Cslib.Crypto.RLWE.PublicKey.bgvSlot_ctSwapRows_indCPAOf_withEvalKeys_of_circularSecure`:
  conditional steps deriving chosen-message security for SIMD-packed BGV with public evaluation
  keys and plain/ciphertext rotations from `RLWE.BGV.CircularSecure` and `DecisionModuleLWEWith`.
* `Cslib.Crypto.RLWE.PublicKey.bfvSlot_keyRecovery_negligible`,
  `Cslib.Crypto.RLWE.PublicKey.bgvSlot_keyRecovery_negligible`: negligible secret-key recovery
  probability from SIMD-packed `IND-CPA` and negligible decryption-error probability.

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

/-! ### 1. Packed Plaintext Words, Slot Decryptors, and Ciphertext Galois Words -/

/-- Native SIMD-packed BFV plaintext word: encodes `slots` modulo `t` at root `ζ` via
`slotEncodeResidues`, scales by `BFV.delta q t = q / t` modulo `q`, and frames with
`encList encNat`. -/
@[expose] def bfvSlotEncodeWord (q t ζ : ℕ) (slots : List ℕ × List ℕ) : List Bool :=
  encList encNat (scaleResidues q (BFV.delta q t) (slotEncodeResidues t ζ slots))

/-- Native SIMD-packed BGV plaintext word: encodes `slots` modulo `t` at root `ζ` via
`slotEncodeResidues`, applies centered lifts via `valMinAbsResidue t` modulo `q`, and frames with
`encList encNat`. -/
@[expose] def bgvSlotEncodeWord (q t ζ : ℕ) (slots : List ℕ × List ℕ) : List Bool :=
  encList encNat
    ((slotEncodeResidues t ζ slots).map fun r => (valMinAbsResidue t r % (q : ℤ)).toNat)

/-- Native word-level BFV decryption into `2 × (d / 2)` slot residue rows. -/
@[expose] def bfvSlotDecryptWord (d t q ζ : ℕ) (sk ct : List Bool) : List ℕ × List ℕ :=
  slotDecodeResidues t ζ ((Decoder.list Decoder.nat).decode (bfvDecryptWord d t q sk ct))

/-- Native word-level BGV decryption into `2 × (d / 2)` slot residue rows. -/
@[expose] def bgvSlotDecryptWord (d t q ζ : ℕ) (sk ct : List Bool) : List ℕ × List ℕ :=
  slotDecodeResidues t ζ ((Decoder.list Decoder.nat).decode (bgvDecryptWord d t q sk ct))

/-- Native Galois column rotation `τ_{5 ^ r}` applied componentwise to the mask and body of an
encoded RLWE ciphertext word (binary shift `r`). -/
@[expose] def ctRotateColWord (d q r : ℕ) (ct : List Bool) : List Bool :=
  let c := decodeRLWEBatchResidues 1 d ct
  ctWord d q (slotRotateColResidues q r (c.1.headD []))
    (slotRotateColResidues q r (c.2.headD []))

/-- Native Galois row swap `τ_{2 * d - 1}` applied componentwise to the mask and body of an
encoded RLWE ciphertext word. -/
@[expose] def ctSwapRowsWord (d q : ℕ) (ct : List Bool) : List Bool :=
  let c := decodeRLWEBatchResidues 1 d ct
  ctWord d q (slotSwapRowsResidues q (c.1.headD []))
    (slotSwapRowsResidues q (c.2.headD []))

/-- Exact secret-key recovery experiment for a word-level public-key scheme `keyGen`. -/
@[expose] noncomputable def slotKeyRecoveryGame (keyGen : ℕ → ProbComp (List Bool × List Bool))
    (K : ℕ → List Bool → ProbComp (List Bool)) (κ : ℕ) : Game :=
  ProbComp.eval do
    let (pk, sk) ← keyGen κ
    let sk' ← K κ pk
    return decide (sk' = sk)

/-! ### 2. Semantic Bridges -/

/-- `bfvSlotEncodeWord` encodes `slotMatrixResidues u` as the scaled `BFV.plainLift` of
`(batchEquiv hm ζ hprim).symm u`. -/
theorem bfvSlotEncodeWord_eq {m q t : ℕ} [Fact t.Prime] (hm : 1 ≤ m) (ζ : ZMod t)
    (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m)) (u : Fin 2 → Fin (2 ^ m / 2) → ZMod t) :
    bfvSlotEncodeWord q t ζ.val (slotMatrixResidues u) =
      encList encNat (coeffResidues (castPoly (q := q)
        ((BFV.delta q t : ℤ) • BFV.plainLift ((batchEquiv hm ζ hprim).symm u)))) := by
  rw [bfvSlotEncodeWord, slotEncodeResidues_eq hm ζ hprim, coeffResidues_eq_polyResidues]
  congr 1
  simp only [scaleResidues, polyResidues, List.map_ofFn, Function.comp_def, castPoly,
    coeffs_mapPoly, Int.coe_castRingHom, coeffs_smul, BFV.coeffs_plainLift, Int.cast_mul,
    Int.cast_natCast, Pi.smul_apply, smul_eq_mul]
  refine congrArg List.ofFn (funext fun i => ?_)
  by_cases hq : q = 0
  · subst hq
    simp
  · rw [← Nat.cast_mul (BFV.delta q t), ZMod.val_natCast]

/-- `bgvSlotEncodeWord` encodes `slotMatrixResidues u` as the centered integer lift of
`(batchEquiv hm ζ hprim).symm u` reduced modulo `q`. -/
theorem bgvSlotEncodeWord_eq {m q t : ℕ} [NeZero q] [Fact t.Prime] (hm : 1 ≤ m) (ζ : ZMod t)
    (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m)) (u : Fin 2 → Fin (2 ^ m / 2) → ZMod t) :
    bgvSlotEncodeWord q t ζ.val (slotMatrixResidues u) =
      encList encNat (coeffResidues (castPoly (q := q)
        (centerLiftPoly ((batchEquiv hm ζ hprim).symm u)))) := by
  rw [bgvSlotEncodeWord, slotEncodeResidues_eq hm ζ hprim, coeffResidues_eq_polyResidues]
  congr 1
  simp only [polyResidues, List.map_ofFn, Function.comp_def, castPoly, coeffs_mapPoly,
    Int.coe_castRingHom, coeffs_centerLiftPoly]
  refine congrArg List.ofFn (funext fun i => ?_)
  rw [valMinAbsResidue_val]
  exact (congrArg Int.toNat (ZMod.val_intCast _)).symm

/-- `bfvSlotDecryptWord` agrees with `slotMatrixResidues ∘ batchEquiv ∘ BFV.decrypt`. -/
theorem bfvSlotDecryptWord_eq {m t q : ℕ} [NeZero q] [Fact t.Prime] (hm : 1 ≤ m) (ζ : ZMod t)
    (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m)) (sk : List ℕ) (ct : Ciphertext (2 ^ m) q) :
    bfvSlotDecryptWord (2 ^ m) t q ζ.val (encList encNat sk) (encodeCiphertext ct) =
      slotMatrixResidues
        (batchEquiv hm ζ hprim (BFV.decrypt t (decodePolyResidues (2 ^ m) q sk) ct)) := by
  rw [bfvSlotDecryptWord, bfvDecryptWord_eq, Decoder.decode_enc, coeffResidues_eq_polyResidues,
    slotDecodeResidues_eq hm ζ hprim]

/-- `bgvSlotDecryptWord` agrees with `slotMatrixResidues ∘ batchEquiv ∘ BGV.decrypt`. -/
theorem bgvSlotDecryptWord_eq {m t q : ℕ} [NeZero q] [Fact t.Prime] (hm : 1 ≤ m) (ζ : ZMod t)
    (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m)) (sk : List ℕ) (ct : Ciphertext (2 ^ m) q) :
    bgvSlotDecryptWord (2 ^ m) t q ζ.val (encList encNat sk) (encodeCiphertext ct) =
      slotMatrixResidues
        (batchEquiv hm ζ hprim (BGV.decrypt t (decodePolyResidues (2 ^ m) q sk) ct)) := by
  rw [bgvSlotDecryptWord, bgvDecryptWord_eq, Decoder.decode_enc, coeffResidues_eq_polyResidues,
    slotDecodeResidues_eq hm ζ hprim]

/-- `ctRotateColWord` applies `galoisAutomorph (5 ^ r)` componentwise to an encoded ciphertext. -/
theorem ctRotateColWord_eq {m q : ℕ} [NeZero q] (r : ℕ) (ct : Ciphertext (2 ^ m) q) :
    ctRotateColWord (2 ^ m) q r (encodeCiphertext ct) =
      encodeCiphertext ⟨galoisAutomorph (5 ^ r) (Odd.pow odd_five) ct.mask,
        galoisAutomorph (5 ^ r) (Odd.pow odd_five) ct.body⟩ := by
  rw [ctRotateColWord, decode_encodeCiphertext]
  dsimp only
  rw [List.headD_cons, List.headD_cons, slotRotateColResidues_eq, slotRotateColResidues_eq]
  exact ctWord_eq ⟨galoisAutomorph (5 ^ r) (Odd.pow odd_five) ct.mask,
    galoisAutomorph (5 ^ r) (Odd.pow odd_five) ct.body⟩

/-- `ctSwapRowsWord` applies `galoisAutomorph (2 * 2 ^ m - 1)` componentwise to an encoded
ciphertext. -/
theorem ctSwapRowsWord_eq {m q : ℕ} [NeZero q] (ct : Ciphertext (2 ^ m) q) :
    ctSwapRowsWord (2 ^ m) q (encodeCiphertext ct) =
      encodeCiphertext ⟨galoisAutomorph (2 * 2 ^ m - 1) (odd_two_mul_two_pow_sub_one m) ct.mask,
        galoisAutomorph (2 * 2 ^ m - 1) (odd_two_mul_two_pow_sub_one m) ct.body⟩ := by
  rw [ctSwapRowsWord, decode_encodeCiphertext]
  dsimp only
  rw [List.headD_cons, List.headD_cons, slotSwapRowsResidues_eq, slotSwapRowsResidues_eq]
  exact ctWord_eq ⟨galoisAutomorph (2 * 2 ^ m - 1) (odd_two_mul_two_pow_sub_one m) ct.mask,
    galoisAutomorph (2 * 2 ^ m - 1) (odd_two_mul_two_pow_sub_one m) ct.body⟩

/-! ### 3. Private Polytime Helpers and Generic `IND-CPA` Transformations -/

private theorem computableInPolyTime_bfvSlotEncodeWord {q t ζ : ℕ → ℕ}
    (hq : ComputableInPolyTime q encUnary encNat)
    (ht : ComputableInPolyTime t encUnary encNat)
    (hζ : ComputableInPolyTime ζ encUnary encNat) :
    ComputableInPolyTime
      (fun p : ℕ × List ℕ × List ℕ => bfvSlotEncodeWord (q p.1) (t p.1) (ζ p.1) p.2)
      (encProd encUnary encSlotMatrixResidues) encBits := by
  realize_ppt [bfvSlotEncodeWord, BFV.delta]

private theorem computableInPolyTime_bgvSlotEncodeWord {q t ζ : ℕ → ℕ}
    (hq : ComputableInPolyTime q encUnary encNat)
    (ht : ComputableInPolyTime t encUnary encNat)
    (hζ : ComputableInPolyTime ζ encUnary encNat) :
    ComputableInPolyTime
      (fun p : ℕ × List ℕ × List ℕ => bgvSlotEncodeWord (q p.1) (t p.1) (ζ p.1) p.2)
      (encProd encUnary encSlotMatrixResidues) encBits := by
  realize_ppt [bgvSlotEncodeWord]

private theorem computableInPolyTime_ctRotateColWord {d q r : ℕ → ℕ}
    (hd : ComputableInPolyTime d encUnary encUnary)
    (hq : ComputableInPolyTime q encUnary encNat)
    (hr : ComputableInPolyTime r encUnary encNat) :
    ComputableInPolyTime
      (fun p : ℕ × List Bool => ctRotateColWord (d p.1) (q p.1) (r p.1) p.2)
      (encProd encUnary encBits) encBits := by
  realize_ppt [ctRotateColWord, ctWord]

private theorem computableInPolyTime_ctSwapRowsWord {d q : ℕ → ℕ}
    (hd : ComputableInPolyTime d encUnary encUnary)
    (hq : ComputableInPolyTime q encUnary encNat) :
    ComputableInPolyTime
      (fun p : ℕ × List Bool => ctSwapRowsWord (d p.1) (q p.1) p.2)
      (encProd encUnary encBits) encBits := by
  realize_ppt [ctSwapRowsWord, ctWord]

private theorem computableInPolyTime_bfvSlotDecryptWord {d t q ζ : ℕ → ℕ}
    (hd : ComputableInPolyTime d encUnary encUnary)
    (ht : ComputableInPolyTime t encUnary encNat)
    (hq : ComputableInPolyTime q encUnary encNat)
    (hζ : ComputableInPolyTime ζ encUnary encNat) :
    ComputableInPolyTime
      (fun p : ℕ × List Bool × List Bool => bfvSlotDecryptWord (d p.1) (t p.1) (q p.1) (ζ p.1)
        p.2.1 p.2.2)
      (encKeyedInput encBits) encSlotMatrixResidues := by
  have hdec := computableInPolyTime_bfvDecryptWord hd ht hq
  realize_ppt [bfvSlotDecryptWord]

private theorem computableInPolyTime_bgvSlotDecryptWord {d t q ζ : ℕ → ℕ}
    (hd : ComputableInPolyTime d encUnary encUnary)
    (ht : ComputableInPolyTime t encUnary encNat)
    (hq : ComputableInPolyTime q encUnary encNat)
    (hζ : ComputableInPolyTime ζ encUnary encNat) :
    ComputableInPolyTime
      (fun p : ℕ × List Bool × List Bool => bgvSlotDecryptWord (d p.1) (t p.1) (q p.1) (ζ p.1)
        p.2.1 p.2.2)
      (encKeyedInput encBits) encSlotMatrixResidues := by
  have hdec := computableInPolyTime_bgvDecryptWord hd ht hq
  realize_ppt [bgvSlotDecryptWord]

private theorem indCPAOf_preprocess_msg {Msg : Type} {encMsg : Msg ↪ List Bool}
    {keyGen : ℕ → ProbComp (List Bool × List Bool)}
    {encrypt : ℕ → List Bool → List Bool → ProbComp (List Bool)}
    (h : Encryption.INDCPAOf encBits keyGen encrypt)
    (pre : ℕ → Msg → List Bool)
    (hpre : ComputableInPolyTime (fun p : ℕ × Msg => pre p.1 p.2)
      (encProd encUnary encMsg) encBits) :
    Encryption.INDCPAOf encMsg keyGen (fun κ pk m => encrypt κ pk (pre κ m)) := by
  intro adv hadv
  let adv' : Encryption.AdversaryOf (List Bool) :=
    { choose := fun κ pk => do
        let c ← adv.choose κ pk
        return ⟨⟨pre κ c.msg₀, pre κ c.msg₁⟩, c.state⟩
      guess := adv.guess }
  have hadv' : adv'.IsPPT encBits := by
    refine ⟨?_, hadv.guess⟩
    have hsub := hadv.choose.on
    have hdecC : ComputableInPolyTime
        (fun c : Encryption.ChoiceOut Msg => (c.toMessagePair, c.state))
        (Encryption.encChoiceOut encMsg) (encProd (encMessagePair encMsg) encBits) :=
      .of_eq fun _ => rfl
    have htoM : ComputableInPolyTime
        (fun p : (ℕ × List Bool) × Encryption.ChoiceOut Msg => p.2.toMessagePair)
        (encProd (encProd encUnary encBits) (Encryption.encChoiceOut encMsg))
        (encMessagePair encMsg) :=
      (ComputableInPolyTime.fst' hdecC).comp (ComputableInPolyTime.snd' .id')
    have hst : ComputableInPolyTime
        (fun p : (ℕ × List Bool) × Encryption.ChoiceOut Msg => p.2.state)
        (encProd (encProd encUnary encBits) (Encryption.encChoiceOut encMsg)) encBits :=
      (ComputableInPolyTime.snd' hdecC).comp (ComputableInPolyTime.snd' .id')
    have hm0 : ComputableInPolyTime
        (fun p : (ℕ × List Bool) × Encryption.ChoiceOut Msg => p.2.msg₀)
        (encProd (encProd encUnary encBits) (Encryption.encChoiceOut encMsg)) encMsg :=
      encMessagePair_msg₀_polyTime htoM
    have hm1 : ComputableInPolyTime
        (fun p : (ℕ × List Bool) × Encryption.ChoiceOut Msg => p.2.msg₁)
        (encProd (encProd encUnary encBits) (Encryption.encChoiceOut encMsg)) encMsg :=
      encMessagePair_msg₁_polyTime htoM
    have hpair : ComputableInPolyTime
        (fun p : (ℕ × List Bool) × Encryption.ChoiceOut Msg =>
          MessagePair.mk (pre p.1.1 p.2.msg₀) (pre p.1.1 p.2.msg₁))
        (encProd (encProd encUnary encBits) (Encryption.encChoiceOut encMsg))
        (encMessagePair encBits) := by
      realize_ppt
    have hf : ComputableInPolyTime
        (fun p : (ℕ × List Bool) × Encryption.ChoiceOut Msg =>
          Encryption.ChoiceOut.mk ⟨pre p.1.1 p.2.msg₀, pre p.1.1 p.2.msg₁⟩ p.2.state)
        (encProd (encProd encUnary encBits) (Encryption.encChoiceOut encMsg))
        (Encryption.encChoiceOut encBits) :=
      Encryption.encChoiceOut_mk_polyTime encBits hpair hst
    have hmap : IsPPTOn (encProd encUnary encBits) (Encryption.encChoiceOut encBits)
        (fun p => (fun c : Encryption.ChoiceOut Msg =>
          Encryption.ChoiceOut.mk ⟨pre p.1 c.msg₀, pre p.1 c.msg₁⟩ c.state) <$>
          adv.choose p.1 p.2) :=
      hsub.map_with
        (f := fun p (c : Encryption.ChoiceOut Msg) =>
          Encryption.ChoiceOut.mk ⟨pre p.1 c.msg₀, pre p.1 c.msg₁⟩ c.state) hf
    exact hmap.congr fun _ => by simp only [adv', bind_pure_comp]
  have heq (bit : Bool) (κ : ℕ) :
      ProbComp.eval (Encryption.game keyGen (fun κ pk m => encrypt κ pk (pre κ m)) adv bit κ) =
        ProbComp.eval (Encryption.game keyGen encrypt adv' bit κ) := by
    cases bit <;> simp [Encryption.game, Encryption.gameOn, adv', pmf_norm]
  simpa only [heq] using h adv' hadv'

private theorem indCPAOf_postprocess_ct {Msg : Type} {encMsg : Msg ↪ List Bool}
    {keyGen : ℕ → ProbComp (List Bool × List Bool)}
    {encrypt : ℕ → List Bool → Msg → ProbComp (List Bool)}
    (h : Encryption.INDCPAOf encMsg keyGen encrypt)
    (post : ℕ → List Bool → List Bool)
    (hpost : ComputableInPolyTime (fun p : ℕ × List Bool => post p.1 p.2)
      (encProd encUnary encBits) encBits) :
    Encryption.INDCPAOf encMsg keyGen (fun κ pk m => post κ <$> encrypt κ pk m) := by
  intro adv hadv
  let adv' : Encryption.AdversaryOf Msg :=
    { choose := adv.choose
      guess := fun κ st ct => adv.guess κ st (post κ ct) }
  have hadv' : adv'.IsPPT encMsg := by
    refine ⟨hadv.choose, ?_⟩
    have hprep : ComputableInPolyTime
        (fun p : ℕ × List Bool × List Bool => (p.1, p.2.1, post p.1 p.2.2))
        Encryption.encGuessInput Encryption.encGuessInput := by
      realize_ppt
    exact hadv.guess.preprocess hprep
  have heq (bit : Bool) (κ : ℕ) :
      ProbComp.eval (Encryption.game keyGen (fun κ pk m => post κ <$> encrypt κ pk m) adv bit κ) =
        ProbComp.eval (Encryption.game keyGen encrypt adv' bit κ) := by
    simp [Encryption.game, Encryption.gameOn, adv', pmf_norm]
  simpa only [heq] using h adv' hadv'

private theorem indCPAOf_rotPlain {keyGen : ℕ → ProbComp (List Bool × List Bool)}
    {encrypt : ℕ → List Bool → List Bool → ProbComp (List Bool)}
    (h : Encryption.INDCPAOf encBits keyGen encrypt)
    (encPlain : ℕ → List ℕ × List ℕ → List Bool)
    (hencPlain : ComputableInPolyTime (fun p : ℕ × List ℕ × List ℕ => encPlain p.1 p.2)
      (encProd encUnary encSlotMatrixResidues) encBits)
    {r : ℕ → ℕ} (hr : ComputableInPolyTime r encUnary encNat) :
    Encryption.INDCPAOf encSlotMatrixResidues keyGen
      (fun κ pk u => encrypt κ pk (encPlain κ (slotRotatePlainResidues (r κ) u))) :=
  indCPAOf_preprocess_msg h (fun κ u => encPlain κ (slotRotatePlainResidues (r κ) u))
    (by realize_ppt)

/-! ### 4. SIMD-Packed BFV and BGV `IND-CPA` Security Theorems -/

/-- Conditional step deriving chosen-message security for SIMD-packed BFV encryption with a public
relinearization key: follows from `RLWE.BFV.CircularSecure` and rank-1 two-sample
`DecisionModuleLWEWith`. -/
theorem bfvSlot_indCPAOf_withRelin_of_circularSecure {F : Family} {b ℓ t ζ : ℕ → ℕ}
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
    Encryption.INDCPAOf encSlotMatrixResidues (bfvKeyGenWithRelin F b ℓ)
      (fun κ pk u => encryptWithEvalKey F κ pk (bfvSlotEncodeWord (F.q κ) (t κ) (ζ κ) u)) :=
  indCPAOf_preprocess_msg
    (bfv_indCPAOf_withRelin_of_circularSecure hη1 hd hq hℓ hU hE0 hE1 hcirc henc)
    (fun κ u => bfvSlotEncodeWord (F.q κ) (t κ) (ζ κ) u)
    (computableInPolyTime_bfvSlotEncodeWord hq ht hζ)

/-- Conditional step deriving chosen-message security for SIMD-packed BFV with pre-encryption plain
slot rotation `slotRotatePlainResidues (r κ)` (binary shift `r`): follows from
`RLWE.BFV.CircularSecure` and rank-1 two-sample `DecisionModuleLWEWith`. -/
theorem bfvSlot_rotatePlain_indCPAOf_withRelin_of_circularSecure {F : Family} {b ℓ t ζ r : ℕ → ℕ}
    (hη1 : ∀ κ, F.η κ = 1)
    (hd : ComputableInPolyTime F.d encUnary encUnary)
    (hq : ComputableInPolyTime F.q encUnary encNat)
    (hℓ : ComputableInPolyTime ℓ encUnary encUnary)
    (ht : ComputableInPolyTime t encUnary encNat)
    (hζ : ComputableInPolyTime ζ encUnary encNat)
    (hr : ComputableInPolyTime r encUnary encNat)
    (hU : IsPPTOn encUnary (encList encNat) F.sampleU)
    (hE0 : IsPPTOn encUnary (encList encNat) F.sampleE0)
    (hE1 : IsPPTOn encUnary (encList encNat) F.sampleE1)
    (hcirc : BFV.CircularSecure F.d F.q b ℓ F.secretLaw F.pkErrorLaw)
    (henc : DecisionModuleLWEWith (fun _ => 2) (fun _ => 1) F.d F.q F.ephemLaw F.encErrorLaw) :
    Encryption.INDCPAOf encSlotMatrixResidues (bfvKeyGenWithRelin F b ℓ)
      (fun κ pk u => encryptWithEvalKey F κ pk
        (bfvSlotEncodeWord (F.q κ) (t κ) (ζ κ) (slotRotatePlainResidues (r κ) u))) :=
  indCPAOf_rotPlain
    (bfv_indCPAOf_withRelin_of_circularSecure hη1 hd hq hℓ hU hE0 hE1 hcirc henc)
    (fun κ u => bfvSlotEncodeWord (F.q κ) (t κ) (ζ κ) u)
    (computableInPolyTime_bfvSlotEncodeWord hq ht hζ) hr

/-- Conditional step deriving chosen-message security for SIMD-packed BFV followed by componentwise
ciphertext Galois column rotation `ctRotateColWord` (binary shift `r`): follows from
`RLWE.BFV.CircularSecure` and rank-1 two-sample `DecisionModuleLWEWith`. -/
theorem bfvSlot_ctRotateCol_indCPAOf_withRelin_of_circularSecure {F : Family} {b ℓ t ζ r : ℕ → ℕ}
    (hη1 : ∀ κ, F.η κ = 1)
    (hd : ComputableInPolyTime F.d encUnary encUnary)
    (hq : ComputableInPolyTime F.q encUnary encNat)
    (hℓ : ComputableInPolyTime ℓ encUnary encUnary)
    (ht : ComputableInPolyTime t encUnary encNat)
    (hζ : ComputableInPolyTime ζ encUnary encNat)
    (hr : ComputableInPolyTime r encUnary encNat)
    (hU : IsPPTOn encUnary (encList encNat) F.sampleU)
    (hE0 : IsPPTOn encUnary (encList encNat) F.sampleE0)
    (hE1 : IsPPTOn encUnary (encList encNat) F.sampleE1)
    (hcirc : BFV.CircularSecure F.d F.q b ℓ F.secretLaw F.pkErrorLaw)
    (henc : DecisionModuleLWEWith (fun _ => 2) (fun _ => 1) F.d F.q F.ephemLaw F.encErrorLaw) :
    Encryption.INDCPAOf encSlotMatrixResidues (bfvKeyGenWithRelin F b ℓ)
      (fun κ pk u => ctRotateColWord (F.d κ) (F.q κ) (r κ) <$>
        encryptWithEvalKey F κ pk (bfvSlotEncodeWord (F.q κ) (t κ) (ζ κ) u)) :=
  indCPAOf_postprocess_ct
    (bfvSlot_indCPAOf_withRelin_of_circularSecure hη1 hd hq hℓ ht hζ hU hE0 hE1 hcirc henc)
    (fun κ ct => ctRotateColWord (F.d κ) (F.q κ) (r κ) ct)
    (computableInPolyTime_ctRotateColWord hd hq hr)

/-- Conditional step deriving chosen-message security for SIMD-packed BFV followed by componentwise
ciphertext Galois row swap `ctSwapRowsWord`: follows from `RLWE.BFV.CircularSecure` and rank-1
two-sample `DecisionModuleLWEWith`. -/
theorem bfvSlot_ctSwapRows_indCPAOf_withRelin_of_circularSecure {F : Family} {b ℓ t ζ : ℕ → ℕ}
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
    Encryption.INDCPAOf encSlotMatrixResidues (bfvKeyGenWithRelin F b ℓ)
      (fun κ pk u => ctSwapRowsWord (F.d κ) (F.q κ) <$>
        encryptWithEvalKey F κ pk (bfvSlotEncodeWord (F.q κ) (t κ) (ζ κ) u)) :=
  indCPAOf_postprocess_ct
    (bfvSlot_indCPAOf_withRelin_of_circularSecure hη1 hd hq hℓ ht hζ hU hE0 hE1 hcirc henc)
    (fun κ ct => ctSwapRowsWord (F.d κ) (F.q κ) ct)
    (computableInPolyTime_ctSwapRowsWord hd hq)

/-- Conditional step deriving chosen-message security for SIMD-packed BGV encryption with public
relinearization and substitution keys: follows from `RLWE.BGV.CircularSecure`,
`Nat.Coprime (F.η κ) (F.q κ)`, and rank-1 two-sample `DecisionModuleLWEWith`. -/
theorem bgvSlot_indCPAOf_withEvalKeys_of_circularSecure {F : Family} {b ℓ k t ζ : ℕ → ℕ}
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
    Encryption.INDCPAOf encSlotMatrixResidues (bgvKeyGenWithEvalKeys F b ℓ k)
      (fun κ pk u => encryptWithEvalKey F κ pk (bgvSlotEncodeWord (F.q κ) (t κ) (ζ κ) u)) :=
  indCPAOf_preprocess_msg
    (bgv_indCPAOf_withEvalKeys_of_circularSecure hk_odd hd hq hη hℓ hU hE0 hE1 hcop hcirc henc)
    (fun κ u => bgvSlotEncodeWord (F.q κ) (t κ) (ζ κ) u)
    (computableInPolyTime_bgvSlotEncodeWord hq ht hζ)

/-- Conditional step deriving chosen-message security for SIMD-packed BGV with pre-encryption plain
slot rotation `slotRotatePlainResidues (r κ)` (binary shift `r`): follows from
`RLWE.BGV.CircularSecure`, `Nat.Coprime (F.η κ) (F.q κ)`, and rank-1 two-sample
`DecisionModuleLWEWith`. -/
theorem bgvSlot_rotatePlain_indCPAOf_withEvalKeys_of_circularSecure
    {F : Family} {b ℓ k t ζ r : ℕ → ℕ}
    (hk_odd : ∀ κ, Odd (k κ))
    (hd : ComputableInPolyTime F.d encUnary encUnary)
    (hq : ComputableInPolyTime F.q encUnary encNat)
    (hη : ComputableInPolyTime F.η encUnary encNat)
    (hℓ : ComputableInPolyTime ℓ encUnary encUnary)
    (ht : ComputableInPolyTime t encUnary encNat)
    (hζ : ComputableInPolyTime ζ encUnary encNat)
    (hr : ComputableInPolyTime r encUnary encNat)
    (hU : IsPPTOn encUnary (encList encNat) F.sampleU)
    (hE0 : IsPPTOn encUnary (encList encNat) F.sampleE0)
    (hE1 : IsPPTOn encUnary (encList encNat) F.sampleE1)
    (hcop : ∀ κ, Nat.Coprime (F.η κ) (F.q κ))
    (hcirc : BGV.CircularSecure F.d F.q F.η b ℓ k hk_odd F.secretLaw F.pkErrorLaw)
    (henc : DecisionModuleLWEWith (fun _ => 2) (fun _ => 1) F.d F.q F.ephemLaw F.encErrorLaw) :
    Encryption.INDCPAOf encSlotMatrixResidues (bgvKeyGenWithEvalKeys F b ℓ k)
      (fun κ pk u => encryptWithEvalKey F κ pk
        (bgvSlotEncodeWord (F.q κ) (t κ) (ζ κ) (slotRotatePlainResidues (r κ) u))) :=
  indCPAOf_rotPlain
    (bgv_indCPAOf_withEvalKeys_of_circularSecure hk_odd hd hq hη hℓ hU hE0 hE1 hcop hcirc henc)
    (fun κ u => bgvSlotEncodeWord (F.q κ) (t κ) (ζ κ) u)
    (computableInPolyTime_bgvSlotEncodeWord hq ht hζ) hr

/-- Conditional step deriving chosen-message security for SIMD-packed BGV followed by componentwise
ciphertext Galois column rotation `ctRotateColWord` (binary shift `r`): follows from
`RLWE.BGV.CircularSecure`, `Nat.Coprime (F.η κ) (F.q κ)`, and rank-1 two-sample
`DecisionModuleLWEWith`. -/
theorem bgvSlot_ctRotateCol_indCPAOf_withEvalKeys_of_circularSecure
    {F : Family} {b ℓ k t ζ r : ℕ → ℕ}
    (hk_odd : ∀ κ, Odd (k κ))
    (hd : ComputableInPolyTime F.d encUnary encUnary)
    (hq : ComputableInPolyTime F.q encUnary encNat)
    (hη : ComputableInPolyTime F.η encUnary encNat)
    (hℓ : ComputableInPolyTime ℓ encUnary encUnary)
    (ht : ComputableInPolyTime t encUnary encNat)
    (hζ : ComputableInPolyTime ζ encUnary encNat)
    (hr : ComputableInPolyTime r encUnary encNat)
    (hU : IsPPTOn encUnary (encList encNat) F.sampleU)
    (hE0 : IsPPTOn encUnary (encList encNat) F.sampleE0)
    (hE1 : IsPPTOn encUnary (encList encNat) F.sampleE1)
    (hcop : ∀ κ, Nat.Coprime (F.η κ) (F.q κ))
    (hcirc : BGV.CircularSecure F.d F.q F.η b ℓ k hk_odd F.secretLaw F.pkErrorLaw)
    (henc : DecisionModuleLWEWith (fun _ => 2) (fun _ => 1) F.d F.q F.ephemLaw F.encErrorLaw) :
    Encryption.INDCPAOf encSlotMatrixResidues (bgvKeyGenWithEvalKeys F b ℓ k)
      (fun κ pk u => ctRotateColWord (F.d κ) (F.q κ) (r κ) <$>
        encryptWithEvalKey F κ pk (bgvSlotEncodeWord (F.q κ) (t κ) (ζ κ) u)) :=
  indCPAOf_postprocess_ct
    (bgvSlot_indCPAOf_withEvalKeys_of_circularSecure hk_odd hd hq hη hℓ ht hζ hU hE0 hE1 hcop
      hcirc henc)
    (fun κ ct => ctRotateColWord (F.d κ) (F.q κ) (r κ) ct)
    (computableInPolyTime_ctRotateColWord hd hq hr)

/-- Conditional step deriving chosen-message security for SIMD-packed BGV followed by componentwise
ciphertext Galois row swap `ctSwapRowsWord`: follows from `RLWE.BGV.CircularSecure`,
`Nat.Coprime (F.η κ) (F.q κ)`, and rank-1 two-sample `DecisionModuleLWEWith`. -/
theorem bgvSlot_ctSwapRows_indCPAOf_withEvalKeys_of_circularSecure
    {F : Family} {b ℓ k t ζ : ℕ → ℕ}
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
    Encryption.INDCPAOf encSlotMatrixResidues (bgvKeyGenWithEvalKeys F b ℓ k)
      (fun κ pk u => ctSwapRowsWord (F.d κ) (F.q κ) <$>
        encryptWithEvalKey F κ pk (bgvSlotEncodeWord (F.q κ) (t κ) (ζ κ) u)) :=
  indCPAOf_postprocess_ct
    (bgvSlot_indCPAOf_withEvalKeys_of_circularSecure hk_odd hd hq hη hℓ ht hζ hU hE0 hE1 hcop
      hcirc henc)
    (fun κ ct => ctSwapRowsWord (F.d κ) (F.q κ) ct)
    (computableInPolyTime_ctSwapRowsWord hd hq)

/-! ### 5. Key-Recovery Hardness from SIMD-Packed `IND-CPA` -/

private abbrev bitsToSlots (n : ℕ) (bits : List ℕ) : List ℕ × List ℕ :=
  (bits.take (n / 2), bits.drop (n / 2))

private noncomputable abbrev rawBitsLaw (n : ℕ) : PMF (List ℕ) :=
  ProbComp.eval (OracleComp.replicate n (ProbComp.sampleModNat 1 2))

private noncomputable def slotKeyRecoveryAdv (F : Family)
    (decWord : ℕ → List Bool → List Bool → List ℕ × List ℕ)
    (K : ℕ → List Bool → ProbComp (List Bool)) :
    Encryption.AdversaryOf (List ℕ × List ℕ) where
  choose κ pk := do
    let raw ← OracleComp.replicate (F.d κ) (ProbComp.sampleModNat 1 2)
    let u₁ := bitsToSlots (F.d κ) raw
    return ⟨⟨(List.replicate (F.d κ / 2) 0, List.replicate (F.d κ / 2) 0), u₁⟩,
      encProd encBits encSlotMatrixResidues (pk, u₁)⟩
  guess κ state ct := do
    let p := (Decoder.pair Decoder.bits
      (Decoder.pair (Decoder.list Decoder.nat) (Decoder.list Decoder.nat))).decode state
    let sk' ← K κ p.1
    return decide (decWord κ sk' ct = p.2)

private theorem eval_sampleModNat_one_two_le (b : ℕ) :
    (ProbComp.eval (ProbComp.sampleModNat 1 2)) b ≤ (2 : ℝ≥0∞)⁻¹ := by
  rw [ProbComp.eval_sampleModNat, PMF.map_apply, tsum_fintype]
  have hcard : (Finset.univ.filter fun x : Fin (2 ^ 1) => x.val % 2 = b).card ≤ 1 := by
    rcases b with _ | _ | b
    · decide
    · decide
    · have hempty : (Finset.univ.filter fun x : Fin (2 ^ 1) => x.val % 2 = b + 2) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro x _
        omega
      simp [hempty]
  refine le_of_eq_of_le (Finset.sum_congr rfl
    (g := fun x : Fin (2 ^ 1) => if x.val % 2 = b then (2 : ℝ≥0∞)⁻¹ else 0)
    fun x _ => ?_) ?_
  · by_cases h : x.val % 2 = b
    · simp [h, PMF.uniformOfFintype_apply]
    · have h' : b ≠ x.val % 2 := fun heq => h heq.symm
      simp [h, h']
  · rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    calc ((Finset.univ.filter fun x : Fin (2 ^ 1) => x.val % 2 = b).card : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹
        ≤ ((1 : ℕ) : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ := mul_le_mul_of_nonneg_right
          (Nat.cast_le.mpr hcard) (by positivity)
      _ = (2 : ℝ≥0∞)⁻¹ := by simp

private theorem eval_replicate_bit_le :
    ∀ (n : ℕ) (l : List ℕ), rawBitsLaw n l ≤ ((2 : ℝ≥0∞)⁻¹) ^ n
  | 0, l => by
    simp only [rawBitsLaw, OracleComp.replicate_zero, pow_zero, ProbComp.eval_pure,
      PMF.pure_apply]
    split_ifs <;> simp
  | n + 1, [] => by
    simp [rawBitsLaw, OracleComp.replicate_succ, ProbComp.eval_bind, ProbComp.eval_map,
      PMF.bind_apply, PMF.map_apply]
  | n + 1, b :: tl => by
    have hstep : rawBitsLaw (n + 1) (b :: tl) =
        (ProbComp.eval (ProbComp.sampleModNat 1 2)) b * rawBitsLaw n tl := by
      simp only [rawBitsLaw, OracleComp.replicate_succ, ProbComp.eval_bind, ProbComp.eval_map,
        PMF.bind_apply, PMF.map_apply, List.cons.injEq]
      rw [tsum_eq_single b]
      · congr 1
        rw [tsum_eq_single tl]
        · simp
        · intro xs hxs
          simp [hxs.symm]
      · intro x hx
        simp [hx.symm]
    calc rawBitsLaw (n + 1) (b :: tl)
        = (ProbComp.eval (ProbComp.sampleModNat 1 2)) b * rawBitsLaw n tl := hstep
      _ ≤ (2 : ℝ≥0∞)⁻¹ * ((2 : ℝ≥0∞)⁻¹) ^ n :=
          mul_le_mul' (eval_sampleModNat_one_two_le b) (eval_replicate_bit_le n tl)
      _ = ((2 : ℝ≥0∞)⁻¹) ^ (n + 1) := (pow_succ' _ n).symm

private theorem eval_replicate_bit_mem_spec :
    ∀ {n : ℕ} {l : List ℕ}, l ∈ (rawBitsLaw n).support → l.length = n ∧ ∀ x ∈ l, x < 2
  | 0, l, hl => by
    supp_cases hl [rawBitsLaw, OracleComp.replicate_zero]
    exact ⟨rfl, fun _ h => nomatch h⟩
  | n + 1, l, hl => by
    supp_cases hl [rawBitsLaw, OracleComp.replicate_succ] with ⟨x, hx, xs, hxs, rfl⟩
    obtain ⟨hlen, hlt⟩ := eval_replicate_bit_mem_spec hxs
    have hx_lt : x < 2 := by
      supp_cases hx [ProbComp.sampleModNat] with ⟨v, -, rfl⟩
      exact Nat.mod_lt _ (by decide)
    exact ⟨by simp [hlen], fun y hy => by
      rcases List.mem_cons.mp hy with rfl | hmem
      · exact hx_lt
      · exact hlt y hmem⟩

private theorem slotKeyRecovery_false_le {F : Family}
    (encPlain : ℕ → List ℕ × List ℕ → List Bool)
    (decWord : ℕ → List Bool → List Bool → List ℕ × List ℕ)
    (hd_ge : ∀ κ, κ ≤ F.d κ)
    (K : ℕ → List Bool → ProbComp (List Bool)) (κ : ℕ) :
    Game.succProbability (ProbComp.eval (Encryption.game F.keyGen
      (fun κ pk u => F.encrypt κ pk (encPlain κ u))
      (slotKeyRecoveryAdv F decWord K) false κ)) ≤ (1 / 2 : ℝ≥0) ^ κ := by
  have hle_d : (ProbComp.eval (Encryption.game F.keyGen
      (fun κ pk u => F.encrypt κ pk (encPlain κ u))
      (slotKeyRecoveryAdv F decWord K) false κ)) true ≤
      (((1 / 2 : ℝ≥0) ^ F.d κ : ℝ≥0) : ℝ≥0∞) := by
    rw [← PMF.toOuterMeasure_apply_singleton]
    have hswap : ProbComp.eval (Encryption.game F.keyGen
        (fun κ pk u => F.encrypt κ pk (encPlain κ u))
        (slotKeyRecoveryAdv F decWord K) false κ) =
      (ProbComp.eval (F.keyGen κ)).bind fun keys =>
        (ProbComp.eval (F.encrypt κ keys.1
          (encPlain κ (List.replicate (F.d κ / 2) 0, List.replicate (F.d κ / 2) 0)))).bind
          fun ct =>
            (ProbComp.eval (K κ keys.1)).bind fun sk' =>
              (rawBitsLaw (F.d κ)).map fun raw =>
                decide (decWord κ sk' ct = bitsToSlots (F.d κ) raw) := by
      simp only [Encryption.game, Encryption.gameOn, slotKeyRecoveryAdv, rawBitsLaw, pmf_norm,
        Decoder.decode_enc, Bool.false_eq_true, ↓reduceIte]
      pmf_swap
    rw [hswap]
    refine PMF.toOuterMeasure_bind_le _ _ _ fun keys =>
      PMF.toOuterMeasure_bind_le _ _ _ fun ct =>
        PMF.toOuterMeasure_bind_le _ _ _ fun sk' => ?_
    rw [← PMF.bind_pure_comp]
    let target := decWord κ sk' ct
    refine (PMF.toOuterMeasure_bind_le_add _ _
      {raw | bitsToSlots (F.d κ) raw = target} {true} 0 fun raw _ hne => by
        have hneq : decWord κ sk' ct ≠ bitsToSlots (F.d κ) raw :=
          fun heq => hne heq.symm
        simp [hneq]).trans ?_
    rw [add_zero]
    have hsub : {raw | bitsToSlots (F.d κ) raw = target} ⊆ {target.1 ++ target.2} := by
      intro raw heq
      have h1 : raw.take (F.d κ / 2) = target.1 := congrArg Prod.fst heq
      have h2 : raw.drop (F.d κ / 2) = target.2 := congrArg Prod.snd heq
      rw [Set.mem_singleton_iff, ← h1, ← h2, List.take_append_drop]
    calc (rawBitsLaw (F.d κ)).toOuterMeasure {raw | bitsToSlots (F.d κ) raw = target}
        ≤ (rawBitsLaw (F.d κ)).toOuterMeasure {target.1 ++ target.2} :=
          MeasureTheory.OuterMeasure.mono _ hsub
      _ = rawBitsLaw (F.d κ) (target.1 ++ target.2) := PMF.toOuterMeasure_apply_singleton _ _
      _ ≤ ((2 : ℝ≥0∞)⁻¹) ^ F.d κ := eval_replicate_bit_le (F.d κ) _
      _ = (((1 / 2 : ℝ≥0) ^ F.d κ : ℝ≥0) : ℝ≥0∞) := by simp [ENNReal.inv_pow]
  exact (Game.succProbability_le_iff_apply_true_le.mpr hle_d).trans
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) (hd_ge κ))

private theorem slotKeyRecovery_true_le {F : Family}
    (encPlain : ℕ → List ℕ × List ℕ → List Bool)
    (decWord : ℕ → List Bool → List Bool → List ℕ × List ℕ)
    (K : ℕ → List Bool → ProbComp (List Bool)) {ε : ℝ≥0} (κ : ℕ)
    (hε_le : ∀ bits : List ℕ, bits.length = F.d κ → (∀ x ∈ bits, x < 2) →
      Game.succProbability (ProbComp.eval do
        let (pk, sk) ← F.keyGen κ
        let ct ← F.encrypt κ pk (encPlain κ (bitsToSlots (F.d κ) bits))
        return decide (decWord κ sk ct ≠ bitsToSlots (F.d κ) bits)) ≤ ε) :
    (slotKeyRecoveryGame F.keyGen K κ).succProbability ≤
      Game.succProbability (ProbComp.eval (Encryption.game F.keyGen
        (fun κ pk u => F.encrypt κ pk (encPlain κ u))
        (slotKeyRecoveryAdv F decWord K) true κ)) + ε := by
  let joint := (rawBitsLaw (F.d κ)).bind fun raw =>
    (ProbComp.eval (F.keyGen κ)).bind fun keys =>
      (ProbComp.eval (F.encrypt κ keys.1 (encPlain κ (bitsToSlots (F.d κ) raw)))).bind fun ct =>
        (ProbComp.eval (K κ keys.1)).map fun sk' => (raw, keys.2, ct, sk')
  have hkr_pmf : slotKeyRecoveryGame F.keyGen K κ =
      joint.map fun z => decide (z.2.2.2 = z.2.1) := by
    have hmap : joint.map (fun z => decide (z.2.2.2 = z.2.1)) =
        (rawBitsLaw (F.d κ)).bind fun _ => slotKeyRecoveryGame F.keyGen K κ := by
      simp only [joint, slotKeyRecoveryGame, pmf_norm, PMF.bind_const]
      pmf_swap
    rw [hmap, PMF.bind_const]
  have hswap : ProbComp.eval (Encryption.game F.keyGen
      (fun κ pk u => F.encrypt κ pk (encPlain κ u))
      (slotKeyRecoveryAdv F decWord K) true κ) =
      joint.map fun z => decide (decWord κ z.2.2.2 z.2.2.1 = bitsToSlots (F.d κ) z.1) := by
    simp only [Encryption.game, Encryption.gameOn, slotKeyRecoveryAdv, joint, rawBitsLaw,
      pmf_norm, Decoder.decode_enc, ↓reduceIte]
    pmf_swap
  have hkr_eq : (slotKeyRecoveryGame F.keyGen K κ).toOuterMeasure {true} =
      joint.toOuterMeasure {z | z.2.2.2 = z.2.1} := by
    rw [hkr_pmf, PMF.toOuterMeasure_map_apply]
    congr 1
    ext z
    simp [Set.mem_preimage]
  have hg1_eq : (ProbComp.eval (Encryption.game F.keyGen
      (fun κ pk u => F.encrypt κ pk (encPlain κ u))
      (slotKeyRecoveryAdv F decWord K) true κ)).toOuterMeasure {true} =
      joint.toOuterMeasure {z | decWord κ z.2.2.2 z.2.2.1 = bitsToSlots (F.d κ) z.1} := by
    rw [hswap, PMF.toOuterMeasure_map_apply]
    congr 1
    ext z
    simp [Set.mem_preimage]
  have herr_le : joint.toOuterMeasure
      {z | decWord κ z.2.1 z.2.2.1 ≠ bitsToSlots (F.d κ) z.1} ≤ (ε : ℝ≥0∞) := by
    refine le_trans ?_ (by simp : (rawBitsLaw (F.d κ)).toOuterMeasure ∅ + (ε : ℝ≥0∞) ≤ ε)
    refine PMF.toOuterMeasure_bind_le_add (rawBitsLaw (F.d κ)) _ ∅ _ _ fun raw hraw _ => ?_
    obtain ⟨hlen, hlt⟩ := eval_replicate_bit_mem_spec hraw
    have hstep := Game.succProbability_le_iff_apply_true_le.mp (hε_le raw hlen hlt)
    rw [← PMF.toOuterMeasure_apply_singleton] at hstep
    refine le_trans ?_ hstep
    simp only [PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_map_apply,
      ProbComp.eval_bind, ProbComp.eval_pure]
    refine tsum_le_tsum fun keys => ?_
    gcongr with ct
    by_cases hbad : decWord κ keys.2 ct = bitsToSlots (F.d κ) raw
    · simp [hbad, Set.preimage]
    · exact (MeasureTheory.OuterMeasure.mono _ (Set.subset_univ _)).trans_eq
        (by simp [PMF.toOuterMeasure_apply, PMF.tsum_coe, hbad])
  have hsum : joint.toOuterMeasure {z | z.2.2.2 = z.2.1} ≤
      joint.toOuterMeasure {z | decWord κ z.2.2.2 z.2.2.1 = bitsToSlots (F.d κ) z.1} +
      joint.toOuterMeasure {z | decWord κ z.2.1 z.2.2.1 ≠ bitsToSlots (F.d κ) z.1} := by
    simp only [PMF.toOuterMeasure_apply, ← tsum_add]
    refine tsum_le_tsum fun z => ?_
    by_cases h1 : z.2.2.2 = z.2.1 <;> by_cases h2 : decWord κ z.2.1 z.2.2.1 =
      bitsToSlots (F.d κ) z.1 <;> simp [Set.indicator, h1, h2]
  rw [← ENNReal.coe_le_coe, Game.coe_succProbability_ennreal,
    ← PMF.toOuterMeasure_apply_singleton, ENNReal.coe_add, Game.coe_succProbability_ennreal,
    ← PMF.toOuterMeasure_apply_singleton, hkr_eq, hg1_eq]
  exact hsum.trans (by gcongr)

private theorem slotKeyRecovery_negligible_of_indCPA {F : Family}
    (encPlain : ℕ → List ℕ × List ℕ → List Bool)
    (decWord : ℕ → List Bool → List Bool → List ℕ × List ℕ)
    (hd : ComputableInPolyTime F.d encUnary encUnary)
    (hdecWord : ComputableInPolyTime
      (fun p : ℕ × List Bool × List Bool => decWord p.1 p.2.1 p.2.2)
      (encKeyedInput encBits) encSlotMatrixResidues)
    (hd_ge : ∀ κ, κ ≤ F.d κ)
    (hfail : ∃ ε : ℕ → ℝ≥0, Negligible ε ∧ ∀ κ (bits : List ℕ),
      bits.length = F.d κ → (∀ x ∈ bits, x < 2) →
      Game.succProbability (ProbComp.eval do
        let (pk, sk) ← F.keyGen κ
        let ct ← F.encrypt κ pk (encPlain κ (bitsToSlots (F.d κ) bits))
        return decide (decWord κ sk ct ≠ bitsToSlots (F.d κ) bits)) ≤ ε κ)
    (hind : Encryption.INDCPAOf encSlotMatrixResidues F.keyGen
      (fun κ pk u => F.encrypt κ pk (encPlain κ u)))
    (K : ℕ → List Bool → ProbComp (List Bool))
    (hK : IsPPTOn (encProd encUnary encBits) encBits (fun p => K p.1 p.2)) :
    Negligible fun κ => (slotKeyRecoveryGame F.keyGen K κ).succProbability := by
  let adv := slotKeyRecoveryAdv F decWord K
  have hadv : adv.IsPPT encSlotMatrixResidues := by
    have hbit : IsPPTOn encUnary encNat (fun _ : ℕ => ProbComp.sampleModNat 1 2) :=
      isPPTOn_sampleModNat (ComputableInPolyTime.const 1) (ComputableInPolyTime.const 2)
    have hraw : IsPPTOn (encProd encUnary encBits) (encList encNat)
        (fun p : ℕ × List Bool => OracleComp.replicate (F.d p.1) (ProbComp.sampleModNat 1 2)) :=
      (hbit.replicate hd).preprocess (ComputableInPolyTime.fst' ComputableInPolyTime.id')
    let mkOut (p : ℕ × List Bool) (raw : List ℕ) :=
      let u₁ := bitsToSlots (F.d p.1) raw
      Encryption.ChoiceOut.mk
        ⟨(List.replicate (F.d p.1 / 2) 0, List.replicate (F.d p.1 / 2) 0), u₁⟩
        (encProd encBits encSlotMatrixResidues (p.2, u₁))
    refine ⟨?_, by realize_ppt [adv, slotKeyRecoveryAdv]⟩
    have hf : ComputableInPolyTime (fun x : (ℕ × List Bool) × List ℕ => mkOut x.1 x.2)
        (encProd (encProd encUnary encBits) (encList encNat))
        (Encryption.encChoiceOut encSlotMatrixResidues) :=
      Encryption.encChoiceOut_mk_polyTime encSlotMatrixResidues
        (by realize_ppt [bitsToSlots]) (by realize_ppt [bitsToSlots])
    have hmap := hraw.map_with (f := mkOut) hf
    exact hmap.congr fun _ => by simp only [adv, slotKeyRecoveryAdv, mkOut, bind_pure_comp]
  obtain ⟨ε, hε, hε_le⟩ := hfail
  let g (b : Bool) (κ : ℕ) :=
    ProbComp.eval (Encryption.game F.keyGen (fun κ pk u => F.encrypt κ pk (encPlain κ u)) adv b κ)
  have hbound (κ : ℕ) : (slotKeyRecoveryGame F.keyGen K κ).succProbability ≤
      Game.advantage (g false κ) (g true κ) + ε κ + (1 / 2 : ℝ≥0) ^ κ := by
    have hfalse : Game.succProbability (g false κ) ≤ (1 / 2 : ℝ≥0) ^ κ :=
      slotKeyRecovery_false_le encPlain decWord hd_ge K κ
    have htrue : (slotKeyRecoveryGame F.keyGen K κ).succProbability ≤
        Game.succProbability (g true κ) + ε κ :=
      slotKeyRecovery_true_le encPlain decWord K κ (hε_le κ)
    have hdiff := Game.succProbability_le_add_of_advantage_le (g₀ := g true κ) (g₁ := g false κ)
      le_rfl
    rw [Game.advantage_comm] at hdiff
    calc (slotKeyRecoveryGame F.keyGen K κ).succProbability
        ≤ Game.succProbability (g true κ) + ε κ := htrue
      _ ≤ (Game.succProbability (g false κ) + Game.advantage (g false κ) (g true κ)) + ε κ := by
          gcongr
      _ ≤ ((1 / 2 : ℝ≥0) ^ κ + Game.advantage (g false κ) (g true κ)) + ε κ := by gcongr
      _ = Game.advantage (g false κ) (g true κ) + ε κ + (1 / 2 : ℝ≥0) ^ κ := by ac_rfl
  have hneg := hind adv hadv
  have hpow : Negligible (fun κ => (1 / 2 : ℝ≥0) ^ κ) := by
    simpa only [one_div_pow, one_pow] using negligible_one_div_two_pow
  negligible using hbound

private theorem slot_decErr_of_pkDecryptError {F : Family} {m t ζ : ℕ → ℕ}
    [∀ κ, Fact (t κ).Prime] (hm : ∀ κ, 1 ≤ m κ) (hd_eq : ∀ κ, F.d κ = 2 ^ m κ)
    (hprim : ∀ κ, IsPrimitiveRoot (ζ κ : ZMod (t κ)) (2 * 2 ^ m κ))
    (encPlain : ℕ → List ℕ × List ℕ → List Bool)
    (decPoly : ℕ → List Bool → List Bool → List Bool)
    (decWord : ℕ → List Bool → List Bool → List ℕ × List ℕ)
    (hdec_eq : ∀ κ sk ct,
      decWord κ sk ct =
        slotDecodeResidues (t κ) (ζ κ : ZMod (t κ)).val
          ((Decoder.list Decoder.nat).decode (decPoly κ sk ct)))
    (κ : ℕ) (bits : List ℕ) (hlen : bits.length = F.d κ) (hlt : ∀ x ∈ bits, x < 2)
    {ε : ℝ≥0}
    (hdec : ∀ u : Fin 2 → Fin (2 ^ m κ / 2) → ZMod (t κ),
      (pkDecryptErrorGame F (decPoly κ) (encPlain κ (slotMatrixResidues u))
        (encList encNat (coeffResidues ((batchEquiv (hm κ) (ζ κ : ZMod (t κ))
          (hprim κ)).symm u))) κ).succProbability ≤ ε) :
    Game.succProbability (ProbComp.eval do
      let (pk, sk) ← F.keyGen κ
      let ct ← F.encrypt κ pk (encPlain κ (bitsToSlots (F.d κ) bits))
      return decide (decWord κ sk ct ≠ bitsToSlots (F.d κ) bits)) ≤ ε := by
  let u : Fin 2 → Fin (2 ^ m κ / 2) → ZMod (t κ) := fun row col =>
    ((bits.getD (row.val * (2 ^ m κ / 2) + col.val) 0 : ℕ) : ZMod (t κ))
  have ht2 : 2 ≤ t κ := (Fact.out : (t κ).Prime).two_le
  have hhd : 2 * (2 ^ m κ / 2) = 2 ^ m κ :=
    Nat.mul_div_cancel' (dvd_pow_self 2 (Nat.pos_iff_ne_zero.mp (hm κ)))
  have hu : slotMatrixResidues u = bitsToSlots (F.d κ) bits := by
    have hval (i : ℕ) (hi : i < bits.length) :
        ((bits.getD i 0 : ℕ) : ZMod (t κ)).val = bits[i] := by
      have hbi : bits[i] < t κ := lt_of_lt_of_le (hlt _ (List.getElem_mem hi)) ht2
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some,
        ZMod.val_natCast_of_lt hbi]
    refine Prod.ext ?_ ?_
    · refine List.ext_getElem
        (by
          simp [slotMatrixResidues, hd_eq, hlen]
          omega)
        fun i hi _ => ?_
      have hi' : i < 2 ^ m κ / 2 := by simpa [slotMatrixResidues] using hi
      have hbi : i < bits.length := by
        rw [hlen, hd_eq]
        omega
      simp only [slotMatrixResidues, List.getElem_ofFn, List.getElem_take, u,
        Fin.val_zero, zero_mul, zero_add]
      exact hval i hbi
    · refine List.ext_getElem
        (by
          simp [slotMatrixResidues, hd_eq, hlen]
          omega)
        fun i hi _ => ?_
      have hi' : i < 2 ^ m κ / 2 := by simpa [slotMatrixResidues] using hi
      have hbi : 2 ^ m κ / 2 + i < bits.length := by
        rw [hlen, hd_eq]
        omega
      simp only [slotMatrixResidues, List.getElem_ofFn, List.getElem_drop, u,
        Fin.val_one, one_mul, hd_eq]
      exact hval (2 ^ m κ / 2 + i) hbi
  rw [← hu]
  refine le_trans ?_ (hdec u)
  rw [← ENNReal.coe_le_coe, Game.coe_succProbability_ennreal, Game.coe_succProbability_ennreal,
    ← PMF.toOuterMeasure_apply_singleton, ← PMF.toOuterMeasure_apply_singleton]
  simp only [pkDecryptErrorGame, pmf_norm, PMF.toOuterMeasure_apply_singleton]
  refine tsum_le_tsum fun keys => mul_le_mul_of_nonneg_left
    (tsum_le_tsum fun ct => mul_le_mul_of_nonneg_left ?_ (by positivity)) (by positivity)
  by_cases hok : decPoly κ keys.2 ct =
      encList encNat (coeffResidues ((batchEquiv (hm κ) (ζ κ : ZMod (t κ)) (hprim κ)).symm u))
  · have hsl : decWord κ keys.2 ct = slotMatrixResidues u := by
      rw [hdec_eq, hok, Decoder.decode_enc, coeffResidues_eq_polyResidues,
        slotDecodeResidues_eq (hm κ) _ (hprim κ), RingEquiv.apply_symm_apply]
    simp [hsl]
  · simp only [PMF.pure_apply, hok, ne_eq, not_false_eq_true, decide_true, ↓reduceIte]
    split_ifs <;> norm_num

private theorem slot_keyRecovery_negligible {F : Family} {m t ζ : ℕ → ℕ}
    [∀ κ, Fact (t κ).Prime] (hm : ∀ κ, 1 ≤ m κ) (hd_eq : ∀ κ, F.d κ = 2 ^ m κ)
    (hprim : ∀ κ, IsPrimitiveRoot (ζ κ : ZMod (t κ)) (2 * 2 ^ m κ))
    (encP : ℕ → List ℕ × List ℕ → List Bool)
    (decP : ℕ → List Bool → List Bool → List Bool)
    (decW : ℕ → List Bool → List Bool → List ℕ × List ℕ)
    (hdec_eq : ∀ κ sk ct, decW κ sk ct =
      slotDecodeResidues (t κ) (ζ κ : ZMod (t κ)).val
        ((Decoder.list Decoder.nat).decode (decP κ sk ct)))
    (hd : ComputableInPolyTime F.d encUnary encUnary)
    (hdecW : ComputableInPolyTime (fun p : ℕ × List Bool × List Bool => decW p.1 p.2.1 p.2.2)
      (encKeyedInput encBits) encSlotMatrixResidues)
    (hd_ge : ∀ κ, κ ≤ F.d κ)
    (hfail : ∃ ε : ℕ → ℝ≥0, Negligible ε ∧ ∀ κ (u : Fin 2 → Fin (2 ^ m κ / 2) → ZMod (t κ)),
      (pkDecryptErrorGame F (decP κ) (encP κ (slotMatrixResidues u))
        (encList encNat (coeffResidues ((batchEquiv (hm κ) (ζ κ : ZMod (t κ))
          (hprim κ)).symm u))) κ).succProbability ≤ ε κ)
    (hind : Encryption.INDCPAOf encSlotMatrixResidues F.keyGen
      (fun κ pk u => F.encrypt κ pk (encP κ u)))
    (K : ℕ → List Bool → ProbComp (List Bool))
    (hK : IsPPTOn (encProd encUnary encBits) encBits (fun p => K p.1 p.2)) :
    Negligible fun κ => (slotKeyRecoveryGame F.keyGen K κ).succProbability := by
  obtain ⟨ε, hε, hdec⟩ := hfail
  exact slotKeyRecovery_negligible_of_indCPA encP decW hd hdecW hd_ge
    ⟨ε, hε, fun κ bits hlen hlt =>
      slot_decErr_of_pkDecryptError hm hd_eq hprim encP decP decW hdec_eq κ bits hlen hlt
        (hdec κ)⟩
    hind K hK

/-- Exact secret-key recovery against a SIMD-packed BFV public-key scheme has negligible
probability under packed `IND-CPA` and a fresh-encryption decryption-error bound uniform over slot
plaintexts. -/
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
        (bfvSlotEncodeWord (F.q κ) (t κ) (ζ κ : ZMod (t κ)).val (slotMatrixResidues u))
        (encList encNat (coeffResidues ((batchEquiv (hm κ) (ζ κ : ZMod (t κ))
          (hprim κ)).symm u))) κ).succProbability ≤ ε κ)
    (hind : Encryption.INDCPAOf encSlotMatrixResidues F.keyGen
      (fun κ pk u => F.encrypt κ pk (bfvSlotEncodeWord (F.q κ) (t κ) (ζ κ : ZMod (t κ)).val u)))
    (K : ℕ → List Bool → ProbComp (List Bool))
    (hK : IsPPTOn (encProd encUnary encBits) encBits (fun p => K p.1 p.2)) :
    Negligible fun κ => (slotKeyRecoveryGame F.keyGen K κ).succProbability :=
  slot_keyRecovery_negligible hm hd_eq hprim
    (fun κ u => bfvSlotEncodeWord (F.q κ) (t κ) (ζ κ : ZMod (t κ)).val u)
    (fun κ => bfvDecryptWord (F.d κ) (t κ) (F.q κ))
    (fun κ => bfvSlotDecryptWord (F.d κ) (t κ) (F.q κ) (ζ κ : ZMod (t κ)).val)
    (fun _ _ _ => rfl) hd (computableInPolyTime_bfvSlotDecryptWord hd ht hq hζ) hd_ge hfail
    hind K hK

/-- Exact secret-key recovery against a SIMD-packed BGV public-key scheme has negligible
probability under packed `IND-CPA` and a fresh-encryption decryption-error bound uniform over slot
plaintexts. -/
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
        (bgvSlotEncodeWord (F.q κ) (t κ) (ζ κ : ZMod (t κ)).val (slotMatrixResidues u))
        (encList encNat (coeffResidues ((batchEquiv (hm κ) (ζ κ : ZMod (t κ))
          (hprim κ)).symm u))) κ).succProbability ≤ ε κ)
    (hind : Encryption.INDCPAOf encSlotMatrixResidues F.keyGen
      (fun κ pk u => F.encrypt κ pk (bgvSlotEncodeWord (F.q κ) (t κ) (ζ κ : ZMod (t κ)).val u)))
    (K : ℕ → List Bool → ProbComp (List Bool))
    (hK : IsPPTOn (encProd encUnary encBits) encBits (fun p => K p.1 p.2)) :
    Negligible fun κ => (slotKeyRecoveryGame F.keyGen K κ).succProbability :=
  slot_keyRecovery_negligible hm hd_eq hprim
    (fun κ u => bgvSlotEncodeWord (F.q κ) (t κ) (ζ κ : ZMod (t κ)).val u)
    (fun κ => bgvDecryptWord (F.d κ) (t κ) (F.q κ))
    (fun κ => bgvSlotDecryptWord (F.d κ) (t κ) (F.q κ) (ζ κ : ZMod (t κ)).val)
    (fun _ _ _ => rfl) hd (computableInPolyTime_bgvSlotDecryptWord hd ht hq hζ) hd_ge hfail
    hind K hK

/-! ### 6. Concrete Non-Degenerate Witness (`m = 2`, `d = 4`, `t = 17`, `ζ = 2`, `q = 2003`) -/

-- Negative witness for `slotKeyRecoveryGame`: a trivial constant key generator is broken with
-- probability `1` by the constant adversary.
private example (κ : ℕ) :
    (slotKeyRecoveryGame (fun _ => pure ([], [])) (fun _ _ => pure []) κ).succProbability = 1 := by
  simp [slotKeyRecoveryGame, Game.succProbability, PMF.pure_apply]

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
    bfvSlotDecryptWord 4 17 2003 2 (encList encNat (polyResidues (castPoly (q := 2003) s).coeffs))
        (encodeCiphertext ctBfv) = ([15, 11], [16, 13]) ∧
    bgvSlotDecryptWord 4 17 2003 2 (encList encNat (polyResidues (castPoly (q := 2003) s).coeffs))
        (encodeCiphertext ctBgv) = ([15, 11], [16, 13]) := by
  have : Fact (Nat.Prime 17) := ⟨by decide⟩
  intro u s a e hprim m ctBfv ctBgv
  have hs : ∀ i, |s.coeffs i| ≤ 1 := fun i => by fin_cases i <;> decide
  have he : ∀ i, |e.coeffs i| ≤ 1 := fun i => by fin_cases i <;> decide
  have hbfv := bfv_decrypt_encryptDet s e e e e a m hs he he he he (by norm_num [pkNoiseBound])
  have hbgv := bgv_decrypt_encryptDet s e e e e a m hs he he he he (by norm_num [pkNoiseBound])
  have hsl : slotMatrixResidues u = ([15, 11], [16, 13]) := by decide
  constructor
  · change bfvSlotDecryptWord (2 ^ 2) 17 2003 (2 : ZMod 17).val
      (encList encNat (polyResidues (castPoly (q := 2003) s).coeffs)) (encodeCiphertext ctBfv) = _
    rw [bfvSlotDecryptWord_eq (m := 2) (by decide) (2 : ZMod 17) hprim,
      decodePolyResidues_polyResidues, show ofCoeffs (castPoly (q := 2003) s).coeffs = castPoly s
        from rfl, hbfv, RingEquiv.apply_symm_apply, hsl]
  · change bgvSlotDecryptWord (2 ^ 2) 17 2003 (2 : ZMod 17).val
      (encList encNat (polyResidues (castPoly (q := 2003) s).coeffs)) (encodeCiphertext ctBgv) = _
    rw [bgvSlotDecryptWord_eq (m := 2) (by decide) (2 : ZMod 17) hprim,
      decodePolyResidues_polyResidues, show ofCoeffs (castPoly (q := 2003) s).coeffs = castPoly s
        from rfl, hbgv, RingEquiv.apply_symm_apply, hsl]

end Cslib.Crypto.RLWE.PublicKey
