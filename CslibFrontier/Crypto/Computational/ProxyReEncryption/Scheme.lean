/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.ProxyReEncryption
public import CslibFrontier.Crypto.Computational.Pairing.Decodable
public import CslibFrontier.Crypto.Computational.DiffieHellman.SampleNonzeroExp
public import CslibFrontier.Crypto.Computational.DiscreteLog.WordSub
public import CslibFrontier.Crypto.Computational.ElGamal
public import CslibFrontier.Crypto.Computational.Encryption.Bitwise
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Gcd
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair.Projections
import CslibFrontier.Computability.Probabilistic.Traverse
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Word-level Proxy Re-Encryption Schemes (`BBS` and `AFGH`)

This module lifts the fixed-group algebraic identities of
`CslibFrontier/Crypto/Computational/ProxyReEncryption.lean` to uniform strict-PPT (`IsPPTOn` /
`ComputableInPolyTime`) word-level algorithms with canonical framing, scalar-range, subgroup
membership (`DecodablePrimeOrderGroupFamily.isElem` / `DecodablePairingGroupFamily.isElem₀` /
`TargetDecodablePairing.toDecodableGT`), non-identity validation, nonzero encryption randomness
(`PrimeOrderGroupFamily.sampleNonzeroExp`), and support-level decryption, re-encryption, and
collusion correctness:

1. **Bidirectional Blaze-Bleumer-Strauss (`Cslib.Crypto.ProxyReEncryption.BBS`)** over a
   `DecodablePrimeOrderGroupFamily` `F`: single-key and fixed two-party key generation
   (`bbsKeyGen`, `bbsPreKeyGen`), validated re-keying (`bbsReKeyGen`), fail-closed encoded
   group-element encryption/re-encryption/decryption (`bbsEncryptEncoded`, `bbsReEncrypt`,
   `bbsDecryptEncoded`), single-bit interfaces using `PrimeOrderGroupFamily.encodeBit`, and
   strictly framed bitwise word operations (`bbsWordEncrypt`, `bbsWordReEncrypt`,
   `bbsWordDecrypt`).
2. **Unidirectional Ateniese-Fu-Green-Hohenberger (`Cslib.Crypto.ProxyReEncryption.AFGH`)** over a
   `TargetDecodablePairing` `P` (extending `DecodablePairingGroupFamily` with canonical target-group
   decoding, requiring `P.G₁ = P.G₀.self` for level-1, level-2 decryption, and re-encryption
   correctness): key and validated re-key generation (`afghKeyGen`, `afghReKeyGen`, modeling
   interactive delegation taking both secret keys `(skA, skB)` rather than non-interactive
   `a⁻¹ • pkB` from `(skA, pkB)`), level-1 and level-2 encoded/bit/word encryption, re-encryption,
   decryption, proxy-delegatee collusion weak-key recovery (`afghColludeWeakKey`,
   `afghDecrypt₂WeakEncoded`), and fixed-party published re-key bundle generators
   (`afghLevel1PreKeyGen`, `afghLevel2PreKeyGen`).

## Main definitions

* `Cslib.Crypto.ProxyReEncryption.BBS.bbsKeyGen`,
  `Cslib.Crypto.ProxyReEncryption.BBS.bbsReKeyGen`,
  `Cslib.Crypto.ProxyReEncryption.BBS.bbsEncryptEncoded`,
  `Cslib.Crypto.ProxyReEncryption.BBS.bbsReEncrypt`,
  `Cslib.Crypto.ProxyReEncryption.BBS.bbsDecryptEncoded`,
  `Cslib.Crypto.ProxyReEncryption.BBS.bbsWordEncrypt`,
  `Cslib.Crypto.ProxyReEncryption.BBS.bbsWordReEncrypt`,
  `Cslib.Crypto.ProxyReEncryption.BBS.bbsWordDecrypt`,
  `Cslib.Crypto.ProxyReEncryption.BBS.bbsPreKeyGen`: word-level `BBS` algorithms and two-party
  published-re-key bundle generator.
* `Cslib.Crypto.ProxyReEncryption.AFGH.TargetDecodablePairing`,
  `Cslib.Crypto.ProxyReEncryption.AFGH.TargetDecodablePairing.toDecodableGT`: pairing group family
  with canonical polynomial-time decoders for both `G₀` and `GT`.
* `Cslib.Crypto.ProxyReEncryption.AFGH.afghKeyGen`,
  `Cslib.Crypto.ProxyReEncryption.AFGH.afghReKeyGen`,
  `Cslib.Crypto.ProxyReEncryption.AFGH.afghEncrypt₁Encoded`,
  `Cslib.Crypto.ProxyReEncryption.AFGH.afghDecrypt₁Encoded`,
  `Cslib.Crypto.ProxyReEncryption.AFGH.afghEncrypt₂Encoded`,
  `Cslib.Crypto.ProxyReEncryption.AFGH.afghDecrypt₂Encoded`,
  `Cslib.Crypto.ProxyReEncryption.AFGH.afghReEncrypt`,
  `Cslib.Crypto.ProxyReEncryption.AFGH.afghColludeWeakKey`,
  `Cslib.Crypto.ProxyReEncryption.AFGH.afghDecrypt₂WeakEncoded`,
  `Cslib.Crypto.ProxyReEncryption.AFGH.afghWordEncrypt₁`,
  `Cslib.Crypto.ProxyReEncryption.AFGH.afghWordEncrypt₂`,
  `Cslib.Crypto.ProxyReEncryption.AFGH.afghWordReEncrypt`,
  `Cslib.Crypto.ProxyReEncryption.AFGH.afghWordDecrypt₁`,
  `Cslib.Crypto.ProxyReEncryption.AFGH.afghWordDecrypt₂`,
  `Cslib.Crypto.ProxyReEncryption.AFGH.afghLevel1PreKeyGen`,
  `Cslib.Crypto.ProxyReEncryption.AFGH.afghLevel2PreKeyGen`: word-level `AFGH` algorithms and
  fixed-party published-re-key bundle generators.

## Main results

* `Cslib.Crypto.ProxyReEncryption.BBS.bbsDecryptEncoded_bbsEncryptEncoded`,
  `Cslib.Crypto.ProxyReEncryption.BBS.bbsReEncrypt_bbsEncryptEncoded`,
  `Cslib.Crypto.ProxyReEncryption.BBS.bbsDecryptEncoded_bbsReEncrypt_bbsEncryptEncoded`,
  `Cslib.Crypto.ProxyReEncryption.BBS.bbsWordDecrypt_bbsWordEncrypt`,
  `Cslib.Crypto.ProxyReEncryption.BBS.bbsWordDecrypt_bbsWordReEncrypt_bbsWordEncrypt`:
  encoded and multi-bit word correctness and re-encryption correctness for `BBS`.
* `Cslib.Crypto.ProxyReEncryption.AFGH.afghDecrypt₁Encoded_afghEncrypt₁Encoded`,
  `Cslib.Crypto.ProxyReEncryption.AFGH.afghReEncrypt_afghEncrypt₂Encoded`,
  `Cslib.Crypto.ProxyReEncryption.AFGH.afghDecrypt₁Encoded_afghReEncrypt_afghEncrypt₂Encoded`,
  `Cslib.Crypto.ProxyReEncryption.AFGH.afghDecrypt₂Encoded_afghEncrypt₂Encoded`,
  `Cslib.Crypto.ProxyReEncryption.AFGH.afghWordDecrypt₁_afghWordEncrypt₁`,
  `Cslib.Crypto.ProxyReEncryption.AFGH.afghWordDecrypt₂_afghWordEncrypt₂`,
  `Cslib.Crypto.ProxyReEncryption.AFGH.afghWordDecrypt₁_afghWordReEncrypt_afghWordEncrypt₂`, and
  `AFGH.afghDecrypt₂WeakEncoded_afghColludeWeakKey_afghEncrypt₂Encoded`:
  encoded, multi-bit word, re-encryption, and collusion weak-key decryption correctness.
* `Cslib.Crypto.ProxyReEncryption.BBS.isPPTOn_bbsKeyGen`,
  `Cslib.Crypto.ProxyReEncryption.BBS.isPPTOn_bbsWordEncrypt`,
  `Cslib.Crypto.ProxyReEncryption.BBS.computableInPolyTime_bbsWordReEncrypt`,
  `Cslib.Crypto.ProxyReEncryption.BBS.computableInPolyTime_bbsWordDecrypt`,
  `Cslib.Crypto.ProxyReEncryption.AFGH.isPPTOn_afghWordEncrypt₁`,
  `Cslib.Crypto.ProxyReEncryption.AFGH.isPPTOn_afghWordEncrypt₂`,
  `Cslib.Crypto.ProxyReEncryption.AFGH.computableInPolyTime_afghWordReEncrypt`,
  `Cslib.Crypto.ProxyReEncryption.AFGH.computableInPolyTime_afghWordDecrypt₂`: uniform strict-PPT
  and deterministic polynomial-time certificates.

## References

* M. Blaze, G. Bleumer, and M. Strauss, "Divertible Protocols and Atomic Proxy Cryptography",
  EUROCRYPT 1998.
* G. Ateniese, K. Fu, M. Green, and S. Hohenberger, "Improved Proxy Re-Encryption Schemes with
  Applications to Secure Distributed Storage", NDSS 2005.
-/

public section

namespace Cslib.Crypto.ProxyReEncryption

open Probability Turing.MultiTapeTM Encryption
open scoped ENNReal NNReal Cslib.Probability.PMF

attribute [local fun_prop] ComputableInPolyTime.binary_modInv'
  PrimeOrderGroupFamily.isPPTOn_sampleNonzeroExp
  PrimeOrderGroupFamily.computableInPolyTime_encodeBit
  PairingGroupFamily.computableInPolyTime_pairEncoded
  computableInPolyTime_frames

/-! ### Shared bundle encodings and private efficiency/correctness helpers -/

/-- Nested `encProd` word encoding of three bit strings (two-party published re-key bundles). -/
abbrev encPreTriple : (List Bool × List Bool × List Bool) ↪ List Bool :=
  encProd encBits (encProd encBits encBits)

/-- Nested `encProd` word encoding of four bit strings (`AFGH` level-1 published re-key bundles). -/
abbrev encPreQuad : (List Bool × List Bool × List Bool × List Bool) ↪ List Bool :=
  encProd encBits encPreTriple

private theorem decryptBitOpt_of_eq_bit (F : PrimeOrderGroupFamily) (d : F.Desc)
    {out : Option (List Bool)} {b : Bool} (hout : out = some (F.encode d (F.bitElement d b))) :
    (match (generalizing := false) out with
      | none => none
      | some w =>
        if w == F.encodeBit d false then some false
        else if w == F.encodeBit d true then some true
        else none) = some b := by
  subst hout
  have hne : F.encode d (F.generator d) ≠ F.encode d 0 :=
    (F.encode_injective d).ne (F.generator_ne_zero d)
  cases b <;> simp [PrimeOrderGroupFamily.bitElement, beq_false_of_ne hne]

@[local fun_prop]
private theorem computableInPolyTime_scalarValid {α : Type} {encIn : α ↪ List Bool}
    {q : α → ℕ} {w : α → List Bool}
    (hq : ComputableInPolyTime q encIn encNat)
    (hw : ComputableInPolyTime w encIn encBits) :
    ComputableInPolyTime
      (fun a => decide (0 < ofBits (w a) ∧ ofBits (w a) < q a) && (encNat (ofBits (w a)) == w a))
      encIn encBool := by
  have henc : ComputableInPolyTime (fun a => encNat (ofBits (w a))) encIn encBits :=
    (by realize_ppt : ComputableInPolyTime (fun a => ofBits (w a)) encIn encNat).encoding_comp
  have hrange : ComputableInPolyTime
      (fun a => decide (0 < ofBits (w a) ∧ ofBits (w a) < q a)) encIn encBool :=
    (by realize_ppt : ComputableInPolyTime
        (fun a => decide (0 < ofBits (w a)) && decide (ofBits (w a) < q a)) encIn encBool).of_enc_eq
      fun a => by simp only [Bool.decide_and]
  realize_ppt

@[local fun_prop]
private theorem computableInPolyTime_canonicalPair {α : Type} {encIn : α ↪ List Bool}
    {w : α → List Bool} (hw : ComputableInPolyTime w encIn encBits) :
    ComputableInPolyTime
      (fun a => encProd encBits encBits (undelimit (w a), dropDelimited (w a)) == w a)
      encIn encBool := by
  have henc : ComputableInPolyTime
      (fun a => encProd encBits encBits (undelimit (w a), dropDelimited (w a))) encIn encBits :=
    (by realize_ppt : ComputableInPolyTime (fun a => (undelimit (w a), dropDelimited (w a)))
      encIn (encProd encBits encBits)).encoding_comp
  realize_ppt

@[local fun_prop]
private theorem computableInPolyTime_canonicalPk {α β : Type} {encIn : α ↪ List Bool}
    {encD : β ↪ List Bool} {d : α → β} {pk : α → List Bool}
    (hd : ComputableInPolyTime d encIn encD)
    (hpk : ComputableInPolyTime pk encIn encBits) :
    ComputableInPolyTime
      (fun a => encProd encD encBits (d a, dropDelimited (pk a)) == pk a) encIn encBool := by
  have henc : ComputableInPolyTime
      (fun a => encProd encD encBits (d a, dropDelimited (pk a))) encIn encBits :=
    (by realize_ppt : ComputableInPolyTime (fun a => (d a, dropDelimited (pk a)))
      encIn (encProd encD encBits)).encoding_comp
  realize_ppt

private theorem computableInPolyTime_keyedBitwiseMap {β : Type} {encB : β ↪ List Bool}
    {stepFn : ℕ → List Bool → List Bool → β}
    (hstepFn : ComputableInPolyTime (fun x : ℕ × List Bool × List Bool => stepFn x.1 x.2.1 x.2.2)
      (encKeyedInput encBits) encB) :
    ComputableInPolyTime
      (fun x : ℕ × List Bool × List Bool => (frames x.2.2).map (stepFn x.1 x.2.1))
      (encKeyedInput encBits) (encList encB) := by
  dsimp only [encKeyedInput] at hstepFn ⊢
  exact ComputableInPolyTime.mapWithInput (by realize_ppt) (by realize_ppt)

private theorem computableInPolyTime_keyedBitwiseOpt {β γ : Type} {encB : β ↪ List Bool}
    {encG : γ ↪ List Bool} {keyOk : ℕ → List Bool → Bool}
    {stepFn : ℕ → List Bool → List Bool → Option β} {defaultB : β} {post : List β → γ}
    (hkey : ComputableInPolyTime (fun x : ℕ × List Bool × List Bool => keyOk x.1 x.2.1)
      (encKeyedInput encBits) encBool)
    (hstepFn : ComputableInPolyTime (fun x : ℕ × List Bool × List Bool => stepFn x.1 x.2.1 x.2.2)
      (encKeyedInput encBits) (encSilentOption encB))
    (hpost : ComputableInPolyTime post (encList encB) encG) :
    ComputableInPolyTime
      (fun x : ℕ × List Bool × List Bool =>
        let fs := frames x.2.2
        if keyOk x.1 x.2.1 && (encList encBits fs == x.2.2) then
          let outs := fs.map (stepFn x.1 x.2.1)
          if outs.all Option.isSome then
            some (post (outs.map fun o => o.getD defaultB))
          else none
        else none)
      (encKeyedInput encBits) (encSilentOption encG) := by
  have hct : ComputableInPolyTime (fun x : ℕ × List Bool × List Bool => x.2.2)
      (encKeyedInput encBits) encBits := by
    dsimp only [encKeyedInput]
    realize_ppt
  have houts := computableInPolyTime_keyedBitwiseMap hstepFn
  have hall : ComputableInPolyTime
      (fun x : ℕ × List Bool × List Bool =>
        ((frames x.2.2).map (stepFn x.1 x.2.1)).all Option.isSome)
      (encKeyedInput encBits) encBool :=
    ComputableInPolyTime.allWithInput houts
      (ComputableInPolyTime.optionIsSome (ComputableInPolyTime.snd _ _))
  have hunwrap : ComputableInPolyTime
      (fun x : ℕ × List Bool × List Bool =>
        ((frames x.2.2).map (stepFn x.1 x.2.1)).map fun o => o.getD defaultB)
      (encKeyedInput encBits) (encList encB) :=
    ComputableInPolyTime.mapWithInput houts
      (ComputableInPolyTime.optionGetDWithInput (ComputableInPolyTime.snd _ _)
        (ComputableInPolyTime.const defaultB))
  have hcanon : ComputableInPolyTime
      (fun x : ℕ × List Bool × List Bool => encList encBits (frames x.2.2) == x.2.2)
      (encKeyedInput encBits) encBool :=
    ((computableInPolyTime_frames.comp hct).encoding_comp).beq hct
  exact (hkey.bool_and' hcanon).ite
    (hall.ite ((ComputableInPolyTime.optionSome encG).comp (hpost.comp hunwrap))
      (ComputableInPolyTime.const none))
    (ComputableInPolyTime.const none)

private theorem bitwiseDecryptOpt_bitwiseEncrypt
    {encrypt : ℕ → List Bool → Bool → ProbComp (List Bool)}
    {keyOk : List Bool → Bool} {decBit : List Bool → List Bool → Option Bool}
    {n : ℕ} {pk sk : List Bool} (hkey : keyOk sk = true)
    (hcorrect : ∀ b ct, ct ∈ (ProbComp.eval (encrypt n pk b)).support → decBit sk ct = some b)
    (bits : List Bool) {ct : List Bool}
    (hct : ct ∈ (ProbComp.eval (bitwiseEncrypt encrypt n pk bits)).support) :
    (let fs := frames ct
      if keyOk sk && (encList encBits fs == ct) then
        let outs := fs.map (decBit sk)
        if outs.all Option.isSome then some (outs.map fun o => o.getD false) else none
      else none) = some bits := by
  simp only [bitwiseEncrypt, ProbComp.eval_map, PMF.mem_support_map_iff,
    ProbComp.mem_support_mapM_iff] at hct
  obtain ⟨cts, hcts, rfl⟩ := hct
  have hmap : cts.map (decBit sk) = bits.map some := by
    induction hcts with
    | nil => rfl
    | cons hhead _ ih => simp only [List.map_cons, hcorrect _ _ hhead, ih]
  have hfr : frames (encList encBits cts) = cts := by simp [frames_encList]
  simp only [hfr, hkey, beq_self_eq_true, Bool.and_self, ↓reduceIte,
    hmap, List.all_map, Function.comp_def, Option.isSome_some, List.all_eq_true, implies_true,
    List.map_map, Option.getD_some, List.map_id']

private theorem bitwiseDecryptOpt_bitwiseReEncryptOpt_bitwiseEncrypt
    {encrypt : ℕ → List Bool → Bool → ProbComp (List Bool)}
    {rkOk skOk : List Bool → Bool}
    {reEnc : List Bool → List Bool → Option (List Bool)}
    {decBit : List Bool → List Bool → Option Bool}
    {n : ℕ} {pk rk sk : List Bool} (hrk : rkOk rk = true) (hsk : skOk sk = true)
    (hstep : ∀ b ct, ct ∈ (ProbComp.eval (encrypt n pk b)).support →
      ∃ ct', reEnc rk ct = some ct' ∧ decBit sk ct' = some b)
    (bits : List Bool) {ct : List Bool}
    (hct : ct ∈ (ProbComp.eval (bitwiseEncrypt encrypt n pk bits)).support) :
    ((let fs := frames ct
      if rkOk rk && (encList encBits fs == ct) then
        let outs := fs.map (reEnc rk)
        if outs.all Option.isSome then some (encList encBits (outs.map fun o => o.getD []))
        else none
      else none).bind fun ct' =>
      let fs' := frames ct'
      if skOk sk && (encList encBits fs' == ct') then
        let outs' := fs'.map (decBit sk)
        if outs'.all Option.isSome then some (outs'.map fun o => o.getD false) else none
      else none) = some bits := by
  simp only [bitwiseEncrypt, ProbComp.eval_map, PMF.mem_support_map_iff,
    ProbComp.mem_support_mapM_iff] at hct
  obtain ⟨cts, hcts, rfl⟩ := hct
  have hre : ∃ cts' : List (List Bool),
      cts.map (reEnc rk) = cts'.map some ∧ cts'.map (decBit sk) = bits.map some := by
    induction hcts with
    | nil => exact ⟨[], rfl, rfl⟩
    | cons hhead _ ih =>
      obtain ⟨c', hrc', hdc'⟩ := hstep _ _ hhead
      obtain ⟨cs', hrcs', hdcs'⟩ := ih
      exact ⟨c' :: cs', by simp only [List.map_cons, hrc', hrcs'],
        by simp only [List.map_cons, hdc', hdcs']⟩
  obtain ⟨cts', hreMap, hdecMap⟩ := hre
  have hfr : ∀ xs : List (List Bool), frames (encList encBits xs) = xs := fun xs => by
    simp [frames_encList]
  have h1 : (let fs := frames (encList encBits cts)
      if rkOk rk && (encList encBits fs == encList encBits cts) then
        let outs := fs.map (reEnc rk)
        if outs.all Option.isSome then some (encList encBits (outs.map fun o => o.getD []))
        else none
      else none) = some (encList encBits cts') := by
    simp only [hfr, hrk, beq_self_eq_true, Bool.and_self, ↓reduceIte, hreMap,
      List.all_map, Function.comp_def, Option.isSome_some, List.all_eq_true, implies_true,
      List.map_map, Option.getD_some, List.map_id']
  rw [h1, Option.bind_some]
  simp only [hfr, hsk, beq_self_eq_true, Bool.and_self, ↓reduceIte, hdecMap,
    List.all_map, Function.comp_def, Option.isSome_some, List.all_eq_true, implies_true,
    List.map_map, Option.getD_some, List.map_id']

private theorem isPPTOn_bitOfEncoded {F : PrimeOrderGroupFamily} {d : ℕ → F.Desc}
    (hd : ComputableInPolyTime d encUnary F.encDesc)
    {encFn : ℕ → List Bool → List Bool → ProbComp (List Bool)}
    (henc : IsPPTOn (encKeyedInput encBits) encBits
      (fun x : ℕ × List Bool × List Bool => encFn x.1 x.2.1 x.2.2)) :
    IsPPTOn (encKeyedInput encBool) encBits
      (fun x : ℕ × List Bool × Bool => encFn x.1 x.2.1 (F.encodeBit (d x.1) x.2.2)) := by
  dsimp only [encKeyedInput] at henc ⊢
  realize_ppt

private theorem computableInPolyTime_decBitOptOfEncoded {F : PrimeOrderGroupFamily}
    {d : ℕ → F.Desc} (hd : ComputableInPolyTime d encUnary F.encDesc)
    {decFn : ℕ → List Bool → List Bool → Option (List Bool)}
    (hdec : ComputableInPolyTime (fun x : ℕ × List Bool × List Bool => decFn x.1 x.2.1 x.2.2)
      (encKeyedInput encBits) (encSilentOption encBits)) :
    ComputableInPolyTime
      (fun x : ℕ × List Bool × List Bool =>
        match decFn x.1 x.2.1 x.2.2 with
        | none => none
        | some w =>
          if w == F.encodeBit (d x.1) false then some false
          else if w == F.encodeBit (d x.1) true then some true
          else none)
      (encKeyedInput encBits) (encSilentOption encBool) := by
  dsimp only [encKeyedInput] at hdec ⊢
  realize_ppt

private theorem isPPTOn_preEncryptUndelimit {Msg : Type} {encMsg : Msg ↪ List Bool}
    {encFn : ℕ → List Bool → Msg → ProbComp (List Bool)}
    (henc : IsPPTOn (encKeyedInput encMsg) encBits (fun x => encFn x.1 x.2.1 x.2.2)) :
    IsPPTOn (encKeyedInput encMsg) encBits
      (fun x : ℕ × List Bool × Msg => encFn x.1 (undelimit x.2.1) x.2.2) := by
  dsimp only [encKeyedInput] at henc ⊢
  realize_ppt

private theorem isPPTOn_elGamalMaskEncrypt (F : DecodablePrimeOrderGroupFamily)
    (C : F.toPrimeOrderGroupFamily.Companion) (isElemM : F.Desc × List Bool → Bool)
    (hM : ComputableInPolyTime isElemM (encProd F.encDesc encBits) encBool)
    {d : ℕ → F.Desc} (hd : ComputableInPolyTime d encUnary F.encDesc) :
    IsPPTOn (encKeyedInput encBits) encBits (fun x : ℕ × List Bool × List Bool =>
      let desc := d x.1
      let u := dropDelimited x.2.1
      if (encProd F.encDesc encBits (desc, u) == x.2.1) &&
          F.isElem (desc, u) && (u != F.encode desc 0) &&
          isElemM (desc, x.2.2) then do
        let r ← F.sampleNonzeroExp x.1 desc
        let c₁ := F.smul (desc, r, u)
        let c₂ := C.toFamily.add (desc, x.2.2,
          C.toFamily.smul (desc, r, C.toFamily.encode desc (C.generator desc)))
        return encProd encBits encBits (c₁, c₂)
      else pure []) :=
  IsPPTOn.ite (by realize_ppt [encKeyedInput]) (by realize_ppt [encKeyedInput])
    (ComputableInPolyTime.const []).isPPTOn

private theorem isPPTOn_preKeyBundle2
    {keyGen : ℕ → ProbComp (List Bool × List Bool)}
    {reKeyGen : ℕ → List Bool → List Bool → Option (List Bool)}
    (hkg : IsPPTOn encUnary (encProd encBits encBits) keyGen)
    (hrk : ComputableInPolyTime (fun x : ℕ × List Bool × List Bool => reKeyGen x.1 x.2.1 x.2.2)
      (encKeyedInput encBits) (encSilentOption encBits)) :
    IsPPTOn encUnary (encProd encBits encBits) (fun n => do
      let keysA ← keyGen n
      let keysB ← keyGen n
      let rkAB := (reKeyGen n keysA.2 keysB.2).getD []
      return (encPreTriple (keysA.1, keysB.1, rkAB),
        encProd encBits encBits (keysA.2, keysB.2))) := by
  dsimp only [encKeyedInput] at hrk
  realize_ppt [encPreTriple]

private theorem map_undelimit_twoKeyBundle {keyGen : ProbComp (List Bool × List Bool)}
    {rest : (List Bool × List Bool) → (List Bool × List Bool) → List Bool × List Bool} :
    (ProbComp.eval (do
        let k₁ ← keyGen
        let k₂ ← keyGen
        return (encProd encBits encBits (k₁.1, (rest k₁ k₂).1), (rest k₁ k₂).2))).map
      (undelimit ∘ Prod.fst) =
      (ProbComp.eval keyGen).map Prod.fst := by
  simp only [pmf_norm, undelimit_encProd, encBits_apply, PMF.bind_const]
  exact PMF.bind_pure_comp _ _

private theorem encode_smul_generator_bne_zero (F : PrimeOrderGroupFamily) (d : F.Desc)
    {α : ZMod (F.order d)} (hα : α ≠ 0) :
    (F.encode d (α • F.generator d) != F.encode d 0) = true :=
  bne_iff_ne.mpr <| (F.encode_injective d).ne (smul_ne_zero hα (F.generator_ne_zero d))

/-! ### Bidirectional Blaze-Bleumer-Strauss (`BBS`) word-level scheme -/

namespace BBS

variable (F : DecodablePrimeOrderGroupFamily)

/-- Word-level `BBS` key generation for group schedule `d`: samples nonzero `a ← F.sampleNonzeroExp`
and returns `(encProd F.encDesc encBits (d n, encode (a • g)), encNat a)`. -/
@[expose] noncomputable def bbsKeyGen (d : ℕ → F.Desc) (n : ℕ) :
    ProbComp (List Bool × List Bool) := do
  let a ← F.sampleNonzeroExp n (d n)
  let pk := encProd F.encDesc encBits
    (d n, F.smul (d n, a, F.encode (d n) (F.generator (d n))))
  return (pk, encNat a)

/-- Word-level `BBS` re-encryption key generation from `skA` to `skB`: validates that both secret
keys are canonical nonzero scalars strictly below `F.order (d n)`, and returns
`some (encNat (a⁻¹ * b mod q))`, or `none` on any invalid scalar. -/
@[expose] def bbsReKeyGen (d : ℕ → F.Desc) (n : ℕ) (skA skB : List Bool) : Option (List Bool) :=
  let q := F.order (d n)
  let a := ofBits skA
  let b := ofBits skB
  if (decide (0 < a ∧ a < q) && (encNat a == skA)) &&
      (decide (0 < b ∧ b < q) && (encNat b == skB)) then
    some (encNat (BinaryGcd.modInv a q * b % q))
  else none

/-- Word-level `BBS` encryption of an encoded group element `m` under `pk`: validates canonical
`encProd F.encDesc encBits (d n, u)` framing, canonical subgroup membership and non-identity of
`u`, and canonical subgroup membership of `m`, then samples nonzero `r ← F.sampleNonzeroExp` and
outputs `encProd encBits encBits (r • u, m + r • g)` (failing closed to `pure []` on invalid
inputs). -/
@[expose] noncomputable def bbsEncryptEncoded (d : ℕ → F.Desc) (n : ℕ) (pk m : List Bool) :
    ProbComp (List Bool) :=
  let desc := d n
  let u := dropDelimited pk
  if (encProd F.encDesc encBits (desc, u) == pk) &&
      F.isElem (desc, u) && (u != F.encode desc 0) &&
      F.isElem (desc, m) then do
    let r ← F.sampleNonzeroExp n desc
    let c₁ := F.smul (desc, r, u)
    let c₂ := F.add (desc, m, F.smul (desc, r, F.encode desc (F.generator desc)))
    return encProd encBits encBits (c₁, c₂)
  else pure []

/-- Word-level `BBS` re-encryption with key word `rk`: validates that `rk` is a canonical nonzero
scalar below `F.order (d n)`, `ct` is canonically framed as `encProd encBits encBits (c₁, c₂)`,
`c₁` is a canonical non-identity subgroup element, and `c₂` is a canonical subgroup element, then
returns `some (encProd encBits encBits (ofBits rk • c₁, c₂))`, or `none` on invalid inputs. -/
@[expose] def bbsReEncrypt (d : ℕ → F.Desc) (n : ℕ) (rk ct : List Bool) : Option (List Bool) :=
  let desc := d n
  let q := F.order desc
  let k := ofBits rk
  let c₁ := undelimit ct
  let c₂ := dropDelimited ct
  if (decide (0 < k ∧ k < q) && (encNat k == rk)) &&
      (encProd encBits encBits (c₁, c₂) == ct) &&
      F.isElem (desc, c₁) && (c₁ != F.encode desc 0) &&
      F.isElem (desc, c₂) then
    some (encProd encBits encBits (F.smul (desc, k, c₁), c₂))
  else none

/-- Word-level `BBS` decryption of ciphertext `ct` under `sk`: validates that `sk` is a canonical
nonzero scalar below `F.order (d n)`, `ct` is canonically framed as `encProd encBits encBits
(c₁, c₂)`, `c₁` is a canonical non-identity subgroup element, and `c₂` is a canonical subgroup
element, then returns `some (c₂ - sk⁻¹ • c₁)`, or `none` on invalid inputs. -/
@[expose] def bbsDecryptEncoded (d : ℕ → F.Desc) (n : ℕ) (sk ct : List Bool) :
    Option (List Bool) :=
  let desc := d n
  let q := F.order desc
  let a := ofBits sk
  let c₁ := undelimit ct
  let c₂ := dropDelimited ct
  if (decide (0 < a ∧ a < q) && (encNat a == sk)) &&
      (encProd encBits encBits (c₁, c₂) == ct) &&
      F.isElem (desc, c₁) && (c₁ != F.encode desc 0) &&
      F.isElem (desc, c₂) then
    let invA := BinaryGcd.modInv a q
    some (F.wordSub desc c₂ (F.smul (desc, invA, c₁)))
  else none

/-- Single-bit `BBS` encryption: maps `false ↦ 0` and `true ↦ F.generator (d n)` via `F.encodeBit`.
-/
@[expose] noncomputable def bbsEncryptBit (d : ℕ → F.Desc) (n : ℕ) (pk : List Bool)
    (b : Bool) : ProbComp (List Bool) :=
  bbsEncryptEncoded F d n pk (F.encodeBit (d n) b)

/-- Single-bit `BBS` decryption: returns `some false` on `F.encodeBit (d n) false`, `some true` on
`F.encodeBit (d n) true`, and `none` on decryption rejection or any other group element. -/
@[expose] def bbsDecryptBit (d : ℕ → F.Desc) (n : ℕ) (sk ct : List Bool) : Option Bool :=
  match bbsDecryptEncoded F d n sk ct with
  | none => none
  | some w =>
    if w == F.encodeBit (d n) false then some false
    else if w == F.encodeBit (d n) true then some true
    else none

/-- Multi-bit `BBS` encryption via `Encryption.bitwiseEncrypt`. -/
noncomputable abbrev bbsWordEncrypt (d : ℕ → F.Desc) :
    ℕ → List Bool → List Bool → ProbComp (List Bool) :=
  bitwiseEncrypt (bbsEncryptBit F d)

/-- Multi-bit `BBS` re-encryption across canonically framed bit ciphertexts, validating `rk`,
canonical `encList encBits` framing, and every component bit ciphertext. -/
@[expose] def bbsWordReEncrypt (d : ℕ → F.Desc) (n : ℕ) (rk ct : List Bool) : Option (List Bool) :=
  let q := F.order (d n)
  let k := ofBits rk
  let fs := frames ct
  if (decide (0 < k ∧ k < q) && (encNat k == rk)) && (encList encBits fs == ct) then
    let outs := fs.map (bbsReEncrypt F d n rk)
    if outs.all Option.isSome then
      some (encList encBits (outs.map fun o => o.getD []))
    else none
  else none

/-- Multi-bit `BBS` decryption across canonically framed bit ciphertexts, validating `sk`,
canonical `encList encBits` framing, and every component bit ciphertext. -/
@[expose] def bbsWordDecrypt (d : ℕ → F.Desc) (n : ℕ) (sk ct : List Bool) : Option (List Bool) :=
  let q := F.order (d n)
  let a := ofBits sk
  let fs := frames ct
  if (decide (0 < a ∧ a < q) && (encNat a == sk)) && (encList encBits fs == ct) then
    let outs := fs.map (bbsDecryptBit F d n sk)
    if outs.all Option.isSome then
      some (outs.map fun o => o.getD false)
    else none
  else none

/-- Fixed two-party published-re-key bundle generator for `BBS`: samples independent honest keys
`(pkA, skA)` and `(pkB, skB)` together with `rkAB = (bbsReKeyGen skA skB).getD []`, publishing
framed `encPreTriple (pkA, pkB, rkAB)` (with `undelimit pkBundle = pkA`) and keeping `(skA, skB)`
secret. -/
@[expose] noncomputable def bbsPreKeyGen (d : ℕ → F.Desc) (n : ℕ) :
    ProbComp (List Bool × List Bool) := do
  let keysA ← bbsKeyGen F d n
  let keysB ← bbsKeyGen F d n
  let rkAB := (bbsReKeyGen F d n keysA.2 keysB.2).getD []
  return (encPreTriple (keysA.1, keysB.1, rkAB),
    encProd encBits encBits (keysA.2, keysB.2))

/-- Encryption under a `bbsPreKeyGen` public bundle: encrypts under `undelimit pkBundle = pkA`. -/
@[expose] noncomputable def bbsPreEncryptEncoded (d : ℕ → F.Desc) (n : ℕ)
    (pkBundle m : List Bool) : ProbComp (List Bool) :=
  bbsEncryptEncoded F d n (undelimit pkBundle) m

/-- Single-bit encryption under a `bbsPreKeyGen` public bundle. -/
@[expose] noncomputable def bbsPreEncryptBit (d : ℕ → F.Desc) (n : ℕ)
    (pkBundle : List Bool) (b : Bool) : ProbComp (List Bool) :=
  bbsEncryptBit F d n (undelimit pkBundle) b

variable {F}

/-- `bbsKeyGen` is uniformly strict PPT whenever `d` is computable in polynomial time. -/
theorem isPPTOn_bbsKeyGen {d : ℕ → F.Desc} (hd : ComputableInPolyTime d encUnary F.encDesc) :
    IsPPTOn encUnary (encProd encBits encBits) (bbsKeyGen F d) := by
  realize_ppt [bbsKeyGen]

/-- `bbsReKeyGen` is computable in polynomial time whenever `d` is. -/
theorem computableInPolyTime_bbsReKeyGen {d : ℕ → F.Desc}
    (hd : ComputableInPolyTime d encUnary F.encDesc) :
    ComputableInPolyTime (fun x : ℕ × List Bool × List Bool => bbsReKeyGen F d x.1 x.2.1 x.2.2)
      (encKeyedInput encBits) (encSilentOption encBits) :=
  ComputableInPolyTime.ite (by realize_ppt [encKeyedInput])
    (by realize_ppt [encKeyedInput]) (ComputableInPolyTime.const none)

/-- `bbsEncryptEncoded` is uniformly strict PPT whenever `d` is computable in polynomial time. -/
theorem isPPTOn_bbsEncryptEncoded {d : ℕ → F.Desc}
    (hd : ComputableInPolyTime d encUnary F.encDesc) :
    IsPPTOn (encKeyedInput encBits) encBits
      (fun x : ℕ × List Bool × List Bool => bbsEncryptEncoded F d x.1 x.2.1 x.2.2) :=
  isPPTOn_elGamalMaskEncrypt F F.self F.isElem F.computableInPolyTime_isElem hd

/-- `bbsReEncrypt` is computable in polynomial time whenever `d` is. -/
theorem computableInPolyTime_bbsReEncrypt {d : ℕ → F.Desc}
    (hd : ComputableInPolyTime d encUnary F.encDesc) :
    ComputableInPolyTime (fun x : ℕ × List Bool × List Bool => bbsReEncrypt F d x.1 x.2.1 x.2.2)
      (encKeyedInput encBits) (encSilentOption encBits) :=
  ComputableInPolyTime.ite (by realize_ppt [encKeyedInput])
    (by realize_ppt [encKeyedInput]) (ComputableInPolyTime.const none)

/-- `bbsDecryptEncoded` is computable in polynomial time whenever `d` is. -/
theorem computableInPolyTime_bbsDecryptEncoded {d : ℕ → F.Desc}
    (hd : ComputableInPolyTime d encUnary F.encDesc) :
    ComputableInPolyTime
      (fun x : ℕ × List Bool × List Bool => bbsDecryptEncoded F d x.1 x.2.1 x.2.2)
      (encKeyedInput encBits) (encSilentOption encBits) :=
  ComputableInPolyTime.ite (by realize_ppt [encKeyedInput])
    (by realize_ppt [encKeyedInput]) (ComputableInPolyTime.const none)

/-- `bbsEncryptBit` is uniformly strict PPT whenever `d` is computable in polynomial time. -/
theorem isPPTOn_bbsEncryptBit {d : ℕ → F.Desc} (hd : ComputableInPolyTime d encUnary F.encDesc) :
    IsPPTOn (encKeyedInput encBool) encBits
      (fun x : ℕ × List Bool × Bool => bbsEncryptBit F d x.1 x.2.1 x.2.2) :=
  isPPTOn_bitOfEncoded hd (isPPTOn_bbsEncryptEncoded hd)

/-- `bbsDecryptBit` is computable in polynomial time whenever `d` is. -/
theorem computableInPolyTime_bbsDecryptBit {d : ℕ → F.Desc}
    (hd : ComputableInPolyTime d encUnary F.encDesc) :
    ComputableInPolyTime
      (fun x : ℕ × List Bool × List Bool => bbsDecryptBit F d x.1 x.2.1 x.2.2)
      (encKeyedInput encBits) (encSilentOption encBool) :=
  computableInPolyTime_decBitOptOfEncoded hd (computableInPolyTime_bbsDecryptEncoded hd)

/-- `bbsWordEncrypt` is uniformly strict PPT whenever `d` is computable in polynomial time. -/
theorem isPPTOn_bbsWordEncrypt {d : ℕ → F.Desc} (hd : ComputableInPolyTime d encUnary F.encDesc) :
    IsPPTOn (encKeyedInput encBits) encBits
      (fun x : ℕ × List Bool × List Bool => bbsWordEncrypt F d x.1 x.2.1 x.2.2) :=
  isPPTOn_bitwiseEncrypt (isPPTOn_bbsEncryptBit hd)

/-- `bbsWordReEncrypt` is computable in polynomial time whenever `d` is. -/
theorem computableInPolyTime_bbsWordReEncrypt {d : ℕ → F.Desc}
    (hd : ComputableInPolyTime d encUnary F.encDesc) :
    ComputableInPolyTime
      (fun x : ℕ × List Bool × List Bool => bbsWordReEncrypt F d x.1 x.2.1 x.2.2)
      (encKeyedInput encBits) (encSilentOption encBits) :=
  computableInPolyTime_keyedBitwiseOpt
    (keyOk := fun n rk =>
      decide (0 < ofBits rk ∧ ofBits rk < F.order (d n)) && (encNat (ofBits rk) == rk))
    (by realize_ppt [encKeyedInput])
    (computableInPolyTime_bbsReEncrypt hd)
    (ComputableInPolyTime.id' (encIn := encList encBits)).encoding_comp

/-- `bbsWordDecrypt` is computable in polynomial time whenever `d` is. -/
theorem computableInPolyTime_bbsWordDecrypt {d : ℕ → F.Desc}
    (hd : ComputableInPolyTime d encUnary F.encDesc) :
    ComputableInPolyTime
      (fun x : ℕ × List Bool × List Bool => bbsWordDecrypt F d x.1 x.2.1 x.2.2)
      (encKeyedInput encBits) (encSilentOption encBits) :=
  computableInPolyTime_keyedBitwiseOpt
    (keyOk := fun n sk =>
      decide (0 < ofBits sk ∧ ofBits sk < F.order (d n)) && (encNat (ofBits sk) == sk))
    (by realize_ppt [encKeyedInput])
    (computableInPolyTime_bbsDecryptBit hd)
    ComputableInPolyTime.listToBits

/-- `bbsPreKeyGen` is uniformly strict PPT whenever `d` is computable in polynomial time. -/
theorem isPPTOn_bbsPreKeyGen {d : ℕ → F.Desc} (hd : ComputableInPolyTime d encUnary F.encDesc) :
    IsPPTOn encUnary (encProd encBits encBits) (bbsPreKeyGen F d) :=
  isPPTOn_preKeyBundle2 (isPPTOn_bbsKeyGen hd) (computableInPolyTime_bbsReKeyGen hd)

/-- `bbsPreEncryptBit` is uniformly strict PPT whenever `d` is computable in polynomial time. -/
theorem isPPTOn_bbsPreEncryptBit {d : ℕ → F.Desc}
    (hd : ComputableInPolyTime d encUnary F.encDesc) :
    IsPPTOn (encKeyedInput encBool) encBits
      (fun x : ℕ × List Bool × Bool => bbsPreEncryptBit F d x.1 x.2.1 x.2.2) :=
  isPPTOn_preEncryptUndelimit (isPPTOn_bbsEncryptBit hd)

/-- Unpacking a valid `bbsKeyGen` public/secret pair gives `(a, a • g)` with `1 ≤ a < order` and
`(a : ZMod (F.order (d n))) ≠ 0`. -/
private theorem bbsKeyGen_spec (d : ℕ → F.Desc) (n : ℕ) {keys : List Bool × List Bool}
    (hkeys : keys ∈ (ProbComp.eval (bbsKeyGen F d n)).support) :
    ∃ a : ℕ, 1 ≤ a ∧ a < F.order (d n) ∧ (a : ZMod (F.order (d n))) ≠ 0 ∧
      keys.1 = encProd F.encDesc encBits
        (d n, F.encode (d n) ((a : ZMod (F.order (d n))) • F.generator (d n))) ∧
      keys.2 = encNat a := by
  supp_cases hkeys [bbsKeyGen] with ⟨a, ha, rfl⟩
  obtain ⟨h1, hlt⟩ := F.mem_support_sampleNonzeroExp n (d n) ha
  exact ⟨a, h1, hlt, F.natCast_ne_zero_of_mem_sampleNonzeroExp n (d n) ha,
    by simp only [F.smul_encode], rfl⟩

/-- Re-key specification: on keys `(a, b)` from `bbsKeyGen`, `bbsReKeyGen` produces
`some (encNat k)` for nonzero `k = (BBS.rk (a : ZMod q) (b : ZMod q)).val`. -/
private theorem bbsReKeyGen_spec (d : ℕ → F.Desc) (n : ℕ) {keysA keysB : List Bool × List Bool}
    (hA : keysA ∈ (ProbComp.eval (bbsKeyGen F d n)).support)
    (hB : keysB ∈ (ProbComp.eval (bbsKeyGen F d n)).support) :
    ∃ a b : ℕ, 1 ≤ a ∧ a < F.order (d n) ∧ 1 ≤ b ∧ b < F.order (d n) ∧
      keysA.2 = encNat a ∧ keysB.2 = encNat b ∧
      bbsReKeyGen F d n keysA.2 keysB.2 =
        some (encNat (BBS.rk (a : ZMod (F.order (d n))) (b : ZMod (F.order (d n)))).val) := by
  obtain ⟨a, ha1, haq, _, _, hskA⟩ := bbsKeyGen_spec d n hA
  obtain ⟨b, hb1, hbq, _, _, hskB⟩ := bbsKeyGen_spec d n hB
  refine ⟨a, b, ha1, haq, hb1, hbq, hskA, hskB, ?_⟩
  have hinv := BinaryGcd.natCast_modInv_eq_inv_of_prime (F.prime_order (d n)) ha1 haq
  have ha0 : 0 < a := by omega
  have hb0 : 0 < b := by omega
  simp only [bbsReKeyGen, hskA, hskB, ofBits_encNat, ha0, haq, hb0, hbq, and_self,
    decide_true, beq_self_eq_true, Bool.and_self, ↓reduceIte, BBS.rk]
  rw [← ZMod.val_natCast_of_lt (Nat.mod_lt _ (F.prime_order (d n)).pos)]
  congr 3
  push_cast [ZMod.natCast_mod, hinv]
  rfl

/-- Support characterization of `bbsEncryptEncoded` on an honest nonzero public key and encoded
message. -/
private theorem mem_support_bbsEncryptEncoded_iff (d : ℕ → F.Desc) (n : ℕ) {a : ℕ}
    (hane : (a : ZMod (F.order (d n))) ≠ 0) (m : F.Carrier (d n)) (ct : List Bool) :
    ct ∈ (ProbComp.eval (bbsEncryptEncoded F d n
        (encProd F.encDesc encBits
          (d n, F.encode (d n) ((a : ZMod (F.order (d n))) • F.generator (d n))))
        (F.encode (d n) m))).support ↔
      ∃ r ∈ (ProbComp.eval (F.sampleNonzeroExp n (d n))).support,
        ct = encProd encBits encBits
          (F.encode (d n)
            (BBS.enc (F.generator (d n)) ((a : ZMod (F.order (d n))) • F.generator (d n)) m
              (r : ZMod (F.order (d n)))).1,
           F.encode (d n)
            (BBS.enc (F.generator (d n)) ((a : ZMod (F.order (d n))) • F.generator (d n)) m
              (r : ZMod (F.order (d n)))).2) := by
  have hne := encode_smul_generator_bne_zero F.toPrimeOrderGroupFamily (d n) hane
  simp only [bbsEncryptEncoded, BBS.enc, dropDelimited_encProd_encBits, beq_self_eq_true,
    F.isElem_encode, hne, Bool.and_self, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.mem_support_bind_iff, PMF.mem_support_pure_iff, F.smul_encode, smul_smul, F.add_encode,
    eq_comm (a := ct)]

/-- Output distribution of `bbsEncryptEncoded` on a valid nonzero public key
`(d n, F.encode (d n) (α • g))` and valid encoded group element `m`. -/
theorem eval_bbsEncryptEncoded (d : ℕ → F.Desc) (n : ℕ)
    {α : ZMod (F.order (d n))} (hα : α ≠ 0) {m : List Bool}
    (hm : m ∈ Set.range (F.encode (d n))) :
    ProbComp.eval (bbsEncryptEncoded F d n
        (encProd F.encDesc encBits (d n, F.encode (d n) (α • F.generator (d n)))) m) =
      (ProbComp.eval (F.sampleNonzeroExp n (d n))).bind fun r =>
        PMF.pure (encProd encBits encBits
          (F.encode (d n) ((α * (r : ZMod (F.order (d n)))) • F.generator (d n)),
            F.add (d n, m, F.encode (d n) ((r : ZMod (F.order (d n))) • F.generator (d n))))) := by
  have hne := encode_smul_generator_bne_zero F.toPrimeOrderGroupFamily (d n) hα
  have hmElem : F.isElem (d n, m) = true := (F.isElem_eq_true_iff (d n) m).mpr hm
  simp only [bbsEncryptEncoded, dropDelimited_encProd_encBits, beq_self_eq_true, F.isElem_encode,
    hne, hmElem, Bool.and_self, ↓reduceIte, pmf_norm, F.smul_encode, smul_smul, mul_comm _ α]

/-- Public-bundle distribution of `bbsPreKeyGen F d n`. -/
theorem eval_bbsPreKeyGen_fst (d : ℕ → F.Desc) (n : ℕ) :
    (ProbComp.eval (bbsPreKeyGen F d n)).map Prod.fst =
      (ProbComp.eval (F.sampleNonzeroExp n (d n))).bind fun a =>
        (ProbComp.eval (F.sampleNonzeroExp n (d n))).bind fun b =>
          let pkA := encProd F.encDesc encBits
            (d n, F.encode (d n) ((a : ZMod (F.order (d n))) • F.generator (d n)))
          let pkB := encProd F.encDesc encBits
            (d n, F.encode (d n) ((b : ZMod (F.order (d n))) • F.generator (d n)))
          let rk := encNat (BinaryGcd.modInv a (F.order (d n)) * b % F.order (d n))
          PMF.pure (encPreTriple (pkA, pkB, rk)) := by
  simp only [bbsPreKeyGen, bbsKeyGen, pmf_norm, F.smul_encode]
  refine PMF.bind_congr_on_support _ _ _ fun a ha =>
    PMF.bind_congr_on_support _ _ _ fun b hb => ?_
  obtain ⟨ha1, haq⟩ := F.mem_support_sampleNonzeroExp n (d n) ha
  obtain ⟨hb1, hbq⟩ := F.mem_support_sampleNonzeroExp n (d n) hb
  have ha0 : 0 < a := by omega
  have hb0 : 0 < b := by omega
  simp only [bbsReKeyGen, ofBits_encNat, ha0, haq, hb0, hbq, and_self, decide_true,
    beq_self_eq_true, Bool.and_self, ↓reduceIte, Option.getD_some]

/-- Unpacking `undelimit` on the public bundle of `bbsPreKeyGen` recovers the `bbsKeyGen` public-key
marginal. -/
theorem map_undelimit_bbsPreKeyGen (d : ℕ → F.Desc) (n : ℕ) :
    (ProbComp.eval (bbsPreKeyGen F d n)).map (undelimit ∘ Prod.fst) =
      (ProbComp.eval (bbsKeyGen F d n)).map Prod.fst :=
  map_undelimit_twoKeyBundle
    (rest := fun k₁ k₂ => (encProd encBits encBits (k₂.1, (bbsReKeyGen F d n k₁.2 k₂.2).getD []),
      encProd encBits encBits (k₁.2, k₂.2)))

/-- Unpacking `bbsPreEncryptEncoded` on `(pkA, pkB, rk)`. -/
theorem eval_bbsPreEncryptEncoded_bundle (d : ℕ → F.Desc) (n : ℕ)
    (pkA pkB rk m : List Bool) :
    ProbComp.eval (bbsPreEncryptEncoded F d n (encPreTriple (pkA, pkB, rk)) m) =
      ProbComp.eval (bbsEncryptEncoded F d n pkA m) := by
  simp only [bbsPreEncryptEncoded, undelimit_encProd, encBits_apply]

/-- Shared decoding identity for encoded `BBS.enc` ciphertexts under secret exponent `a` and nonzero
randomness `r`. -/
private theorem bbsDecryptEncoded_of_bbsEnc (F : DecodablePrimeOrderGroupFamily)
    (d : ℕ → F.Desc) (n : ℕ) {a : ℕ} (ha1 : 1 ≤ a) (haq : a < F.order (d n))
    (hane : (a : ZMod (F.order (d n))) ≠ 0) (m : F.Carrier (d n))
    {r : ZMod (F.order (d n))} (hr : r ≠ 0) :
    bbsDecryptEncoded F d n (encNat a)
      (encProd encBits encBits
        (F.encode (d n) (BBS.enc (F.generator (d n))
          ((a : ZMod (F.order (d n))) • F.generator (d n)) m r).1,
         F.encode (d n) (BBS.enc (F.generator (d n))
          ((a : ZMod (F.order (d n))) • F.generator (d n)) m r).2)) = some (F.encode (d n) m) := by
  have hinv := BinaryGcd.natCast_modInv_eq_inv_of_prime (F.prime_order (d n)) ha1 haq
  have ha0 : 0 < a := by omega
  have hc₁ : (F.encode (d n) (r • ((a : ZMod (F.order (d n))) • F.generator (d n))) !=
      F.encode (d n) 0) = true := by
    rw [smul_smul]
    exact encode_smul_generator_bne_zero F.toPrimeOrderGroupFamily (d n) (mul_ne_zero hr hane)
  simp only [bbsDecryptEncoded, BBS.enc, ofBits_encNat, ha0, haq, and_self, decide_true,
    beq_self_eq_true, undelimit_encProd, dropDelimited_encProd_encBits, encBits_apply,
    F.isElem_encode, hc₁, Bool.and_self, ↓reduceIte, F.smul_encode, hinv, F.wordSub_encode]
  exact congrArg (fun x => some (F.encode (d n) x)) (BBS.dec_enc (F.generator (d n)) m hane r)

/-- **Word-level `BBS` decryption correctness**: decrypting any ciphertext in the support of
`bbsEncryptEncoded` under `keys.1` with `keys.2` recovers `some (F.encode (d n) m)`. -/
theorem bbsDecryptEncoded_bbsEncryptEncoded (d : ℕ → F.Desc) (n : ℕ)
    {keys : List Bool × List Bool} (hkeys : keys ∈ (ProbComp.eval (bbsKeyGen F d n)).support)
    (m : F.Carrier (d n)) {ct : List Bool}
    (hct : ct ∈ (ProbComp.eval (bbsEncryptEncoded F d n keys.1 (F.encode (d n) m))).support) :
    bbsDecryptEncoded F d n keys.2 ct = some (F.encode (d n) m) := by
  obtain ⟨a, ha1, haq, hane, hpk, hsk⟩ := bbsKeyGen_spec d n hkeys
  rw [hpk] at hct
  obtain ⟨r, hr, rfl⟩ := (mem_support_bbsEncryptEncoded_iff d n hane m ct).mp hct
  rw [hsk]
  exact bbsDecryptEncoded_of_bbsEnc F d n ha1 haq hane m
    (F.natCast_ne_zero_of_mem_sampleNonzeroExp n (d n) hr)

private theorem bbsRk_val_bounds {q : ℕ} (hq : q.Prime) {a b : ZMod q}
    (ha : a ≠ 0) (hb : b ≠ 0) :
    0 < (BBS.rk a b).val ∧ (BBS.rk a b).val < q := by
  have : Fact q.Prime := ⟨hq⟩
  exact ⟨Nat.pos_of_ne_zero fun h0 =>
    mul_ne_zero (inv_ne_zero ha) hb ((ZMod.val_eq_zero _).mp h0), ZMod.val_lt _⟩

/-- **Word-level `BBS` re-encryption identity**: applying `bbsReEncrypt` with `bbsReKeyGen skA skB`
turns a ciphertext for `A` into `some` of the corresponding `BBS.enc` ciphertext for `B` with
nonzero randomness `r`. -/
theorem bbsReEncrypt_bbsEncryptEncoded (d : ℕ → F.Desc) (n : ℕ)
    {keysA keysB : List Bool × List Bool}
    (hA : keysA ∈ (ProbComp.eval (bbsKeyGen F d n)).support)
    (hB : keysB ∈ (ProbComp.eval (bbsKeyGen F d n)).support)
    (m : F.Carrier (d n)) {ct : List Bool}
    (hct : ct ∈ (ProbComp.eval (bbsEncryptEncoded F d n keysA.1 (F.encode (d n) m))).support) :
    ∃ r : ZMod (F.order (d n)), r ≠ 0 ∧ ∃ b : ℕ, 1 ≤ b ∧ b < F.order (d n) ∧
      (b : ZMod (F.order (d n))) ≠ 0 ∧ keysB.2 = encNat b ∧
      (bbsReKeyGen F d n keysA.2 keysB.2).bind (fun rk => bbsReEncrypt F d n rk ct) =
        some (encProd encBits encBits
          (F.encode (d n) (BBS.enc (F.generator (d n))
            ((b : ZMod (F.order (d n))) • F.generator (d n)) m r).1,
           F.encode (d n) (BBS.enc (F.generator (d n))
            ((b : ZMod (F.order (d n))) • F.generator (d n)) m r).2)) := by
  obtain ⟨a, _, _, hane, hpkA, hskA⟩ := bbsKeyGen_spec d n hA
  obtain ⟨b, hb1, hbq, hbne, _, hskB⟩ := bbsKeyGen_spec d n hB
  obtain ⟨a', b', _, _, _, _, hskA', hskB', hrk⟩ := bbsReKeyGen_spec d n hA hB
  have haeq : a' = a := encNat.injective (hskA'.symm.trans hskA)
  have hbeq : b' = b := encNat.injective (hskB'.symm.trans hskB)
  rw [hpkA] at hct
  obtain ⟨r, hr, rfl⟩ := (mem_support_bbsEncryptEncoded_iff d n hane m ct).mp hct
  have hrne := F.natCast_ne_zero_of_mem_sampleNonzeroExp n (d n) hr
  obtain ⟨hrkPos, hrkLt⟩ := bbsRk_val_bounds (F.prime_order (d n)) hane hbne
  have hc₁ : (F.encode (d n) ((r : ZMod (F.order (d n))) •
      ((a : ZMod (F.order (d n))) • F.generator (d n))) != F.encode (d n) 0) = true := by
    rw [smul_smul]
    exact encode_smul_generator_bne_zero F.toPrimeOrderGroupFamily (d n) (mul_ne_zero hrne hane)
  refine ⟨r, hrne, b, hb1, hbq, hbne, hskB, ?_⟩
  simp only [hrk, haeq, hbeq, Option.bind_some, bbsReEncrypt, BBS.enc, ofBits_encNat, hrkPos, hrkLt,
    and_self, decide_true, beq_self_eq_true, undelimit_encProd, dropDelimited_encProd_encBits,
    encBits_apply, F.isElem_encode, hc₁, Bool.and_self, ↓reduceIte, F.smul_encode,
    ZMod.natCast_zmod_val]
  exact congrArg (fun p => some (encProd encBits encBits (F.encode (d n) p.1, F.encode (d n) p.2)))
    (BBS.reEnc_enc (F.generator (d n)) m hane (b : ZMod (F.order (d n))) r)

/-- **Word-level `BBS` re-encrypted decryption correctness**: decrypting a re-encrypted ciphertext
under `keysB.2` recovers `some (F.encode (d n) m)`. -/
theorem bbsDecryptEncoded_bbsReEncrypt_bbsEncryptEncoded (d : ℕ → F.Desc) (n : ℕ)
    {keysA keysB : List Bool × List Bool}
    (hA : keysA ∈ (ProbComp.eval (bbsKeyGen F d n)).support)
    (hB : keysB ∈ (ProbComp.eval (bbsKeyGen F d n)).support)
    (m : F.Carrier (d n)) {ct : List Bool}
    (hct : ct ∈ (ProbComp.eval (bbsEncryptEncoded F d n keysA.1 (F.encode (d n) m))).support) :
    ((bbsReKeyGen F d n keysA.2 keysB.2).bind (fun rk => bbsReEncrypt F d n rk ct)).bind
        (bbsDecryptEncoded F d n keysB.2) =
      some (F.encode (d n) m) := by
  obtain ⟨r, hrne, b, hb1, hbq, hbne, hskB, hre⟩ :=
    bbsReEncrypt_bbsEncryptEncoded d n hA hB m hct
  rw [hre, Option.bind_some, hskB]
  exact bbsDecryptEncoded_of_bbsEnc F d n hb1 hbq hbne m hrne

/-- Single-bit `BBS` decryption recovers directly encrypted bits. -/
theorem bbsDecryptBit_bbsEncryptBit (d : ℕ → F.Desc) (n : ℕ)
    {keys : List Bool × List Bool} (hkeys : keys ∈ (ProbComp.eval (bbsKeyGen F d n)).support)
    (b : Bool) {ct : List Bool}
    (hct : ct ∈ (ProbComp.eval (bbsEncryptBit F d n keys.1 b)).support) :
    bbsDecryptBit F d n keys.2 ct = some b :=
  decryptBitOpt_of_eq_bit F.toPrimeOrderGroupFamily (d n) <|
    bbsDecryptEncoded_bbsEncryptEncoded d n hkeys (F.bitElement (d n) b)
      (by simpa only [bbsEncryptBit, F.encodeBit_eq_encode_bitElement] using hct)

/-- Single-bit `BBS` decryption recovers a re-encrypted ciphertext bit under `keysB.2`. -/
theorem bbsDecryptBit_bbsReEncrypt_bbsEncryptBit (d : ℕ → F.Desc) (n : ℕ)
    {keysA keysB : List Bool × List Bool}
    (hA : keysA ∈ (ProbComp.eval (bbsKeyGen F d n)).support)
    (hB : keysB ∈ (ProbComp.eval (bbsKeyGen F d n)).support)
    (b : Bool) {ct : List Bool}
    (hct : ct ∈ (ProbComp.eval (bbsEncryptBit F d n keysA.1 b)).support) :
    ((bbsReKeyGen F d n keysA.2 keysB.2).bind (fun rk => bbsReEncrypt F d n rk ct)).bind
        (bbsDecryptBit F d n keysB.2) = some b := by
  obtain ⟨r, hrne, bSk, hb1, hbq, hbne, hskB, hre⟩ :=
    bbsReEncrypt_bbsEncryptEncoded d n hA hB (F.bitElement (d n) b)
      (by simpa only [bbsEncryptBit, F.encodeBit_eq_encode_bitElement] using hct)
  rw [hre, Option.bind_some]
  exact decryptBitOpt_of_eq_bit F.toPrimeOrderGroupFamily (d n) <|
    hskB ▸ bbsDecryptEncoded_of_bbsEnc F d n hb1 hbq hbne (F.bitElement (d n) b) hrne

/-- Multi-bit `BBS` decryption correctness on direct ciphertexts. -/
theorem bbsWordDecrypt_bbsWordEncrypt (d : ℕ → F.Desc) (n : ℕ)
    {keys : List Bool × List Bool} (hkeys : keys ∈ (ProbComp.eval (bbsKeyGen F d n)).support)
    (bits : List Bool) {ct : List Bool}
    (hct : ct ∈ (ProbComp.eval (bbsWordEncrypt F d n keys.1 bits)).support) :
    bbsWordDecrypt F d n keys.2 ct = some bits := by
  obtain ⟨a, ha1, haq, _, _, hsk⟩ := bbsKeyGen_spec d n hkeys
  have ha0 : 0 < a := by omega
  refine bitwiseDecryptOpt_bitwiseEncrypt
    (keyOk := fun sk => decide (0 < ofBits sk ∧ ofBits sk < F.order (d n)) &&
      (encNat (ofBits sk) == sk)) ?_ (fun b _ h => bbsDecryptBit_bbsEncryptBit d n hkeys b h)
    bits hct
  simp only [hsk, ofBits_encNat, ha0, haq, and_self, decide_true, beq_self_eq_true, Bool.and_self]

/-- Multi-bit `BBS` decryption correctness after proxy re-encryption from `keysA` to `keysB`. -/
theorem bbsWordDecrypt_bbsWordReEncrypt_bbsWordEncrypt (d : ℕ → F.Desc) (n : ℕ)
    {keysA keysB : List Bool × List Bool}
    (hA : keysA ∈ (ProbComp.eval (bbsKeyGen F d n)).support)
    (hB : keysB ∈ (ProbComp.eval (bbsKeyGen F d n)).support)
    (bits : List Bool) {ct : List Bool}
    (hct : ct ∈ (ProbComp.eval (bbsWordEncrypt F d n keysA.1 bits)).support) :
    ((bbsReKeyGen F d n keysA.2 keysB.2).bind (fun rk => bbsWordReEncrypt F d n rk ct)).bind
        (bbsWordDecrypt F d n keysB.2) = some bits := by
  obtain ⟨a, _, _, hane, _, hskA⟩ := bbsKeyGen_spec d n hA
  obtain ⟨b, hb1, hbq, hbne, _, hskB⟩ := bbsKeyGen_spec d n hB
  obtain ⟨a', b', _, _, _, _, hskA', hskB', hrk⟩ := bbsReKeyGen_spec d n hA hB
  have haeq : a' = a := encNat.injective (hskA'.symm.trans hskA)
  have hbeq : b' = b := encNat.injective (hskB'.symm.trans hskB)
  have hb0 : 0 < b := by omega
  obtain ⟨hrkPos, hrkLt⟩ := bbsRk_val_bounds (F.prime_order (d n)) hane hbne
  rw [hrk, haeq, hbeq, Option.bind_some]
  refine bitwiseDecryptOpt_bitwiseReEncryptOpt_bitwiseEncrypt
    (rkOk := fun rk => decide (0 < ofBits rk ∧ ofBits rk < F.order (d n)) &&
      (encNat (ofBits rk) == rk))
    (skOk := fun sk => decide (0 < ofBits sk ∧ ofBits sk < F.order (d n)) &&
      (encNat (ofBits sk) == sk)) ?_ ?_ ?_ bits hct
  · simp only [ofBits_encNat, hrkPos, hrkLt, and_self, decide_true, beq_self_eq_true, Bool.and_self]
  · simp only [hskB, ofBits_encNat, hb0, hbq, and_self, decide_true, beq_self_eq_true,
      Bool.and_self]
  · intro bit ctBit hctBit
    have hstep := bbsDecryptBit_bbsReEncrypt_bbsEncryptBit d n hA hB bit hctBit
    rw [hrk, haeq, hbeq, Option.bind_some] at hstep
    cases hre : bbsReEncrypt F d n _ ctBit with
    | none =>
      rw [hre, Option.bind_none] at hstep
      cases hstep
    | some ctBit' =>
      rw [hre, Option.bind_some] at hstep
      exact ⟨ctBit', rfl, hstep⟩

/-! #### Inline boundary and mutation-killing witnesses for `BBS` -/

private example (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc) (n : ℕ)
    (skA skB : List Bool)
    (hbad : ofBits skA = 0 ∨ F.order (d n) ≤ ofBits skA ∨ encNat (ofBits skA) ≠ skA ∨
      ofBits skB = 0 ∨ F.order (d n) ≤ ofBits skB ∨ encNat (ofBits skB) ≠ skB) :
    bbsReKeyGen F d n skA skB = none := by
  rcases hbad with h | h | h | h | h | h <;>
    simp_all [bbsReKeyGen, Nat.not_lt.mpr, encNat_apply]

private example (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc) (n : ℕ)
    (pk m : List Bool)
    (hbad : encProd F.encDesc encBits (d n, dropDelimited pk) ≠ pk ∨
      F.isElem (d n, dropDelimited pk) = false ∨ dropDelimited pk = F.encode (d n) 0 ∨
      F.isElem (d n, m) = false) :
    bbsEncryptEncoded F d n pk m = pure [] := by
  rcases hbad with h | h | h | h <;>
    simp_all [bbsEncryptEncoded, encProd_apply, encBits_apply]

private example (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc) (n : ℕ)
    (u m : F.Carrier (d n)) :
    let pk := encProd F.encDesc encBits (d n, F.encode (d n) u)
    encProd encBits encBits (F.encode (d n) 0, F.encode (d n) m) ∉
      (ProbComp.eval (bbsEncryptEncoded F d n pk (F.encode (d n) m))).support := by
  intro pk hmem
  by_cases hu : u = 0
  · subst hu
    simp only [bbsEncryptEncoded, pk, dropDelimited_encProd_encBits, bne_self_eq_false,
      Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte, ProbComp.eval_pure,
      PMF.mem_support_pure_iff] at hmem
    have : (delimit (F.encode (d n) 0) ++ F.encode (d n) m).length = 0 := by
      simpa [encProd_apply, encBits_apply] using congrArg List.length hmem
    simp only [List.length_append, length_delimit] at this
    omega
  · obtain ⟨α, rfl⟩ := F.smul_generator_surjective (d n) u
    have hα : α ≠ 0 := fun h0 => hu (by simp [h0])
    have hα' : ((α.val : ℕ) : ZMod (F.order (d n))) ≠ 0 := by
      simpa [ZMod.natCast_zmod_val] using hα
    have hpkEq : pk = encProd F.encDesc encBits
        (d n, F.encode (d n) (((α.val : ℕ) : ZMod (F.order (d n))) • F.generator (d n))) := by
      simp [pk]
    rw [hpkEq] at hmem
    obtain ⟨r, hr, heq⟩ := (mem_support_bbsEncryptEncoded_iff d n hα' m _).mp hmem
    have hc1 := congrArg undelimit heq
    simp only [undelimit_encProd_encBits, BBS.enc] at hc1
    have h0 := F.encode_injective (d n) hc1
    rw [smul_smul] at h0
    exact smul_ne_zero
      (mul_ne_zero (F.natCast_ne_zero_of_mem_sampleNonzeroExp n (d n) hr) hα')
      (F.generator_ne_zero (d n)) h0.symm

private example (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc) (n : ℕ)
    (rk ct : List Bool)
    (hbad : ofBits rk = 0 ∨ F.order (d n) ≤ ofBits rk ∨ encNat (ofBits rk) ≠ rk ∨
      encProd encBits encBits (undelimit ct, dropDelimited ct) ≠ ct ∨
      F.isElem (d n, undelimit ct) = false ∨ undelimit ct = F.encode (d n) 0 ∨
      F.isElem (d n, dropDelimited ct) = false) :
    bbsReEncrypt F d n rk ct = none := by
  rcases hbad with h | h | h | h | h | h | h <;>
    simp_all [bbsReEncrypt, Nat.not_lt.mpr, encNat_apply, encProd_apply, encBits_apply]

private example (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc) (n : ℕ)
    (sk ct : List Bool)
    (hbad : ofBits sk = 0 ∨ F.order (d n) ≤ ofBits sk ∨ encNat (ofBits sk) ≠ sk ∨
      encProd encBits encBits (undelimit ct, dropDelimited ct) ≠ ct ∨
      F.isElem (d n, undelimit ct) = false ∨ undelimit ct = F.encode (d n) 0 ∨
      F.isElem (d n, dropDelimited ct) = false) :
    bbsDecryptEncoded F d n sk ct = none ∧ bbsDecryptBit F d n sk ct = none := by
  have hdec : bbsDecryptEncoded F d n sk ct = none := by
    rcases hbad with h | h | h | h | h | h | h <;>
      simp_all [bbsDecryptEncoded, Nat.not_lt.mpr, encNat_apply, encProd_apply, encBits_apply]
  exact ⟨hdec, by simp [bbsDecryptBit, hdec]⟩

private example (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc) (n : ℕ)
    (k ct : List Bool)
    (hbad : ofBits k = 0 ∨ F.order (d n) ≤ ofBits k ∨ encNat (ofBits k) ≠ k ∨
      encList encBits (frames ct) ≠ ct) :
    bbsWordReEncrypt F d n k ct = none ∧ bbsWordDecrypt F d n k ct = none := by
  rcases hbad with h | h | h | h <;>
    simp_all [bbsWordReEncrypt, bbsWordDecrypt, Nat.not_lt.mpr, encNat_apply]

private example (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc) (n : ℕ)
    (k : List Bool) :
    bbsWordReEncrypt F d n k (encList encBits [[]]) = none ∧
      bbsWordDecrypt F d n k (encList encBits [[]]) = none := by
  have hre : bbsReEncrypt F d n k [] = none := by
    simp [bbsReEncrypt, encProd_apply, encBits_apply, delimit]
  have hdec : bbsDecryptBit F d n k [] = none := by
    have : bbsDecryptEncoded F d n k [] = none := by
      simp [bbsDecryptEncoded, encProd_apply, encBits_apply, delimit]
    simp [bbsDecryptBit, this]
  have hfr : frames (encList encBits [[]]) = [[]] := by rw [frames_encList]; rfl
  constructor
  · simp only [bbsWordReEncrypt, hfr, List.map_cons, List.map_nil, hre,
      List.all_cons, Option.isSome_none, Bool.false_and, Bool.false_eq_true, ↓reduceIte, ite_self]
  · simp only [bbsWordDecrypt, hfr, List.map_cons, List.map_nil, hdec,
      List.all_cons, Option.isSome_none, Bool.false_and, Bool.false_eq_true, ↓reduceIte, ite_self]

private example (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc) (n : ℕ)
    (sk ct w : List Bool) (hdec : bbsDecryptEncoded F d n sk ct = some w)
    (h0 : w ≠ F.encodeBit (d n) false) (h1 : w ≠ F.encodeBit (d n) true) :
    bbsDecryptBit F d n sk ct = none := by
  simp only [bbsDecryptBit, hdec, beq_false_of_ne h0, beq_false_of_ne h1, Bool.false_eq_true,
    ↓reduceIte]

end BBS

/-! ### Unidirectional Ateniese-Fu-Green-Hohenberger (`AFGH`) word-level scheme -/

namespace AFGH

/-- A `DecodablePairingGroupFamily` whose target group `GT` also admits a canonical
polynomial-time recognizable decoder, enabling canonical subgroup validation on both source-group
(level-2) and target-group (level-1) `AFGH` ciphertexts. -/
structure TargetDecodablePairing extends DecodablePairingGroupFamily where
  /-- Decode a bit string as an element of `GT.Carrier d`, returning `none` if the word is not
  the canonical encoding of any target-group element. -/
  decodeT : ∀ d : G₀.Desc, List Bool → Option (GT.Carrier d)
  /-- Decoding the encoding of any target-group element recovers it. -/
  decodeT_encode : ∀ (d : G₀.Desc) (x : GT.Carrier d), decodeT d (GT.encode d x) = some x
  /-- `decodeT` rejects non-canonical encodings. -/
  encodeT_eq_of_decodeT_eq_some :
    ∀ {d : G₀.Desc} {w : List Bool} {x : GT.Carrier d}, decodeT d w = some x → w = GT.encode d x
  /-- Testing membership in `Set.range (GT.encode d)` is computable in polynomial time. -/
  computableInPolyTime_isElemT :
    ComputableInPolyTime (fun p : G₀.Desc × List Bool => (decodeT p.1 p.2).isSome)
      (encProd G₀.encDesc encBits) encBool

/-- View the target group `P.GT` of a `TargetDecodablePairing` as a
`DecodablePrimeOrderGroupFamily`. -/
@[expose] def TargetDecodablePairing.toDecodableGT (P : TargetDecodablePairing) :
    DecodablePrimeOrderGroupFamily where
  toPrimeOrderGroupFamily := P.GT.toFamily
  decode := P.decodeT
  decode_encode := P.decodeT_encode
  encode_eq_of_decode_eq_some := P.encodeT_eq_of_decodeT_eq_some
  computableInPolyTime_isElem := P.computableInPolyTime_isElemT

private theorem isElemT_encode (P : TargetDecodablePairing) (d : P.G₀.Desc)
    (x : P.GT.Carrier d) : P.toDecodableGT.isElem (d, P.GT.encode d x) = true :=
  P.toDecodableGT.isElem_encode d x

private theorem afghG0_smul_valid (P : TargetDecodablePairing) (d : P.G₀.Desc)
    {α : ZMod (P.G₀.order d)} (hα : α ≠ 0) :
    P.isElem₀ (d, P.G₀.encode d (α • P.G₀.generator d)) = true ∧
      (P.G₀.encode d (α • P.G₀.generator d) != P.G₀.encode d 0) = true :=
  ⟨P.toDecodableG₀.isElem_encode d _,
    encode_smul_generator_bne_zero P.G₀ d hα⟩

variable (P : TargetDecodablePairing)

/-- Word-level `AFGH` key generation: samples nonzero `a` and outputs `(encProd P.G₀.encDesc encBits
(d n, encode (a • g₀)), encNat a)`. -/
noncomputable abbrev afghKeyGen (d : ℕ → P.G₀.Desc) (n : ℕ) :
    ProbComp (List Bool × List Bool) :=
  BBS.bbsKeyGen P.toDecodableG₀ d n

/-- Word-level `AFGH` re-encryption key from `skA` to `skB`: validates that both secret keys are
canonical nonzero scalars below `P.G₀.order (d n)`, and outputs
`some (P.G₀.encode (d n) ((a⁻¹ * b) • g₀))` (or `none` on invalid scalars). This models
interactive delegation taking both secret keys `(skA, skB)` rather than non-interactive `a⁻¹ • pkB`
delegation from `(skA, pkB)`. -/
@[expose] def afghReKeyGen (d : ℕ → P.G₀.Desc) (n : ℕ) (skA skB : List Bool) : Option (List Bool) :=
  let desc := d n
  let q := P.G₀.order desc
  let a := ofBits skA
  let b := ofBits skB
  if (decide (0 < a ∧ a < q) && (encNat a == skA)) &&
      (decide (0 < b ∧ b < q) && (encNat b == skB)) then
    let k := BinaryGcd.modInv a q * b % q
    some (P.G₀.smul (desc, k, P.G₀.encode desc (P.G₀.generator desc)))
  else none

/-- Word-level `AFGH` level-1 encryption of an encoded target-group element `m` under `pk`:
validates canonical `G₀` public-key framing, subgroup membership, and non-identity, then delegates
to `BBS.bbsEncryptEncoded P.toDecodableGT` under the derived target-group public key `e(pk, g₀)`
(failing closed to `pure []` on invalid inputs). -/
@[expose] noncomputable def afghEncrypt₁Encoded (d : ℕ → P.G₀.Desc) (n : ℕ)
    (pk m : List Bool) : ProbComp (List Bool) :=
  let desc := d n
  let u := dropDelimited pk
  if (encProd P.G₀.encDesc encBits (desc, u) == pk) &&
      P.isElem₀ (desc, u) && (u != P.G₀.encode desc 0) then
    BBS.bbsEncryptEncoded P.toDecodableGT d n
      (encProd P.G₀.encDesc encBits
        (desc, P.pairEncoded (desc, u, P.G₀.encode desc (P.G₀.generator desc)))) m
  else pure []

/-- Word-level `AFGH` level-1 decryption under `sk`: validated `BBS` decryption in `P.GT`. -/
abbrev afghDecrypt₁Encoded (d : ℕ → P.G₀.Desc) (n : ℕ) (sk ct : List Bool) :
    Option (List Bool) :=
  BBS.bbsDecryptEncoded P.toDecodableGT d n sk ct

/-- Word-level `AFGH` level-2 encryption of an encoded target-group element `m` under `pk`:
validates canonical `G₀` public-key framing, subgroup membership, and non-identity plus `GT`
membership of `m`, samples nonzero `r ← P.G₀.sampleNonzeroExp`, and outputs `(r • pkElem, m + r •
gT)` (failing closed to `pure []` on invalid inputs). -/
@[expose] noncomputable def afghEncrypt₂Encoded (d : ℕ → P.G₀.Desc) (n : ℕ)
    (pk m : List Bool) : ProbComp (List Bool) :=
  let desc := d n
  let u := dropDelimited pk
  if (encProd P.G₀.encDesc encBits (desc, u) == pk) &&
      P.isElem₀ (desc, u) && (u != P.G₀.encode desc 0) &&
      P.toDecodableGT.isElem (desc, m) then do
    let r ← P.G₀.sampleNonzeroExp n desc
    let c₁ := P.G₀.smul (desc, r, u)
    let c₂ := P.GT.toFamily.add
      (desc, m, P.GT.toFamily.smul (desc, r, P.GT.toFamily.encode desc (P.GT.generator desc)))
    return encProd encBits encBits (c₁, c₂)
  else pure []

/-- Word-level `AFGH` re-encryption from level-2 to level-1: validates canonical non-identity `G₀`
re-key `rk`, canonical `encProd` framing on `ct`, canonical non-identity `G₀` component `c₁`, and
canonical `GT` component `c₂`, then returns `some (encProd (pair c₁ rk, c₂))`, or `none`. -/
@[expose] def afghReEncrypt (d : ℕ → P.G₀.Desc) (n : ℕ) (rk ct : List Bool) : Option (List Bool) :=
  let desc := d n
  let c₁ := undelimit ct
  let c₂ := dropDelimited ct
  if (P.isElem₀ (desc, rk) && (rk != P.G₀.encode desc 0)) &&
      (encProd encBits encBits (c₁, c₂) == ct) &&
      P.isElem₀ (desc, c₁) && (c₁ != P.G₀.encode desc 0) &&
      P.toDecodableGT.isElem (desc, c₂) then
    some (encProd encBits encBits (P.pairEncoded (desc, c₁, rk), c₂))
  else none

/-- Collusion weak key `b⁻¹ • rk = a⁻¹ • g₀` recovered by proxy + delegatee `skB`, validating
canonical nonzero scalar `skB` and canonical non-identity `G₀` re-key `rk`. -/
@[expose] def afghColludeWeakKey (d : ℕ → P.G₀.Desc) (n : ℕ) (skB rk : List Bool) :
    Option (List Bool) :=
  let desc := d n
  let q := P.G₀.order desc
  let b := ofBits skB
  if (decide (0 < b ∧ b < q) && (encNat b == skB)) &&
      (P.isElem₀ (desc, rk) && (rk != P.G₀.encode desc 0)) then
    some (P.G₀.smul (desc, BinaryGcd.modInv b q, rk))
  else none

/-- Weak level-2 decryption using `w = a⁻¹ • g₀`: validates canonical non-identity `G₀` weak key
`w`, canonical `encProd` framing on `ct`, canonical non-identity `G₀` component `c₁`, and canonical
`GT` component `c₂`, then returns `some (c₂ - pair c₁ w)`, or `none`. -/
@[expose] def afghDecrypt₂WeakEncoded (d : ℕ → P.G₀.Desc) (n : ℕ) (w ct : List Bool) :
    Option (List Bool) :=
  let desc := d n
  let c₁ := undelimit ct
  let c₂ := dropDelimited ct
  if (P.isElem₀ (desc, w) && (w != P.G₀.encode desc 0)) &&
      (encProd encBits encBits (c₁, c₂) == ct) &&
      P.isElem₀ (desc, c₁) && (c₁ != P.G₀.encode desc 0) &&
      P.toDecodableGT.isElem (desc, c₂) then
    some (P.GT.toFamily.wordSub desc c₂ (P.pairEncoded (desc, c₁, w)))
  else none

/-- Honest level-2 decryption under `sk = encNat a`: validates canonical nonzero scalar `sk`,
canonical `encProd` framing on `ct`, canonical non-identity `G₀` component `c₁`, and canonical
`GT` component `c₂`, then returns `some (c₂ - a⁻¹ • pair c₁ g₀)`, or `none`. -/
@[expose] def afghDecrypt₂Encoded (d : ℕ → P.G₀.Desc) (n : ℕ) (sk ct : List Bool) :
    Option (List Bool) :=
  let desc := d n
  let q := P.G₀.order desc
  let a := ofBits sk
  let c₁ := undelimit ct
  let c₂ := dropDelimited ct
  if (decide (0 < a ∧ a < q) && (encNat a == sk)) &&
      (encProd encBits encBits (c₁, c₂) == ct) &&
      P.isElem₀ (desc, c₁) && (c₁ != P.G₀.encode desc 0) &&
      P.toDecodableGT.isElem (desc, c₂) then
    let invA := BinaryGcd.modInv a q
    let p := P.pairEncoded (desc, c₁, P.G₀.encode desc (P.G₀.generator desc))
    some (P.GT.toFamily.wordSub desc c₂ (P.GT.toFamily.smul (desc, invA, p)))
  else none

/-- Single-bit `AFGH` level-1 encryption (`false ↦ 0`, `true ↦ gT`). -/
@[expose] noncomputable def afghEncryptBit₁ (d : ℕ → P.G₀.Desc) (n : ℕ) (pk : List Bool)
    (b : Bool) : ProbComp (List Bool) :=
  afghEncrypt₁Encoded P d n pk (P.GT.toFamily.encodeBit (d n) b)

/-- Single-bit `AFGH` level-2 encryption (`false ↦ 0`, `true ↦ gT`). -/
@[expose] noncomputable def afghEncryptBit₂ (d : ℕ → P.G₀.Desc) (n : ℕ) (pk : List Bool)
    (b : Bool) : ProbComp (List Bool) :=
  afghEncrypt₂Encoded P d n pk (P.GT.toFamily.encodeBit (d n) b)

/-- Single-bit `AFGH` level-1 decryption. -/
abbrev afghDecryptBit₁ (d : ℕ → P.G₀.Desc) (n : ℕ) (sk ct : List Bool) : Option Bool :=
  BBS.bbsDecryptBit P.toDecodableGT d n sk ct

/-- Single-bit `AFGH` level-2 decryption: returns `some false` on `encodeBit false`, `some true` on
`encodeBit true`, and `none` on decryption rejection or any other target-group element. -/
@[expose] def afghDecryptBit₂ (d : ℕ → P.G₀.Desc) (n : ℕ) (sk ct : List Bool) : Option Bool :=
  match afghDecrypt₂Encoded P d n sk ct with
  | none => none
  | some w =>
    if w == P.GT.toFamily.encodeBit (d n) false then some false
    else if w == P.GT.toFamily.encodeBit (d n) true then some true
    else none

/-- Multi-bit `AFGH` level-1 encryption. -/
noncomputable abbrev afghWordEncrypt₁ (d : ℕ → P.G₀.Desc) :
    ℕ → List Bool → List Bool → ProbComp (List Bool) :=
  bitwiseEncrypt (afghEncryptBit₁ P d)

/-- Multi-bit `AFGH` level-2 encryption. -/
noncomputable abbrev afghWordEncrypt₂ (d : ℕ → P.G₀.Desc) :
    ℕ → List Bool → List Bool → ProbComp (List Bool) :=
  bitwiseEncrypt (afghEncryptBit₂ P d)

/-- Multi-bit `AFGH` re-encryption across canonically framed level-2 bit ciphertexts, validating
`rk`, canonical `encList encBits` framing, and every component bit ciphertext. -/
@[expose] def afghWordReEncrypt (d : ℕ → P.G₀.Desc) (n : ℕ) (rk ct : List Bool) :
    Option (List Bool) :=
  let desc := d n
  let fs := frames ct
  if (P.isElem₀ (desc, rk) && (rk != P.G₀.encode desc 0)) && (encList encBits fs == ct) then
    let outs := fs.map (afghReEncrypt P d n rk)
    if outs.all Option.isSome then
      some (encList encBits (outs.map fun o => o.getD []))
    else none
  else none

/-- Multi-bit `AFGH` level-1 decryption. -/
abbrev afghWordDecrypt₁ (d : ℕ → P.G₀.Desc) (n : ℕ) (sk ct : List Bool) : Option (List Bool) :=
  BBS.bbsWordDecrypt P.toDecodableGT d n sk ct

/-- Multi-bit `AFGH` level-2 decryption across canonically framed bit ciphertexts, validating `sk`,
canonical `encList encBits` framing, and every component bit ciphertext. -/
@[expose] def afghWordDecrypt₂ (d : ℕ → P.G₀.Desc) (n : ℕ) (sk ct : List Bool) :
    Option (List Bool) :=
  let q := P.G₀.order (d n)
  let a := ofBits sk
  let fs := frames ct
  if (decide (0 < a ∧ a < q) && (encNat a == sk)) && (encList encBits fs == ct) then
    let outs := fs.map (afghDecryptBit₂ P d n sk)
    if outs.all Option.isSome then
      some (outs.map fun o => o.getD false)
    else none
  else none

/-- Fixed-party level-1 published-re-key bundle generator: samples honest target delegatee `keysB`
and one fixed corrupted delegator `keysC`, publishing framed
`encPreQuad (pkB, skC, pkC, rk_{C → B})` (with `undelimit pkBundle = pkB`) and keeping `skB`
secret. -/
@[expose] noncomputable def afghLevel1PreKeyGen (d : ℕ → P.G₀.Desc) (n : ℕ) :
    ProbComp (List Bool × List Bool) := do
  let keysB ← afghKeyGen P d n
  let keysC ← afghKeyGen P d n
  let rkCB := (afghReKeyGen P d n keysC.2 keysB.2).getD []
  return (encPreQuad (keysB.1, keysC.2, keysC.1, rkCB), keysB.2)

/-- Level-1 encryption under `afghLevel1PreKeyGen`'s public bundle. -/
@[expose] noncomputable def afghLevel1PreEncryptEncoded (d : ℕ → P.G₀.Desc) (n : ℕ)
    (pkBundle m : List Bool) : ProbComp (List Bool) :=
  afghEncrypt₁Encoded P d n (undelimit pkBundle) m

/-- Single-bit level-1 encryption under `afghLevel1PreKeyGen`'s public bundle. -/
@[expose] noncomputable def afghLevel1PreEncryptBit (d : ℕ → P.G₀.Desc) (n : ℕ)
    (pkBundle : List Bool) (b : Bool) : ProbComp (List Bool) :=
  afghEncryptBit₁ P d n (undelimit pkBundle) b

/-- Fixed two-party level-2 published-re-key bundle generator: samples delegator `keysA` and honest
delegatee `keysB`, publishing framed `encPreTriple (pkA, pkB, rk_{A → B})` (with
`undelimit pkBundle = pkA`) and keeping `(skA, skB)` secret. -/
@[expose] noncomputable def afghLevel2PreKeyGen (d : ℕ → P.G₀.Desc) (n : ℕ) :
    ProbComp (List Bool × List Bool) := do
  let keysA ← afghKeyGen P d n
  let keysB ← afghKeyGen P d n
  let rkAB := (afghReKeyGen P d n keysA.2 keysB.2).getD []
  return (encPreTriple (keysA.1, keysB.1, rkAB),
    encProd encBits encBits (keysA.2, keysB.2))

/-- Level-2 encryption under `afghLevel2PreKeyGen`'s public bundle. -/
@[expose] noncomputable def afghLevel2PreEncryptEncoded (d : ℕ → P.G₀.Desc) (n : ℕ)
    (pkBundle m : List Bool) : ProbComp (List Bool) :=
  afghEncrypt₂Encoded P d n (undelimit pkBundle) m

/-- Single-bit level-2 encryption under `afghLevel2PreKeyGen`'s public bundle. -/
@[expose] noncomputable def afghLevel2PreEncryptBit (d : ℕ → P.G₀.Desc) (n : ℕ)
    (pkBundle : List Bool) (b : Bool) : ProbComp (List Bool) :=
  afghEncryptBit₂ P d n (undelimit pkBundle) b

variable {P}

/-- `afghReKeyGen` is computable in polynomial time whenever `d` is. -/
theorem computableInPolyTime_afghReKeyGen {d : ℕ → P.G₀.Desc}
    (hd : ComputableInPolyTime d encUnary P.G₀.encDesc) :
    ComputableInPolyTime (fun x : ℕ × List Bool × List Bool => afghReKeyGen P d x.1 x.2.1 x.2.2)
      (encKeyedInput encBits) (encSilentOption encBits) :=
  ComputableInPolyTime.ite (by realize_ppt [encKeyedInput])
    (by realize_ppt [encKeyedInput]) (ComputableInPolyTime.const none)

/-- `afghEncrypt₁Encoded` is uniformly strict PPT whenever `d` is. -/
theorem isPPTOn_afghEncrypt₁Encoded {d : ℕ → P.G₀.Desc}
    (hd : ComputableInPolyTime d encUnary P.G₀.encDesc) :
    IsPPTOn (encKeyedInput encBits) encBits
      (fun x : ℕ × List Bool × List Bool => afghEncrypt₁Encoded P d x.1 x.2.1 x.2.2) := by
  have hbbs := BBS.isPPTOn_bbsEncryptEncoded (F := P.toDecodableGT) hd
  dsimp only [encKeyedInput] at hbbs
  exact IsPPTOn.ite (by realize_ppt [encKeyedInput])
    (by dsimp only [encKeyedInput]; realize_ppt)
    (ComputableInPolyTime.const []).isPPTOn

/-- `afghEncrypt₂Encoded` is uniformly strict PPT whenever `d` is. -/
theorem isPPTOn_afghEncrypt₂Encoded {d : ℕ → P.G₀.Desc}
    (hd : ComputableInPolyTime d encUnary P.G₀.encDesc) :
    IsPPTOn (encKeyedInput encBits) encBits
      (fun x : ℕ × List Bool × List Bool => afghEncrypt₂Encoded P d x.1 x.2.1 x.2.2) :=
  isPPTOn_elGamalMaskEncrypt P.toDecodableG₀ P.GT P.toDecodableGT.isElem
    P.computableInPolyTime_isElemT hd

/-- `afghReEncrypt` is computable in polynomial time whenever `d` is. -/
theorem computableInPolyTime_afghReEncrypt {d : ℕ → P.G₀.Desc}
    (hd : ComputableInPolyTime d encUnary P.G₀.encDesc) :
    ComputableInPolyTime
      (fun x : ℕ × List Bool × List Bool => afghReEncrypt P d x.1 x.2.1 x.2.2)
      (encKeyedInput encBits) (encSilentOption encBits) :=
  ComputableInPolyTime.ite (by realize_ppt [encKeyedInput])
    (by realize_ppt [encKeyedInput]) (ComputableInPolyTime.const none)

/-- `afghColludeWeakKey` is computable in polynomial time whenever `d` is. -/
theorem computableInPolyTime_afghColludeWeakKey {d : ℕ → P.G₀.Desc}
    (hd : ComputableInPolyTime d encUnary P.G₀.encDesc) :
    ComputableInPolyTime
      (fun x : ℕ × List Bool × List Bool => afghColludeWeakKey P d x.1 x.2.1 x.2.2)
      (encKeyedInput encBits) (encSilentOption encBits) :=
  ComputableInPolyTime.ite (by realize_ppt [encKeyedInput])
    (by realize_ppt [encKeyedInput]) (ComputableInPolyTime.const none)

/-- `afghDecrypt₂WeakEncoded` is computable in polynomial time whenever `d` is. -/
theorem computableInPolyTime_afghDecrypt₂WeakEncoded {d : ℕ → P.G₀.Desc}
    (hd : ComputableInPolyTime d encUnary P.G₀.encDesc) :
    ComputableInPolyTime
      (fun x : ℕ × List Bool × List Bool => afghDecrypt₂WeakEncoded P d x.1 x.2.1 x.2.2)
      (encKeyedInput encBits) (encSilentOption encBits) :=
  ComputableInPolyTime.ite (by realize_ppt [encKeyedInput])
    (by realize_ppt [encKeyedInput]) (ComputableInPolyTime.const none)

/-- `afghDecrypt₂Encoded` is computable in polynomial time whenever `d` is. -/
theorem computableInPolyTime_afghDecrypt₂Encoded {d : ℕ → P.G₀.Desc}
    (hd : ComputableInPolyTime d encUnary P.G₀.encDesc) :
    ComputableInPolyTime
      (fun x : ℕ × List Bool × List Bool => afghDecrypt₂Encoded P d x.1 x.2.1 x.2.2)
      (encKeyedInput encBits) (encSilentOption encBits) :=
  ComputableInPolyTime.ite (by realize_ppt [encKeyedInput])
    (by realize_ppt [encKeyedInput]) (ComputableInPolyTime.const none)

/-- `afghEncryptBit₁` is uniformly strict PPT whenever `d` is computable in polynomial time. -/
theorem isPPTOn_afghEncryptBit₁ {d : ℕ → P.G₀.Desc}
    (hd : ComputableInPolyTime d encUnary P.G₀.encDesc) :
    IsPPTOn (encKeyedInput encBool) encBits
      (fun x : ℕ × List Bool × Bool => afghEncryptBit₁ P d x.1 x.2.1 x.2.2) :=
  isPPTOn_bitOfEncoded (F := P.GT.toFamily) hd (isPPTOn_afghEncrypt₁Encoded hd)

/-- `afghEncryptBit₂` is uniformly strict PPT whenever `d` is computable in polynomial time. -/
theorem isPPTOn_afghEncryptBit₂ {d : ℕ → P.G₀.Desc}
    (hd : ComputableInPolyTime d encUnary P.G₀.encDesc) :
    IsPPTOn (encKeyedInput encBool) encBits
      (fun x : ℕ × List Bool × Bool => afghEncryptBit₂ P d x.1 x.2.1 x.2.2) :=
  isPPTOn_bitOfEncoded (F := P.GT.toFamily) hd (isPPTOn_afghEncrypt₂Encoded hd)

/-- `afghDecryptBit₂` is computable in polynomial time whenever `d` is. -/
theorem computableInPolyTime_afghDecryptBit₂ {d : ℕ → P.G₀.Desc}
    (hd : ComputableInPolyTime d encUnary P.G₀.encDesc) :
    ComputableInPolyTime
      (fun x : ℕ × List Bool × List Bool => afghDecryptBit₂ P d x.1 x.2.1 x.2.2)
      (encKeyedInput encBits) (encSilentOption encBool) :=
  computableInPolyTime_decBitOptOfEncoded (F := P.GT.toFamily) hd
    (computableInPolyTime_afghDecrypt₂Encoded hd)

/-- `afghWordEncrypt₁` is uniformly strict PPT whenever `d` is computable in polynomial time. -/
theorem isPPTOn_afghWordEncrypt₁ {d : ℕ → P.G₀.Desc}
    (hd : ComputableInPolyTime d encUnary P.G₀.encDesc) :
    IsPPTOn (encKeyedInput encBits) encBits
      (fun x : ℕ × List Bool × List Bool => afghWordEncrypt₁ P d x.1 x.2.1 x.2.2) :=
  isPPTOn_bitwiseEncrypt (isPPTOn_afghEncryptBit₁ hd)

/-- `afghWordEncrypt₂` is uniformly strict PPT whenever `d` is computable in polynomial time. -/
theorem isPPTOn_afghWordEncrypt₂ {d : ℕ → P.G₀.Desc}
    (hd : ComputableInPolyTime d encUnary P.G₀.encDesc) :
    IsPPTOn (encKeyedInput encBits) encBits
      (fun x : ℕ × List Bool × List Bool => afghWordEncrypt₂ P d x.1 x.2.1 x.2.2) :=
  isPPTOn_bitwiseEncrypt (isPPTOn_afghEncryptBit₂ hd)

/-- `afghWordReEncrypt` is computable in polynomial time whenever `d` is. -/
theorem computableInPolyTime_afghWordReEncrypt {d : ℕ → P.G₀.Desc}
    (hd : ComputableInPolyTime d encUnary P.G₀.encDesc) :
    ComputableInPolyTime
      (fun x : ℕ × List Bool × List Bool => afghWordReEncrypt P d x.1 x.2.1 x.2.2)
      (encKeyedInput encBits) (encSilentOption encBits) :=
  computableInPolyTime_keyedBitwiseOpt
    (keyOk := fun n rk => P.isElem₀ (d n, rk) && (rk != P.G₀.encode (d n) 0))
    (by realize_ppt [encKeyedInput])
    (computableInPolyTime_afghReEncrypt hd)
    (ComputableInPolyTime.id' (encIn := encList encBits)).encoding_comp

/-- `afghWordDecrypt₂` is computable in polynomial time whenever `d` is. -/
theorem computableInPolyTime_afghWordDecrypt₂ {d : ℕ → P.G₀.Desc}
    (hd : ComputableInPolyTime d encUnary P.G₀.encDesc) :
    ComputableInPolyTime
      (fun x : ℕ × List Bool × List Bool => afghWordDecrypt₂ P d x.1 x.2.1 x.2.2)
      (encKeyedInput encBits) (encSilentOption encBits) :=
  computableInPolyTime_keyedBitwiseOpt
    (keyOk := fun n sk =>
      decide (0 < ofBits sk ∧ ofBits sk < P.G₀.order (d n)) && (encNat (ofBits sk) == sk))
    (by
      dsimp only [encKeyedInput]
      fun_prop)
    (computableInPolyTime_afghDecryptBit₂ hd)
    ComputableInPolyTime.listToBits

/-- `afghLevel1PreKeyGen` is uniformly strict PPT whenever `d` is computable in polynomial time. -/
theorem isPPTOn_afghLevel1PreKeyGen {d : ℕ → P.G₀.Desc}
    (hd : ComputableInPolyTime d encUnary P.G₀.encDesc) :
    IsPPTOn encUnary (encProd encBits encBits) (afghLevel1PreKeyGen P d) := by
  have _ := BBS.isPPTOn_bbsKeyGen (F := P.toDecodableG₀) hd
  have hrk := computableInPolyTime_afghReKeyGen hd
  dsimp only [encKeyedInput] at hrk
  realize_ppt [afghLevel1PreKeyGen, afghKeyGen, encPreQuad]

/-- `afghLevel1PreEncryptBit` is uniformly strict PPT whenever `d` is computable in polynomial time.
-/
theorem isPPTOn_afghLevel1PreEncryptBit {d : ℕ → P.G₀.Desc}
    (hd : ComputableInPolyTime d encUnary P.G₀.encDesc) :
    IsPPTOn (encKeyedInput encBool) encBits
      (fun x : ℕ × List Bool × Bool => afghLevel1PreEncryptBit P d x.1 x.2.1 x.2.2) :=
  isPPTOn_preEncryptUndelimit (isPPTOn_afghEncryptBit₁ hd)

/-- `afghLevel2PreKeyGen` is uniformly strict PPT whenever `d` is computable in polynomial time. -/
theorem isPPTOn_afghLevel2PreKeyGen {d : ℕ → P.G₀.Desc}
    (hd : ComputableInPolyTime d encUnary P.G₀.encDesc) :
    IsPPTOn encUnary (encProd encBits encBits) (afghLevel2PreKeyGen P d) :=
  isPPTOn_preKeyBundle2 (BBS.isPPTOn_bbsKeyGen (F := P.toDecodableG₀) hd)
    (computableInPolyTime_afghReKeyGen hd)

/-- `afghLevel2PreEncryptBit` is uniformly strict PPT whenever `d` is computable in polynomial time.
-/
theorem isPPTOn_afghLevel2PreEncryptBit {d : ℕ → P.G₀.Desc}
    (hd : ComputableInPolyTime d encUnary P.G₀.encDesc) :
    IsPPTOn (encKeyedInput encBool) encBits
      (fun x : ℕ × List Bool × Bool => afghLevel2PreEncryptBit P d x.1 x.2.1 x.2.2) :=
  isPPTOn_preEncryptUndelimit (isPPTOn_afghEncryptBit₂ hd)

private theorem afghTargetPk_spec (hsym : P.G₁ = P.G₀.self) (d : P.G₀.Desc)
    (α : ZMod (P.G₀.order d)) :
    P.pairEncoded (d, P.G₀.encode d (α • P.G₀.generator d), P.G₀.encode d (P.G₀.generator d)) =
      P.GT.encode d (α • P.GT.generator d) := by
  simpa only [one_smul, mul_one] using P.pairEncoded_smul_smul_self hsym d α 1

private theorem afghReKeyGen_eq_some_encode (d : ℕ → P.G₀.Desc) (n : ℕ) {a b : ℕ}
    (ha1 : 1 ≤ a) (haq : a < P.G₀.order (d n)) (hb1 : 1 ≤ b) (hbq : b < P.G₀.order (d n)) :
    afghReKeyGen P d n (encNat a) (encNat b) =
      some (P.G₀.encode (d n)
        (((a : ZMod (P.G₀.order (d n)))⁻¹ * (b : ZMod (P.G₀.order (d n)))) •
          P.G₀.generator (d n))) := by
  have hinv := BinaryGcd.natCast_modInv_eq_inv_of_prime (P.G₀.prime_order (d n)) ha1 haq
  have ha0 : 0 < a := by omega
  have hb0 : 0 < b := by omega
  simp only [afghReKeyGen, ofBits_encNat, ha0, haq, hb0, hbq, and_self, decide_true,
    beq_self_eq_true, Bool.and_self, ↓reduceIte, P.G₀.smul_encode]
  congr 3
  push_cast [ZMod.natCast_mod, hinv]
  rfl

private theorem toDecodableGT_sampleNonzeroExp (P : TargetDecodablePairing) (n : ℕ)
    (d : P.G₀.Desc) :
    P.toDecodableGT.sampleNonzeroExp n d = P.G₀.sampleNonzeroExp n d := by
  simp only [PrimeOrderGroupFamily.sampleNonzeroExp, TargetDecodablePairing.toDecodableGT]

private theorem afghKeyGen_spec (d : ℕ → P.G₀.Desc) (n : ℕ) {keys : List Bool × List Bool}
    (hkeys : keys ∈ (ProbComp.eval (afghKeyGen P d n)).support) :
    ∃ a : ℕ, 1 ≤ a ∧ a < P.G₀.order (d n) ∧ (a : ZMod (P.G₀.order (d n))) ≠ 0 ∧
      keys.1 = encProd P.G₀.encDesc encBits
        (d n, P.G₀.encode (d n) ((a : ZMod (P.G₀.order (d n))) • P.G₀.generator (d n))) ∧
      keys.2 = encNat a := by
  supp_cases hkeys [afghKeyGen, BBS.bbsKeyGen, DecodablePairingGroupFamily.toDecodableG₀] with
    ⟨a, ha, rfl⟩
  obtain ⟨h1, hlt⟩ := P.G₀.mem_support_sampleNonzeroExp n (d n) ha
  exact ⟨a, h1, hlt, P.G₀.natCast_ne_zero_of_mem_sampleNonzeroExp n (d n) ha,
    by simp only [P.G₀.smul_encode]; rfl, rfl⟩

/-- Support characterization of `afghEncrypt₁Encoded` on an honest nonzero public key
`(d n, a • g₀)`. -/
private theorem mem_support_afghEncrypt₁Encoded_iff (hsym : P.G₁ = P.G₀.self)
    (d : ℕ → P.G₀.Desc) (n : ℕ) {a : ℕ} (hane : (a : ZMod (P.G₀.order (d n))) ≠ 0)
    (m : P.GT.Carrier (d n)) (ct : List Bool) :
    ct ∈ (ProbComp.eval (afghEncrypt₁Encoded P d n
        (encProd P.G₀.encDesc encBits
          (d n, P.G₀.encode (d n) ((a : ZMod (P.G₀.order (d n))) • P.G₀.generator (d n))))
        (P.GT.encode (d n) m))).support ↔
      ∃ r ∈ (ProbComp.eval (P.G₀.sampleNonzeroExp n (d n))).support,
        ct = encProd encBits encBits
          (P.GT.encode (d n)
            (BBS.enc (P.GT.generator (d n))
              ((a : ZMod (P.G₀.order (d n))) • P.GT.generator (d n)) m
              (r : ZMod (P.G₀.order (d n)))).1,
           P.GT.encode (d n)
            (BBS.enc (P.GT.generator (d n))
              ((a : ZMod (P.G₀.order (d n))) • P.GT.generator (d n)) m
              (r : ZMod (P.G₀.order (d n)))).2) := by
  obtain ⟨his, hne⟩ := afghG0_smul_valid P (d n) hane
  have hbbs := BBS.mem_support_bbsEncryptEncoded_iff (F := P.toDecodableGT) d n hane m ct
  rw [toDecodableGT_sampleNonzeroExp] at hbbs
  simp only [afghEncrypt₁Encoded, dropDelimited_encProd_encBits, beq_self_eq_true, his, hne,
    Bool.and_self, ↓reduceIte, afghTargetPk_spec hsym (d n) (a : ZMod (P.G₀.order (d n)))]
  exact hbbs

/-- **Word-level `AFGH` level-1 decryption correctness** for symmetric pairing `P`. -/
theorem afghDecrypt₁Encoded_afghEncrypt₁Encoded (hsym : P.G₁ = P.G₀.self) (d : ℕ → P.G₀.Desc)
    (n : ℕ) {keys : List Bool × List Bool}
    (hkeys : keys ∈ (ProbComp.eval (afghKeyGen P d n)).support)
    (m : P.GT.Carrier (d n)) {ct : List Bool}
    (hct : ct ∈ (ProbComp.eval (afghEncrypt₁Encoded P d n keys.1 (P.GT.encode (d n) m))).support) :
    afghDecrypt₁Encoded P d n keys.2 ct = some (P.GT.encode (d n) m) := by
  obtain ⟨a, ha1, haq, hane, hpk, hsk⟩ := afghKeyGen_spec d n hkeys
  rw [hpk] at hct
  obtain ⟨r, hr, rfl⟩ := (mem_support_afghEncrypt₁Encoded_iff hsym d n hane m ct).mp hct
  rw [hsk]
  exact BBS.bbsDecryptEncoded_of_bbsEnc P.toDecodableGT d n ha1 haq hane m
    (P.G₀.natCast_ne_zero_of_mem_sampleNonzeroExp n (d n) hr)

/-- Support characterization of `afghEncrypt₂Encoded` on an honest nonzero public key
`(d n, a • g₀)`. -/
private theorem mem_support_afghEncrypt₂Encoded_iff (d : ℕ → P.G₀.Desc) (n : ℕ)
    {a : ℕ} (hane : (a : ZMod (P.G₀.order (d n))) ≠ 0)
    (m : P.GT.Carrier (d n)) (ct : List Bool) :
    ct ∈ (ProbComp.eval (afghEncrypt₂Encoded P d n
        (encProd P.G₀.encDesc encBits
          (d n, P.G₀.encode (d n) ((a : ZMod (P.G₀.order (d n))) • P.G₀.generator (d n))))
        (P.GT.encode (d n) m))).support ↔
      ∃ r ∈ (ProbComp.eval (P.G₀.sampleNonzeroExp n (d n))).support,
        ct = encProd encBits encBits
          (P.G₀.encode (d n) ((r : ZMod (P.G₀.order (d n))) •
              ((a : ZMod (P.G₀.order (d n))) • P.G₀.generator (d n))),
           P.GT.encode (d n) (m + (r : ZMod (P.G₀.order (d n))) • P.GT.generator (d n))) := by
  obtain ⟨his₀, hne⟩ := afghG0_smul_valid P (d n) hane
  simp only [afghEncrypt₂Encoded, dropDelimited_encProd_encBits, beq_self_eq_true, his₀, hne,
    isElemT_encode, Bool.and_self, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.mem_support_bind_iff, PMF.mem_support_pure_iff, P.G₀.smul_encode,
    PrimeOrderGroupFamily.Companion.toFamily, P.GT.smul_encode, P.GT.add_encode, eq_comm (a := ct)]

/-- Output distribution of `afghEncrypt₁Encoded` on a valid nonzero public key
`(d n, P.G₀.encode (d n) (α • g₀))` and valid encoded target-group element `m`. -/
theorem eval_afghEncrypt₁Encoded (hsym : P.G₁ = P.G₀.self) (d : ℕ → P.G₀.Desc) (n : ℕ)
    {α : ZMod (P.G₀.order (d n))} (hα : α ≠ 0) {m : List Bool}
    (hm : m ∈ Set.range (P.GT.encode (d n))) :
    ProbComp.eval (afghEncrypt₁Encoded P d n
        (encProd P.G₀.encDesc encBits (d n, P.G₀.encode (d n) (α • P.G₀.generator (d n)))) m) =
      (ProbComp.eval (P.G₀.sampleNonzeroExp n (d n))).bind fun r =>
        PMF.pure (encProd encBits encBits
          (P.GT.encode (d n) ((α * (r : ZMod (P.G₀.order (d n)))) • P.GT.generator (d n)),
            P.GT.toFamily.add (d n, m,
              P.GT.encode (d n) ((r : ZMod (P.G₀.order (d n))) • P.GT.generator (d n))))) := by
  obtain ⟨his, hne⟩ := afghG0_smul_valid P (d n) hα
  have hbbs := BBS.eval_bbsEncryptEncoded (F := P.toDecodableGT) d n hα hm
  rw [toDecodableGT_sampleNonzeroExp] at hbbs
  simp only [afghEncrypt₁Encoded, dropDelimited_encProd_encBits, beq_self_eq_true, his, hne,
    Bool.and_self, ↓reduceIte, afghTargetPk_spec hsym (d n) α]
  exact hbbs

/-- Output distribution of `afghEncrypt₂Encoded` on a valid nonzero public key
`(d n, P.G₀.encode (d n) u)` and valid encoded target-group element `m`. -/
theorem eval_afghEncrypt₂Encoded (d : ℕ → P.G₀.Desc) (n : ℕ)
    {u : P.G₀.Carrier (d n)} (hu : u ≠ 0) {m : List Bool}
    (hm : m ∈ Set.range (P.GT.encode (d n))) :
    ProbComp.eval (afghEncrypt₂Encoded P d n
        (encProd P.G₀.encDesc encBits (d n, P.G₀.encode (d n) u)) m) =
      (ProbComp.eval (P.G₀.sampleNonzeroExp n (d n))).bind fun r =>
        PMF.pure (encProd encBits encBits
          (P.G₀.encode (d n) ((r : ZMod (P.G₀.order (d n))) • u),
            P.GT.toFamily.add (d n, m,
              P.GT.encode (d n) ((r : ZMod (P.G₀.order (d n))) • P.GT.generator (d n))))) := by
  have hne : (P.G₀.encode (d n) u != P.G₀.encode (d n) 0) = true :=
    bne_iff_ne.mpr <| (P.G₀.encode_injective (d n)).ne hu
  have his₀ : P.isElem₀ (d n, P.G₀.encode (d n) u) = true :=
    P.toDecodableG₀.isElem_encode (d n) u
  have hisT : P.toDecodableGT.isElem (d n, m) = true :=
    (P.toDecodableGT.isElem_eq_true_iff (d n) m).mpr hm
  simp only [afghEncrypt₂Encoded, dropDelimited_encProd_encBits, beq_self_eq_true, his₀, hne, hisT,
    Bool.and_self, ↓reduceIte, pmf_norm, P.G₀.smul_encode, PrimeOrderGroupFamily.Companion.toFamily,
    P.GT.smul_encode]

/-- Unpacking `undelimit` on `afghLevel1PreKeyGen` recovers the `afghKeyGen` public-key marginal. -/
theorem map_undelimit_afghLevel1PreKeyGen (d : ℕ → P.G₀.Desc) (n : ℕ) :
    (ProbComp.eval (afghLevel1PreKeyGen P d n)).map (undelimit ∘ Prod.fst) =
      (ProbComp.eval (afghKeyGen P d n)).map Prod.fst :=
  map_undelimit_twoKeyBundle
    (rest := fun kB kC => (encPreTriple (kC.2, kC.1, (afghReKeyGen P d n kC.2 kB.2).getD []), kB.2))

/-- Unpacking `undelimit` on `afghLevel2PreKeyGen` recovers the `afghKeyGen` public-key marginal. -/
theorem map_undelimit_afghLevel2PreKeyGen (d : ℕ → P.G₀.Desc) (n : ℕ) :
    (ProbComp.eval (afghLevel2PreKeyGen P d n)).map (undelimit ∘ Prod.fst) =
      (ProbComp.eval (afghKeyGen P d n)).map Prod.fst :=
  map_undelimit_twoKeyBundle
    (rest := fun kA kB =>
      (encProd encBits encBits (kB.1, (afghReKeyGen P d n kA.2 kB.2).getD []),
        encProd encBits encBits (kA.2, kB.2)))

/-- Unpacking `afghLevel1PreEncryptEncoded` on a 4-tuple bundle `(pkB, skC, pkC, rk)`. -/
theorem eval_afghLevel1PreEncryptEncoded_bundle (d : ℕ → P.G₀.Desc) (n : ℕ)
    (pkB skC pkC rk m : List Bool) :
    ProbComp.eval (afghLevel1PreEncryptEncoded P d n (encPreQuad (pkB, skC, pkC, rk)) m) =
      ProbComp.eval (afghEncrypt₁Encoded P d n pkB m) := by
  simp only [afghLevel1PreEncryptEncoded, undelimit_encProd, encBits_apply]

/-- Unpacking `afghLevel2PreEncryptEncoded` on a 3-tuple bundle `(pkA, pkB, rk)`. -/
theorem eval_afghLevel2PreEncryptEncoded_bundle (d : ℕ → P.G₀.Desc) (n : ℕ)
    (pkA pkB rk m : List Bool) :
    ProbComp.eval (afghLevel2PreEncryptEncoded P d n (encPreTriple (pkA, pkB, rk)) m) =
      ProbComp.eval (afghEncrypt₂Encoded P d n pkA m) := by
  simp only [afghLevel2PreEncryptEncoded, undelimit_encProd, encBits_apply]

/-- Public-bundle distribution of `afghLevel1PreKeyGen P d n` in `ZMod q` form. -/
theorem eval_afghLevel1PreKeyGen_fst (d : ℕ → P.G₀.Desc) (n : ℕ) :
    (ProbComp.eval (afghLevel1PreKeyGen P d n)).map Prod.fst =
      (ProbComp.eval (P.G₀.sampleNonzeroExp n (d n))).bind fun b =>
        (ProbComp.eval (P.G₀.sampleNonzeroExp n (d n))).bind fun c =>
          let pkB := encProd P.G₀.encDesc encBits
            (d n, P.G₀.encode (d n) ((b : ZMod (P.G₀.order (d n))) • P.G₀.generator (d n)))
          let pkC := encProd P.G₀.encDesc encBits
            (d n, P.G₀.encode (d n) ((c : ZMod (P.G₀.order (d n))) • P.G₀.generator (d n)))
          let rk := P.G₀.encode (d n)
            (((c : ZMod (P.G₀.order (d n)))⁻¹ * (b : ZMod (P.G₀.order (d n)))) •
              P.G₀.generator (d n))
          PMF.pure (encPreQuad (pkB, encNat c, pkC, rk)) := by
  simp only [afghLevel1PreKeyGen, afghKeyGen, BBS.bbsKeyGen,
    DecodablePairingGroupFamily.toDecodableG₀, pmf_norm, P.G₀.smul_encode]
  refine PMF.bind_congr_on_support _ _ _ fun b hb =>
    PMF.bind_congr_on_support _ _ _ fun c hc => ?_
  obtain ⟨hb1, hbq⟩ := P.G₀.mem_support_sampleNonzeroExp n (d n) hb
  obtain ⟨hc1, hcq⟩ := P.G₀.mem_support_sampleNonzeroExp n (d n) hc
  rw [afghReKeyGen_eq_some_encode d n hc1 hcq hb1 hbq, Option.getD_some]
  rfl

/-- Public-bundle distribution of `afghLevel2PreKeyGen P d n` in `ZMod q` form. -/
theorem eval_afghLevel2PreKeyGen_fst (d : ℕ → P.G₀.Desc) (n : ℕ) :
    (ProbComp.eval (afghLevel2PreKeyGen P d n)).map Prod.fst =
      (ProbComp.eval (P.G₀.sampleNonzeroExp n (d n))).bind fun a =>
        (ProbComp.eval (P.G₀.sampleNonzeroExp n (d n))).bind fun b =>
          let pkA := encProd P.G₀.encDesc encBits
            (d n, P.G₀.encode (d n) ((a : ZMod (P.G₀.order (d n))) • P.G₀.generator (d n)))
          let pkB := encProd P.G₀.encDesc encBits
            (d n, P.G₀.encode (d n) ((b : ZMod (P.G₀.order (d n))) • P.G₀.generator (d n)))
          let rk := P.G₀.encode (d n)
            (((a : ZMod (P.G₀.order (d n)))⁻¹ * (b : ZMod (P.G₀.order (d n)))) •
              P.G₀.generator (d n))
          PMF.pure (encPreTriple (pkA, pkB, rk)) := by
  simp only [afghLevel2PreKeyGen, afghKeyGen, BBS.bbsKeyGen,
    DecodablePairingGroupFamily.toDecodableG₀, pmf_norm, P.G₀.smul_encode]
  refine PMF.bind_congr_on_support _ _ _ fun a ha =>
    PMF.bind_congr_on_support _ _ _ fun b hb => ?_
  obtain ⟨ha1, haq⟩ := P.G₀.mem_support_sampleNonzeroExp n (d n) ha
  obtain ⟨hb1, hbq⟩ := P.G₀.mem_support_sampleNonzeroExp n (d n) hb
  rw [afghReKeyGen_eq_some_encode d n ha1 haq hb1 hbq, Option.getD_some]
  rfl

/-- **Word-level `AFGH` re-encryption identity**: `afghReEncrypt` turns a level-2 ciphertext under
`keysA` into `some` of the exact corresponding level-1 `BBS` ciphertext under `keysB` in `P.GT`
with nonzero randomness `r`. -/
theorem afghReEncrypt_afghEncrypt₂Encoded (hsym : P.G₁ = P.G₀.self) (d : ℕ → P.G₀.Desc) (n : ℕ)
    {keysA keysB : List Bool × List Bool}
    (hA : keysA ∈ (ProbComp.eval (afghKeyGen P d n)).support)
    (hB : keysB ∈ (ProbComp.eval (afghKeyGen P d n)).support)
    (m : P.GT.Carrier (d n)) {ct : List Bool}
    (hct : ct ∈ (ProbComp.eval (afghEncrypt₂Encoded P d n keysA.1 (P.GT.encode (d n) m))).support) :
    ∃ r : ZMod (P.G₀.order (d n)), r ≠ 0 ∧ ∃ b : ℕ, 1 ≤ b ∧ b < P.G₀.order (d n) ∧
      (b : ZMod (P.G₀.order (d n))) ≠ 0 ∧ keysB.2 = encNat b ∧
      (afghReKeyGen P d n keysA.2 keysB.2).bind (fun rk => afghReEncrypt P d n rk ct) =
        some (encProd encBits encBits
          (P.GT.encode (d n)
            (BBS.enc (P.GT.generator (d n))
              ((b : ZMod (P.G₀.order (d n))) • P.GT.generator (d n)) m r).1,
           P.GT.encode (d n)
            (BBS.enc (P.GT.generator (d n))
              ((b : ZMod (P.G₀.order (d n))) • P.GT.generator (d n)) m r).2)) := by
  obtain ⟨a, ha1, haq, hane, hpkA, hskA⟩ := afghKeyGen_spec d n hA
  obtain ⟨b, hb1, hbq, hbne, _, hskB⟩ := afghKeyGen_spec d n hB
  rw [hpkA] at hct
  obtain ⟨r, hr, rfl⟩ := (mem_support_afghEncrypt₂Encoded_iff d n hane m ct).mp hct
  have : Fact (P.G₀.order (d n)).Prime := ⟨P.G₀.prime_order (d n)⟩
  let q := P.G₀.order (d n)
  have hrne := P.G₀.natCast_ne_zero_of_mem_sampleNonzeroExp n (d n) hr
  obtain ⟨hisRk, hrkNe⟩ := afghG0_smul_valid P (d n) (mul_ne_zero (inv_ne_zero hane) hbne)
  obtain ⟨hisC₁, hc₁Ne⟩ := afghG0_smul_valid P (d n) (mul_ne_zero hrne hane)
  refine ⟨r, hrne, b, hb1, hbq, hbne, hskB, ?_⟩
  simp only [hskA, hskB, afghReKeyGen_eq_some_encode d n ha1 haq hb1 hbq, Option.bind_some,
    afghReEncrypt, undelimit_encProd, dropDelimited_encProd_encBits, encBits_apply, smul_smul,
    hisRk, hisC₁, isElemT_encode, beq_self_eq_true, hrkNe, hc₁Ne, Bool.and_self, ↓reduceIte]
  rw [P.pairEncoded_smul_smul_self hsym]
  have hk : ((r : ZMod q) * (a : ZMod q)) * ((a : ZMod q)⁻¹ * (b : ZMod q)) =
      (r : ZMod q) * (b : ZMod q) := by
    calc (r : ZMod q) * (a : ZMod q) * ((a : ZMod q)⁻¹ * (b : ZMod q))
        = (a : ZMod q) * (a : ZMod q)⁻¹ * ((r : ZMod q) * (b : ZMod q)) := by ring
      _ = (r : ZMod q) * (b : ZMod q) := by rw [mul_inv_cancel₀ hane, one_mul]
  rw [hk]
  simp only [BBS.enc, smul_smul]

/-- **Word-level `AFGH` re-encrypted decryption correctness**: level-1 decryption under `keysB.2`
of a re-encrypted level-2 ciphertext recovers `some (P.GT.encode (d n) m)`. -/
theorem afghDecrypt₁Encoded_afghReEncrypt_afghEncrypt₂Encoded (hsym : P.G₁ = P.G₀.self)
    (d : ℕ → P.G₀.Desc) (n : ℕ) {keysA keysB : List Bool × List Bool}
    (hA : keysA ∈ (ProbComp.eval (afghKeyGen P d n)).support)
    (hB : keysB ∈ (ProbComp.eval (afghKeyGen P d n)).support)
    (m : P.GT.Carrier (d n)) {ct : List Bool}
    (hct : ct ∈ (ProbComp.eval (afghEncrypt₂Encoded P d n keysA.1 (P.GT.encode (d n) m))).support) :
    ((afghReKeyGen P d n keysA.2 keysB.2).bind (fun rk => afghReEncrypt P d n rk ct)).bind
        (afghDecrypt₁Encoded P d n keysB.2) =
      some (P.GT.encode (d n) m) := by
  obtain ⟨r, hrne, b, hb1, hbq, hbne, hskB, hre⟩ :=
    afghReEncrypt_afghEncrypt₂Encoded hsym d n hA hB m hct
  rw [hre, Option.bind_some, hskB]
  exact BBS.bbsDecryptEncoded_of_bbsEnc P.toDecodableGT d n hb1 hbq hbne m hrne

/-- **Word-level `AFGH` level-2 decryption correctness**. -/
theorem afghDecrypt₂Encoded_afghEncrypt₂Encoded (hsym : P.G₁ = P.G₀.self) (d : ℕ → P.G₀.Desc)
    (n : ℕ) {keys : List Bool × List Bool}
    (hkeys : keys ∈ (ProbComp.eval (afghKeyGen P d n)).support)
    (m : P.GT.Carrier (d n)) {ct : List Bool}
    (hct : ct ∈ (ProbComp.eval (afghEncrypt₂Encoded P d n keys.1 (P.GT.encode (d n) m))).support) :
    afghDecrypt₂Encoded P d n keys.2 ct = some (P.GT.encode (d n) m) := by
  obtain ⟨a, ha1, haq, hane, hpk, hsk⟩ := afghKeyGen_spec d n hkeys
  rw [hpk] at hct
  obtain ⟨r, hr, rfl⟩ := (mem_support_afghEncrypt₂Encoded_iff d n hane m ct).mp hct
  have : Fact (P.G₀.order (d n)).Prime := ⟨P.G₀.prime_order (d n)⟩
  let q := P.G₀.order (d n)
  have ha0 : 0 < a := by omega
  have hrne := P.G₀.natCast_ne_zero_of_mem_sampleNonzeroExp n (d n) hr
  obtain ⟨hisC₁, hc₁Ne⟩ := afghG0_smul_valid P (d n) (mul_ne_zero hrne hane)
  have hinv := BinaryGcd.natCast_modInv_eq_inv_of_prime (P.G₀.prime_order (d n)) ha1 haq
  simp only [afghDecrypt₂Encoded, hsk, ofBits_encNat, ha0, haq, and_self, decide_true,
    beq_self_eq_true, undelimit_encProd, dropDelimited_encProd_encBits, encBits_apply, smul_smul,
    hisC₁, isElemT_encode, hc₁Ne, Bool.and_self, ↓reduceIte]
  have hp := P.pairEncoded_smul_smul_self hsym (d n) ((r : ZMod q) * (a : ZMod q)) 1
  rw [one_smul] at hp
  rw [hp]
  have hk : (a : ZMod q)⁻¹ * ((r : ZMod q) * (a : ZMod q) * 1) = (r : ZMod q) := by
    calc (a : ZMod q)⁻¹ * ((r : ZMod q) * (a : ZMod q) * 1)
        = (a : ZMod q)⁻¹ * (a : ZMod q) * (r : ZMod q) := by ring
      _ = (r : ZMod q) := by rw [inv_mul_cancel₀ hane, one_mul]
  change some (P.GT.toFamily.wordSub (d n)
    (P.GT.encode (d n) (m + (r : ZMod q) • P.GT.generator (d n)))
    (P.GT.smul (d n, BinaryGcd.modInv a q,
      P.GT.encode (d n) (((r : ZMod q) * (a : ZMod q) * 1) • P.GT.generator (d n))))) =
    some (P.GT.encode (d n) m)
  rw [P.GT.smul_encode, smul_smul, hinv, hk]
  exact congrArg some <| (P.GT.toFamily.wordSub_encode (d n)
    (m + (r : ZMod q) • P.GT.generator (d n)) ((r : ZMod q) • P.GT.generator (d n))).trans
    (congrArg (P.GT.encode (d n)) (add_sub_cancel_right m _))

/-- Collusion recovery: combining `keysB.2` and `afghReKeyGen keysA.2 keysB.2` recovers
`some (a⁻¹ • g₀)`, which decrypts level-2 ciphertexts of `keysA` via `afghDecrypt₂WeakEncoded`. -/
theorem afghDecrypt₂WeakEncoded_afghColludeWeakKey_afghEncrypt₂Encoded (hsym : P.G₁ = P.G₀.self)
    (d : ℕ → P.G₀.Desc) (n : ℕ) {keysA keysB : List Bool × List Bool}
    (hA : keysA ∈ (ProbComp.eval (afghKeyGen P d n)).support)
    (hB : keysB ∈ (ProbComp.eval (afghKeyGen P d n)).support)
    (m : P.GT.Carrier (d n)) {ct : List Bool}
    (hct : ct ∈ (ProbComp.eval (afghEncrypt₂Encoded P d n keysA.1 (P.GT.encode (d n) m))).support) :
    ((afghReKeyGen P d n keysA.2 keysB.2).bind (afghColludeWeakKey P d n keysB.2)).bind
        (fun w => afghDecrypt₂WeakEncoded P d n w ct) =
      some (P.GT.encode (d n) m) := by
  obtain ⟨a, ha1, haq, hane, hpkA, hskA⟩ := afghKeyGen_spec d n hA
  obtain ⟨b, hb1, hbq, hbne, _, hskB⟩ := afghKeyGen_spec d n hB
  rw [hpkA] at hct
  obtain ⟨r, hr, rfl⟩ := (mem_support_afghEncrypt₂Encoded_iff d n hane m ct).mp hct
  have : Fact (P.G₀.order (d n)).Prime := ⟨P.G₀.prime_order (d n)⟩
  let q := P.G₀.order (d n)
  have hb0 : 0 < b := by omega
  have hrne := P.G₀.natCast_ne_zero_of_mem_sampleNonzeroExp n (d n) hr
  have hinvB := BinaryGcd.natCast_modInv_eq_inv_of_prime (P.G₀.prime_order (d n)) hb1 hbq
  have hwEq : ((BinaryGcd.modInv b (P.G₀.order (d n)) : ℕ) : ZMod q) *
      ((a : ZMod q)⁻¹ * (b : ZMod q)) = (a : ZMod q)⁻¹ := by
    rw [hinvB, show (b : ZMod q)⁻¹ * ((a : ZMod q)⁻¹ * (b : ZMod q)) =
      (b : ZMod q)⁻¹ * (b : ZMod q) * (a : ZMod q)⁻¹ by ring, inv_mul_cancel₀ hbne, one_mul]
  obtain ⟨hisRk, hrkNe⟩ := afghG0_smul_valid P (d n) (mul_ne_zero (inv_ne_zero hane) hbne)
  obtain ⟨hisW, hwNe⟩ := afghG0_smul_valid P (d n) (inv_ne_zero hane)
  obtain ⟨hisC₁, hc₁Ne⟩ := afghG0_smul_valid P (d n) (mul_ne_zero hrne hane)
  simp only [hskA, hskB, afghReKeyGen_eq_some_encode d n ha1 haq hb1 hbq, Option.bind_some,
    afghColludeWeakKey, ofBits_encNat, hb0, hbq, and_self, decide_true, beq_self_eq_true,
    hisRk, hrkNe, Bool.and_self, ↓reduceIte, P.G₀.smul_encode, smul_smul, hwEq,
    afghDecrypt₂WeakEncoded, undelimit_encProd, dropDelimited_encProd_encBits, encBits_apply,
    hisW, hisC₁, isElemT_encode, hwNe, hc₁Ne]
  rw [P.pairEncoded_smul_smul_self hsym]
  have hk : ((r : ZMod q) * (a : ZMod q)) * (a : ZMod q)⁻¹ = (r : ZMod q) := by
    rw [mul_assoc, mul_inv_cancel₀ hane, mul_one]
  rw [hk]
  exact congrArg some <| (P.GT.toFamily.wordSub_encode (d n)
    (m + (r : ZMod q) • P.GT.generator (d n)) ((r : ZMod q) • P.GT.generator (d n))).trans
    (congrArg (P.GT.encode (d n)) (add_sub_cancel_right m _))

/-- Single-bit `AFGH` level-1 decryption correctness. -/
theorem afghDecryptBit₁_afghEncryptBit₁ (hsym : P.G₁ = P.G₀.self) (d : ℕ → P.G₀.Desc) (n : ℕ)
    {keys : List Bool × List Bool} (hkeys : keys ∈ (ProbComp.eval (afghKeyGen P d n)).support)
    (b : Bool) {ct : List Bool}
    (hct : ct ∈ (ProbComp.eval (afghEncryptBit₁ P d n keys.1 b)).support) :
    afghDecryptBit₁ P d n keys.2 ct = some b :=
  decryptBitOpt_of_eq_bit P.GT.toFamily (d n) <|
    afghDecrypt₁Encoded_afghEncrypt₁Encoded hsym d n hkeys (P.GT.toFamily.bitElement (d n) b)
      (by simpa only [afghEncryptBit₁, P.GT.toFamily.encodeBit_eq_encode_bitElement] using hct)

/-- Single-bit `AFGH` level-2 decryption correctness. -/
theorem afghDecryptBit₂_afghEncryptBit₂ (hsym : P.G₁ = P.G₀.self) (d : ℕ → P.G₀.Desc) (n : ℕ)
    {keys : List Bool × List Bool} (hkeys : keys ∈ (ProbComp.eval (afghKeyGen P d n)).support)
    (b : Bool) {ct : List Bool}
    (hct : ct ∈ (ProbComp.eval (afghEncryptBit₂ P d n keys.1 b)).support) :
    afghDecryptBit₂ P d n keys.2 ct = some b :=
  decryptBitOpt_of_eq_bit P.GT.toFamily (d n) <|
    afghDecrypt₂Encoded_afghEncrypt₂Encoded hsym d n hkeys (P.GT.toFamily.bitElement (d n) b)
      (by simpa only [afghEncryptBit₂, P.GT.toFamily.encodeBit_eq_encode_bitElement] using hct)

/-- Single-bit `AFGH` level-1 decryption recovers re-encrypted level-2 bit ciphertexts. -/
theorem afghDecryptBit₁_afghReEncrypt_afghEncryptBit₂ (hsym : P.G₁ = P.G₀.self)
    (d : ℕ → P.G₀.Desc) (n : ℕ) {keysA keysB : List Bool × List Bool}
    (hA : keysA ∈ (ProbComp.eval (afghKeyGen P d n)).support)
    (hB : keysB ∈ (ProbComp.eval (afghKeyGen P d n)).support)
    (b : Bool) {ct : List Bool}
    (hct : ct ∈ (ProbComp.eval (afghEncryptBit₂ P d n keysA.1 b)).support) :
    ((afghReKeyGen P d n keysA.2 keysB.2).bind (fun rk => afghReEncrypt P d n rk ct)).bind
        (afghDecryptBit₁ P d n keysB.2) = some b := by
  obtain ⟨r, hrne, bSk, hb1, hbq, hbne, hskB, hre⟩ :=
    afghReEncrypt_afghEncrypt₂Encoded hsym d n hA hB (P.GT.toFamily.bitElement (d n) b)
      (by simpa only [afghEncryptBit₂, P.GT.toFamily.encodeBit_eq_encode_bitElement] using hct)
  rw [hre, Option.bind_some]
  exact decryptBitOpt_of_eq_bit P.GT.toFamily (d n) <|
    hskB ▸ BBS.bbsDecryptEncoded_of_bbsEnc P.toDecodableGT d n hb1 hbq hbne
      (P.GT.toFamily.bitElement (d n) b) hrne

/-- Multi-bit `AFGH` level-1 decryption correctness. -/
theorem afghWordDecrypt₁_afghWordEncrypt₁ (hsym : P.G₁ = P.G₀.self) (d : ℕ → P.G₀.Desc) (n : ℕ)
    {keys : List Bool × List Bool} (hkeys : keys ∈ (ProbComp.eval (afghKeyGen P d n)).support)
    (bits : List Bool) {ct : List Bool}
    (hct : ct ∈ (ProbComp.eval (afghWordEncrypt₁ P d n keys.1 bits)).support) :
    afghWordDecrypt₁ P d n keys.2 ct = some bits := by
  obtain ⟨a, ha1, haq, _, _, hsk⟩ := afghKeyGen_spec d n hkeys
  have ha0 : 0 < a := by omega
  refine bitwiseDecryptOpt_bitwiseEncrypt
    (keyOk := fun sk => decide (0 < ofBits sk ∧ ofBits sk < P.G₀.order (d n)) &&
      (encNat (ofBits sk) == sk)) ?_
    (fun b _ h => afghDecryptBit₁_afghEncryptBit₁ hsym d n hkeys b h) bits hct
  simp only [hsk, ofBits_encNat, ha0, haq, and_self, decide_true, beq_self_eq_true, Bool.and_self]

/-- Multi-bit `AFGH` level-2 decryption correctness. -/
theorem afghWordDecrypt₂_afghWordEncrypt₂ (hsym : P.G₁ = P.G₀.self) (d : ℕ → P.G₀.Desc) (n : ℕ)
    {keys : List Bool × List Bool} (hkeys : keys ∈ (ProbComp.eval (afghKeyGen P d n)).support)
    (bits : List Bool) {ct : List Bool}
    (hct : ct ∈ (ProbComp.eval (afghWordEncrypt₂ P d n keys.1 bits)).support) :
    afghWordDecrypt₂ P d n keys.2 ct = some bits := by
  obtain ⟨a, ha1, haq, _, _, hsk⟩ := afghKeyGen_spec d n hkeys
  have ha0 : 0 < a := by omega
  refine bitwiseDecryptOpt_bitwiseEncrypt
    (keyOk := fun sk => decide (0 < ofBits sk ∧ ofBits sk < P.G₀.order (d n)) &&
      (encNat (ofBits sk) == sk)) ?_
    (fun b _ h => afghDecryptBit₂_afghEncryptBit₂ hsym d n hkeys b h) bits hct
  simp only [hsk, ofBits_encNat, ha0, haq, and_self, decide_true, beq_self_eq_true, Bool.and_self]

/-- Multi-bit `AFGH` re-encryption correctness from level-2 `keysA` to level-1 `keysB`. -/
theorem afghWordDecrypt₁_afghWordReEncrypt_afghWordEncrypt₂ (hsym : P.G₁ = P.G₀.self)
    (d : ℕ → P.G₀.Desc) (n : ℕ) {keysA keysB : List Bool × List Bool}
    (hA : keysA ∈ (ProbComp.eval (afghKeyGen P d n)).support)
    (hB : keysB ∈ (ProbComp.eval (afghKeyGen P d n)).support)
    (bits : List Bool) {ct : List Bool}
    (hct : ct ∈ (ProbComp.eval (afghWordEncrypt₂ P d n keysA.1 bits)).support) :
    ((afghReKeyGen P d n keysA.2 keysB.2).bind (fun rk => afghWordReEncrypt P d n rk ct)).bind
        (afghWordDecrypt₁ P d n keysB.2) = some bits := by
  obtain ⟨a, ha1, haq, hane, _, hskA⟩ := afghKeyGen_spec d n hA
  obtain ⟨b, hb1, hbq, hbne, _, hskB⟩ := afghKeyGen_spec d n hB
  have : Fact (P.G₀.order (d n)).Prime := ⟨P.G₀.prime_order (d n)⟩
  have hb0 : 0 < b := by omega
  obtain ⟨hisRk, hrkNe⟩ := afghG0_smul_valid P (d n) (mul_ne_zero (inv_ne_zero hane) hbne)
  have hrk : afghReKeyGen P d n keysA.2 keysB.2 =
      some (P.G₀.encode (d n) (((a : ZMod (P.G₀.order (d n)))⁻¹ *
        (b : ZMod (P.G₀.order (d n)))) • P.G₀.generator (d n))) := by
    rw [hskA, hskB]
    exact afghReKeyGen_eq_some_encode d n ha1 haq hb1 hbq
  rw [hrk, Option.bind_some]
  refine bitwiseDecryptOpt_bitwiseReEncryptOpt_bitwiseEncrypt
    (rkOk := fun rk => P.isElem₀ (d n, rk) && (rk != P.G₀.encode (d n) 0))
    (skOk := fun sk => decide (0 < ofBits sk ∧ ofBits sk < P.G₀.order (d n)) &&
      (encNat (ofBits sk) == sk)) ?_ ?_ ?_ bits hct
  · simp only [hisRk, hrkNe, Bool.and_self]
  · simp only [hskB, ofBits_encNat, hb0, hbq, and_self, decide_true, beq_self_eq_true,
      Bool.and_self]
  · intro bit ctBit hctBit
    have hstep := afghDecryptBit₁_afghReEncrypt_afghEncryptBit₂ hsym d n hA hB bit hctBit
    rw [hrk, Option.bind_some] at hstep
    cases hre : afghReEncrypt P d n _ ctBit with
    | none => simp [hre] at hstep
    | some ctBit' =>
      rw [hre, Option.bind_some] at hstep
      exact ⟨ctBit', rfl, hstep⟩

/-! #### Inline boundary and mutation-killing witnesses for `AFGH` -/

private example (P : TargetDecodablePairing) (d : ℕ → P.G₀.Desc) (n : ℕ)
    (skA skB : List Bool)
    (hbad : ofBits skA = 0 ∨ P.G₀.order (d n) ≤ ofBits skA ∨ encNat (ofBits skA) ≠ skA ∨
      ofBits skB = 0 ∨ P.G₀.order (d n) ≤ ofBits skB ∨ encNat (ofBits skB) ≠ skB) :
    afghReKeyGen P d n skA skB = none := by
  rcases hbad with h | h | h | h | h | h <;>
    simp_all [afghReKeyGen, Nat.not_lt.mpr, encNat_apply]

private example (P : TargetDecodablePairing) (d : ℕ → P.G₀.Desc) (n : ℕ)
    (pk m : List Bool)
    (hbad : encProd P.G₀.encDesc encBits (d n, dropDelimited pk) ≠ pk ∨
      P.isElem₀ (d n, dropDelimited pk) = false ∨ dropDelimited pk = P.G₀.encode (d n) 0) :
    afghEncrypt₁Encoded P d n pk m = pure [] ∧ afghEncrypt₂Encoded P d n pk m = pure [] := by
  rcases hbad with h | h | h <;>
    simp_all [afghEncrypt₁Encoded, afghEncrypt₂Encoded, encProd_apply, encBits_apply]

private example (P : TargetDecodablePairing) (d : ℕ → P.G₀.Desc) (n : ℕ)
    (pk m : List Bool) (hm : P.toDecodableGT.isElem (d n, m) = false) :
    afghEncrypt₁Encoded P d n pk m = pure [] ∧ afghEncrypt₂Encoded P d n pk m = pure [] := by
  constructor
  · dsimp only [afghEncrypt₁Encoded]
    split_ifs <;> simp [BBS.bbsEncryptEncoded, hm]
  · simp [afghEncrypt₂Encoded, hm]

private example (P : TargetDecodablePairing) (hsym : P.G₁ = P.G₀.self) (d : ℕ → P.G₀.Desc)
    (n : ℕ) (α : ZMod (P.G₀.order (d n))) (m : P.GT.Carrier (d n)) :
    let pk := encProd P.G₀.encDesc encBits (d n, P.G₀.encode (d n) (α • P.G₀.generator (d n)))
    encProd encBits encBits (P.GT.encode (d n) 0, P.GT.encode (d n) m) ∉
        (ProbComp.eval (afghEncrypt₁Encoded P d n pk (P.GT.encode (d n) m))).support ∧
      encProd encBits encBits (P.G₀.encode (d n) 0, P.GT.encode (d n) m) ∉
        (ProbComp.eval (afghEncrypt₂Encoded P d n pk (P.GT.encode (d n) m))).support := by
  have : Fact (P.G₀.order (d n)).Prime := ⟨P.G₀.prime_order (d n)⟩
  intro pk
  by_cases hα : α = 0
  · subst hα
    simp [afghEncrypt₁Encoded, afghEncrypt₂Encoded, pk]
  · have hα' : ((α.val : ℕ) : ZMod (P.G₀.order (d n))) ≠ 0 := by
      simpa [ZMod.natCast_zmod_val] using hα
    have hpkEq : pk = encProd P.G₀.encDesc encBits
        (d n, P.G₀.encode (d n)
          (((α.val : ℕ) : ZMod (P.G₀.order (d n))) • P.G₀.generator (d n))) := by
      simp [pk]
    constructor
    · intro hmem
      rw [hpkEq] at hmem
      obtain ⟨r, hr, heq⟩ := (mem_support_afghEncrypt₁Encoded_iff hsym d n hα' m _).mp hmem
      have hc1 : P.GT.encode (d n) 0 = P.GT.encode (d n)
          ((r : ZMod (P.G₀.order (d n))) •
            (((α.val : ℕ) : ZMod (P.G₀.order (d n))) • P.GT.generator (d n))) := by
        simpa [BBS.enc] using congrArg undelimit heq
      have h0 := P.GT.encode_injective (d n) hc1
      rw [smul_smul] at h0
      exact smul_ne_zero
        (mul_ne_zero (P.G₀.natCast_ne_zero_of_mem_sampleNonzeroExp n (d n) hr) hα')
        (P.GT.toFamily.generator_ne_zero (d n)) h0.symm
    · intro hmem
      rw [hpkEq] at hmem
      obtain ⟨r, hr, heq⟩ := (mem_support_afghEncrypt₂Encoded_iff d n hα' m _).mp hmem
      have hc1 : P.G₀.encode (d n) 0 = P.G₀.encode (d n)
          ((r : ZMod (P.G₀.order (d n))) •
            (((α.val : ℕ) : ZMod (P.G₀.order (d n))) • P.G₀.generator (d n))) := by
        simpa using congrArg undelimit heq
      have h0 := P.G₀.encode_injective (d n) hc1
      rw [smul_smul] at h0
      exact smul_ne_zero
        (mul_ne_zero (P.G₀.natCast_ne_zero_of_mem_sampleNonzeroExp n (d n) hr) hα')
        (P.G₀.generator_ne_zero (d n)) h0.symm

private example (P : TargetDecodablePairing) (d : ℕ → P.G₀.Desc) (n : ℕ)
    (rk ct : List Bool)
    (hbad : P.isElem₀ (d n, rk) = false ∨ rk = P.G₀.encode (d n) 0 ∨
      encProd encBits encBits (undelimit ct, dropDelimited ct) ≠ ct ∨
      P.isElem₀ (d n, undelimit ct) = false ∨ undelimit ct = P.G₀.encode (d n) 0 ∨
      P.toDecodableGT.isElem (d n, dropDelimited ct) = false) :
    afghReEncrypt P d n rk ct = none ∧ afghDecrypt₂WeakEncoded P d n rk ct = none := by
  rcases hbad with h | h | h | h | h | h <;>
    simp_all [afghReEncrypt, afghDecrypt₂WeakEncoded, encProd_apply, encBits_apply]

private example (P : TargetDecodablePairing) (d : ℕ → P.G₀.Desc) (n : ℕ)
    (skB rk : List Bool)
    (hbad : ofBits skB = 0 ∨ P.G₀.order (d n) ≤ ofBits skB ∨ encNat (ofBits skB) ≠ skB ∨
      P.isElem₀ (d n, rk) = false ∨ rk = P.G₀.encode (d n) 0) :
    afghColludeWeakKey P d n skB rk = none := by
  rcases hbad with h | h | h | h | h <;>
    simp_all [afghColludeWeakKey, Nat.not_lt.mpr, encNat_apply]

private example (P : TargetDecodablePairing) (d : ℕ → P.G₀.Desc) (n : ℕ)
    (sk ct : List Bool)
    (hbad : ofBits sk = 0 ∨ P.G₀.order (d n) ≤ ofBits sk ∨ encNat (ofBits sk) ≠ sk ∨
      encProd encBits encBits (undelimit ct, dropDelimited ct) ≠ ct ∨
      P.isElem₀ (d n, undelimit ct) = false ∨ undelimit ct = P.G₀.encode (d n) 0 ∨
      P.toDecodableGT.isElem (d n, dropDelimited ct) = false) :
    afghDecrypt₂Encoded P d n sk ct = none ∧ afghDecryptBit₂ P d n sk ct = none := by
  have hdec : afghDecrypt₂Encoded P d n sk ct = none := by
    rcases hbad with h | h | h | h | h | h | h <;>
      simp_all [afghDecrypt₂Encoded, Nat.not_lt.mpr, encNat_apply, encProd_apply, encBits_apply]
  exact ⟨hdec, by simp [afghDecryptBit₂, hdec]⟩

private example (P : TargetDecodablePairing) (d : ℕ → P.G₀.Desc) (n : ℕ)
    (rk ct : List Bool)
    (hbad : P.isElem₀ (d n, rk) = false ∨ rk = P.G₀.encode (d n) 0 ∨
      encList encBits (frames ct) ≠ ct) :
    afghWordReEncrypt P d n rk ct = none := by
  rcases hbad with h | h | h <;> simp_all [afghWordReEncrypt]

private example (P : TargetDecodablePairing) (d : ℕ → P.G₀.Desc) (n : ℕ)
    (sk ct : List Bool)
    (hbad : ofBits sk = 0 ∨ P.G₀.order (d n) ≤ ofBits sk ∨ encNat (ofBits sk) ≠ sk ∨
      encList encBits (frames ct) ≠ ct) :
    afghWordDecrypt₂ P d n sk ct = none := by
  rcases hbad with h | h | h | h <;>
    simp_all [afghWordDecrypt₂, Nat.not_lt.mpr, encNat_apply]

private example (P : TargetDecodablePairing) (d : ℕ → P.G₀.Desc) (n : ℕ)
    (rk sk : List Bool) :
    afghWordReEncrypt P d n rk (encList encBits [[]]) = none ∧
      afghWordDecrypt₂ P d n sk (encList encBits [[]]) = none := by
  have hre : afghReEncrypt P d n rk [] = none := by
    simp [afghReEncrypt, encProd_apply, encBits_apply, delimit]
  have hdec : afghDecryptBit₂ P d n sk [] = none := by
    have : afghDecrypt₂Encoded P d n sk [] = none := by
      simp [afghDecrypt₂Encoded, encProd_apply, encBits_apply, delimit]
    simp [afghDecryptBit₂, this]
  have hfr : frames (encList encBits [[]]) = [[]] := by rw [frames_encList]; rfl
  constructor
  · simp only [afghWordReEncrypt, hfr, List.map_cons, List.map_nil, hre,
      List.all_cons, Option.isSome_none, Bool.false_and, Bool.false_eq_true, ↓reduceIte, ite_self]
  · simp only [afghWordDecrypt₂, hfr, List.map_cons, List.map_nil, hdec,
      List.all_cons, Option.isSome_none, Bool.false_and, Bool.false_eq_true, ↓reduceIte, ite_self]

private example (P : TargetDecodablePairing) (d : ℕ → P.G₀.Desc) (n : ℕ)
    (sk ct w : List Bool) (hdec : afghDecrypt₂Encoded P d n sk ct = some w)
    (h0 : w ≠ P.GT.toFamily.encodeBit (d n) false)
    (h1 : w ≠ P.GT.toFamily.encodeBit (d n) true) :
    afghDecryptBit₂ P d n sk ct = none := by
  simp only [afghDecryptBit₂, hdec, beq_false_of_ne h0, beq_false_of_ne h1, Bool.false_eq_true,
    ↓reduceIte]

end AFGH

end Cslib.Crypto.ProxyReEncryption
