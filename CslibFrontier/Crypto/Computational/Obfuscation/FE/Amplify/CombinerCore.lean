/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Computational.Obfuscation.FE.Amplify.SetHSS
public import CslibFrontier.Crypto.Computational.Obfuscation.FE.Amplify.TrojanSKE
import CslibFrontier.Computability.Probabilistic.Traverse
import CslibFrontier.Foundations.Control.Monad.MapM
import CslibFrontier.Languages.Probabilistic.Norm -- shake: keep
import CslibFrontier.Languages.Probabilistic.Traverse.Product
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Homogeneous parallel Trojan-SKE `CompactSKFE` combiner core and view factorization

Defines the wire encodings (`CombinedMSK`, `CombinedSK`, `CombinedCT`, `decSKFEView`), the
homogeneous parallel Trojan-SKE `CompactSKFE` combiner `combineSKFE E H S` on a single base
`CompactSKFE` scheme `E` for arbitrary nonlinear multi-output De Morgan circuits
(`MultiBoolCircuit`), its efficiency (`combineSKFE_isPPT`), exact correctness
(`combineSKFE_correct`), exact sublinear ciphertext compactness
(`combineSKFE_hasSublinearCiphertext`), and the exact multi-ciphertext independent-slot view
factorization (`combineSKFE_viewDist_eq_bind_slots`) feeding the per-slot hybrid and `SetHSS`
reduction primitives in `Combiner.lean`.

## Main definitions

* `Cslib.Crypto.Obfuscation.FE.Amplify.CombinedMSK`,
  `Cslib.Crypto.Obfuscation.FE.Amplify.CombinedSK`,
  `Cslib.Crypto.Obfuscation.FE.Amplify.CombinedCT`,
  `Cslib.Crypto.Obfuscation.FE.Amplify.decSKFEView`: framed wire records and total polynomial-time
  left-inverse decoders.
* `Cslib.Crypto.Obfuscation.FE.Amplify.trojanShareLen`,
  `Cslib.Crypto.Obfuscation.FE.Amplify.trojanSlotSizeBound`,
  `Cslib.Crypto.Obfuscation.FE.Amplify.combineSKFE`: homogeneous parallel Trojan-SKE
  `CompactSKFE` combiner on a single base scheme `E` with randomized `H.setup` stored in
  `CombinedMSK`/`CombinedSK`.
* `Cslib.Crypto.Obfuscation.FE.Amplify.CombinedShareSample`,
  `Cslib.Crypto.Obfuscation.FE.Amplify.sampleCombinedShares`,
  `Cslib.Crypto.Obfuscation.FE.Amplify.SlotMode`,
  `Cslib.Crypto.Obfuscation.FE.Amplify.slotViewWithMode`,
  `Cslib.Crypto.Obfuscation.FE.Amplify.slotViewsDistWithMode`,
  `Cslib.Crypto.Obfuscation.FE.Amplify.packCombinedView`,
  `Cslib.Crypto.Obfuscation.FE.Amplify.PackViewInput`,
  `Cslib.Crypto.Obfuscation.FE.Amplify.combinedViewWidth`: hybrid view factorization primitives.

## Main results

* `Cslib.Crypto.Obfuscation.FE.Amplify.combineSKFE_isPPT`: uniform strict-PPT efficiency.
* `Cslib.Crypto.Obfuscation.FE.Amplify.combineSKFE_correct`: exact multi-output functional
  correctness for arbitrary nonlinear De Morgan circuits.
* `Cslib.Crypto.Obfuscation.FE.Amplify.combineSKFE_hasSublinearCiphertext`: exact preservation of
  the sublinear ciphertext exponent `1 - σ`.
* `Cslib.Crypto.Obfuscation.FE.Amplify.length_packCombinedView_le`,
  `Cslib.Crypto.Obfuscation.FE.Amplify.packCombinedView_polyTime`: explicit width bound and
  polynomial-time computability of combined view packing.
* `Cslib.Crypto.Obfuscation.FE.Amplify.combineSKFE_viewDist_eq_bind_slots`: exact multi-CT
  independent-slot view factorization.

## References

* P. Ananth, Z. Brakerski, G. Segev, V. Vaikuntanathan, *From Selective to Adaptive Security in
  Functional Encryption*, CRYPTO 2015 (ePrint 2015/794).
* A. Jain, A. Korb, N. Manohar, A. Sahai, *Amplifying the Security of Functional Encryption,
  Unconditionally*, CRYPTO 2020 (ePrint 2020/951).
* F. Kitagawa, R. Nishimaki, *Functional Encryption with Secure Key Leasing*, Section 5
  (arXiv:2209.13081).
-/

public section

namespace Cslib.Crypto.Obfuscation.FE.Amplify

open Cslib.BitString Cslib.Circuits Cslib.Circuits.Boolean Cslib.Crypto Cslib.Crypto.Obfuscation
open Cslib.Crypto.Obfuscation.FE Cslib.Encoding Cslib.Probability Turing.MultiTapeTM
open scoped NNReal

/-! ### Wire formats and total polynomial-time decoders -/

/-- Master secret key of `combineSKFE E H S`: framed `SetHSS` setup parameters `H.encParam param`,
`Q` base FE master secret keys, and `Q` Trojan SKE keys. -/
structure CombinedMSK where
  /-- Encoded `SetHSS` setup parameter word `H.encParam param`. -/
  hssParamWord : List Bool
  /-- Per-slot base FE master secret keys `[msk_0, ..., msk_{Q-1}]`. -/
  slotMsks : List (List Bool)
  /-- Per-slot Trojan SKE keys `[K_0, ..., K_{Q-1}]`. -/
  skeKeys : List (List Bool)

/-- Framed binary encoding of `CombinedMSK`. -/
enc_structure encCombinedMSK : CombinedMSK where
  hssParamWord : encBits, slotMsks : (encList encBits), skeKeys : (encList encBits)

/-- Total polynomial-time left inverse of `encCombinedMSK`. -/
@[expose] def decCombinedMSK (bs : List Bool) : CombinedMSK :=
  ⟨undelimit bs, frames (undelimit (dropDelimited bs)), frames (dropDelimited (dropDelimited bs))⟩

/-- `decCombinedMSK` is a left inverse to `encCombinedMSK`. -/
@[scoped grind =]
theorem decCombinedMSK_encCombinedMSK (msk : CombinedMSK) :
    decCombinedMSK (encCombinedMSK msk) = msk := by
  simp [decCombinedMSK, encCombinedMSK_apply, encCombinedMSKFields,
    Turing.MultiTapeTM.encProd_apply, frames_encList]

/-- `decCombinedMSK` is computable in polynomial time. -/
theorem decCombinedMSK_poly : ComputableInPolyTime decCombinedMSK encBits encCombinedMSK := by
  have _ := computableInPolyTime_frames
  polytime [decCombinedMSK]

/-- Functional secret key of `combineSKFE E H S`: framed `SetHSS` parameters, `Q` base FE keys,
and public `SetHSS` reconstruction metadata `recAux`. -/
structure CombinedSK where
  /-- Encoded `SetHSS` setup parameter word `H.encParam param`. -/
  hssParamWord : List Bool
  /-- Per-slot base FE functional keys `[sk_0, ..., sk_{Q-1}]`. -/
  slotSks : List (List Bool)
  /-- Public `SetHSS` reconstruction metadata `recAux`. -/
  recAux : List Bool

/-- Framed binary encoding of `CombinedSK`. -/
enc_structure encCombinedSK : CombinedSK where
  hssParamWord : encBits, slotSks : (encList encBits), recAux : encBits

/-- Total polynomial-time left inverse of `encCombinedSK`. -/
@[expose] def decCombinedSK (bs : List Bool) : CombinedSK :=
  ⟨undelimit bs, frames (undelimit (dropDelimited bs)), dropDelimited (dropDelimited bs)⟩

/-- `decCombinedSK` is a left inverse to `encCombinedSK`. -/
@[scoped grind =]
theorem decCombinedSK_encCombinedSK (sk : CombinedSK) :
    decCombinedSK (encCombinedSK sk) = sk := by
  simp [decCombinedSK, encCombinedSK_apply, encCombinedSKFields,
    Turing.MultiTapeTM.encProd_apply, frames_encList]

/-- `decCombinedSK` is computable in polynomial time. -/
theorem decCombinedSK_poly : ComputableInPolyTime decCombinedSK encBits encCombinedSK := by
  have _ := computableInPolyTime_frames
  polytime [decCombinedSK]

/-- Ciphertext of `combineSKFE E H S`: `Q` parallel base FE ciphertexts. -/
structure CombinedCT where
  /-- Per-slot base FE ciphertexts `[ct_0, ..., ct_{Q-1}]`. -/
  slotCts : List (List Bool)

/-- Framed binary encoding of `CombinedCT`. -/
enc_structure encCombinedCT : CombinedCT where
  slotCts : (encList encBits)

/-- Total polynomial-time left inverse of `encCombinedCT`. -/
@[expose] def decCombinedCT (bs : List Bool) : CombinedCT :=
  ⟨frames bs⟩

/-- `decCombinedCT` is a left inverse to `encCombinedCT`. -/
@[scoped grind =]
theorem decCombinedCT_encCombinedCT (ct : CombinedCT) :
    decCombinedCT (encCombinedCT ct) = ct := by
  simp [decCombinedCT, encCombinedCT_apply, encCombinedCTFields, frames_encList]

/-- `decCombinedCT` is computable in polynomial time. -/
theorem decCombinedCT_poly : ComputableInPolyTime decCombinedCT encBits encCombinedCT := by
  have _ := computableInPolyTime_frames
  polytime [decCombinedCT]

/-- Total polynomial-time left inverse of `encSKFEView`. -/
@[expose] def decSKFEView (bs : List Bool) : SKFEView :=
  ⟨undelimit bs, undelimit (dropDelimited bs), frames (dropDelimited (dropDelimited bs))⟩

/-- `decSKFEView` is a left inverse to `encSKFEView`. -/
@[scoped grind =]
theorem decSKFEView_encSKFEView (v : SKFEView) : decSKFEView (encSKFEView v) = v := by
  simp [decSKFEView, encSKFEView_apply, encSKFEViewFields,
    Turing.MultiTapeTM.encProd_apply, frames_encList]

/-- `decSKFEView` is computable in polynomial time. -/
theorem decSKFEView_poly : ComputableInPolyTime decSKFEView encBits encSKFEView := by
  have _ := computableInPolyTime_frames
  polytime [decSKFEView]

/-! ### Homogeneous parallel Trojan-SKE `CompactSKFE` combiner `combineSKFE` -/

/-- Per-slot Trojan plaintext bit-length `H.shareLen + S.keyLen + 1`. -/
@[expose] def trojanShareLen (H : CircuitSetHSS) (S : TrojanSKE)
    (κ : ℕ) (param : H.Param) (msgLen : ℕ) : ℕ :=
  H.shareLen κ param msgLen + S.keyLen κ + 1

/-- Per-slot Trojan circuit gate-count bound
`H.slotSizeBound + S.decSizeBound (H.slotOutBound) + (3 * H.slotOutBound + 1)`. -/
@[expose] def trojanSlotSizeBound (H : CircuitSetHSS) (S : TrojanSKE)
    (κ : ℕ) (param : H.Param) (msgLen sizeBound : ℕ) : ℕ :=
  H.slotSizeBound κ param msgLen sizeBound +
    S.decSizeBound κ (H.slotOutBound κ param msgLen sizeBound) +
    (3 * H.slotOutBound κ param msgLen sizeBound + 1)

/-- **Homogeneous parallel Trojan-SKE `CompactSKFE` combiner**:
combines `Q = H.numShares κ param` independent instances of a single base `CompactSKFE` scheme `E`
with a `CircuitSetHSS` `H` and Trojan symmetric encryption `S` for arbitrary nonlinear multi-output
De Morgan circuits. All slots share the same base scheme `E` (homogeneous parallel combining rather
than a heterogeneous combiner over distinct candidate schemes). -/
@[expose] noncomputable def combineSKFE (E : CompactSKFE) (H : CircuitSetHSS) (S : TrojanSKE) :
    CompactSKFE where
  setup κ msgLen sizeBound := do
    let param ← H.setup κ
    let Q := H.numShares κ param
    let l' := trojanShareLen H S κ param msgLen
    let S' := trojanSlotSizeBound H S κ param msgLen sizeBound
    let slotMsks ← (List.range Q).mapM fun _ => E.setup κ l' S'
    let skeKeys ← (List.range Q).mapM fun _ => S.keyGen κ
    pure (encCombinedMSK ⟨H.encParam param, slotMsks, skeKeys⟩)
  keyGen κ mskWord C := do
    let msk := decCombinedMSK mskWord
    let param := H.decParam msk.hssParamWord
    let sp ← H.splitCircuit κ param C
    let slotSks ← (List.zip sp.slotCircuits (List.zip msk.slotMsks msk.skeKeys)).mapM
      fun (fi, mskI, kI) => do
        let sct ← S.enc κ kI (List.replicate fi.numOutputs false)
        E.keyGen κ mskI (trojanCircuit fi (S.decCircuit κ sct fi.numOutputs))
    pure (encCombinedSK ⟨msk.hssParamWord, slotSks, sp.recAux⟩)
  enc κ mskWord msg := do
    let msk := decCombinedMSK mskWord
    let param := H.decParam msk.hssParamWord
    let shares ← H.share κ param msg
    let pad := List.replicate (S.keyLen κ) false ++ [false]
    let slotCts ← (List.zip msk.slotMsks shares).mapM fun p =>
      E.enc κ p.1 (p.2 ++ pad)
    pure (encCombinedCT ⟨slotCts⟩)
  dec κ skWord ctWord :=
    let sk := decCombinedSK skWord
    let ct := decCombinedCT ctWord
    let param := H.decParam sk.hssParamWord
    let ys := List.zipWith (E.dec κ) sk.slotSks ct.slotCts
    H.reconstruct κ param sk.recAux ys

/-- `MultiBoolCircuit.numOutputs` is computable in unary polynomial time. -/
theorem computableInPolyTime_numOutputs :
    ComputableInPolyTime MultiBoolCircuit.numOutputs encMultiBoolCircuit encUnary :=
  (ComputableInPolyTime.of_enc_eq (encD := encProd encUnary encBits)
    (g := fun C : MultiBoolCircuit =>
      (C.numOutputs, encCircuit C.numOutputs ⟨C.numInputs, C.circuit⟩))
    (ComputableInPolyTime.id' (encIn := encMultiBoolCircuit)) fun _ => rfl).fst'

/-- `(combineSKFE E H S).setup` is uniform strict PPT. -/
theorem combineSKFE_setup_ppt {E : CompactSKFE} {H : CircuitSetHSS} {S : TrojanSKE}
    (hE : E.IsPPT) (hH : H.IsPPT) (hS : S.IsPPT) :
    IsPPTOn encFESetupInput encBits
      (fun x => (combineSKFE E H S).setup x.secParam x.msgLen x.sizeBound) := by
  have _ := hH.setup_ppt
  have _ := hH.numShares_poly
  have _ := hH.shareLen_poly
  have _ := hH.slotSizeBound_poly
  have _ := hH.slotOutBound_poly
  have _ := hS.keyLen_poly
  have _ := hS.decSizeBound_poly
  have _ : ComputableInPolyTime H.encParam H.encParam encBits :=
    ComputableInPolyTime.of_enc_eq ComputableInPolyTime.id' fun _ => rfl
  have hInE : ComputableInPolyTime
      (fun q : (FESetupInput × H.Param) × ℕ =>
        (⟨q.1.1.secParam, trojanShareLen H S q.1.1.secParam q.1.2 q.1.1.msgLen,
          trojanSlotSizeBound H S q.1.1.secParam q.1.2 q.1.1.msgLen q.1.1.sizeBound⟩ :
          FESetupInput))
      (encProd (encProd encFESetupInput H.encParam) encUnary) encFESetupInput := by
    polytime [trojanShareLen, trojanSlotSizeBound]
  have hStepE : IsPPTOn (encProd encFESetupInput H.encParam) (encList encBits)
      (fun p => (List.range (H.numShares p.1.secParam p.2)).mapM fun _ =>
        E.setup p.1.secParam (trojanShareLen H S p.1.secParam p.2 p.1.msgLen)
          (trojanSlotSizeBound H S p.1.secParam p.2 p.1.msgLen p.1.sizeBound)) :=
    IsPPTOn.mapMWith (hE.setup_ppt.preprocess hInE) (by polytime)
  have hStepS : IsPPTOn (encProd encFESetupInput H.encParam) (encList encBits)
      (fun p => (List.range (H.numShares p.1.secParam p.2)).mapM fun _ =>
        S.keyGen p.1.secParam) :=
    IsPPTOn.mapMWith (hS.keyGen_ppt.preprocess (by polytime :
      ComputableInPolyTime (fun q : (FESetupInput × H.Param) × ℕ => q.1.1.secParam)
        (encProd (encProd encFESetupInput H.encParam) encUnary) encUnary)) (by polytime)
  have _ : ComputableInPolyTime encCombinedMSK encCombinedMSK encBits :=
    ComputableInPolyTime.of_enc_eq ComputableInPolyTime.id' fun _ => rfl
  realize_ppt [combineSKFE]

private structure KeyGenSlotInput where
  secParam : ℕ
  circuit : MultiBoolCircuit
  slotMsk : List Bool
  skeKey : List Bool

private enc_structure encKeyGenSlotInput : KeyGenSlotInput where
  secParam : encUnary, circuit : encMultiBoolCircuit, slotMsk : encBits, skeKey : encBits

/-- `(combineSKFE E H S).keyGen` is uniform strict PPT. -/
theorem combineSKFE_keyGen_ppt {E : CompactSKFE} {H : CircuitSetHSS} {S : TrojanSKE}
    (hE : E.IsPPT) (hH : H.IsPPT) (hS : S.IsPPT) :
    IsPPTOn encFEKeyGenInput encBits
      (fun x => (combineSKFE E H S).keyGen x.secParam x.msk x.circuit) := by
  have _ := decCombinedMSK_poly
  have _ := hH.decParam_poly
  have _ := hH.splitCircuit_ppt
  have _ := hS.enc_ppt
  have _ := computableInPolyTime_numOutputs
  have hTroj : ComputableInPolyTime
      (fun q : KeyGenSlotInput × List Bool =>
        trojanCircuit q.1.circuit (S.decCircuit q.1.secParam q.2 q.1.circuit.numOutputs))
      (encProd encKeyGenSlotInput encBits) encMultiBoolCircuit :=
    computableInPolyTime_trojanCircuit (by polytime)
      (hS.keyLen_poly.comp (by polytime :
        ComputableInPolyTime (fun q : KeyGenSlotInput × List Bool => q.1.secParam)
          (encProd encKeyGenSlotInput encBits) encUnary))
      (hS.decCircuit_code_poly.comp (by polytime :
        ComputableInPolyTime (fun q : KeyGenSlotInput × List Bool =>
          ((q.1.secParam, q.2), q.1.circuit.numOutputs))
          (encProd encKeyGenSlotInput encBits) (encProd (encProd encUnary encBits) encUnary)))
  have hKeyStep : IsPPTOn (encProd encKeyGenSlotInput encBits) encBits
      (fun q => E.keyGen q.1.secParam q.1.slotMsk
        (trojanCircuit q.1.circuit (S.decCircuit q.1.secParam q.2 q.1.circuit.numOutputs))) :=
    hE.keyGen_ppt.preprocess (by polytime :
      ComputableInPolyTime (fun q : KeyGenSlotInput × List Bool =>
        (⟨q.1.secParam, q.1.slotMsk,
          trojanCircuit q.1.circuit (S.decCircuit q.1.secParam q.2 q.1.circuit.numOutputs)⟩ :
          FEKeyGenInput)) (encProd encKeyGenSlotInput encBits) encFEKeyGenInput)
  have hOne : IsPPTOn encKeyGenSlotInput encBits
      (fun s => do
        let sct ← S.enc s.secParam s.skeKey (List.replicate s.circuit.numOutputs false)
        E.keyGen s.secParam s.slotMsk
          (trojanCircuit s.circuit (S.decCircuit s.secParam sct s.circuit.numOutputs))) := by
    realize_ppt
  have hMap : IsPPTOn (encProd encFEKeyGenInput encCircuitSplit) (encList encBits)
      (fun p => (List.zip p.2.slotCircuits
        (List.zip (decCombinedMSK p.1.msk).slotMsks (decCombinedMSK p.1.msk).skeKeys)).mapM
        fun (fi, mskI, kI) => do
          let sct ← S.enc p.1.secParam kI (List.replicate fi.numOutputs false)
          E.keyGen p.1.secParam mskI
            (trojanCircuit fi (S.decCircuit p.1.secParam sct fi.numOutputs))) :=
    IsPPTOn.mapMWith (hOne.preprocess (by polytime :
      ComputableInPolyTime
        (fun r : (FEKeyGenInput × CircuitSplit) × (MultiBoolCircuit × (List Bool × List Bool)) =>
          (⟨r.1.1.secParam, r.2.1, r.2.2.1, r.2.2.2⟩ : KeyGenSlotInput))
        (encProd (encProd encFEKeyGenInput encCircuitSplit)
          (encProd encMultiBoolCircuit (encProd encBits encBits))) encKeyGenSlotInput))
      (by polytime)
  have _ : ComputableInPolyTime encCombinedSK encCombinedSK encBits :=
    ComputableInPolyTime.of_enc_eq ComputableInPolyTime.id' fun _ => rfl
  realize_ppt [combineSKFE]

/-- `(combineSKFE E H S).enc` is uniform strict PPT. -/
theorem combineSKFE_enc_ppt {E : CompactSKFE} {H : CircuitSetHSS} {S : TrojanSKE}
    (hE : E.IsPPT) (hH : H.IsPPT) (hS : S.IsPPT) :
    IsPPTOn encFEEncInput encBits
      (fun x => (combineSKFE E H S).enc x.secParam x.key x.msg) := by
  have _ := decCombinedMSK_poly
  have _ := hH.decParam_poly
  have _ := hH.share_ppt
  have _ := hS.keyLen_poly
  have hIn : ComputableInPolyTime
      (fun q : (FEEncInput × List (List Bool)) × (List Bool × List Bool) =>
        (⟨q.1.1.secParam, q.2.1,
          q.2.2 ++ (List.replicate (S.keyLen q.1.1.secParam) false ++ [false])⟩ : FEEncInput))
      (encProd (encProd encFEEncInput (encList encBits)) (encProd encBits encBits))
      encFEEncInput := by
    polytime
  have hMap : IsPPTOn (encProd encFEEncInput (encList encBits)) (encList encBits)
      (fun p => (List.zip (decCombinedMSK p.1.key).slotMsks p.2).mapM fun q =>
        E.enc p.1.secParam q.1
          (q.2 ++ (List.replicate (S.keyLen p.1.secParam) false ++ [false]))) :=
    IsPPTOn.mapMWith (hE.enc_ppt.preprocess hIn) (by polytime)
  have _ : ComputableInPolyTime encCombinedCT encCombinedCT encBits :=
    ComputableInPolyTime.of_enc_eq ComputableInPolyTime.id' fun _ => rfl
  realize_ppt [combineSKFE]

/-- `(combineSKFE E H S).dec` is deterministic polynomial time. -/
theorem combineSKFE_dec_poly {E : CompactSKFE} {H : CircuitSetHSS} {S : TrojanSKE}
    (hE : E.IsPPT) (hH : H.IsPPT) :
    ComputableInPolyTime (fun x : FEDecInput => (combineSKFE E H S).dec x.secParam x.sk x.ct)
      encFEDecInput encBits := by
  have _ := decCombinedSK_poly
  have _ := decCombinedCT_poly
  have _ := hH.decParam_poly
  have _ := hH.reconstruct_poly
  have hZip : ComputableInPolyTime
      (fun x : FEDecInput =>
        List.zipWith (E.dec x.secParam) (decCombinedSK x.sk).slotSks (decCombinedCT x.ct).slotCts)
      encFEDecInput (encList encBits) := by
    have hPairs : ComputableInPolyTime
        (fun x : FEDecInput =>
          (List.zip (decCombinedSK x.sk).slotSks (decCombinedCT x.ct).slotCts).map fun p =>
            (⟨x.secParam, p.1, p.2⟩ : FEDecInput))
        encFEDecInput (encList encFEDecInput) := by polytime
    exact (hE.dec_poly.map.comp hPairs).of_enc_eq fun x => congrArg (encList encBits)
      (List.ext_getElem (by simp) fun i _ _ => by simp)
  polytime [combineSKFE]

/-- `combineSKFE E H S` is uniform strict PPT whenever `E`, `H`, and `S` are uniform strict PPT. -/
theorem combineSKFE_isPPT {E : CompactSKFE} {H : CircuitSetHSS} {S : TrojanSKE}
    (hE : E.IsPPT) (hH : H.IsPPT) (hS : S.IsPPT) : (combineSKFE E H S).IsPPT :=
  ⟨combineSKFE_setup_ppt hE hH hS, combineSKFE_keyGen_ppt hE hH hS,
    combineSKFE_enc_ppt hE hH hS, combineSKFE_dec_poly hE hH⟩

/-- **Exact multi-output correctness of `combineSKFE E H S` for arbitrary nonlinear circuits**:
holds whenever `E`, `H`, and `S` are correct. -/
theorem combineSKFE_correct {E : CompactSKFE} {H : CircuitSetHSS} {S : TrojanSKE}
    (hE : E.Correct) (hH : H.Correct) (hS : S.Correct) : (combineSKFE E H S).Correct := by
  intro κ sizeBound C hC msg hmsg mskWord hmsk skWord hsk ctWord hct
  dsimp only [combineSKFE] at hmsk hsk hct
  supp_cases hmsk with ⟨param, hparam, slotMsks, hslotMsks, skeKeys, hskeKeys, rfl⟩
  simp only [decCombinedMSK_encCombinedMSK, H.decParam_encParam] at hsk hct
  supp_cases hsk with ⟨sp, hsp, slotSks, hslotSks, rfl⟩
  supp_cases hct with ⟨shares, hshares, slotCts, hslotCts, rfl⟩
  rw [ProbComp.mem_support_mapM_iff] at hslotMsks hskeKeys hslotSks hslotCts
  obtain ⟨hshLen, hshBits⟩ := hH.share_spec κ param hparam msg shares hshares
  obtain ⟨hspLen, hspCirc⟩ := hH.split_spec κ sizeBound param hparam C hC sp hsp
  have hQ : H.numShares κ param = slotMsks.length := by
    simpa [List.length_range] using hslotMsks.length_eq
  have hQsk : H.numShares κ param = skeKeys.length := by
    simpa [List.length_range] using hskeKeys.length_eq
  have hlenSks : slotSks.length = H.numShares κ param := by
    have := hslotSks.length_eq
    simp [hspLen, ← hQ, ← hQsk] at this
    omega
  have hlenCts : slotCts.length = H.numShares κ param := by
    have := hslotCts.length_eq
    simp [← hQ, hshLen] at this
    omega
  have hZipDec : List.zipWith (E.dec κ) slotSks slotCts =
      List.zipWith MultiBoolCircuit.evalList sp.slotCircuits shares := by
    refine List.ext_getElem (by simp [hlenSks, hlenCts, hspLen, hshLen]) fun i h₁ _ => ?_
    have hi : i < H.numShares κ param := by simpa [hlenSks, hlenCts] using h₁
    have hmskI := (List.forall₂_iff_get.mp hslotMsks).2 i (by simp [hi]) (by omega)
    have hskPair := (List.forall₂_iff_get.mp hslotSks).2 i (by simp [hspLen, ← hQ, ← hQsk, hi])
      (by omega)
    have hctPair := (List.forall₂_iff_get.mp hslotCts).2 i (by simp [← hQ, hshLen, hi]) (by omega)
    have hz1 : (sp.slotCircuits.zip (slotMsks.zip skeKeys)).get
        ⟨i, by simp [hspLen, ← hQ, ← hQsk, hi]⟩ =
        (sp.slotCircuits[i], slotMsks[i], skeKeys[i]) := by simp
    have hz2 : (slotMsks.zip shares).get ⟨i, by simp [← hQ, hshLen, hi]⟩ =
        (slotMsks[i], shares[i]) := by simp
    rw [hz1] at hskPair
    rw [hz2] at hctPair
    simp only [List.get_eq_getElem, ProbComp.eval_bind, PMF.mem_support_bind_iff] at hskPair hctPair
    obtain ⟨sct, -, hskI⟩ := hskPair
    obtain ⟨hfIn, hfSize, hfOut⟩ := hspCirc sp.slotCircuits[i] (List.getElem_mem (by omega))
    have hshI : shares[i].length = sp.slotCircuits[i].numInputs := by
      rw [hshBits shares[i] (List.getElem_mem (by omega)), hmsg, hfIn]
    have hFsize : (trojanCircuit sp.slotCircuits[i]
        (S.decCircuit κ sct sp.slotCircuits[i].numOutputs)).circuit.size ≤
        trojanSlotSizeBound H S κ param C.numInputs sizeBound := by
      rw [trojanCircuit_size, trojanSlotSizeBound]
      have hds := (hS.decSize_le κ sct sp.slotCircuits[i].numOutputs).trans
        (hS.decSize_mono κ hfOut)
      omega
    have hInLen : (shares[i] ++ (List.replicate (S.keyLen κ) false ++ [false])).length =
        (trojanCircuit sp.slotCircuits[i]
          (S.decCircuit κ sct sp.slotCircuits[i].numOutputs)).numInputs := by
      simp [hshI, Nat.add_assoc]
    simp only [List.getElem_zipWith]
    rw [hE κ (trojanSlotSizeBound H S κ param C.numInputs sizeBound) _ hFsize _ hInLen _
      (by simpa [trojanShareLen, hfIn] using hmskI) _ hskI _ hctPair,
      ← List.append_assoc, trojanCircuit_evalList_false _ _ hshI (by simp)]
  simp only [combineSKFE, decCombinedSK_encCombinedSK, decCombinedCT_encCombinedCT,
    H.decParam_encParam, hZipDec]
  exact hH.reconstruct_eval κ param hparam C msg hmsg shares hshares sp hsp

private theorem sublinear_encList_bits {xs : List (List Bool)} {Q A B num den : ℕ}
    (hB : 1 ≤ B) (hQ : xs.length ≤ Q) (hA : 1 ≤ A)
    (hEach : ∀ c ∈ xs, c.length ^ den ≤ A ^ den * B ^ num) :
    (encList encBits xs).length ^ den ≤ (Q * (3 * A)) ^ den * B ^ num := by
  rcases Nat.eq_zero_or_pos den with rfl | hden
  · simpa using Nat.one_le_pow num B hB
  · cases xs with
    | nil => simp [Nat.zero_pow hden]
    | cons y ys =>
      set M := (y :: ys).toFinset.sup List.length
      obtain ⟨c₀, hc₀mem, hc₀eq⟩ := Finset.exists_mem_eq_sup _
        ⟨y, List.mem_toFinset.mpr List.mem_cons_self⟩ List.length
      have hMpow : M ^ den ≤ A ^ den * B ^ num := by
        rw [show M = c₀.length from hc₀eq]; exact hEach c₀ (List.mem_toFinset.mp hc₀mem)
      have hlen : (encList encBits (y :: ys)).length ≤ Q * (2 * M + 1) :=
        (length_encList_le encBits _ fun a ha =>
          Finset.le_sup (f := List.length) (List.mem_toFinset.mpr ha)).trans
          (Nat.mul_le_mul_right _ hQ)
      rcases Nat.eq_zero_or_pos M with hM0 | hMpos
      · exact (Nat.pow_le_pow_left (hlen.trans (Nat.mul_le_mul_left Q (by omega))) den).trans
          (Nat.le_mul_of_pos_right _ (Nat.one_le_pow num B hB))
      · calc (encList encBits (y :: ys)).length ^ den
            ≤ ((Q * 3) * M) ^ den := Nat.pow_le_pow_left (hlen.trans (by nlinarith)) den
          _ = (Q * 3) ^ den * M ^ den := mul_pow _ _ _
          _ ≤ (Q * 3) ^ den * (A ^ den * B ^ num) := Nat.mul_le_mul_left _ hMpow
          _ = (Q * (3 * A)) ^ den * B ^ num := by rw [← mul_assoc, ← mul_pow, mul_assoc]

private theorem sublinear_slotCt_step {num den cE dE cK dK cD dD κ msgLen sizeBound l' S' ctLen : ℕ}
    {pE pL pS pO pD : ℕ → ℕ} (hlt : num < den)
    (hsub : ctLen ^ den ≤ pE (κ + l') ^ den * (S' + 1) ^ num)
    (hLle : l' ≤ msgLen + pL (κ + msgLen) + cK * (κ + 1) ^ dK + 1)
    (hSle : S' ≤ pS (κ + msgLen) * (sizeBound + 1) +
      pD κ * (pO (κ + msgLen) * (sizeBound + 1) + 1) + 3 * (pO (κ + msgLen) * (sizeBound + 1)) + 1)
    (hcE : ∀ n, pE n ≤ cE * (n + 1) ^ dE) (hcD : pD κ ≤ cD * (κ + 1) ^ dD) :
    let pA := pS (κ + msgLen) + cD * (κ + msgLen + 1) ^ dD * (pO (κ + msgLen) + 1) +
      3 * pO (κ + msgLen) + 2
    let pL' := pL (κ + msgLen) + cK * (κ + msgLen + 1) ^ dK + 1
    ctLen ^ den ≤ ((cE * (κ + msgLen + pL' + 1) ^ dE + 1) * pA) ^ den * (sizeBound + 1) ^ num := by
  intro pA pL'
  have hKmono : cK * (κ + 1) ^ dK ≤ cK * (κ + msgLen + 1) ^ dK := by gcongr; omega
  have hDmono : pD κ ≤ cD * (κ + msgLen + 1) ^ dD := hcD.trans (by gcongr; omega)
  have hDterm : pD κ * (pO (κ + msgLen) * (sizeBound + 1) + 1) ≤
      cD * (κ + msgLen + 1) ^ dD * (pO (κ + msgLen) + 1) * (sizeBound + 1) :=
    (Nat.mul_le_mul hDmono
      (show pO (κ + msgLen) * (sizeBound + 1) + 1 ≤ (pO (κ + msgLen) + 1) * (sizeBound + 1) by
        nlinarith)).trans_eq (by ring)
  have hSbound : S' + 1 ≤ pA * (sizeBound + 1) := by dsimp only [pA]; nlinarith
  have hpEbound : pE (κ + l') ≤ cE * (κ + msgLen + pL' + 1) ^ dE + 1 :=
    (hcE _).trans ((Nat.mul_le_mul_left cE
      (Nat.pow_le_pow_left (by dsimp only [pL']; omega) dE)).trans (Nat.le_succ _))
  have hApow : pA ^ num ≤ pA ^ den := Nat.pow_le_pow_right (by dsimp only [pA]; omega) hlt.le
  calc ctLen ^ den
      ≤ (cE * (κ + msgLen + pL' + 1) ^ dE + 1) ^ den * (pA * (sizeBound + 1)) ^ num :=
        hsub.trans (Nat.mul_le_mul (Nat.pow_le_pow_left hpEbound den)
          (Nat.pow_le_pow_left hSbound num))
    _ ≤ ((cE * (κ + msgLen + pL' + 1) ^ dE + 1) * pA) ^ den * (sizeBound + 1) ^ num := by
        rw [mul_pow, ← mul_assoc, mul_pow]
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hApow)

/-- **Sublinear ciphertext compactness of `combineSKFE E H S`**: preserves the exact sublinear
exponent `num / den = 1 - σ` of `E` whenever `H` and `S` satisfy `HasCompactParams`. -/
theorem combineSKFE_hasSublinearCiphertext {E : CompactSKFE} {H : CircuitSetHSS} {S : TrojanSKE}
    (hE : E.HasSublinearCiphertext) (hH : H.HasCompactParams) (hS : S.HasCompactParams) :
    (combineSKFE E H S).HasSublinearCiphertext := by
  obtain ⟨num, den, pE, hden, hlt, hpE, hEsub⟩ := hE
  obtain ⟨pQ, hpQ, hQle⟩ := hH.numShares_poly
  obtain ⟨pL, hpL, hLle⟩ := hH.shareLen_poly
  obtain ⟨pS, hpS, hSle⟩ := hH.slotSizeBound_linear
  obtain ⟨pO, hpO, hOle⟩ := hH.slotOutBound_linear
  obtain ⟨pD, hpD, hDle⟩ := hS.decSize_linear
  obtain ⟨cE, dE, hcE⟩ := polynomiallyBounded_iff_le.mp hpE
  obtain ⟨cK, dK, hcK⟩ := polynomiallyBounded_iff_le.mp hS.keyLen_poly
  obtain ⟨cD, dD, hcD⟩ := polynomiallyBounded_iff_le.mp hpD
  obtain ⟨cQ, dQ, hcQ⟩ := polynomiallyBounded_iff_le.mp hpQ
  let pA (n : ℕ) := pS n + cD * (n + 1) ^ dD * (pO n + 1) + 3 * pO n + 2
  let pL' (n : ℕ) := pL n + cK * (n + 1) ^ dK + 1
  let p (n : ℕ) := cQ * (n + 1) ^ dQ * (3 * ((cE * (n + pL' n + 1) ^ dE + 1) * pA n))
  refine ⟨num, den, p, hden, hlt,
    by have : PolynomiallyBounded pA := by fun_prop
       have : PolynomiallyBounded pL' := by fun_prop
       fun_prop,
    fun κ msgLen sizeBound msg hmsg mskWord hmsk ctWord hct => ?_⟩
  dsimp only [combineSKFE] at hmsk hct
  supp_cases hmsk with ⟨param, hparam, slotMsks, hslotMsks, skeKeys, _, rfl⟩
  simp only [decCombinedMSK_encCombinedMSK, H.decParam_encParam] at hct
  supp_cases hct with ⟨shares, hshares, slotCts, hslotCts, rfl⟩
  rw [ProbComp.mem_support_mapM_iff] at hslotMsks hslotCts
  obtain ⟨hshLen, hshBits⟩ := hH.share_spec κ param hparam msg shares hshares
  have hQlen : slotMsks.length = H.numShares κ param := by
    simpa [List.length_range] using hslotMsks.length_eq.symm
  have hCtLenEq : slotCts.length = H.numShares κ param := by
    have := hslotCts.length_eq; simp [hQlen, hshLen] at this; omega
  have hCtLen : slotCts.length ≤ cQ * (κ + msgLen + 1) ^ dQ :=
    hCtLenEq.le.trans ((hQle κ param hparam).trans ((hcQ κ).trans
      (Nat.mul_le_mul_left cQ (Nat.pow_le_pow_left (by omega) dQ))))
  simp only [IsSublinearBound, encCombinedCT_apply, encCombinedCTFields]
  refine sublinear_encList_bits (Nat.succ_pos sizeBound) hCtLen
    (Nat.mul_pos (Nat.succ_pos _) (by dsimp only [pA]; omega)) fun c hc => ?_
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
  have hiQ : i < H.numShares κ param := by omega
  have hmskI := (List.forall₂_iff_get.mp hslotMsks).2 i (by simp [hiQ]) (by omega)
  have hctI := (List.forall₂_iff_get.mp hslotCts).2 i (by simp [hQlen, hshLen, hiQ]) hi
  simp only [List.get_eq_getElem, List.getElem_zip] at hctI
  have hpadLen : (shares[i] ++ (List.replicate (S.keyLen κ) false ++ [false])).length =
      trojanShareLen H S κ param msgLen := by
    simp [trojanShareLen, hshBits shares[i] (List.getElem_mem (by omega)), hmsg, Nat.add_assoc]
  exact sublinear_slotCt_step hlt
    (hEsub κ (trojanShareLen H S κ param msgLen)
      (trojanSlotSizeBound H S κ param msgLen sizeBound) _ hpadLen _ hmskI _ hctI)
    (by have := hLle κ param msgLen hparam; have := hcK κ; dsimp only [trojanShareLen]; omega)
    (by have h1 := hSle κ param msgLen sizeBound hparam
        have h2 := hOle κ param msgLen sizeBound hparam
        have h3 := (hDle κ (H.slotOutBound κ param msgLen sizeBound)).trans
          (Nat.mul_le_mul_left (pD κ) (h2.trans (Nat.le_add_right _ 1)))
        dsimp only [trojanSlotSizeBound]; omega)
    hcE (hcD κ)

/-! ### Multi-CT independent-slot view factorization and `SlotMode` hybrids -/

/-- Default empty circuit used for total out-of-bounds `List.getD` lookups. -/
@[expose] def emptyCircuit : MultiBoolCircuit :=
  ⟨0, 0, Circuit.wiring signature Fin.elim0⟩

/-- Shared `SetHSS` randomness sampled once per combined challenge view. -/
structure CombinedShareSample (H : CircuitSetHSS) where
  /-- `SetHSS` setup parameters from `H.setup κ`. -/
  hssParam : H.Param
  /-- Circuit split `(slotCircuits, recAux)` from `H.splitCircuit`. -/
  split : CircuitSplit
  /-- Challenge message shares from `H.share`. -/
  challengeShares : List (List Bool)
  /-- Auxiliary message shares from `auxMsgs.mapM (H.share κ hssParam)`. -/
  auxShares : List (List (List Bool))

/-- Sample all `SetHSS` randomness `(param, sp, challengeShares, auxShares)`. -/
@[expose] noncomputable def sampleCombinedShares (H : CircuitSetHSS) (κ : ℕ)
    (C : MultiBoolCircuit) (msg : List Bool) (auxMsgs : List (List Bool)) :
    ProbComp (CombinedShareSample H) := do
  let param ← H.setup κ
  let sp ← H.splitCircuit κ param C
  let chShares ← H.share κ param msg
  let auxShares ← auxMsgs.mapM (H.share κ param)
  pure ⟨param, sp, chShares, auxShares⟩

/-- Per-slot hybrid mode in the `ABSV15` / `JKMS20` Trojan-SKE switch. -/
inductive SlotMode where
  /-- Real mode: `sct ← S.enc K 0^{m}`, `ct^* ← E.enc msk (s_i, 0, false)`. -/
  | real
  /-- Intermediate Trojan-key mode: `sct ← S.enc K (f_i(s_i))`, `ct^*` uses `(s_i, 0, false)`. -/
  | trojanKey
  /-- Full Trojan mode: `sct ← S.enc K (f_i(s_i))`, `ct^* ← E.enc msk (0, K, true)`. -/
  | trojanFull
  deriving DecidableEq

/-- Single-slot encoded `SKFEView` distribution in hybrid mode `mode`. -/
@[expose] noncomputable def slotViewWithMode (E : CompactSKFE) (H : CircuitSetHSS) (S : TrojanSKE)
    (κ sizeBound : ℕ) (param : H.Param) (msgLen : ℕ) (mode : SlotMode)
    (f : MultiBoolCircuit) (s : List Bool) (auxSlotShares : List (List Bool)) :
    ProbComp (List Bool) := do
  let l' := trojanShareLen H S κ param msgLen
  let S' := trojanSlotSizeBound H S κ param msgLen sizeBound
  let msk ← E.setup κ l' S'
  let K ← S.keyGen κ
  let skeMsg := if mode = .real then List.replicate f.numOutputs false else f.evalList s
  let sct ← S.enc κ K skeMsg
  let sk ← E.keyGen κ msk (trojanCircuit f (S.decCircuit κ sct f.numOutputs))
  let pad0 := List.replicate (S.keyLen κ) false ++ [false]
  let ctMsg := if mode = .trojanFull then
      List.replicate (H.shareLen κ param msgLen) false ++ K ++ [true]
    else s ++ pad0
  let ct ← E.enc κ msk ctMsg
  let auxCts ← auxSlotShares.mapM fun a => E.enc κ msk (a ++ pad0)
  pure (encSKFEView ⟨sk, ct, auxCts⟩)

/-- Independent `Q`-slot list of encoded `SKFEView`s with per-slot mode schedule `modes`. -/
@[expose] noncomputable def slotViewsDistWithMode (E : CompactSKFE) (H : CircuitSetHSS)
    (S : TrojanSKE) (κ sizeBound : ℕ) (param : H.Param) (msgLen : ℕ)
    (sp : CircuitSplit) (chShares : List (List Bool)) (auxShares : List (List (List Bool)))
    (modes : ℕ → SlotMode) : ProbComp (List (List Bool)) :=
  (List.range (H.numShares κ param)).mapM fun i =>
    slotViewWithMode E H S κ sizeBound param msgLen (modes i)
      (sp.slotCircuits.getD i emptyCircuit) (chShares.getD i [])
      (auxShares.map fun sh => sh.getD i [])

/-- Pack `Q` per-slot encoded `SKFEView`s together with `(hssParamWord, auxCount, recAux)` into a
combined encoded `SKFEView` of `combineSKFE E H S`. -/
@[expose] def packCombinedView (hssParamWord : List Bool) (auxCount : ℕ) (recAux : List Bool)
    (slotViews : List (List Bool)) : List Bool :=
  let decoded := slotViews.map decSKFEView
  let sk := encCombinedSK ⟨hssParamWord, decoded.map SKFEView.sk, recAux⟩
  let ct := encCombinedCT ⟨decoded.map SKFEView.ct⟩
  let auxCts := (List.range auxCount).map fun r =>
    encCombinedCT ⟨decoded.map fun v => v.auxCts.getD r []⟩
  encSKFEView ⟨sk, ct, auxCts⟩

/-- Explicit upper bound on `(packCombinedView hssParamWord auxCount recAux slotViews).length`
whenever `slotViews.length ≤ Q` and every `v ∈ slotViews` has `v.length ≤ wSlot`. -/
@[expose] def combinedViewWidth (paramLen recAuxLen Q auxCount wSlot : ℕ) : ℕ :=
  2 * (2 * paramLen + 1 + (2 * (Q * (2 * wSlot + 1)) + 1 + recAuxLen)) + 1 +
    (2 * (Q * (2 * wSlot + 1)) + 1 + auxCount * (2 * (Q * (2 * wSlot + 1)) + 1))

private theorem decSKFEView_lengths_le (v : List Bool) :
    (decSKFEView v).sk.length ≤ v.length ∧
    (decSKFEView v).ct.length ≤ v.length ∧
    ∀ r, ((decSKFEView v).auxCts.getD r []).length ≤ v.length := by
  have h1 := length_undelimit_add_dropDelimited_le v
  have h2 := length_undelimit_add_dropDelimited_le (dropDelimited v)
  refine ⟨by simp only [decSKFEView]; omega, by simp only [decSKFEView]; omega, fun r => ?_⟩
  simp only [decSKFEView]
  by_cases hr : r < (frames (dropDelimited (dropDelimited v))).length
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr, Option.getD_some]
    have hlen : ∀ w : List Bool, ((frames w).map List.length).sum ≤ w.length := by
      intro w
      induction h : w.length using Nat.strong_induction_on generalizing w with
      | _ n ih =>
        rw [frames]
        split_ifs with hw
        · simp
        · have hstep := ih (dropDelimited w).length (h ▸ length_dropDelimited_lt hw) _ rfl
          have hsp := length_undelimit_add_dropDelimited_le w
          simp only [List.map_cons, List.sum_cons]
          omega
    have hle := List.single_le_sum (fun x _ => Nat.zero_le x) _
      (List.mem_map_of_mem (f := List.length) (List.getElem_mem hr))
    have hsum := hlen (dropDelimited (dropDelimited v))
    omega
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none]
    exact Nat.zero_le _

/-- Length bound for `packCombinedView` whenever `slotViews.length ≤ Q` and every slot view has
length at most `wSlot`. -/
theorem length_packCombinedView_le {hssParamWord recAux : List Bool} {auxCount Q wSlot : ℕ}
    {slotViews : List (List Bool)} (hLen : slotViews.length ≤ Q)
    (hBound : ∀ v ∈ slotViews, v.length ≤ wSlot) :
    (packCombinedView hssParamWord auxCount recAux slotViews).length ≤
      combinedViewWidth hssParamWord.length recAux.length Q auxCount wSlot := by
  have hProj (proj : SKFEView → List Bool)
      (hp : ∀ v, (proj (decSKFEView v)).length ≤ v.length) :
      (encList encBits ((slotViews.map decSKFEView).map proj)).length ≤ Q * (2 * wSlot + 1) :=
    (length_encList_le encBits _ fun x hx => by
      obtain ⟨_, h1, rfl⟩ := List.mem_map.mp hx
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp h1
      exact (hp v).trans (hBound v hv)).trans
      (Nat.mul_le_mul_right _ (by simpa using hLen))
  have hSks := hProj SKFEView.sk fun v => (decSKFEView_lengths_le v).1
  have hCts := hProj SKFEView.ct fun v => (decSKFEView_lengths_le v).2.1
  have hAux : (encList encBits ((List.range auxCount).map fun r =>
      encCombinedCT ⟨(slotViews.map decSKFEView).map fun v => v.auxCts.getD r []⟩)).length ≤
      auxCount * (2 * (Q * (2 * wSlot + 1)) + 1) :=
    (length_encList_le encBits _ fun x hx => by
      obtain ⟨r, -, rfl⟩ := List.mem_map.mp hx
      simpa only [Turing.MultiTapeTM.encBits_apply, encCombinedCT_apply, encCombinedCTFields] using
        hProj (fun v => v.auxCts.getD r []) fun v => (decSKFEView_lengths_le v).2.2 r).trans
      (by simp)
  simp only [encCombinedCT_apply, encCombinedCTFields] at hAux
  simp only [packCombinedView, combinedViewWidth, encSKFEView_apply, encSKFEViewFields,
    encCombinedSK_apply, encCombinedSKFields, encCombinedCT_apply, encCombinedCTFields,
    Turing.MultiTapeTM.encProd_apply, Turing.MultiTapeTM.encBits_apply, List.length_append,
    length_delimit]
  omega

private theorem list_zip_eq_map_range {α β : Type} {Q : ℕ} (d₁ : α) (d₂ : β)
    {l₁ : List α} {l₂ : List β} (h₁ : l₁.length = Q) (h₂ : l₂.length = Q) :
    List.zip l₁ l₂ = (List.range Q).map fun i => (l₁.getD i d₁, l₂.getD i d₂) :=
  List.ext_getElem (by simp [h₁, h₂]) fun i hi _ => by
    have hiQ : i < Q := by simpa [h₁, h₂] using hi
    simp [List.getD_eq_getElem?_getD, hiQ, h₁, h₂]

private theorem combineSKFE_auxCts_eq_bind_shares {E : CompactSKFE} {H : CircuitSetHSS}
    {κ : ℕ} {param : H.Param} {pad0 : List Bool} {auxMsgs : List (List Bool)}
    {slotMsks : List (List Bool)} (hQ : slotMsks.length = H.numShares κ param)
    (hShareLen : ∀ a ∈ auxMsgs, ∀ sh ∈ (ProbComp.eval (H.share κ param a)).support,
      sh.length = H.numShares κ param) :
    ProbComp.eval (auxMsgs.mapM fun a => do
      let sh ← H.share κ param a
      let cts ← (List.zip slotMsks sh).mapM fun p => E.enc κ p.1 (p.2 ++ pad0)
      pure (encCombinedCT ⟨cts⟩)) =
    (ProbComp.eval (auxMsgs.mapM (H.share κ param))).bind fun auxSh =>
      (ProbComp.eval (auxSh.mapM fun sh =>
        (List.range (H.numShares κ param)).mapM fun i =>
          E.enc κ (slotMsks.getD i []) (sh.getD i [] ++ pad0))).map
        (List.map fun cts => encCombinedCT ⟨cts⟩) := by
  rw [ProbComp.eval_mapM_bind_snd auxMsgs (H.share κ param) (fun sh => do
    let cts ← (List.zip slotMsks sh).mapM fun p => E.enc κ p.1 (p.2 ++ pad0)
    pure (encCombinedCT ⟨cts⟩))]
  refine PMF.bind_congr_on_support _ _ _ fun auxSh hauxSh => ?_
  have hF2 := (ProbComp.mem_support_mapM_iff _ _ _).mp hauxSh
  rw [show (auxSh.mapM fun sh => do
        let cts ← (List.zip slotMsks sh).mapM fun p => E.enc κ p.1 (p.2 ++ pad0)
        pure (encCombinedCT ⟨cts⟩)) =
      (List.map fun cts => encCombinedCT ⟨cts⟩) <$>
      auxSh.mapM (fun sh => (List.zip slotMsks sh).mapM fun p => E.enc κ p.1 (p.2 ++ pad0)) from by
        rw [List.map_mapM]
        exact List.mapM_congr_left fun _ _ => by simp only [map_eq_pure_bind],
    ProbComp.eval_map]
  refine congrArg (PMF.map _ ∘ ProbComp.eval) (List.mapM_congr_left fun sh hsh => ?_)
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hsh
  have hshL : auxSh[j].length = H.numShares κ param :=
    hShareLen _ (List.getElem_mem (hF2.length_eq ▸ hj)) _
      ((List.forall₂_iff_get.mp hF2).2 j (hF2.length_eq ▸ hj) hj)
  rw [list_zip_eq_map_range [] [] hQ hshL, List.mapM_map]
  rfl

private theorem combineSKFE_viewDist_reorder_slot_draws {E : CompactSKFE} {H : CircuitSetHSS}
    {S : TrojanSKE} {κ : ℕ} {param : H.Param} {sp : CircuitSplit} {msg : List Bool}
    {auxMsgs : List (List Bool)} {ps : List (List Bool × List Bool)}
    (hspL : sp.slotCircuits.length = H.numShares κ param) (hpsL : ps.length = H.numShares κ param)
    (hShareLen : ∀ m ∈ msg :: auxMsgs, ∀ sh ∈ (ProbComp.eval (H.share κ param m)).support,
      sh.length = H.numShares κ param) :
    let Q := H.numShares κ param
    let pad0 := List.replicate (S.keyLen κ) false ++ [false]
    ((ProbComp.eval ((List.zip sp.slotCircuits (List.zip (ps.map Prod.fst) (ps.map Prod.snd))).mapM
      fun q => do
        let sct ← S.enc κ q.2.2 (List.replicate q.1.numOutputs false)
        E.keyGen κ q.2.1 (trojanCircuit q.1 (S.decCircuit κ sct q.1.numOutputs)))).bind fun sks =>
      (ProbComp.eval (H.share κ param msg)).bind fun chSh =>
        (ProbComp.eval ((List.zip (ps.map Prod.fst) chSh).mapM fun q =>
          E.enc κ q.1 (q.2 ++ pad0))).bind fun cts =>
          (ProbComp.eval (auxMsgs.mapM fun a => do
            let sh ← H.share κ param a
            let act ← (List.zip (ps.map Prod.fst) sh).mapM fun q => E.enc κ q.1 (q.2 ++ pad0)
            pure (encCombinedCT ⟨act⟩))).bind fun auxCts =>
            PMF.pure (encSKFEView ⟨encCombinedSK ⟨H.encParam param, sks, sp.recAux⟩,
              encCombinedCT ⟨cts⟩, auxCts⟩)) =
    (ProbComp.eval (H.share κ param msg)).bind fun chSh =>
      (ProbComp.eval (auxMsgs.mapM (H.share κ param))).bind fun auxSh =>
        (ProbComp.eval ((List.range Q).mapM fun i => do
          let f := sp.slotCircuits.getD i emptyCircuit
          let sct ← S.enc κ (ps.getD i ([], [])).2 (List.replicate f.numOutputs false)
          E.keyGen κ (ps.getD i ([], [])).1
            (trojanCircuit f (S.decCircuit κ sct f.numOutputs)))).bind
        fun sks =>
          (ProbComp.eval ((List.range Q).mapM fun i =>
            E.enc κ (ps.getD i ([], [])).1 (chSh.getD i [] ++ pad0))).bind fun cts =>
            (ProbComp.eval ((List.range Q).mapM fun i =>
              auxSh.mapM fun sh =>
                E.enc κ (ps.getD i ([], [])).1 (sh.getD i [] ++ pad0))).map fun auxMat =>
              encSKFEView ⟨encCombinedSK ⟨H.encParam param, sks, sp.recAux⟩,
                encCombinedCT ⟨cts⟩,
                (List.range auxMsgs.length).map fun r =>
                  encCombinedCT ⟨auxMat.map fun col => col.getD r []⟩⟩ := by
  intro Q pad0
  have hFst (i : ℕ) : (ps.map Prod.fst).getD i [] = (ps.getD i ([], [])).1 := by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map]; cases ps[i]? <;> rfl
  rw [show List.zip (ps.map Prod.fst) (ps.map Prod.snd) = ps from
      List.ext_getElem (by simp) (fun i _ _ => by simp),
    list_zip_eq_map_range emptyCircuit ([], []) hspL hpsL, List.mapM_map, PMF.bind_comm]
  refine PMF.bind_congr_on_support _ _ _ fun chSh hchSh => ?_
  have hAuxR := combineSKFE_auxCts_eq_bind_shares (E := E) (H := H) (param := param) (pad0 := pad0)
    (slotMsks := ps.map Prod.fst) (by simp [hpsL])
    (fun a ha sh hsh => hShareLen a (List.mem_cons_of_mem msg ha) sh hsh)
  rw [list_zip_eq_map_range [] [] (by simp [hpsL]) (hShareLen msg List.mem_cons_self chSh hchSh),
    List.mapM_map,
    List.mapM_congr_left
      (f := (fun q : List Bool × List Bool => E.enc κ q.1 (q.2 ++ pad0)) ∘
        fun i => ((ps.map Prod.fst).getD i [], chSh.getD i []))
      (g := fun i => E.enc κ (ps.getD i ([], [])).1 (chSh.getD i [] ++ pad0))
      fun i _ => by simp only [Function.comp_apply, hFst i]]
  simp only [hAuxR, pmf_norm]
  conv_lhs =>
    arg 2
    ext sks
    rw [PMF.bind_comm]
  rw [PMF.bind_comm]
  refine PMF.bind_congr_on_support _ _ _ fun auxSh hauxSh =>
    PMF.bind_congr_on_support _ _ _ fun sks _ =>
    PMF.bind_congr_on_support _ _ _ fun cts _ => ?_
  rw [ProbComp.eval_mapM_transpose ([] : List Bool) auxSh (List.range Q) (fun sh i =>
      E.enc κ ((ps.map Prod.fst).getD i []) (sh.getD i [] ++ pad0)),
    List.mapM_congr_left
      (g := fun i => auxSh.mapM fun sh => E.enc κ (ps.getD i ([], [])).1 (sh.getD i [] ++ pad0))
      fun i _ => by simp only [hFst i],
    PMF.bind_map, ((ProbComp.mem_support_mapM_iff _ _ _).mp hauxSh).length_eq.symm]
  simp only [List.map_map, Function.comp_def, PMF.map]

/-- **Exact multi-CT independent-slot view factorization**: `combineSKFE`'s full multi-CT challenge
view factors as sampling `SetHSS` randomness `st ← sampleCombinedShares`, then independently
sampling all `Q` per-slot views in `.real` mode and deterministically packing via
`packCombinedView`. -/
theorem combineSKFE_viewDist_eq_bind_slots {E : CompactSKFE} {H : CircuitSetHSS} {S : TrojanSKE}
    {κ sizeBound : ℕ} {C : MultiBoolCircuit} {msg : List Bool} {auxMsgs : List (List Bool)}
    (hShareLen : ∀ param ∈ (ProbComp.eval (H.setup κ)).support,
      ∀ m ∈ msg :: auxMsgs, ∀ sh ∈ (ProbComp.eval (H.share κ param m)).support,
        sh.length = H.numShares κ param)
    (hSplitLen : ∀ param ∈ (ProbComp.eval (H.setup κ)).support,
      ∀ sp ∈ (ProbComp.eval (H.splitCircuit κ param C)).support,
        sp.slotCircuits.length = H.numShares κ param) :
    (combineSKFE E H S).viewDist κ sizeBound C msg auxMsgs =
      (ProbComp.eval (sampleCombinedShares H κ C msg auxMsgs)).bind fun st =>
        (ProbComp.eval (slotViewsDistWithMode E H S κ sizeBound st.hssParam C.numInputs
          st.split st.challengeShares st.auxShares (fun _ => .real))).map
          (packCombinedView (H.encParam st.hssParam) auxMsgs.length st.split.recAux) := by
  simp only [CompactSKFE.viewDist, combineSKFE, sampleCombinedShares, pmf_norm,
    decCombinedMSK_encCombinedMSK, H.decParam_encParam]
  refine PMF.bind_congr_on_support _ _ _ fun param hparam => ?_
  set Q := H.numShares κ param
  set l' := trojanShareLen H S κ param C.numInputs
  set S' := trojanSlotSizeBound H S κ param C.numInputs sizeBound
  set pad0 := List.replicate (S.keyLen κ) false ++ [false]
  rw [ProbComp.eval_mapM_pair_bind (List.range Q) (fun _ => E.setup κ l' S') (fun _ => S.keyGen κ),
    PMF.bind_comm]
  refine PMF.bind_congr_on_support _ _ _ fun sp hsp => ?_
  rw [PMF.bind_congr_on_support _ _ _ fun ps hps =>
    combineSKFE_viewDist_reorder_slot_draws (E := E) (H := H) (S := S) (param := param) (sp := sp)
      (msg := msg) (auxMsgs := auxMsgs) (hSplitLen param hparam sp hsp)
      (by simpa [List.length_range] using
        ((ProbComp.mem_support_mapM_iff _ _ _).mp hps).length_eq.symm)
      (hShareLen param hparam),
    PMF.bind_comm]
  refine PMF.bind_congr_on_support _ _ _ fun chSh _ => ?_
  rw [PMF.bind_comm]
  refine PMF.bind_congr_on_support _ _ _ fun auxSh _ => ?_
  change _ = (ProbComp.eval _).map fun ls =>
    packCombinedView (H.encParam param) auxMsgs.length sp.recAux ls
  simpa only [slotViewsDistWithMode, slotViewWithMode, packCombinedView, ↓reduceIte, reduceCtorEq,
    bind_assoc, pure_bind, List.mapM_map, List.map_map, Function.comp_def, Q, l', S', pad0] using
    ProbComp.eval_mapM_fuse_three_pack ([], []) Q
      (fun _ => do let msk ← E.setup κ l' S'; let K ← S.keyGen κ; pure (msk, K))
      (fun i p => do
        let f := sp.slotCircuits.getD i emptyCircuit
        let sct ← S.enc κ p.2 (List.replicate f.numOutputs false)
        E.keyGen κ p.1 (trojanCircuit f (S.decCircuit κ sct f.numOutputs)))
      (fun i p => E.enc κ p.1 (chSh.getD i [] ++ pad0))
      (fun i p => auxSh.mapM fun sh => E.enc κ p.1 (sh.getD i [] ++ pad0))
      (fun sk ct auxCts => encSKFEView ⟨sk, ct, auxCts⟩)
      (fun v => (decSKFEView v).sk) (fun v => (decSKFEView v).ct) (fun v => (decSKFEView v).auxCts)
      (fun _ _ _ => by simp only [decSKFEView_encSKFEView])
      (fun _ _ _ => by simp only [decSKFEView_encSKFEView])
      (fun _ _ _ => by simp only [decSKFEView_encSKFEView])
      (fun sks cts auxMat => encSKFEView ⟨encCombinedSK ⟨H.encParam param, sks, sp.recAux⟩,
        encCombinedCT ⟨cts⟩,
        (List.range auxMsgs.length).map fun r =>
          encCombinedCT ⟨auxMat.map fun col => col.getD r []⟩⟩)

/-! ### `PackViewInput` and polynomial-time view packing -/

/-- Structured input to `packCombinedView`. -/
structure PackViewInput where
  /-- Framed `SetHSS` setup parameters `H.encParam param`. -/
  hssParamWord : List Bool
  /-- Number of auxiliary ciphertexts `auxMsgs.length`. -/
  auxCount : ℕ
  /-- Public `SetHSS` reconstruction metadata `recAux`. -/
  recAux : List Bool
  /-- Per-slot encoded `SKFEView`s. -/
  slotViews : List (List Bool)

/-- Framed binary encoding of `PackViewInput`. -/
enc_structure encPackViewInput : PackViewInput where
  hssParamWord : encBits, auxCount : encUnary, recAux : encBits, slotViews : (encList encBits)

/-- `packCombinedView` is deterministic polynomial time. -/
theorem packCombinedView_polyTime :
    ComputableInPolyTime
      (fun x : PackViewInput => packCombinedView x.hssParamWord x.auxCount x.recAux x.slotViews)
      encPackViewInput encBits := by
  have _ := decSKFEView_poly
  have _ : ComputableInPolyTime encSKFEView encSKFEView encBits :=
    ComputableInPolyTime.of_enc_eq ComputableInPolyTime.id' fun _ => rfl
  have _ : ComputableInPolyTime encCombinedSK encCombinedSK encBits :=
    ComputableInPolyTime.of_enc_eq ComputableInPolyTime.id' fun _ => rfl
  have _ : ComputableInPolyTime encCombinedCT encCombinedCT encBits :=
    ComputableInPolyTime.of_enc_eq ComputableInPolyTime.id' fun _ => rfl
  polytime [packCombinedView]

end Cslib.Crypto.Obfuscation.FE.Amplify
