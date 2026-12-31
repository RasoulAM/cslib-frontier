/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Computational.Obfuscation.FEToIO.SubTree
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Computability.Probabilistic.Sampling
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime

/-!
# Strict-PPT and polynomial-time reduction wrappers for the `FEToIO` hybrid proof

Constructs the five reduction wrappers used across the recursive `CompactPKFE`-to-`iO` hybrid
proof (`treeProgOfSubTreeView`, `subTreeOfPKFEView`, `otpKeyGenProg`, `prfKeyGenProg`, and
`liftStepProg`), proves their uniform polynomial-time / strict-PPT certificates, establishes exact
word-level semantic agreement with `NodeCircuit.normalNodeOut` and `Slowdown.feEncRunCoins`, and
bundles their uniform polynomial circuit-size overhead schedules into `TreeHopOverheads`.

## Main definitions

* `Cslib.Crypto.Obfuscation.FEToIO.subTreeOfPKFEView`: deterministic projection turning an encoded
  `PKFEView` into an encoded `SubTreeView` (at both internal and leaf levels).
* `Cslib.Crypto.Obfuscation.FEToIO.OtpHopAux`, `encOtpHopAux`, `otpKeyGenProg`: strict-PPT wrapper
  for trapdoor OTP GGM multi-query hops.
* `Cslib.Crypto.Obfuscation.FEToIO.updatePrefWord`, `childPtWord`, `feEncChildWord`,
  `PrfHopAux`, `encPrfHopAux`, `prfKeyGenProg`: strict-PPT wrapper for normal-mode PRF GGM
  multi-query hops.
* `Cslib.Crypto.Obfuscation.FEToIO.LiftHopAux`, `encLiftHopAux`, `liftStepProg`: strict-PPT
  recursive level-lifting wrapper embedding a child `SubTreeView` into its parent level.
* `Cslib.Crypto.Obfuscation.FEToIO.TreeHopOverheads`: bundled monotone polynomial circuit-size
  overhead schedules and concrete `CircuitIndistinguishableAt` transfer laws for all five wrappers.

## Main results

* `Cslib.Crypto.Obfuscation.FEToIO.feEncChildWord_eq_ofFn_feEncRunCoins`,
  `childPtWord_eq_encodeNodePlaintext`: exact word agreement with `Slowdown.feEncRunCoins` and
  `NodeCircuit.childPlaintext`.
* `Cslib.Crypto.Obfuscation.FEToIO.computableInPolyTime_treeProgOfSubTreeView`,
  `computableInPolyTime_subTreeOfPKFEView`, `isPPTOn_otpKeyGenProg`, `isPPTOn_prfKeyGenProg`,
  `isPPTOn_liftStepProg`: uniform polynomial-time and strict-PPT certificates for all five
  reduction wrappers.
* `Cslib.Crypto.Obfuscation.FEToIO.exists_treeHopOverheads`: constructs uniform polynomial
  `TreeHopOverheads` from `E.IsPPT`, `E.HasSublinearEncTime`, and `TreeWidthData`.

## References

* P. Ananth, A. Jain, *Indistinguishability Obfuscation from Compact Functional Encryption*,
  CRYPTO 2015.
* N. Bitansky, V. Vaikuntanathan, *Indistinguishability Obfuscation from Functional Encryption*,
  FOCS 2015 / JACM 2018.
* A. Jain, H. Lin, A. Sahai, *Indistinguishability Obfuscation from Well-Founded Assumptions*,
  STOC 2021 (arXiv:2008.09317v1), Theorem 5.4.
* Builds on existing `cslib-frontier` modules (https://github.com/cslib-community/cslib-frontier,
  Apache-2.0, commit `ac171fabdf40925be260658ddd070ad34829406d`), including
  `CslibFrontier/Tactic/EncLen.lean` (Christian Reitwiessner, Samuel Schlesinger).
-/

public section

namespace Cslib.Crypto.Obfuscation.FEToIO

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.Crypto Cslib.Crypto.GGM
open Cslib.Crypto.Obfuscation Cslib.Crypto.Obfuscation.FE Cslib.Encoding Cslib.Probability
open Turing Turing.MultiTapeTM
open scoped NNReal

/-! ### Shared deterministic helpers -/

/-- Deterministic projection turning an encoded `PKFEView` into an encoded `SubTreeView` for either
the leaf level (`isLeaf = true`, setting `nodeSks = []`, `leafSk = v.sk`) or an internal level
(`isLeaf = false`, prepending `v.sk` onto `nextSks`). -/
@[expose] def subTreeOfPKFEView (isLeaf : Bool) (nextSks : List (List Bool))
    (leafSk : List Bool) (pkfeWord : List Bool) : List Bool :=
  let v := decPKFEView pkfeWord
  if isLeaf then encSubTreeView ⟨v.mpk, v.ct, [], v.sk⟩
  else encSubTreeView ⟨v.mpk, v.ct, v.sk :: nextSks, leafSk⟩

/-- Update position `level` of an `n`-bit prefix word to `b`. -/
@[expose] def updatePrefWord (n level : ℕ) (b : Bool) (prefBits : List Bool) : List Bool :=
  (List.range n).map fun j => if j = level then b else prefBits.getD j false

/-- Bit-list encoding of a normal-mode child plaintext with prefix bit `level` set to `b`. -/
@[expose] def childPtWord (κ₂ n level : ℕ) (b : Bool)
    (prefBits circCode seed : List Bool) : List Bool :=
  [false] ++ updatePrefWord n level b prefBits ++ circCode ++
    (seed ++ List.replicate κ₂ false).take κ₂ ++ List.replicate κ₂ false

/-- Uniform polynomial-time circuit evaluation computing `toFixedBitString T (feEncRunCoins ...)`
directly from raw `mpkNext`, `pt`, and `coins`. -/
@[expose] noncomputable def feEncChildWord {E : CompactPKFE} (hEnc : E.HasSublinearEncTime)
    (κ₂ T : ℕ) (mpkNext pt coins : List Bool) : List Bool :=
  let inp := encFEEncInput ⟨κ₂, mpkNext, pt⟩
  let cPad := (coins ++ List.replicate T false).take T
  Cslib.Complexity.evalCircuitOutputs (feEncCircuit hEnc T inp.length).code (cPad ++ inp)

/-- `childPtWord` agrees verbatim with `encodeNodePlaintext` of a normal child plaintext. -/
theorem childPtWord_eq_encodeNodePlaintext {κ₂ n S_C : ℕ} (level : ℕ) (b : Bool)
    (pref : BitString n) (code : BitString (codeLen n S_C)) (seed : List Bool) :
    childPtWord κ₂ n level b (List.ofFn pref) (List.ofFn code) seed =
      encodeNodePlaintext (normalPlaintext (fun j : Fin n => if j.val = level then b else pref j)
        code (BitString.ofList κ₂ seed)) := by
  have hpref : updatePrefWord n level b (List.ofFn pref) =
      List.ofFn (fun j : Fin n => if j.val = level then b else pref j) := by
    refine List.ext_getElem (by simp [updatePrefWord]) fun j hj _ => ?_
    simp only [updatePrefWord, List.length_map, List.length_range] at hj
    simp only [updatePrefWord, List.getElem_map, List.getElem_range, List.getElem_ofFn,
      List.getD_eq_getElem?_getD, List.getElem?_ofFn, dite_eq_left hj, Option.getD_some]
  rw [encodeNodePlaintext_eq_append]
  simp only [childPtWord, normalPlaintext, hpref, BitString.ofFn_ofList_eq_take, List.ofFn_const]

/-- `feEncChildWord` agrees verbatim with `List.ofFn (toFixedBitString T (feEncRunCoins ...))`
whenever `coins.length = T`. -/
theorem feEncChildWord_eq_ofFn_feEncRunCoins {E : CompactPKFE} (hEnc : E.HasSublinearEncTime)
    (κ₂ T : ℕ) (mpkNext pt coins : List Bool) (hc : coins.length = T) :
    feEncChildWord hEnc κ₂ T mpkNext pt coins =
      List.ofFn (toFixedBitString T
        (feEncRunCoins hEnc coins (encFEEncInput ⟨κ₂, mpkNext, pt⟩))) := by
  let inp := encFEEncInput ⟨κ₂, mpkNext, pt⟩
  have hpad : (coins ++ List.replicate T false).take T = coins := by
    rw [List.take_append_of_le_length hc.ge, List.take_of_length_le hc.le]
  have hvec : coins ++ inp =
      List.ofFn (Fin.append (BitString.ofList T coins) (BitString.ofList inp.length inp)) := by
    rw [List.ofFn_fin_append, BitString.ofFn_ofList hc, BitString.ofFn_ofList rfl]
  simp only [feEncChildWord, hpad]
  rw [hvec, Cslib.Complexity.evalCircuitOutputs_code, eval_feEncCircuit,
    BitString.ofFn_ofList hc, BitString.ofFn_ofList rfl]

/-! ### Auxiliary input records and PPT wrapper programs -/

/-- Auxiliary record for the trapdoor OTP GGM multi-query hop wrapper `otpKeyGenProg`. -/
structure OtpHopAux where
  /-- Inner security parameter `κ₂` (unary). -/
  secParam : ℕ
  /-- Circuit input arity `n` (unary). -/
  arity : ℕ
  /-- Circuit size bound `S_C` (unary). -/
  circSize : ℕ
  /-- Tree level `level < n - 1` (unary). -/
  level : ℕ
  /-- Encryption step bound `T` (unary). -/
  encTime : ℕ
  /-- Master public key `mpk_level`. -/
  mpk : List Bool
  /-- Master secret key `msk_level`. -/
  msk : List Bool
  /-- Current level ciphertext `ct_level`. -/
  ct : List Bool
  /-- Next-level master public key `mpk_{level+1}`. -/
  mpkNext : List Bool
  /-- Target `2 * (2 * T + 1)`-bit normal output word `normalNodeOut`. -/
  normOut : List Bool
  /-- Lower-level internal function secret keys `[sk_{level+1}, ..., sk_{n-2}]`. -/
  nextSks : List (List Bool)
  /-- Leaf-level function secret key `sk_{n-1}`. -/
  leafSk : List Bool

/-- Framed binary encoding of `OtpHopAux`. -/
enc_structure encOtpHopAux : OtpHopAux where
  secParam : encUnary, arity : encUnary, circSize : encUnary, level : encUnary,
  encTime : encUnary, mpk : encBits, msk : encBits, ct : encBits, mpkNext : encBits,
  normOut : encBits, nextSks : (encList encBits), leafSk : encBits

/-- Strict-PPT wrapper consuming an expanded OTP GGM word (`2 * ctLen * κ₂` bits), extracting bit
`0` of each block, XORing with `aux.normOut`, generating `sk_level`, and emitting
`encSubTreeView`. -/
@[expose] noncomputable def otpKeyGenProg {E : CompactPKFE} (hEnc : E.HasSublinearEncTime)
    (G : PRG.NC0PRGFamily) (aux : OtpHopAux) (otpExpandWord : List Bool) :
    ProbComp (List Bool) := do
  let ctLen := 2 * aux.encTime + 1
  let mask := extractOtpMask aux.secParam (2 * ctLen) otpExpandWord
  let maskedTrap := xorList (2 * ctLen) aux.normOut mask
  let sk ← E.keyGen aux.secParam aux.msk
    (nodeMultiCircuit hEnc G aux.secParam aux.arity aux.circSize aux.level aux.encTime
      aux.mpkNext (BitString.ofList (2 * ctLen) maskedTrap))
  return encSubTreeView ⟨aux.mpk, aux.ct, sk :: aux.nextSks, aux.leafSk⟩

/-- Auxiliary record for the normal-mode PRF GGM multi-query hop wrapper `prfKeyGenProg`. -/
structure PrfHopAux where
  /-- Inner security parameter `κ₂` (unary). -/
  secParam : ℕ
  /-- Circuit input arity `n` (unary). -/
  arity : ℕ
  /-- Circuit size bound `S_C` (unary). -/
  circSize : ℕ
  /-- Tree level `level < n - 1` (unary). -/
  level : ℕ
  /-- Encryption step bound `T` (unary). -/
  encTime : ℕ
  /-- Master public key `mpk_level`. -/
  mpk : List Bool
  /-- Master secret key `msk_level`. -/
  msk : List Bool
  /-- Trapdoor ciphertext `ct_level`. -/
  ct : List Bool
  /-- Next-level master public key `mpk_{level+1}`. -/
  mpkNext : List Bool
  /-- Current `n`-bit prefix word. -/
  prefBits : List Bool
  /-- Current `codeLen n S_C`-bit padded circuit code word. -/
  circCode : List Bool
  /-- Fixed `2 * (2 * T + 1)`-bit trapdoor OTP mask word. -/
  otpMask : List Bool
  /-- Lower-level internal function secret keys `[sk_{level+1}, ..., sk_{n-2}]`. -/
  nextSks : List (List Bool)
  /-- Leaf-level function secret key `sk_{n-1}`. -/
  leafSk : List Bool

/-- Framed binary encoding of `PrfHopAux`. -/
enc_structure encPrfHopAux : PrfHopAux where
  secParam : encUnary, arity : encUnary, circSize : encUnary, level : encUnary,
  encTime : encUnary, mpk : encBits, msk : encBits, ct : encBits, mpkNext : encBits,
  prefBits : encBits, circCode : encBits, otpMask : encBits,
  nextSks : (encList encBits), leafSk : encBits

/-- Strict-PPT wrapper consuming an expanded PRF GGM word `(prfNumQueries T * κ₂ bits)`, slicing
child seeds and coins, encrypting both children via `feEncChildWord`, masking with `aux.otpMask`,
generating `sk_level`, and emitting `encSubTreeView`. -/
@[expose] noncomputable def prfKeyGenProg {E : CompactPKFE} (hEnc : E.HasSublinearEncTime)
    (G : PRG.NC0PRGFamily) (aux : PrfHopAux) (prfExpandWord : List Bool) :
    ProbComp (List Bool) := do
  let s0 := prfExpandWord.take aux.secParam
  let s1 := (prfExpandWord.drop aux.secParam).take aux.secParam
  let c0 := (prfExpandWord.drop (2 * aux.secParam)).take aux.encTime
  let c1 := (prfExpandWord.drop (2 * aux.secParam + aux.encTime)).take aux.encTime
  let pt0 := childPtWord aux.secParam aux.arity aux.level false aux.prefBits aux.circCode s0
  let pt1 := childPtWord aux.secParam aux.arity aux.level true aux.prefBits aux.circCode s1
  let out0 := feEncChildWord hEnc aux.secParam aux.encTime aux.mpkNext pt0 c0
  let out1 := feEncChildWord hEnc aux.secParam aux.encTime aux.mpkNext pt1 c1
  let ctLen := 2 * aux.encTime + 1
  let maskedTrap := xorList (2 * ctLen) (out0 ++ out1) aux.otpMask
  let sk ← E.keyGen aux.secParam aux.msk
    (nodeMultiCircuit hEnc G aux.secParam aux.arity aux.circSize aux.level aux.encTime
      aux.mpkNext (BitString.ofList (2 * ctLen) maskedTrap))
  return encSubTreeView ⟨aux.mpk, aux.ct, sk :: aux.nextSks, aux.leafSk⟩

/-- Auxiliary record for the recursive level-lifting wrapper `liftStepProg`. -/
structure LiftHopAux where
  /-- Inner security parameter `κ₂` (unary). -/
  secParam : ℕ
  /-- Circuit input arity `n` (unary). -/
  arity : ℕ
  /-- Circuit size bound `S_C` (unary). -/
  circSize : ℕ
  /-- Parent tree level `level < n - 1` (unary). -/
  level : ℕ
  /-- Encryption step bound `T` (unary). -/
  encTime : ℕ
  /-- Which child (`false` = left, `true` = right) is supplied by the input `SubTreeView`. -/
  side : Bool
  /-- Parent master public key `mpk_level`. -/
  mpk : List Bool
  /-- Parent master secret key `msk_level`. -/
  msk : List Bool
  /-- Parent trapdoor ciphertext `ct_level`. -/
  ct : List Bool
  /-- Sibling child's `n`-bit prefix word. -/
  otherPref : List Bool
  /-- Sibling child's `codeLen n S_C`-bit circuit code word. -/
  otherCode : List Bool
  /-- Fixed `2 * (2 * T + 1)`-bit trapdoor OTP mask word. -/
  otpMask : List Bool

/-- Framed binary encoding of `LiftHopAux`. -/
enc_structure encLiftHopAux : LiftHopAux where
  secParam : encUnary, arity : encUnary, circSize : encUnary, level : encUnary,
  encTime : encUnary, side : encBool, mpk : encBits, msk : encBits, ct : encBits,
  otherPref : encBits, otherCode : encBits, otpMask : encBits

/-- Strict-PPT recursive level-lifting wrapper embedding a child `SubTreeView` into the parent
level by freshly encrypting the sibling child under `v.mpk`, masking with `aux.otpMask`, and
generating `sk_level`. -/
@[expose] noncomputable def liftStepProg {E : CompactPKFE} (hEnc : E.HasSublinearEncTime)
    (G : PRG.NC0PRGFamily) (aux : LiftHopAux) (vWord : List Bool) : ProbComp (List Bool) := do
  let v := decSubTreeView vWord
  let seedOther ← BitString.sampleList aux.secParam
  let ptOther := [false] ++ aux.otherPref ++ aux.otherCode ++
    (seedOther ++ List.replicate aux.secParam false).take aux.secParam ++
    List.replicate aux.secParam false
  let ctOther ← E.enc aux.secParam v.mpk ptOther
  let ct0 := if aux.side then ctOther else v.ct
  let ct1 := if aux.side then v.ct else ctOther
  let frame0 := List.ofFn (BitString.ofList (2 * aux.encTime + 1) (delimit ct0))
  let frame1 := List.ofFn (BitString.ofList (2 * aux.encTime + 1) (delimit ct1))
  let ctLen := 2 * aux.encTime + 1
  let maskedTrap := xorList (2 * ctLen) (frame0 ++ frame1) aux.otpMask
  let sk ← E.keyGen aux.secParam aux.msk
    (nodeMultiCircuit hEnc G aux.secParam aux.arity aux.circSize aux.level aux.encTime
      v.mpk (BitString.ofList (2 * ctLen) maskedTrap))
  return encSubTreeView ⟨aux.mpk, aux.ct, sk :: v.nodeSks, v.leafSk⟩

/-! ### Uniform polynomial-time and strict-PPT certificates -/

open ComputableInPolyTime in
private theorem computableInPolyTime_xorList {α : Type} {enc : α ↪ List Bool}
    {len : α → ℕ} {a b : α → List Bool}
    (hlen : ComputableInPolyTime len enc encUnary)
    (ha : ComputableInPolyTime a enc encBits) (hb : ComputableInPolyTime b enc encBits) :
    ComputableInPolyTime (fun x => xorList (len x) (a x) (b x)) enc encBits := by
  unfold xorList
  refine mapToBitsWithInput (range.comp hlen) ?_
  exact (of_finite (fun p : Bool × Bool => xor p.1 p.2)).comp
    (((bitsGetD false).comp ((ha.comp (fst enc encUnary)).prod (snd enc encUnary))).prod
      ((bitsGetD false).comp ((hb.comp (fst enc encUnary)).prod (snd enc encUnary))))

open ComputableInPolyTime in
private theorem computableInPolyTime_extractOtpMask {α : Type} {enc : α ↪ List Bool}
    {κ₂ len : α → ℕ} {w : α → List Bool}
    (hκ : ComputableInPolyTime κ₂ enc encUnary) (hlen : ComputableInPolyTime len enc encUnary)
    (hw : ComputableInPolyTime w enc encBits) :
    ComputableInPolyTime (fun x => extractOtpMask (κ₂ x) (len x) (w x)) enc encBits := by
  unfold extractOtpMask
  refine mapToBitsWithInput (range.comp hlen) ?_
  exact (bitsGetD false).comp
    ((hw.comp (fst enc encUnary)).prod (unary_mul' (snd enc encUnary) (hκ.comp (fst enc encUnary))))

open ComputableInPolyTime in
/-- `treeProgOfSubTreeView` is uniformly computable in polynomial time. -/
theorem computableInPolyTime_treeProgOfSubTreeView :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × List Bool => treeProgOfSubTreeView p.1.1 p.1.2 p.2)
      (encProd (encProd encUnary encUnary) encBits) encBits := by
  let encP := encProd (encProd encUnary encUnary) encBits
  have hv := computableInPolyTime_decSubTreeView.comp (snd (encProd encUnary encUnary) encBits)
  exact (encTreeProgram_mk_polyTime (.const false) (.const false)
    (by polytime : ComputableInPolyTime (fun p : (ℕ × ℕ) × List Bool => p.1.1) encP encUnary)
    (by polytime : ComputableInPolyTime (fun p : (ℕ × ℕ) × List Bool => p.1.2) encP encUnary)
    (encSubTreeView_ct_polyTime hv) (encSubTreeView_nodeSks_polyTime hv)
    (encSubTreeView_leafSk_polyTime hv)).of_enc_eq fun _ => rfl

open ComputableInPolyTime in
/-- `subTreeOfPKFEView` is uniformly computable in polynomial time. -/
theorem computableInPolyTime_subTreeOfPKFEView :
    ComputableInPolyTime
      (fun p : (Bool × List (List Bool) × List Bool) × List Bool =>
        subTreeOfPKFEView p.1.1 p.1.2.1 p.1.2.2 p.2)
      (encProd (encProd encBool (encProd (encList encBits) encBits)) encBits) encBits := by
  let encAux := encProd encBool (encProd (encList encBits) encBits)
  let encP := encProd encAux encBits
  have hdec : ComputableInPolyTime (fun bs : List Bool => decPKFEView bs) encBits encPKFEView := by
    unfold decPKFEView
    exact encPKFEView_mk_polyTime (by polytime) (by polytime) (by polytime)
  have hv := hdec.comp (snd encAux encBits)
  have hleaf : ComputableInPolyTime
      (fun p : (Bool × List (List Bool) × List Bool) × List Bool =>
        encSubTreeView ⟨(decPKFEView p.2).mpk, (decPKFEView p.2).ct, [], (decPKFEView p.2).sk⟩)
      encP encBits :=
    (encSubTreeView_mk_polyTime (encPKFEView_mpk_polyTime hv) (encPKFEView_ct_polyTime hv)
      (.const []) (encPKFEView_sk_polyTime hv)).of_enc_eq fun _ => rfl
  have hnode : ComputableInPolyTime
      (fun p : (Bool × List (List Bool) × List Bool) × List Bool =>
        encSubTreeView ⟨(decPKFEView p.2).mpk, (decPKFEView p.2).ct,
          (decPKFEView p.2).sk :: p.1.2.1, p.1.2.2⟩) encP encBits :=
    (encSubTreeView_mk_polyTime (encPKFEView_mpk_polyTime hv) (encPKFEView_ct_polyTime hv)
      ((cons encBits).comp ((encPKFEView_sk_polyTime hv).prod
        ((fst (encList encBits) encBits).comp ((snd encBool _).comp (fst encAux encBits)))))
      ((snd (encList encBits) encBits).comp ((snd encBool _).comp (fst encAux encBits)))
      ).of_enc_eq fun _ => rfl
  exact ((fst encBool _).comp (fst encAux encBits)).ite hleaf hnode

open ComputableInPolyTime in
private theorem isPPTOn_nodeKeyGen {E : CompactPKFE} (hEnc : E.HasSublinearEncTime)
    (hPPT : E.IsPPT) (G : PRG.NC0PRGFamily) {α : Type} {enc : α ↪ List Bool}
    {kF nF sF lvF tF : α → ℕ} {mskF mpkNextF maskF : α → List Bool}
    (hk : ComputableInPolyTime kF enc encUnary) (hn : ComputableInPolyTime nF enc encUnary)
    (hs : ComputableInPolyTime sF enc encUnary) (hlv : ComputableInPolyTime lvF enc encUnary)
    (ht : ComputableInPolyTime tF enc encUnary) (hmsk : ComputableInPolyTime mskF enc encBits)
    (hmpkN : ComputableInPolyTime mpkNextF enc encBits)
    (hmask : ComputableInPolyTime maskF enc encBits) :
    IsPPTOn enc encBits (fun x =>
      E.keyGen (kF x) (mskF x) (nodeMultiCircuit hEnc G (kF x) (nF x) (sF x) (lvF x) (tF x)
        (mpkNextF x) (BitString.ofList (2 * (2 * tF x + 1)) (maskF x)))) := by
  have hMsg : ComputableInPolyTime (fun x => nodeMsgLen (kF x) (nF x) (sF x)) enc encUnary := by
    unfold nodeMsgLen codeLen encCircuitBound
    polytime
  have h2Ct : ComputableInPolyTime (fun x => 2 * (2 * tF x + 1)) enc encUnary := by polytime
  have hCode := (computableInPolyTime_code_nodeCircuit hEnc G).comp
    (encNodeCircInput_mk_polyTime hk hn hs hlv ht hmpkN hmask)
  exact (hPPT.keyGen_ppt.preprocess (encFEKeyGenInput_mk_polyTime hk hmsk
    ((h2Ct.prod (hMsg.prod hCode)).of_enc_eq fun _ => rfl))).congr fun _ => rfl

open ComputableInPolyTime in
/-- `otpKeyGenProg` is uniformly strict-PPT. -/
theorem isPPTOn_otpKeyGenProg {E : CompactPKFE} (hEnc : E.HasSublinearEncTime)
    (hPPT : E.IsPPT) (G : PRG.NC0PRGFamily) :
    IsPPTOn (encProd encOtpHopAux encBits) encBits
      (fun p : OtpHopAux × List Bool => otpKeyGenProg hEnc G p.1 p.2) := by
  have hA := fst encOtpHopAux encBits
  have hk := encOtpHopAux_secParam_polyTime hA
  have hn := encOtpHopAux_arity_polyTime hA
  have hs := encOtpHopAux_circSize_polyTime hA
  have hlv := encOtpHopAux_level_polyTime hA
  have ht := encOtpHopAux_encTime_polyTime hA
  have h2ct : ComputableInPolyTime (fun p : OtpHopAux × List Bool => 2 * (2 * p.1.encTime + 1))
      (encProd encOtpHopAux encBits) encUnary := by polytime
  have hmask := computableInPolyTime_xorList h2ct (encOtpHopAux_normOut_polyTime hA)
    (computableInPolyTime_extractOtpMask hk h2ct (snd encOtpHopAux encBits))
  have hsk := isPPTOn_nodeKeyGen hEnc hPPT G hk hn hs hlv ht (encOtpHopAux_msk_polyTime hA)
    (encOtpHopAux_mpkNext_polyTime hA) hmask
  have hpack : ComputableInPolyTime (fun q : (OtpHopAux × List Bool) × List Bool =>
      encSubTreeView ⟨q.1.1.mpk, q.1.1.ct, q.2 :: q.1.1.nextSks, q.1.1.leafSk⟩)
      (encProd (encProd encOtpHopAux encBits) encBits) encBits :=
    (encSubTreeView_mk_polyTime (encOtpHopAux_mpk_polyTime (hA.comp (fst _ _)))
      (encOtpHopAux_ct_polyTime (hA.comp (fst _ _)))
      ((cons encBits).comp ((snd _ _).prod (encOtpHopAux_nextSks_polyTime (hA.comp (fst _ _)))))
      (encOtpHopAux_leafSk_polyTime (hA.comp (fst _ _)))).of_enc_eq fun _ => rfl
  exact hsk.bind_with (second := fun p sk => pure
    (encSubTreeView ⟨p.1.mpk, p.1.ct, sk :: p.1.nextSks, p.1.leafSk⟩)) hpack.isPPTOn

open ComputableInPolyTime in
private theorem computableInPolyTime_childPtWord {α : Type} {enc : α ↪ List Bool} (b : Bool)
    {kF nF lvF : α → ℕ} {prefF codeF seedF : α → List Bool}
    (hk : ComputableInPolyTime kF enc encUnary) (hn : ComputableInPolyTime nF enc encUnary)
    (hlv : ComputableInPolyTime lvF enc encUnary)
    (hpref : ComputableInPolyTime prefF enc encBits)
    (hcode : ComputableInPolyTime codeF enc encBits)
    (hseed : ComputableInPolyTime seedF enc encBits) :
    ComputableInPolyTime (fun x => childPtWord (kF x) (nF x) (lvF x) b (prefF x) (codeF x)
      (seedF x)) enc encBits := by
  unfold childPtWord updatePrefWord
  have hupd : ComputableInPolyTime (fun x => (List.range (nF x)).map fun j =>
      if j = lvF x then b else (prefF x).getD j false) enc encBits := by
    refine mapToBitsWithInput (range.comp hn) ?_
    have heq := unary_beq (snd enc encUnary) (hlv.comp (fst enc encUnary))
    exact (heq.ite (.const b) ((bitsGetD false).comp
      ((hpref.comp (fst enc encUnary)).prod (snd enc encUnary)))).of_enc_eq fun q => by
      simp only [Function.comp_apply, beq_iff_eq]
  have hpad := bitsTakeWithInput (bitsAppend hseed ((bitsReplicate false).comp hk)) hk
  exact bitsAppend (bitsAppend (bitsAppend (bitsAppend (.const [false]) hupd) hcode) hpad)
    ((bitsReplicate false).comp hk)

open ComputableInPolyTime in
private theorem computableInPolyTime_feEncChildWord {E : CompactPKFE}
    (hEnc : E.HasSublinearEncTime) {α : Type} {enc : α ↪ List Bool}
    {kF tF : α → ℕ} {mpkF ptF coinsF : α → List Bool}
    (hk : ComputableInPolyTime kF enc encUnary) (ht : ComputableInPolyTime tF enc encUnary)
    (hmpk : ComputableInPolyTime mpkF enc encBits) (hpt : ComputableInPolyTime ptF enc encBits)
    (hcoins : ComputableInPolyTime coinsF enc encBits) :
    ComputableInPolyTime (fun x => feEncChildWord hEnc (kF x) (tF x) (mpkF x) (ptF x) (coinsF x))
      enc encBits := by
  unfold feEncChildWord
  have hinp : ComputableInPolyTime (fun x => encFEEncInput ⟨kF x, mpkF x, ptF x⟩) enc encBits :=
    (encFEEncInput_mk_polyTime hk hmpk hpt).of_enc_eq fun _ => rfl
  have hcode := (computableInPolyTime_code_feEncCircuit hEnc).comp (ht.prod (length_bits.comp hinp))
  have hcpad := bitsTakeWithInput (bitsAppend hcoins ((bitsReplicate false).comp ht)) ht
  exact Cslib.Complexity.computableInPolyTime_evalCircuitOutputs hcode (bitsAppend hcpad hinp)

open ComputableInPolyTime in
/-- `prfKeyGenProg` is uniformly strict-PPT. -/
theorem isPPTOn_prfKeyGenProg {E : CompactPKFE} (hEnc : E.HasSublinearEncTime)
    (hPPT : E.IsPPT) (G : PRG.NC0PRGFamily) :
    IsPPTOn (encProd encPrfHopAux encBits) encBits
      (fun p : PrfHopAux × List Bool => prfKeyGenProg hEnc G p.1 p.2) := by
  let encP := encProd encPrfHopAux encBits
  have hA := fst encPrfHopAux encBits
  have hW := snd encPrfHopAux encBits
  have hk := encPrfHopAux_secParam_polyTime hA
  have hn := encPrfHopAux_arity_polyTime hA
  have hs := encPrfHopAux_circSize_polyTime hA
  have hlv := encPrfHopAux_level_polyTime hA
  have ht := encPrfHopAux_encTime_polyTime hA
  have hs0 := bitsTakeWithInput hW hk
  have hs1 := bitsTakeWithInput (bitsDropWithInput hW hk) hk
  have h2k := unary_mul' (.const 2) hk
  have hc0 := bitsTakeWithInput (bitsDropWithInput hW h2k) ht
  have hc1 := bitsTakeWithInput (bitsDropWithInput hW (unary_add' h2k ht)) ht
  have hpt0 := computableInPolyTime_childPtWord false hk hn hlv
    (encPrfHopAux_prefBits_polyTime hA) (encPrfHopAux_circCode_polyTime hA) hs0
  have hpt1 := computableInPolyTime_childPtWord true hk hn hlv
    (encPrfHopAux_prefBits_polyTime hA) (encPrfHopAux_circCode_polyTime hA) hs1
  have hout0 := computableInPolyTime_feEncChildWord hEnc hk ht
    (encPrfHopAux_mpkNext_polyTime hA) hpt0 hc0
  have hout1 := computableInPolyTime_feEncChildWord hEnc hk ht
    (encPrfHopAux_mpkNext_polyTime hA) hpt1 hc1
  have hmask := computableInPolyTime_xorList (by polytime : ComputableInPolyTime
      (fun p : PrfHopAux × List Bool => 2 * (2 * p.1.encTime + 1)) encP encUnary)
    (bitsAppend hout0 hout1) (encPrfHopAux_otpMask_polyTime hA)
  have hsk := isPPTOn_nodeKeyGen hEnc hPPT G hk hn hs hlv ht (encPrfHopAux_msk_polyTime hA)
    (encPrfHopAux_mpkNext_polyTime hA) hmask
  have hpack : ComputableInPolyTime (fun q : (PrfHopAux × List Bool) × List Bool =>
      encSubTreeView ⟨q.1.1.mpk, q.1.1.ct, q.2 :: q.1.1.nextSks, q.1.1.leafSk⟩)
      (encProd encP encBits) encBits :=
    (encSubTreeView_mk_polyTime (encPrfHopAux_mpk_polyTime (hA.comp (fst _ _)))
      (encPrfHopAux_ct_polyTime (hA.comp (fst _ _)))
      ((cons encBits).comp ((snd _ _).prod (encPrfHopAux_nextSks_polyTime (hA.comp (fst _ _)))))
      (encPrfHopAux_leafSk_polyTime (hA.comp (fst _ _)))).of_enc_eq fun _ => rfl
  exact hsk.bind_with (second := fun p sk => pure
    (encSubTreeView ⟨p.1.mpk, p.1.ct, sk :: p.1.nextSks, p.1.leafSk⟩)) hpack.isPPTOn

open ComputableInPolyTime in
private theorem isPPTOn_liftKeyGen {E : CompactPKFE} (hEnc : E.HasSublinearEncTime)
    (hPPT : E.IsPPT) (G : PRG.NC0PRGFamily) :
    IsPPTOn (encProd (encProd encLiftHopAux encBits) encBits) encBits
      (fun q : (LiftHopAux × List Bool) × List Bool =>
        let aux := q.1.1
        let v := decSubTreeView q.1.2
        let ct0 := if aux.side then q.2 else v.ct
        let ct1 := if aux.side then v.ct else q.2
        let frame0 := List.ofFn (BitString.ofList (2 * aux.encTime + 1) (delimit ct0))
        let frame1 := List.ofFn (BitString.ofList (2 * aux.encTime + 1) (delimit ct1))
        E.keyGen aux.secParam aux.msk
          (nodeMultiCircuit hEnc G aux.secParam aux.arity aux.circSize aux.level aux.encTime v.mpk
            (BitString.ofList (2 * (2 * aux.encTime + 1))
              (xorList (2 * (2 * aux.encTime + 1)) (frame0 ++ frame1) aux.otpMask)))) := by
  let encQ := encProd (encProd encLiftHopAux encBits) encBits
  have hA : ComputableInPolyTime (fun q : (LiftHopAux × List Bool) × List Bool => q.1.1)
      encQ encLiftHopAux := by polytime
  have hv := computableInPolyTime_decSubTreeView.comp
    (by polytime : ComputableInPolyTime (fun q : (LiftHopAux × List Bool) × List Bool => q.1.2)
      encQ encBits)
  have ht := encLiftHopAux_encTime_polyTime hA
  have hct0 := (encLiftHopAux_side_polyTime hA).ite
    (snd (encProd encLiftHopAux encBits) encBits) (encSubTreeView_ct_polyTime hv)
  have hct1 := (encLiftHopAux_side_polyTime hA).ite
    (encSubTreeView_ct_polyTime hv) (snd (encProd encLiftHopAux encBits) encBits)
  have hmask := computableInPolyTime_xorList (by polytime : ComputableInPolyTime
      (fun q : (LiftHopAux × List Bool) × List Bool => 2 * (2 * q.1.1.encTime + 1)) encQ encUnary)
    (bitsAppend (computableInPolyTime_ofFn_ofList_delimit.comp (ht.prod hct0))
      (computableInPolyTime_ofFn_ofList_delimit.comp (ht.prod hct1)))
    (encLiftHopAux_otpMask_polyTime hA)
  exact isPPTOn_nodeKeyGen hEnc hPPT G (encLiftHopAux_secParam_polyTime hA)
    (encLiftHopAux_arity_polyTime hA) (encLiftHopAux_circSize_polyTime hA)
    (encLiftHopAux_level_polyTime hA) ht (encLiftHopAux_msk_polyTime hA)
    (encSubTreeView_mpk_polyTime hv) hmask

open ComputableInPolyTime in
/-- `liftStepProg` is uniformly strict-PPT. -/
theorem isPPTOn_liftStepProg {E : CompactPKFE} (hEnc : E.HasSublinearEncTime)
    (hPPT : E.IsPPT) (G : PRG.NC0PRGFamily) :
    IsPPTOn (encProd encLiftHopAux encBits) encBits
      (fun p : LiftHopAux × List Bool => liftStepProg hEnc G p.1 p.2) := by
  let encP := encProd encLiftHopAux encBits
  let encQ := encProd encP encBits
  have hSeed := (encLiftHopAux_secParam_polyTime (fst encLiftHopAux encBits)).sampleList
  have hEncOther : IsPPTOn encQ encBits
      (fun q : (LiftHopAux × List Bool) × List Bool =>
      let aux := q.1.1
      let v := decSubTreeView q.1.2
      E.enc aux.secParam v.mpk ([false] ++ aux.otherPref ++ aux.otherCode ++
        (q.2 ++ List.replicate aux.secParam false).take aux.secParam ++
        List.replicate aux.secParam false)) := by
    have hA1 : ComputableInPolyTime (fun q : (LiftHopAux × List Bool) × List Bool => q.1.1)
        encQ encLiftHopAux := by polytime
    have hk1 := encLiftHopAux_secParam_polyTime hA1
    have hv1 := computableInPolyTime_decSubTreeView.comp
      (by polytime : ComputableInPolyTime (fun q : (LiftHopAux × List Bool) × List Bool => q.1.2)
        encQ encBits)
    have hpt : ComputableInPolyTime (fun q : (LiftHopAux × List Bool) × List Bool =>
        [false] ++ q.1.1.otherPref ++ q.1.1.otherCode ++
          (q.2 ++ List.replicate q.1.1.secParam false).take q.1.1.secParam ++
          List.replicate q.1.1.secParam false) encQ encBits := by polytime
    exact (hPPT.enc_ppt.preprocess (encFEEncInput_mk_polyTime hk1
      (encSubTreeView_mpk_polyTime hv1) hpt)).congr fun _ => rfl
  have hPack : ComputableInPolyTime (fun q : ((LiftHopAux × List Bool) × List Bool) × List Bool =>
      encSubTreeView ⟨q.1.1.1.mpk, q.1.1.1.ct,
        q.2 :: (decSubTreeView q.1.1.2).nodeSks, (decSubTreeView q.1.1.2).leafSk⟩)
      (encProd encQ encBits) encBits := by
    have hA2 : ComputableInPolyTime (fun q : ((LiftHopAux × List Bool) × List Bool) × List Bool =>
        q.1.1.1) (encProd encQ encBits) encLiftHopAux := by polytime
    have hv2 := computableInPolyTime_decSubTreeView.comp (by polytime : ComputableInPolyTime
      (fun q : ((LiftHopAux × List Bool) × List Bool) × List Bool => q.1.1.2)
      (encProd encQ encBits) encBits)
    exact (encSubTreeView_mk_polyTime (encLiftHopAux_mpk_polyTime hA2)
      (encLiftHopAux_ct_polyTime hA2)
      ((cons encBits).comp ((snd encQ encBits).prod (encSubTreeView_nodeSks_polyTime hv2)))
      (encSubTreeView_leafSk_polyTime hv2)).of_enc_eq fun _ => rfl
  have hCt := hSeed.bind_with (second := fun p seed =>
    E.enc p.1.secParam (decSubTreeView p.2).mpk ([false] ++ p.1.otherPref ++ p.1.otherCode ++
      (seed ++ List.replicate p.1.secParam false).take p.1.secParam ++
      List.replicate p.1.secParam false)) hEncOther
  have hAll := hCt.bind_with (second := fun p ct => do
      let v := decSubTreeView p.2
      let ct0 := if p.1.side then ct else v.ct
      let ct1 := if p.1.side then v.ct else ct
      let frame0 := List.ofFn (BitString.ofList (2 * p.1.encTime + 1) (delimit ct0))
      let frame1 := List.ofFn (BitString.ofList (2 * p.1.encTime + 1) (delimit ct1))
      let sk ← E.keyGen p.1.secParam p.1.msk
        (nodeMultiCircuit hEnc G p.1.secParam p.1.arity p.1.circSize p.1.level p.1.encTime v.mpk
          (BitString.ofList (2 * (2 * p.1.encTime + 1))
            (xorList (2 * (2 * p.1.encTime + 1)) (frame0 ++ frame1) p.1.otpMask)))
      return encSubTreeView ⟨p.1.mpk, p.1.ct, sk :: v.nodeSks, v.leafSk⟩)
    ((isPPTOn_liftKeyGen hEnc hPPT G).bind_with (second := fun q sk => pure (encSubTreeView
      ⟨q.1.1.mpk, q.1.1.ct, sk :: (decSubTreeView q.1.2).nodeSks,
        (decSubTreeView q.1.2).leafSk⟩)) hPack.isPPTOn)
  exact hAll.congr fun p => by simp only [liftStepProg, ProbComp.eval_bind, PMF.bind_bind]

/-! ### Auxiliary length bounds and bundled `TreeHopOverheads` -/

/-- Uniform output length bound for `encTreeProgram` produced by `treeProgOfSubTreeView`. -/
@[expose] noncomputable def obfWidthFor {E : CompactPKFE} {hEnc : E.HasSublinearEncTime}
    {G : PRG.NC0PRGFamily} (B : TreeWidthData E hEnc G) (κ₂ n S_C : ℕ) : ℕ :=
  20 + 2 * κ₂ + 2 * treeCtLen hEnc G κ₂ n S_C + B.viewMax κ₂ n S_C

/-- Bound on `(treeProgOfSubTreeView κ₂ ctLen (encSubTreeView v)).length` from `TreeWidthData`. -/
theorem length_treeProgOfSubTreeView_le {E : CompactPKFE} {hEnc : E.HasSublinearEncTime}
    {G : PRG.NC0PRGFamily} (B : TreeWidthData E hEnc G) {κ₂ n S_C : ℕ} (v : SubTreeView)
    (hv : (encSubTreeView v).length ≤ B.viewMax κ₂ n S_C) :
    (treeProgOfSubTreeView κ₂ (treeCtLen hEnc G κ₂ n S_C) (encSubTreeView v)).length ≤
      obfWidthFor B κ₂ n S_C := by
  simp only [treeProgOfSubTreeView, decSubTreeView_encSubTreeView, encTreeProgram_apply,
    encTreeProgramFields, Turing.MultiTapeTM.encProd_apply, Turing.MultiTapeTM.encBool_apply,
    encUnary_apply, Turing.MultiTapeTM.encBits_apply, List.length_append, length_delimit,
    List.length_replicate, List.length_singleton, obfWidthFor]
  simp only [encSubTreeView_apply, encSubTreeViewFields, Turing.MultiTapeTM.encProd_apply,
    Turing.MultiTapeTM.encBits_apply, List.length_append, length_delimit] at hv
  omega

/-- Bundled monotone polynomial circuit-size overhead schedules and concrete transfer laws for all
five hybrid wrappers. -/
structure TreeHopOverheads (E : CompactPKFE) (hEnc : E.HasSublinearEncTime)
    (G : PRG.NC0PRGFamily) (B : TreeWidthData E hEnc G) where
  /-- Uniform monotone polynomial overhead bounding every wrapper at `(κ₂, n, S_C)`. -/
  ov : ℕ → ℕ
  /-- `ov` is polynomially bounded. -/
  ov_pb : PolynomiallyBounded ov
  /-- `ov` is monotone. -/
  ov_mono : Monotone ov
  /-- Top projection transfer (`treeProgOfSubTreeView`). -/
  top_transfer : ∀ κ₂ n S_C sizeBound (err : ℝ≥0) (X Y : PMF (List Bool)),
    (∀ w ∈ X.support, (treeProgOfSubTreeView κ₂ (treeCtLen hEnc G κ₂ n S_C) w).length ≤
      obfWidthFor B κ₂ n S_C) →
    (∀ w ∈ Y.support, (treeProgOfSubTreeView κ₂ (treeCtLen hEnc G κ₂ n S_C) w).length ≤
      obfWidthFor B κ₂ n S_C) →
    CircuitIndistinguishableAt (B.viewMax κ₂ n S_C) (sizeBound + ov (κ₂ + n + S_C)) err X Y →
    CircuitIndistinguishableAt (obfWidthFor B κ₂ n S_C) sizeBound err
      (X.map (treeProgOfSubTreeView κ₂ (treeCtLen hEnc G κ₂ n S_C)))
      (Y.map (treeProgOfSubTreeView κ₂ (treeCtLen hEnc G κ₂ n S_C)))
  /-- FE view transfer (`subTreeOfPKFEView`). -/
  fe_transfer : ∀ κ₂ n S_C isLeaf nextSks leafSk sizeBound (err : ℝ≥0) (X Y : PMF (List Bool)),
    nextSks.length ≤ n → (∀ s ∈ nextSks, s.length ≤ B.skMax κ₂ n S_C) →
    leafSk.length ≤ B.skMax κ₂ n S_C →
    (∀ w ∈ X.support, (subTreeOfPKFEView isLeaf nextSks leafSk w).length ≤ B.viewMax κ₂ n S_C) →
    (∀ w ∈ Y.support, (subTreeOfPKFEView isLeaf nextSks leafSk w).length ≤ B.viewMax κ₂ n S_C) →
    CircuitIndistinguishableAt (B.pkfeMax κ₂ n S_C) (sizeBound + ov (κ₂ + n + S_C)) err X Y →
    CircuitIndistinguishableAt (B.viewMax κ₂ n S_C) sizeBound err
      (X.map (subTreeOfPKFEView isLeaf nextSks leafSk))
      (Y.map (subTreeOfPKFEView isLeaf nextSks leafSk))
  /-- OTP GGM hop transfer (`otpKeyGenProg`). -/
  otp_transfer : ∀ κ₂ n S_C (aux : OtpHopAux) sizeBound (err : ℝ≥0) (X Y : PMF (List Bool)),
    aux.secParam = κ₂ → aux.arity = n → aux.circSize = S_C → aux.level ≤ n →
    aux.encTime = treeEncTimeMax hEnc G κ₂ n S_C →
    aux.mpk.length ≤ B.mpkMax κ₂ n S_C → aux.msk.length ≤ B.mpkMax κ₂ n S_C →
    aux.ct.length ≤ treeEncTimeMax hEnc G κ₂ n S_C →
    aux.mpkNext.length ≤ B.mpkMax κ₂ n S_C →
    aux.normOut.length ≤ 2 * treeCtLen hEnc G κ₂ n S_C →
    aux.nextSks.length ≤ n → (∀ s ∈ aux.nextSks, s.length ≤ B.skMax κ₂ n S_C) →
    aux.leafSk.length ≤ B.skMax κ₂ n S_C →
    (∀ w ∈ X.support, ∀ y ∈ (ProbComp.eval (otpKeyGenProg hEnc G aux w)).support,
      y.length ≤ B.viewMax κ₂ n S_C) →
    (∀ w ∈ Y.support, ∀ y ∈ (ProbComp.eval (otpKeyGenProg hEnc G aux w)).support,
      y.length ≤ B.viewMax κ₂ n S_C) →
    CircuitIndistinguishableAt (2 * treeCtLen hEnc G κ₂ n S_C * κ₂)
      (sizeBound + ov (κ₂ + n + S_C)) err X Y →
    CircuitIndistinguishableAt (B.viewMax κ₂ n S_C) sizeBound err
      (X.bind fun w => ProbComp.eval (otpKeyGenProg hEnc G aux w))
      (Y.bind fun w => ProbComp.eval (otpKeyGenProg hEnc G aux w))
  /-- PRF GGM hop transfer (`prfKeyGenProg`). -/
  prf_transfer : ∀ κ₂ n S_C (aux : PrfHopAux) sizeBound (err : ℝ≥0) (X Y : PMF (List Bool)),
    aux.secParam = κ₂ → aux.arity = n → aux.circSize = S_C → aux.level ≤ n →
    aux.encTime = treeEncTimeMax hEnc G κ₂ n S_C →
    aux.mpk.length ≤ B.mpkMax κ₂ n S_C → aux.msk.length ≤ B.mpkMax κ₂ n S_C →
    aux.ct.length ≤ treeEncTimeMax hEnc G κ₂ n S_C →
    aux.mpkNext.length ≤ B.mpkMax κ₂ n S_C →
    aux.prefBits.length ≤ n → aux.circCode.length ≤ codeLen n S_C →
    aux.otpMask.length ≤ 2 * treeCtLen hEnc G κ₂ n S_C →
    aux.nextSks.length ≤ n → (∀ s ∈ aux.nextSks, s.length ≤ B.skMax κ₂ n S_C) →
    aux.leafSk.length ≤ B.skMax κ₂ n S_C →
    (∀ w ∈ X.support, ∀ y ∈ (ProbComp.eval (prfKeyGenProg hEnc G aux w)).support,
      y.length ≤ B.viewMax κ₂ n S_C) →
    (∀ w ∈ Y.support, ∀ y ∈ (ProbComp.eval (prfKeyGenProg hEnc G aux w)).support,
      y.length ≤ B.viewMax κ₂ n S_C) →
    CircuitIndistinguishableAt (prfNumQueries (treeEncTimeMax hEnc G κ₂ n S_C) * κ₂)
      (sizeBound + ov (κ₂ + n + S_C)) err X Y →
    CircuitIndistinguishableAt (B.viewMax κ₂ n S_C) sizeBound err
      (X.bind fun w => ProbComp.eval (prfKeyGenProg hEnc G aux w))
      (Y.bind fun w => ProbComp.eval (prfKeyGenProg hEnc G aux w))
  /-- Recursive level-lifting transfer (`liftStepProg`). -/
  lift_transfer : ∀ κ₂ n S_C (aux : LiftHopAux) sizeBound (err : ℝ≥0) (X Y : PMF (List Bool)),
    aux.secParam = κ₂ → aux.arity = n → aux.circSize = S_C → aux.level ≤ n →
    aux.encTime = treeEncTimeMax hEnc G κ₂ n S_C →
    aux.mpk.length ≤ B.mpkMax κ₂ n S_C → aux.msk.length ≤ B.mpkMax κ₂ n S_C →
    aux.ct.length ≤ treeEncTimeMax hEnc G κ₂ n S_C →
    aux.otherPref.length ≤ n → aux.otherCode.length ≤ codeLen n S_C →
    aux.otpMask.length ≤ 2 * treeCtLen hEnc G κ₂ n S_C →
    (∀ w ∈ X.support, ∀ y ∈ (ProbComp.eval (liftStepProg hEnc G aux w)).support,
      y.length ≤ B.viewMax κ₂ n S_C) →
    (∀ w ∈ Y.support, ∀ y ∈ (ProbComp.eval (liftStepProg hEnc G aux w)).support,
      y.length ≤ B.viewMax κ₂ n S_C) →
    CircuitIndistinguishableAt (B.viewMax κ₂ n S_C) (sizeBound + ov (κ₂ + n + S_C)) err X Y →
    CircuitIndistinguishableAt (B.viewMax κ₂ n S_C) sizeBound err
      (X.bind fun w => ProbComp.eval (liftStepProg hEnc G aux w))
      (Y.bind fun w => ProbComp.eval (liftStepProg hEnc G aux w))

private theorem length_encList_sks_le {E : CompactPKFE} {hEnc : E.HasSublinearEncTime}
    {G : PRG.NC0PRGFamily} (B : TreeWidthData E hEnc G) {κ₂ n S_C : ℕ}
    {sks : List (List Bool)} (hlen : sks.length ≤ n)
    (hsks : ∀ s ∈ sks, s.length ≤ B.skMax κ₂ n S_C) :
    (encList encBits sks).length ≤ (κ₂ + n + S_C) * (2 * B.poly (κ₂ + n + S_C) + 1) :=
  (length_encList_le_mul encBits hlen fun s hs => by
    simpa [Turing.MultiTapeTM.encBits_apply] using hsks s hs).trans
    (Nat.mul_le_mul (by omega) (by
      have := B.skMax_le κ₂ n S_C
      omega))

private def codeBoundPoly (u : ℕ) : ℕ :=
  2 * (2 * u + 1 + (2 * u * (23 + 8 * (u + u)) + 1 + (2 * (u + u) + 1))) + 1

private theorem length_codeLen_le (κ₂ n S_C : ℕ) :
    codeLen n S_C ≤ codeBoundPoly (κ₂ + n + S_C) := by
  unfold codeLen encCircuitBound codeBoundPoly
  have : 2 * S_C * (23 + 8 * (n + S_C)) ≤
      2 * (κ₂ + n + S_C) * (23 + 8 * (κ₂ + n + S_C + (κ₂ + n + S_C))) := by gcongr <;> omega
  omega

private def wrapperArgBound {E : CompactPKFE} {hEnc : E.HasSublinearEncTime}
    {G : PRG.NC0PRGFamily} (B : TreeWidthData E hEnc G) (u : ℕ) : ℕ :=
  60 + 30 * u + 2 * codeBoundPoly u + 30 * B.poly u +
    4 * (u * (2 * B.poly u + 1)) + (4 * B.poly u + 4) * u

private theorem wrapperArgBound_pb_mono {E : CompactPKFE} {hEnc : E.HasSublinearEncTime}
    {G : PRG.NC0PRGFamily} (B : TreeWidthData E hEnc G) :
    PolynomiallyBounded (wrapperArgBound B) ∧ Monotone (wrapperArgBound B) :=
  ⟨by
    have := B.poly_pb
    unfold wrapperArgBound codeBoundPoly
    fun_prop,
   fun _ _ h => by
    have := B.poly_mono h
    unfold wrapperArgBound codeBoundPoly
    gcongr⟩

private theorem otpArg_le_wrapperArgBound {E : CompactPKFE} {hEnc : E.HasSublinearEncTime}
    {G : PRG.NC0PRGFamily} (B : TreeWidthData E hEnc G) {κ₂ n S_C : ℕ} (aux : OtpHopAux)
    (hk : aux.secParam = κ₂) (hn : aux.arity = n) (hs : aux.circSize = S_C) (hlv : aux.level ≤ n)
    (ht : aux.encTime = treeEncTimeMax hEnc G κ₂ n S_C)
    (hmpk : aux.mpk.length ≤ B.mpkMax κ₂ n S_C) (hmsk : aux.msk.length ≤ B.mpkMax κ₂ n S_C)
    (hct : aux.ct.length ≤ treeEncTimeMax hEnc G κ₂ n S_C)
    (hmpkN : aux.mpkNext.length ≤ B.mpkMax κ₂ n S_C)
    (hnorm : aux.normOut.length ≤ 2 * treeCtLen hEnc G κ₂ n S_C)
    (hsksL : aux.nextSks.length ≤ n) (hsks : ∀ s ∈ aux.nextSks, s.length ≤ B.skMax κ₂ n S_C)
    (hleaf : aux.leafSk.length ≤ B.skMax κ₂ n S_C) :
    (encOtpHopAux aux).length + (2 * treeCtLen hEnc G κ₂ n S_C * κ₂) + B.viewMax κ₂ n S_C ≤
      wrapperArgBound B (κ₂ + n + S_C) := by
  have := length_encList_sks_le B hsksL hsks
  have := B.mpkMax_le κ₂ n S_C
  have := B.skMax_le κ₂ n S_C
  have := B.encTime_le κ₂ n S_C
  have := B.viewMax_le κ₂ n S_C
  have := Nat.mul_le_mul (show 2 * treeCtLen hEnc G κ₂ n S_C ≤ 4 * B.poly (κ₂ + n + S_C) + 4 by
    unfold treeCtLen
    omega) (show κ₂ ≤ κ₂ + n + S_C by omega)
  unfold treeCtLen at hnorm
  simp only [encOtpHopAux_apply, encOtpHopAuxFields, Turing.MultiTapeTM.encProd_apply,
    encUnary_apply, Turing.MultiTapeTM.encBits_apply, List.length_append, length_delimit,
    List.length_replicate, hk, hn, hs, ht, wrapperArgBound]
  omega

private theorem prfArg_le_wrapperArgBound {E : CompactPKFE} {hEnc : E.HasSublinearEncTime}
    {G : PRG.NC0PRGFamily} (B : TreeWidthData E hEnc G) {κ₂ n S_C : ℕ} (aux : PrfHopAux)
    (hk : aux.secParam = κ₂) (hn : aux.arity = n) (hs : aux.circSize = S_C) (hlv : aux.level ≤ n)
    (ht : aux.encTime = treeEncTimeMax hEnc G κ₂ n S_C)
    (hmpk : aux.mpk.length ≤ B.mpkMax κ₂ n S_C) (hmsk : aux.msk.length ≤ B.mpkMax κ₂ n S_C)
    (hct : aux.ct.length ≤ treeEncTimeMax hEnc G κ₂ n S_C)
    (hmpkN : aux.mpkNext.length ≤ B.mpkMax κ₂ n S_C)
    (hpref : aux.prefBits.length ≤ n) (hcode : aux.circCode.length ≤ codeLen n S_C)
    (hotp : aux.otpMask.length ≤ 2 * treeCtLen hEnc G κ₂ n S_C)
    (hsksL : aux.nextSks.length ≤ n) (hsks : ∀ s ∈ aux.nextSks, s.length ≤ B.skMax κ₂ n S_C)
    (hleaf : aux.leafSk.length ≤ B.skMax κ₂ n S_C) :
    (encPrfHopAux aux).length + (prfNumQueries (treeEncTimeMax hEnc G κ₂ n S_C) * κ₂) +
      B.viewMax κ₂ n S_C ≤ wrapperArgBound B (κ₂ + n + S_C) := by
  have := length_encList_sks_le B hsksL hsks
  have := length_codeLen_le κ₂ n S_C
  have := B.mpkMax_le κ₂ n S_C
  have := B.skMax_le κ₂ n S_C
  have := B.encTime_le κ₂ n S_C
  have := B.viewMax_le κ₂ n S_C
  have := Nat.mul_le_mul (show prfNumQueries (treeEncTimeMax hEnc G κ₂ n S_C) ≤
      4 * B.poly (κ₂ + n + S_C) + 4 by
    unfold prfNumQueries
    omega) (by omega : κ₂ ≤ κ₂ + n + S_C)
  unfold treeCtLen at hotp
  simp only [encPrfHopAux_apply, encPrfHopAuxFields, Turing.MultiTapeTM.encProd_apply,
    encUnary_apply, Turing.MultiTapeTM.encBits_apply, List.length_append, length_delimit,
    List.length_replicate, hk, hn, hs, ht, wrapperArgBound]
  omega

private theorem topArg_le_wrapperArgBound {E : CompactPKFE} {hEnc : E.HasSublinearEncTime}
    {G : PRG.NC0PRGFamily} (B : TreeWidthData E hEnc G) (κ₂ n S_C : ℕ) :
    (encProd encUnary encUnary (κ₂, treeCtLen hEnc G κ₂ n S_C)).length +
        B.viewMax κ₂ n S_C + obfWidthFor B κ₂ n S_C ≤ wrapperArgBound B (κ₂ + n + S_C) := by
  have := B.viewMax_le κ₂ n S_C
  have := B.encTime_le κ₂ n S_C
  enc_len [obfWidthFor, treeCtLen, wrapperArgBound]

private theorem feArg_le_wrapperArgBound {E : CompactPKFE} {hEnc : E.HasSublinearEncTime}
    {G : PRG.NC0PRGFamily} (B : TreeWidthData E hEnc G) {κ₂ n S_C : ℕ}
    (isLeaf : Bool) (nextSks : List (List Bool)) (leafSk : List Bool)
    (hsksL : nextSks.length ≤ n) (hsks : ∀ sk ∈ nextSks, sk.length ≤ B.skMax κ₂ n S_C)
    (hleaf : leafSk.length ≤ B.skMax κ₂ n S_C) :
    (encProd encBool (encProd (encList encBits) encBits) (isLeaf, nextSks, leafSk)).length +
        B.pkfeMax κ₂ n S_C + B.viewMax κ₂ n S_C ≤ wrapperArgBound B (κ₂ + n + S_C) := by
  have := length_encList_sks_le B hsksL hsks
  have := B.skMax_le κ₂ n S_C
  have := B.pkfeMax_le κ₂ n S_C
  have := B.viewMax_le κ₂ n S_C
  enc_len [wrapperArgBound]

private theorem liftArg_le_wrapperArgBound {E : CompactPKFE} {hEnc : E.HasSublinearEncTime}
    {G : PRG.NC0PRGFamily} (B : TreeWidthData E hEnc G) {κ₂ n S_C : ℕ} (aux : LiftHopAux)
    (hk : aux.secParam = κ₂) (hn : aux.arity = n) (hs : aux.circSize = S_C)
    (hlv : aux.level ≤ n) (ht : aux.encTime = treeEncTimeMax hEnc G κ₂ n S_C)
    (hmpk : aux.mpk.length ≤ B.mpkMax κ₂ n S_C) (hmsk : aux.msk.length ≤ B.mpkMax κ₂ n S_C)
    (hct : aux.ct.length ≤ treeEncTimeMax hEnc G κ₂ n S_C)
    (hpref : aux.otherPref.length ≤ n) (hcode : aux.otherCode.length ≤ codeLen n S_C)
    (hotp : aux.otpMask.length ≤ 2 * treeCtLen hEnc G κ₂ n S_C) :
    (encLiftHopAux aux).length + B.viewMax κ₂ n S_C + B.viewMax κ₂ n S_C ≤
      wrapperArgBound B (κ₂ + n + S_C) := by
  have := length_codeLen_le κ₂ n S_C
  have := B.mpkMax_le κ₂ n S_C
  have := B.encTime_le κ₂ n S_C
  have := B.viewMax_le κ₂ n S_C
  unfold treeCtLen at hotp
  enc_len [encLiftHopAux_apply, encLiftHopAuxFields, hk, hn, hs, ht, wrapperArgBound]

/-- Every uniform strict-PPT sublinear-encryption-time `CompactPKFE` admits uniform polynomial
`TreeHopOverheads` across all five hybrid wrappers. -/
theorem exists_treeHopOverheads {E : CompactPKFE} (hPPT : E.IsPPT) (hEnc : E.HasSublinearEncTime)
    (G : PRG.NC0PRGFamily) (B : TreeWidthData E hEnc G) :
    Nonempty (TreeHopOverheads E hEnc G B) := by
  obtain ⟨pTop, hpTop, hmTop, hTop⟩ :=
    exists_polyTime_postprocess_circuitIndistinguishableAt
      computableInPolyTime_treeProgOfSubTreeView
  obtain ⟨pFe, hpFe, hmFe, hFe⟩ :=
    exists_polyTime_postprocess_circuitIndistinguishableAt computableInPolyTime_subTreeOfPKFEView
  obtain ⟨pOtp, hpOtp, hmOtp, hOtp⟩ :=
    exists_ppt_postprocess_circuitIndistinguishableAt (isPPTOn_otpKeyGenProg hEnc hPPT G)
  obtain ⟨pPrf, hpPrf, hmPrf, hPrf⟩ :=
    exists_ppt_postprocess_circuitIndistinguishableAt (isPPTOn_prfKeyGenProg hEnc hPPT G)
  obtain ⟨pLift, hpLift, hmLift, hLift⟩ :=
    exists_ppt_postprocess_circuitIndistinguishableAt (isPPTOn_liftStepProg hEnc hPPT G)
  obtain ⟨hargPB, hargMono⟩ := wrapperArgBound_pb_mono B
  let argB := wrapperArgBound B
  let ov (u : ℕ) := pTop (argB u) + pFe (argB u) + pOtp (argB u) + pPrf (argB u) + pLift (argB u)
  refine ⟨⟨ov, ((((hpTop.comp hargPB).add (hpFe.comp hargPB)).add (hpOtp.comp hargPB)).add
      (hpPrf.comp hargPB)).add (hpLift.comp hargPB), fun _ _ h => by
      have := hargMono h
      exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
        (hmTop this) (hmFe this)) (hmOtp this)) (hmPrf this)) (hmLift this),
    fun κ₂ n S_C sizeBound err X Y hX hY hind => hTop (κ₂, treeCtLen hEnc G κ₂ n S_C)
      (B.viewMax κ₂ n S_C) (obfWidthFor B κ₂ n S_C) sizeBound err X Y hX hY
      (hind.mono (Nat.add_le_add_left ((hmTop (topArg_le_wrapperArgBound B κ₂ n S_C)).trans
        (by dsimp only [ov, argB]
            omega)) _) le_rfl),
    fun κ₂ n S_C isLeaf nextSks leafSk sizeBound err X Y hsksL hsks hleaf hX hY hind =>
      hFe (isLeaf, nextSks, leafSk) (B.pkfeMax κ₂ n S_C) (B.viewMax κ₂ n S_C) sizeBound err X Y
      hX hY (hind.mono (Nat.add_le_add_left ((hmFe (feArg_le_wrapperArgBound B isLeaf nextSks leafSk
        hsksL hsks hleaf)).trans (by
          dsimp only [ov, argB]
          omega)) _) le_rfl),
    fun κ₂ n S_C aux sizeBound err X Y hk hn hs hlv ht hmpk hmsk hct hmpkN hnorm hsksL hsks hleaf
        hX hY hind =>
      hOtp aux (2 * treeCtLen hEnc G κ₂ n S_C * κ₂) (B.viewMax κ₂ n S_C) sizeBound err X Y hX hY
      (hind.mono (Nat.add_le_add_left ((hmOtp (otpArg_le_wrapperArgBound B aux hk hn hs hlv ht hmpk
        hmsk hct hmpkN hnorm hsksL hsks hleaf)).trans (by
          dsimp only [ov, argB]
          omega)) _) le_rfl),
    fun κ₂ n S_C aux sizeBound err X Y hk hn hs hlv ht hmpk hmsk hct hmpkN hpref hcode hotp hsksL
        hsks hleaf hX hY hind =>
      hPrf aux (prfNumQueries (treeEncTimeMax hEnc G κ₂ n S_C) * κ₂) (B.viewMax κ₂ n S_C) sizeBound
      err X Y hX hY (hind.mono (Nat.add_le_add_left ((hmPrf (prfArg_le_wrapperArgBound B aux hk hn
        hs hlv ht hmpk hmsk hct hmpkN hpref hcode hotp hsksL hsks hleaf)).trans (by
          dsimp only [ov, argB]
          omega)) _) le_rfl),
    fun κ₂ n S_C aux sizeBound err X Y hk hn hs hlv ht hmpk hmsk hct hpref hcode hotp hX hY hind =>
      hLift aux (B.viewMax κ₂ n S_C) (B.viewMax κ₂ n S_C) sizeBound err X Y hX hY
      (hind.mono (Nat.add_le_add_left ((hmLift (liftArg_le_wrapperArgBound B aux hk hn hs hlv ht
        hmpk hmsk hct hpref hcode hotp)).trans (by
          dsimp only [ov, argB]
          omega)) _) le_rfl)⟩⟩

end Cslib.Crypto.Obfuscation.FEToIO
