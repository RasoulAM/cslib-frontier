/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.DiffieHellman.EncodingBounds
public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCVOPRF.Security
public import CslibFrontier.Crypto.Protocols.UC.PortCodec
import CslibFrontier.Crypto.Protocols.UC.Constructions.UCOPRF.HonestServerCommon
import CslibFrontier.Crypto.Protocols.UC.Constructions.UCVOPRF.RealUnifiedRO
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Word Ports and Reply Windowing for `UCVOPRF`

Shared word-port and reply-windowing infrastructure for the honest-server security reductions of
the verifiable `2HashDH` UC VOPRF (`voprfReal` vs `fvoprf` + `voprfSim`), mirroring
`CslibFrontier.Crypto.Protocols.UC.Constructions.UCOPRF.HonestServerCommon`:

* Canonical encodings and total decoders for `DLEQProof`, `DLEQTranscript`, and `VOPRFServerResp`,
  and word ports (`voprfInputPort`, `voprfPartyPort`, `voprfROPort`, `voprfOwnNetPort`,
  `voprfRealNetPort`, `voprfExecWire`) for `VOPRFExecSpec F`.
* Uniform reply-length cap `voprfReplyCap`, query-indexed `VOPRFReplyFits` (independent of any
  off-group cap `B`), dynamic off-group bound `VOPRFElemBoundedAt` (monotone in `B`, bounding both
  `F.elemLenBound d'` on `hashGroup d'` and `(encNat (F.order d')).length` on `hashChal d'`), and
  reply-windowing wrapper `voprfWindowProg`.
* Query-bound transport `isQueryBounded_voprfWindowProg_of_lowerWith` and exact unified-game
  windowing equivalence `runWith_voprfUnified_windowProg_eq` across all static corruption sets
  `C : Finset (Fin 2)` (via a file-private unified-state reply-fit invariant).

Library infrastructure in this library's local pull-based UC word-port model (no cited theorem).

## Main definitions

* `Cslib.Crypto.Protocols.UC.VOPRF.encDLEQProof`,
  `Cslib.Crypto.Protocols.UC.VOPRF.dleqProofDecoder`,
  `Cslib.Crypto.Protocols.UC.VOPRF.encDLEQTranscript`,
  `Cslib.Crypto.Protocols.UC.VOPRF.dleqTranscriptDecoder`,
  `Cslib.Crypto.Protocols.UC.VOPRF.encVOPRFServerResp`,
  `Cslib.Crypto.Protocols.UC.VOPRF.voprfServerRespDecoder`: canonical encodings and total decoders.
* `Cslib.Crypto.Protocols.UC.VOPRF.voprfInputPort`,
  `Cslib.Crypto.Protocols.UC.VOPRF.voprfPartyPort`,
  `Cslib.Crypto.Protocols.UC.VOPRF.voprfROPort`,
  `Cslib.Crypto.Protocols.UC.VOPRF.voprfOwnNetPort`,
  `Cslib.Crypto.Protocols.UC.VOPRF.voprfRealNetPort`,
  `Cslib.Crypto.Protocols.UC.VOPRF.voprfExecWire`: word ports for `VOPRFExecSpec F`.
* `Cslib.Crypto.Protocols.UC.VOPRF.voprfReplyCap`,
  `Cslib.Crypto.Protocols.UC.VOPRF.voprfDummyReply`,
  `Cslib.Crypto.Protocols.UC.VOPRF.VOPRFReplyFits`,
  `Cslib.Crypto.Protocols.UC.VOPRF.VOPRFQueryElemBound`,
  `Cslib.Crypto.Protocols.UC.VOPRF.VOPRFElemBoundedAt`,
  `Cslib.Crypto.Protocols.UC.VOPRF.voprfWindowProg`: reply-length cap, dynamic off-group bound, and
  reply-windowing wrapper.

## Main results

* `Cslib.Crypto.Protocols.UC.VOPRF.VOPRFElemBoundedAt.mono`,
  `Cslib.Crypto.Protocols.UC.VOPRF.VOPRFElemBoundedAt.of_queriesSatisfy`: monotonicity and static
  `QueriesSatisfy` constructor.
* `Cslib.Crypto.Protocols.UC.VOPRF.length_voprfReply_le_of_fits`: encoded reply-length bound.
* `Cslib.Crypto.Protocols.UC.VOPRF.isQueryBounded_voprfWindowProg_of_lowerWith`,
  `Cslib.Crypto.Protocols.UC.VOPRF.runWith_voprfWindowProg_eq_of_elemBounded`,
  `Cslib.Crypto.Protocols.UC.VOPRF.runWith_voprfUnified_windowProg_eq`: query-bound transport and
  windowed execution invariance.
-/

public section

namespace Cslib.Crypto.Protocols.UC.VOPRF

open Probability Turing.MultiTapeTM
open Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.OPRF

/-! ### Canonical encodings and word ports for `VOPRFExecSpec F` -/

/-- Canonical binary encoding and total decoder for `DLEQProof` (binary `chal` framed before
binary `resp`). -/
dec_structure encDLEQProof dleqProofDecoder : DLEQProof where
  chal : Decoder.nat, resp : Decoder.nat

/-- Canonical binary encoding and total decoder for `DLEQTranscript` (five framed bit-string
fields in declaration order). -/
dec_structure encDLEQTranscript dleqTranscriptDecoder : DLEQTranscript where
  pk : Decoder.bits,
  blinded : Decoder.bits,
  evaluated : Decoder.bits,
  commitG : Decoder.bits,
  commitA : Decoder.bits

/-- Canonical binary encoding and total decoder for `VOPRFServerResp` (raw `evalElem` word framed
before `encDLEQProof proof`). -/
dec_structure encVOPRFServerResp voprfServerRespDecoder : VOPRFServerResp where
  evalElem : Decoder.bits, proof : dleqProofDecoder

/-- Bijective encoding layout for `VOPRFInput`. -/
@[expose] port_equiv voprfInputEquiv :
    VOPRFInput ≃ Unit ⊕ (List Bool ⊕ (Unit ⊕ (List Bool ⊕ Unit))) where
  | .params <=> .inl ()
  | .serverEval x <=> .inr (.inl x)
  | .allow <=> .inr (.inr (.inl ()))
  | .eval x <=> .inr (.inr (.inr (.inl x)))
  | .poll <=> .inr (.inr (.inr (.inr ())))

/-- Bijective encoding layout for `VOPRFOutput Desc (List Bool)`. -/
@[expose] def voprfOutputEquiv (Desc : Type) :
    VOPRFOutput Desc (List Bool) ≃ (Desc × List Bool) ⊕ ℕ where
  toFun | .params d pk => .inl (d, pk) | .value y => .inr y
  invFun | .inl (d, pk) => .params d pk | .inr y => .value y
  left_inv | .params _ _ => rfl | .value _ => rfl
  right_inv | .inl (_, _) => rfl | .inr _ => rfl

/-- Bijective encoding layout for `VOPRFNetQ`. -/
@[expose] port_equiv voprfNetQEquiv :
    VOPRFNetQ ≃ Unit ⊕ (Unit ⊕ (List Bool ⊕ (Unit ⊕ (List Bool ⊕ (Unit ⊕ VOPRFServerResp))))) where
  | .readParams <=> .inl ()
  | .publishPK <=> .inr (.inl ())
  | .registerPK pk <=> .inr (.inr (.inl pk))
  | .readBlinded <=> .inr (.inr (.inr (.inl ())))
  | .deliverToServer a <=> .inr (.inr (.inr (.inr (.inl a))))
  | .readResponse <=> .inr (.inr (.inr (.inr (.inr (.inl ())))))
  | .deliverToClient resp <=> .inr (.inr (.inr (.inr (.inr (.inr resp)))))

/-- Bijective encoding layout for `VOPRFNetR Desc`. -/
@[expose] def voprfNetREquiv (Desc : Type) :
    VOPRFNetR Desc ≃
      (Desc × Option (List Bool)) ⊕ (Option (List Bool) ⊕ (Option VOPRFServerResp ⊕ Unit)) where
  toFun
    | .params d pk => .inl (d, pk)
    | .blinded w => .inr (.inl w)
    | .response r => .inr (.inr (.inl r))
    | .ack => .inr (.inr (.inr ()))
  invFun
    | .inl (d, pk) => .params d pk
    | .inr (.inl w) => .blinded w
    | .inr (.inr (.inl r)) => .response r
    | .inr (.inr (.inr ())) => .ack
  left_inv | .params _ _ => rfl | .blinded _ => rfl | .response _ => rfl | .ack => rfl
  right_inv
    | .inl (_, _) => rfl | .inr (.inl _) => rfl
    | .inr (.inr (.inl _)) => rfl | .inr (.inr (.inr ())) => rfl

/-- Bijective encoding layout for `VOPRFROQuery F`. -/
@[expose] def voprfROQueryEquiv (F : DecodablePrimeOrderGroupFamily) :
    VOPRFROQuery F ≃
      (F.Desc × List Bool) ⊕ ((List Bool × List Bool) ⊕ (F.Desc × DLEQTranscript)) where
  toFun
    | .hashGroup d x => .inl (d, x)
    | .hashOut x u => .inr (.inl (x, u))
    | .hashChal d tr => .inr (.inr (d, tr))
  invFun
    | .inl (d, x) => .hashGroup d x
    | .inr (.inl (x, u)) => .hashOut x u
    | .inr (.inr (d, tr)) => .hashChal d tr
  left_inv | .hashGroup _ _ => rfl | .hashOut _ _ => rfl | .hashChal _ _ => rfl
  right_inv | .inl (_, _) => rfl | .inr (.inl (_, _)) => rfl | .inr (.inr (_, _)) => rfl

/-- Bijective encoding layout for `VOPRFROValue`. -/
@[expose] port_equiv voprfROValueEquiv : VOPRFROValue ≃ List Bool ⊕ (ℕ ⊕ ℕ) where
  | .groupElem w <=> .inl w
  | .digest y <=> .inr (.inl y)
  | .chal c <=> .inr (.inr c)

/-- Single-party input/output word port for `fvoprf` and `voprfReal`. -/
@[expose] def voprfInputPort (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) :
    WordPort VOPRFInput (VOPRFOutput F.Desc (List Bool)) :=
  WordPort.ofEquiv voprfInputEquiv
    (Decoder.sum Decoder.unit (Decoder.sum Decoder.bits
      (Decoder.sum Decoder.unit (Decoder.sum Decoder.bits Decoder.unit))))
    (voprfOutputEquiv F.Desc)
    (Decoder.sum (Decoder.pair descDecoder Decoder.bits) Decoder.nat)

/-- Party-indexed word port `(Fin 2 × VOPRFInput) → Option (VOPRFOutput F.Desc (List Bool))`. -/
@[expose] def voprfPartyPort (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) :
    WordPort (Fin 2 × VOPRFInput) (Option (VOPRFOutput F.Desc (List Bool))) :=
  WordPort.party (voprfInputPort F descDecoder)

/-- Local random-oracle word port for `VOPRFROQuery F` / `VOPRFROValue`. -/
@[expose] def voprfROPort (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) : WordPort (VOPRFROQuery F) VOPRFROValue :=
  WordPort.ofEquiv (voprfROQueryEquiv F)
    (Decoder.sum (Decoder.pair descDecoder Decoder.bits)
      (Decoder.sum (Decoder.pair Decoder.bits Decoder.bits)
        (Decoder.pair descDecoder dleqTranscriptDecoder)))
    voprfROValueEquiv (Decoder.sum Decoder.bits (Decoder.sum Decoder.nat Decoder.nat))

/-- Unrouted `voprfHybrid` network word port. -/
@[expose] def voprfOwnNetPort (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) : WordPort VOPRFNetQ (VOPRFNetR F.Desc) :=
  WordPort.ofEquiv voprfNetQEquiv
    (Decoder.sum Decoder.unit (Decoder.sum Decoder.unit (Decoder.sum Decoder.bits
      (Decoder.sum Decoder.unit (Decoder.sum Decoder.bits
        (Decoder.sum Decoder.unit voprfServerRespDecoder))))))
    (voprfNetREquiv F.Desc)
    (Decoder.sum (Decoder.pair descDecoder (Decoder.option Decoder.bits))
      (Decoder.sum (Decoder.option Decoder.bits)
        (Decoder.sum (Decoder.option voprfServerRespDecoder) Decoder.unit)))

/-- Routed real network word port for `voprfReal` (party routing + `VOPRFNetQ` + routed `voprfRO`).
-/
@[expose] def voprfRealNetPort (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) :
    WordPort (RoutedNetQ 2 VOPRFInput (VOPRFRealNetQ F))
      (RoutedNetR (VOPRFOutput F.Desc (List Bool)) (VOPRFRealNetR F)) :=
  WordPort.sum (voprfPartyPort F descDecoder)
    (WordPort.sum (voprfOwnNetPort F descDecoder)
      (WordPort.sum (WordPort.party (voprfROPort F descDecoder)) (voprfROPort F descDecoder)))

/-- Combined execution word interface for absorbed `voprfReal` environments (`VOPRFExecSpec F`). -/
abbrev voprfExecWire (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) : WordInterface (VOPRFExecSpec F) :=
  WordInterface.exec (voprfPartyPort F descDecoder) (voprfRealNetPort F descDecoder)

/-! ### Polynomial-time wire-adapter rules -/

private abbrev encVOPRFOutputRaw (F : DecodablePrimeOrderGroupFamily) :=
  encSum (encProd F.encDesc encBits) encNat

private abbrev encVOPRFNetRRaw (F : DecodablePrimeOrderGroupFamily) :=
  encSum (encProd F.encDesc (encOption encBits))
    (encSum (encOption encBits) (encSum (encOption encVOPRFServerResp) encUnit))

private abbrev encVOPRFROValueRaw := encSum encBits (encSum encNat encNat)

/-- `VOPRFOutput.params` is polynomial-time computable into
`(voprfInputPort F descDecoder).reply`. -/
@[fun_prop] theorem computableInPolyTime_voprfOutput_params (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) {α : Type} {enc : α ↪ List Bool}
    {d : α → F.Desc} {pk : α → List Bool}
    (hd : ComputableInPolyTime d enc F.encDesc) (hpk : ComputableInPolyTime pk enc encBits) :
    ComputableInPolyTime (fun a => VOPRFOutput.params (d a) (pk a)) enc
      (voprfInputPort F descDecoder).reply :=
  ((ComputableInPolyTime.sumInl (encProd F.encDesc encBits) encNat).comp
    (hd.prod hpk)).of_enc_eq fun _ => rfl

/-- `VOPRFOutput.value` is polynomial-time computable into `(voprfInputPort F descDecoder).reply`.
-/
@[fun_prop] theorem computableInPolyTime_voprfOutput_value (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) {α : Type} {enc : α ↪ List Bool} {f : α → ℕ}
    (hf : ComputableInPolyTime f enc encNat) :
    ComputableInPolyTime (fun a => (VOPRFOutput.value (f a) : VOPRFOutput F.Desc (List Bool))) enc
      (voprfInputPort F descDecoder).reply :=
  ((ComputableInPolyTime.sumInr (encProd F.encDesc encBits) encNat).comp hf).of_enc_eq fun _ => rfl

/-- `VOPRFNetR.params` is polynomial-time computable into `(voprfOwnNetPort F descDecoder).reply`.
-/
@[fun_prop] theorem computableInPolyTime_voprfNetR_params (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) {α : Type} {enc : α ↪ List Bool}
    {d : α → F.Desc} {pk : α → Option (List Bool)}
    (hd : ComputableInPolyTime d enc F.encDesc)
    (hpk : ComputableInPolyTime pk enc (encOption encBits)) :
    ComputableInPolyTime (fun a => VOPRFNetR.params (d a) (pk a)) enc
      (voprfOwnNetPort F descDecoder).reply :=
  (show ComputableInPolyTime (fun a => Sum.inl (d a, pk a)) enc (encVOPRFNetRRaw F) by
    fun_prop).of_enc_eq fun _ => rfl

/-- `VOPRFNetR.blinded` is polynomial-time computable into
`(voprfOwnNetPort F descDecoder).reply`. -/
@[fun_prop] theorem computableInPolyTime_voprfNetR_blinded (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) {α : Type} {enc : α ↪ List Bool}
    {f : α → Option (List Bool)} (hf : ComputableInPolyTime f enc (encOption encBits)) :
    ComputableInPolyTime (fun a => (VOPRFNetR.blinded (f a) : VOPRFNetR F.Desc)) enc
      (voprfOwnNetPort F descDecoder).reply :=
  (show ComputableInPolyTime (fun a => Sum.inr (Sum.inl (f a))) enc (encVOPRFNetRRaw F) by
    fun_prop).of_enc_eq fun _ => rfl

/-- `VOPRFNetR.response` is polynomial-time computable into
`(voprfOwnNetPort F descDecoder).reply`. -/
@[fun_prop] theorem computableInPolyTime_voprfNetR_response (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) {α : Type} {enc : α ↪ List Bool}
    {f : α → Option VOPRFServerResp}
    (hf : ComputableInPolyTime f enc (encOption encVOPRFServerResp)) :
    ComputableInPolyTime (fun a => (VOPRFNetR.response (f a) : VOPRFNetR F.Desc)) enc
      (voprfOwnNetPort F descDecoder).reply :=
  (show ComputableInPolyTime (fun a => Sum.inr (Sum.inr (Sum.inl (f a)))) enc (encVOPRFNetRRaw F) by
    fun_prop).of_enc_eq fun _ => rfl

/-- `VOPRFROValue.groupElem` is polynomial-time computable into
`(voprfROPort F descDecoder).reply`. -/
@[fun_prop] theorem computableInPolyTime_voprfROValue_groupElem (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) {α : Type} {enc : α ↪ List Bool} {f : α → List Bool}
    (hf : ComputableInPolyTime f enc encBits) :
    ComputableInPolyTime (fun a => VOPRFROValue.groupElem (f a)) enc
      (voprfROPort F descDecoder).reply :=
  (show ComputableInPolyTime (fun a => Sum.inl (f a)) enc encVOPRFROValueRaw by
    fun_prop).of_enc_eq fun _ => rfl

/-- `VOPRFROValue.digest` is polynomial-time computable into `(voprfROPort F descDecoder).reply`. -/
@[fun_prop] theorem computableInPolyTime_voprfROValue_digest (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) {α : Type} {enc : α ↪ List Bool} {f : α → ℕ}
    (hf : ComputableInPolyTime f enc encNat) :
    ComputableInPolyTime (fun a => VOPRFROValue.digest (f a)) enc
      (voprfROPort F descDecoder).reply :=
  (show ComputableInPolyTime (fun a => Sum.inr (Sum.inl (f a))) enc encVOPRFROValueRaw by
    fun_prop).of_enc_eq fun _ => rfl

/-- `VOPRFROValue.chal` is polynomial-time computable into `(voprfROPort F descDecoder).reply`. -/
@[fun_prop] theorem computableInPolyTime_voprfROValue_chal (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) {α : Type} {enc : α ↪ List Bool} {f : α → ℕ}
    (hf : ComputableInPolyTime f enc encNat) :
    ComputableInPolyTime (fun a => VOPRFROValue.chal (f a)) enc
      (voprfROPort F descDecoder).reply :=
  (show ComputableInPolyTime (fun a => Sum.inr (Sum.inr (f a))) enc encVOPRFROValueRaw by
    fun_prop).of_enc_eq fun _ => rfl

/-! ### Reply-length cap, `VOPRFElemBoundedAt`, and reply windowing -/

/-- Uniform reply-length cap for lowering `VOPRFExecSpec F` when off-group `hashGroup d'` queries
satisfy `F.elemLenBound d' ≤ elemCap κ d` and off-group `hashChal d'` queries satisfy
`(encNat (F.order d')).length ≤ elemCap κ d`. Includes the session group's own `F.elemLenBound d`
and `(encNat (F.order d)).length` so same-group party/network replies fit even at `elemCap = 0`. -/
@[expose] noncomputable def voprfReplyCap (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (elemCap : ℕ → F.Desc → ℕ) (κ : ℕ) (d : F.Desc) : ℕ :=
  4 * (F.encDesc d).length + 4 * F.elemLenBound d + 4 * (encNat (F.order d)).length +
    elemCap κ d + outBits κ + 32

/-- `voprfReplyCap` is computable in polynomial time (unary output). -/
@[fun_prop] theorem computableInPolyTime_voprfReplyCap (F : DecodablePrimeOrderGroupFamily)
    (outBits : ℕ → ℕ) (elemCap : ℕ → F.Desc → ℕ)
    (houtBits : ComputableInPolyTime outBits encUnary encUnary)
    (helemCap : ComputableInPolyTime (fun p : ℕ × F.Desc => elemCap p.1 p.2)
      (encProd encUnary F.encDesc) encUnary) :
    ComputableInPolyTime (fun p : ℕ × F.Desc => voprfReplyCap F outBits elemCap p.1 p.2)
      (encProd encUnary F.encDesc) encUnary := by
  have hd : ComputableInPolyTime (fun p : ℕ × F.Desc => p.2)
      (encProd encUnary F.encDesc) F.encDesc := .snd' .id'
  have _ := (ComputableInPolyTime.encoding_length F.encDesc).comp hd
  have _ := F.computableInPolyTime_elemLenBound hd
  have _ :=
    (ComputableInPolyTime.encoding_length encNat).comp (F.computableInPolyTime_order.comp hd)
  have _ : ComputableInPolyTime (fun p : ℕ × F.Desc => outBits p.1)
      (encProd encUnary F.encDesc) encUnary := houtBits.comp (.fst' .id')
  dsimp only [voprfReplyCap]
  realize_ppt

/-- Dummy reply for post-win freezing on `VOPRFExecSpec F`. -/
@[expose] def voprfDummyReply (F : DecodablePrimeOrderGroupFamily) (d : F.Desc) :
    (q : (Fin 2 × VOPRFInput) ⊕ RoutedNetQ 2 VOPRFInput (VOPRFRealNetQ F)) → VOPRFExecSpec F q
  | .inl _ => none
  | .inr (.inl _) => .inl none
  | .inr (.inr (.inl .readParams)) => .inr (.inl (.params d none))
  | .inr (.inr (.inl .readBlinded)) => .inr (.inl (.blinded none))
  | .inr (.inr (.inl .readResponse)) => .inr (.inl (.response none))
  | .inr (.inr (.inl _)) => .inr (.inl .ack)
  | .inr (.inr (.inr (.inl _))) => .inr (.inr (.inl none))
  | .inr (.inr (.inr (.inr (.hashGroup _ _)))) => .inr (.inr (.inr (.groupElem [])))
  | .inr (.inr (.inr (.inr (.hashOut _ _)))) => .inr (.inr (.inr (.digest 0)))
  | .inr (.inr (.inr (.inr (.hashChal _ _)))) => .inr (.inr (.inr (.chal 0)))

/-- Reply-validity predicate for a single `VOPRFInput` / `Option (VOPRFOutput F.Desc (List Bool))`
exchange on session group `d` and digest bit-length `m`. -/
@[expose] def VOPRFPartyReplyFits (F : DecodablePrimeOrderGroupFamily) (d : F.Desc) (m : ℕ) :
    VOPRFInput → Option (VOPRFOutput F.Desc (List Bool)) → Prop
  | _, none => True
  | .params, some (.params d' pk) => d' = d ∧ pk.length ≤ F.elemLenBound d
  | .serverEval _, some (.value y) => (encNat y).length ≤ m
  | .poll, some (.value y) => (encNat y).length ≤ m
  | _, _ => False

/-- Reply-validity predicate for a single `VOPRFROQuery F` / `VOPRFROValue` exchange at digest
bit-length `m`, bounding `hashGroup d'` by `F.elemLenBound d'` and `hashChal d'` by
`(encNat (F.order d')).length`. -/
@[expose] def VOPRFROReplyFits (F : DecodablePrimeOrderGroupFamily) (m : ℕ) :
    VOPRFROQuery F → VOPRFROValue → Prop
  | .hashGroup d' _, .groupElem w => w.length ≤ F.elemLenBound d'
  | .hashOut _ _, .digest y => (encNat y).length ≤ m
  | .hashChal d' _, .chal c => (encNat c).length ≤ (encNat (F.order d')).length
  | _, _ => False

/-- Query-indexed reply-validity predicate on `VOPRFExecSpec F` for session group `d` and digest
bit-length `m`, independent of any off-group cap `B` so `VOPRFElemBoundedAt` is monotone in `B`. -/
@[expose] def VOPRFReplyFits (F : DecodablePrimeOrderGroupFamily) (d : F.Desc) (m : ℕ) :
    (q : (Fin 2 × VOPRFInput) ⊕ RoutedNetQ 2 VOPRFInput (VOPRFRealNetQ F)) →
      VOPRFExecSpec F q → Prop
  | .inl (_, inp), r => VOPRFPartyReplyFits F d m inp r
  | .inr (.inl (_, inp)), .inl r => VOPRFPartyReplyFits F d m inp r
  | .inr (.inr (.inl .readParams)), .inr (.inl (.params d' pkOpt)) =>
      d' = d ∧ ∀ pk, pkOpt = some pk → pk.length ≤ F.elemLenBound d
  | .inr (.inr (.inl .readBlinded)), .inr (.inl (.blinded wOpt)) =>
      ∀ w, wOpt = some w → w.length ≤ F.elemLenBound d
  | .inr (.inr (.inl .readResponse)), .inr (.inl (.response rOpt)) =>
      ∀ resp, rOpt = some resp → resp.evalElem.length ≤ F.elemLenBound d ∧
        (encNat resp.proof.chal).length ≤ (encNat (F.order d)).length ∧
        (encNat resp.proof.resp).length ≤ (encNat (F.order d)).length
  | .inr (.inr (.inl .publishPK)), .inr (.inl .ack) => True
  | .inr (.inr (.inl (.registerPK _))), .inr (.inl .ack) => True
  | .inr (.inr (.inl (.deliverToServer _))), .inr (.inl .ack) => True
  | .inr (.inr (.inl (.deliverToClient _))), .inr (.inl .ack) => True
  | .inr (.inr (.inr (.inl (_, _)))), .inr (.inr (.inl none)) => True
  | .inr (.inr (.inr (.inl (_, roQ)))), .inr (.inr (.inl (some v))) => VOPRFROReplyFits F m roQ v
  | .inr (.inr (.inr (.inr roQ))), .inr (.inr (.inr v)) => VOPRFROReplyFits F m roQ v
  | .inr _, _ => False

/-- Off-group random-oracle reply-size bound on a single `VOPRFExecSpec F` query: every
`hashGroup d' _` satisfies `F.elemLenBound d' ≤ B` and every `hashChal d' _` satisfies
`(encNat (F.order d')).length ≤ B`. -/
@[expose] def VOPRFQueryElemBound (F : DecodablePrimeOrderGroupFamily) (B : ℕ) :
    (Fin 2 × VOPRFInput) ⊕ RoutedNetQ 2 VOPRFInput (VOPRFRealNetQ F) → Prop
  | .inr (.inr (.inr (.inl (_, .hashGroup d' _)))) => F.elemLenBound d' ≤ B
  | .inr (.inr (.inr (.inr (.hashGroup d' _)))) => F.elemLenBound d' ≤ B
  | .inr (.inr (.inr (.inl (_, .hashChal d' _)))) => (encNat (F.order d')).length ≤ B
  | .inr (.inr (.inr (.inr (.hashChal d' _)))) => (encNat (F.order d')).length ≤ B
  | _ => True

/-- Dynamic off-group reply-size bound on `ProbOracleComp (VOPRFExecSpec F) α`: along every
continuation whose replies satisfy `VOPRFReplyFits F d m`, every query satisfies
`VOPRFQueryElemBound F B`. -/
inductive VOPRFElemBoundedAt (F : DecodablePrimeOrderGroupFamily) (d : F.Desc) (B m : ℕ) :
    ∀ {α : Type}, ProbOracleComp (VOPRFExecSpec F) α → Prop
  | pure {α : Type} (a : α) : VOPRFElemBoundedAt F d B m (pure a)
  | coin {α : Type} (k : ℕ) (cont : Fin (k + 1) → ProbOracleComp (VOPRFExecSpec F) α)
      (h : ∀ r, VOPRFElemBoundedAt F d B m (cont r)) :
      VOPRFElemBoundedAt F d B m (PFunctor.FreeM.liftBind (Sum.inl k) cont)
  | query {α : Type} (q : (Fin 2 × VOPRFInput) ⊕ RoutedNetQ 2 VOPRFInput (VOPRFRealNetQ F))
      (cont : VOPRFExecSpec F q → ProbOracleComp (VOPRFExecSpec F) α)
      (hq : VOPRFQueryElemBound F B q)
      (hcont : ∀ r, VOPRFReplyFits F d m q r → VOPRFElemBoundedAt F d B m (cont r)) :
      VOPRFElemBoundedAt F d B m (PFunctor.FreeM.liftBind (Sum.inr q) cont)

/-- `VOPRFElemBoundedAt` is monotone in the off-group cap `B`. -/
theorem VOPRFElemBoundedAt.mono {F : DecodablePrimeOrderGroupFamily} {d : F.Desc}
    {B B' m : ℕ} (hBB' : B ≤ B') {α : Type} {P : ProbOracleComp (VOPRFExecSpec F) α}
    (h : VOPRFElemBoundedAt F d B m P) : VOPRFElemBoundedAt F d B' m P := by
  induction h with
  | pure a => exact .pure a
  | coin k cont _ ih => exact .coin k cont ih
  | query q cont hq _ ih =>
    refine .query q cont ?_ ih
    rcases q with _ | (_ | (_ | (⟨_, roQ⟩ | roQ))) <;> try trivial
    all_goals cases roQ <;> first | exact hq.trans hBB' | trivial

/-- Static `QueriesSatisfy` implies dynamic `VOPRFElemBoundedAt`. -/
theorem VOPRFElemBoundedAt.of_queriesSatisfy {F : DecodablePrimeOrderGroupFamily} {d : F.Desc}
    {B m : ℕ} {α : Type} {P : ProbOracleComp (VOPRFExecSpec F) α}
    (h : P.QueriesSatisfy (VOPRFQueryElemBound F B)) : VOPRFElemBoundedAt F d B m P := by
  classical
  have hgen : ∀ {Q : ProbOracleComp (VOPRFExecSpec F) α} {n}, OracleComp.IsCostBounded
      (fun q => if Sum.elim (fun _ => True) (VOPRFQueryElemBound F B) q then 0 else 1) Q n →
      n = 0 → VOPRFElemBoundedAt F d B m Q := by
    intro Q n hcb
    induction hcb with
    | pure a _ => exact fun _ => .pure a
    | liftBind q cont _ _ ih =>
      intro h0
      rcases q with k | q
      · exact .coin k cont fun r => ih r (by simpa using h0)
      · by_cases hq : VOPRFQueryElemBound F B q
        · exact .query q cont hq fun r _ => ih r (by simpa [hq] using h0)
        · simp [hq] at h0
  exact hgen h rfl

private theorem length_voprfPartyReply_le (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) (d : F.Desc) (m : ℕ) (inp : VOPRFInput)
    (r : Option (VOPRFOutput F.Desc (List Bool))) (hr : VOPRFPartyReplyFits F d m inp r) :
    ((voprfPartyPort F descDecoder).reply r).length ≤
      2 * (F.encDesc d).length + F.elemLenBound d + m + 8 := by
  change (encSilentOption ((voprfOutputEquiv F.Desc).toEmbedding.trans
    (encVOPRFOutputRaw F)) r).length ≤ _
  cases inp <;> rcases r with _ | (⟨d', pk⟩ | y) <;> dsimp only [VOPRFPartyReplyFits] at hr
  all_goals
    try rcases (hr : _ ∧ _) with ⟨rfl, hr⟩
    enc_len [encVOPRFOutputRaw, voprfOutputEquiv, Equiv.toEmbedding,
      Function.Embedding.trans_apply, Function.Embedding.coeFn_mk, Equiv.coe_fn_mk]

private theorem length_voprfROReply_le (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) (B m : ℕ) (roQ : VOPRFROQuery F) (v : VOPRFROValue)
    (hq : match roQ with
      | .hashGroup d' _ => F.elemLenBound d' ≤ B
      | .hashChal d' _ => (encNat (F.order d')).length ≤ B
      | .hashOut _ _ => True)
    (hv : VOPRFROReplyFits F m roQ v) :
    ((voprfROPort F descDecoder).reply v).length ≤ B + m + 4 := by
  change ((voprfROValueEquiv.toEmbedding.trans encVOPRFROValueRaw) v).length ≤ _
  cases roQ <;> cases v <;> dsimp only [VOPRFROReplyFits] at hv hq
  all_goals
    enc_len [encVOPRFROValueRaw, voprfROValueEquiv, Equiv.toEmbedding,
      Function.Embedding.trans_apply, Function.Embedding.coeFn_mk, Equiv.coe_fn_mk]

/-- Any reply satisfying `VOPRFReplyFits` on a `VOPRFQueryElemBound`-admitted query encodes within
`voprfReplyCap` bits. -/
theorem length_voprfReply_le_of_fits (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) (outBits : ℕ → ℕ) (elemCap : ℕ → F.Desc → ℕ)
    (κ : ℕ) (d : F.Desc)
    (q : (Fin 2 × VOPRFInput) ⊕ RoutedNetQ 2 VOPRFInput (VOPRFRealNetQ F))
    (r : VOPRFExecSpec F q) (hq : VOPRFQueryElemBound F (elemCap κ d) q)
    (hfit : VOPRFReplyFits F d (outBits κ) q r) :
    ((voprfExecWire F descDecoder).reply q r).length ≤ voprfReplyCap F outBits elemCap κ d := by
  rcases q with ⟨_, inp⟩ | (⟨_, inp⟩ | (nq | (⟨_, roQ⟩ | roQ)))
  · have := length_voprfPartyReply_le F descDecoder d (outBits κ) inp r hfit
    change ((voprfPartyPort F descDecoder).reply r).length ≤ _
    dsimp only [voprfReplyCap]
    omega
  · rcases r with r | _
    · have := length_voprfPartyReply_le F descDecoder d (outBits κ) inp r hfit
      change (encSum (voprfPartyPort F descDecoder).reply _ (.inl r)).length ≤ _
      enc_len [voprfReplyCap]
    · exact False.elim hfit
  · rcases r with _ | (nr | _) <;> try (cases nq <;> exact False.elim hfit)
    change (encSum (voprfPartyPort F descDecoder).reply
      (encSum ((voprfNetREquiv F.Desc).toEmbedding.trans (encVOPRFNetRRaw F)) _)
      (.inr (.inl nr))).length ≤ _
    cases nq <;> rcases nr with ⟨d', _ | pk⟩ | (_ | w) | (_ | ⟨b, ⟨c, s⟩⟩) | _ <;>
      dsimp only [VOPRFReplyFits] at hfit
    all_goals
      try rcases (hfit : _ ∧ _) with ⟨rfl, hfit⟩
      try have h1 := hfit _ rfl
      try dsimp only at h1
      enc_len [encVOPRFNetRRaw, voprfNetREquiv, voprfReplyCap, encVOPRFServerResp_apply,
        encDLEQProof_apply, encUnit_apply, Equiv.toEmbedding, Function.Embedding.trans_apply,
        Function.Embedding.coeFn_mk, Equiv.coe_fn_mk]
  · rcases r with _ | (_ | (rv | _)) <;> try exact False.elim hfit
    change (encSum (voprfPartyPort F descDecoder).reply
      (encSum (voprfOwnNetPort F descDecoder).reply
        (encSum (encSilentOption (voprfROPort F descDecoder).reply) _))
      (.inr (.inr (.inl rv)))).length ≤ _
    cases rv with
    | none => enc_len [voprfReplyCap]
    | some v =>
      have := length_voprfROReply_le F descDecoder (elemCap κ d) (outBits κ) roQ v
        (by cases roQ <;> exact hq) hfit
      enc_len [voprfReplyCap]
  · rcases r with _ | (_ | (_ | v)) <;> try exact False.elim hfit
    have := length_voprfROReply_le F descDecoder (elemCap κ d) (outBits κ) roQ v
      (by cases roQ <;> exact hq) hfit
    change (encSum (voprfPartyPort F descDecoder).reply
      (encSum (voprfOwnNetPort F descDecoder).reply
        (encSum (WordPort.party (voprfROPort F descDecoder)).reply
          (voprfROPort F descDecoder).reply))
      (.inr (.inr (.inr v)))).length ≤ _
    enc_len [voprfReplyCap]

/-- Reply-windowing wrapper on `ProbOracleComp (VOPRFExecSpec F) α`: truncates every reply word to
`lim` bits through `voprfExecWire F descDecoder`. -/
@[expose] def voprfWindowProg (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) (lim : ℕ) {α : Type}
    (P : ProbOracleComp (VOPRFExecSpec F) α) : ProbOracleComp (VOPRFExecSpec F) α :=
  let I := voprfExecWire F descDecoder
  ProbOracleComp.simulate
    (fun q => (fun r => I.decodeReply q ((I.reply q r).take lim)) <$> ProbOracleComp.query q)
    P

/-- Any query bound on the lowered execution `P.lowerWith (voprfExecWire F descDecoder) lim`
transfers directly to the reply-windowed typed program `voprfWindowProg F descDecoder lim P`. -/
theorem isQueryBounded_voprfWindowProg_of_lowerWith {F : DecodablePrimeOrderGroupFamily}
    (descDecoder : Decoder F.encDesc) (lim : ℕ) {α : Type}
    {P : ProbOracleComp (VOPRFExecSpec F) α} {q : ℕ}
    (hQ : (P.lowerWith (voprfExecWire F descDecoder) lim).IsQueryBounded q) :
    (voprfWindowProg F descDecoder lim P).IsQueryBounded q := by
  let I := voprfExecWire F descDecoder
  induction P generalizing q with
  | pure a =>
    change (voprfWindowProg F descDecoder lim (pure a)).IsQueryBounded q
    simpa only [voprfWindowProg, ProbOracleComp.simulate_pure] using
      OracleComp.IsCostBounded.pure a q
  | liftBind req cont ih =>
    rcases req with k | req
    · have hQ' : ProbOracleComp.IsQueryBounded (PFunctor.FreeM.liftBind (Sum.inl k)
          (fun r : Fin (k + 1) => ProbOracleComp.lowerWith I lim (cont r)) :
          FunctionOracleComp I.Channel α) q := hQ
      obtain ⟨hle, hm⟩ := OracleComp.IsCostBounded.liftBind_iff.mp hQ'
      exact (OracleComp.IsCostBounded.liftBind_iff
        (q := Sum.inl k)
        (cont := fun r : Fin (k + 1) => voprfWindowProg F descDecoder lim (cont r))).mpr
        ⟨hle, fun r => ih r (hm r)⟩
    · have hQ' : ProbOracleComp.IsQueryBounded
          (PFunctor.FreeM.liftBind (Sum.inr (I.channel req, I.request req))
            (fun w : List Bool => ProbOracleComp.lowerWith I lim
              (cont (I.decodeReply req (w.take lim)))) :
            FunctionOracleComp I.Channel α) q := hQ
      obtain ⟨hle, hm⟩ := OracleComp.IsCostBounded.liftBind_iff.mp hQ'
      exact (OracleComp.IsCostBounded.liftBind_iff
        (q := Sum.inr req)
        (cont := fun r => voprfWindowProg F descDecoder lim
          (cont (I.decodeReply req ((I.reply req r).take lim))))).mpr
        ⟨hle, fun r => ih _ (hm (I.reply req r))⟩

/-- Running a reply-windowed `VOPRFElemBoundedAt` program against any stateful oracle whose
supported replies preserve `inv` and satisfy `VOPRFReplyFits` matches the untruncated run. -/
theorem runWith_voprfWindowProg_eq_of_elemBounded {F : DecodablePrimeOrderGroupFamily}
    (descDecoder : Decoder F.encDesc) (outBits : ℕ → ℕ) (elemCap : ℕ → F.Desc → ℕ)
    (κ : ℕ) (d : F.Desc) {α σ : Type}
    (oracle : (q : (Fin 2 × VOPRFInput) ⊕ RoutedNetQ 2 VOPRFInput (VOPRFRealNetQ F)) →
      StateT σ PMF (VOPRFExecSpec F q))
    (inv : σ → Prop)
    (hstep : ∀ q s, inv s →
      ∀ x ∈ (oracle q s).support, VOPRFReplyFits F d (outBits κ) q x.1 ∧ inv x.2)
    {P : ProbOracleComp (VOPRFExecSpec F) α}
    (hP : VOPRFElemBoundedAt F d (elemCap κ d) (outBits κ) P) (s : σ) (hs : inv s) :
    ProbOracleComp.runWith oracle
        (voprfWindowProg F descDecoder (voprfReplyCap F outBits elemCap κ d) P) s =
      ProbOracleComp.runWith oracle P s := by
  let I := voprfExecWire F descDecoder
  let lim := voprfReplyCap F outBits elemCap κ d
  induction hP generalizing s with
  | pure a => simp only [voprfWindowProg, ProbOracleComp.simulate_pure]
  | coin k cont _ ih =>
    change ProbOracleComp.runWith oracle
        (voprfWindowProg F descDecoder lim
          (ProbOracleComp.sample (ProbComp.unifFin k) >>= cont)) s =
      ProbOracleComp.runWith oracle (ProbOracleComp.sample (ProbComp.unifFin k) >>= cont) s
    simp only [voprfWindowProg, ProbOracleComp.simulate_bind, ProbOracleComp.simulate_sample,
      ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample, PMF.bind_map, Function.comp_def]
    exact congrArg (PMF.bind _) (funext fun r => ih r s hs)
  | query q cont hq _ ih =>
    change ProbOracleComp.runWith oracle
        (voprfWindowProg F descDecoder lim (ProbOracleComp.query q >>= cont)) s =
      ProbOracleComp.runWith oracle (ProbOracleComp.query q >>= cont) s
    simp only [voprfWindowProg, ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query,
      ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map, ProbOracleComp.runWith_query,
      PMF.bind_map, Function.comp_def, Prod.map, id_eq]
    refine PMF.bind_congr_on_support _ _ _ fun ⟨r, s'⟩ hx => ?_
    obtain ⟨hfit, hs'⟩ := hstep q s hs (r, s') hx
    dsimp only
    rw [List.take_of_length_le (length_voprfReply_le_of_fits F descDecoder outBits elemCap κ d
      q r hq hfit), I.decodeReply_reply]
    exact ih r hfit s' hs'

/-! ### Reply-fit invariance of `voprfUnifiedStep` -/

/-- Reply-length invariant on `VOPRFUnifiedState F d` ensuring every reply emitted by
`voprfUnifiedStep F outBits κ C d k false` satisfies `VOPRFReplyFits F d (outBits κ)`. -/
private structure VOPRFUnifiedFits (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ) (κ : ℕ)
    (d : F.Desc) (s : VOPRFUnifiedState F d) : Prop where
  /-- Any committed server public key fits within `F.elemLenBound d`. -/
  pk : ∀ w, s.committedKey = some w → w.length ≤ F.elemLenBound d
  /-- Any outgoing server response carries a bounded element and canonical-length DLEQ scalars. -/
  resp : ∀ r, s.resp = some r → r.evalElem.length ≤ F.elemLenBound d ∧
    (encNat r.proof.chal).length ≤ (encNat (F.order d)).length ∧
    (encNat r.proof.resp).length ≤ (encNat (F.order d)).length
  /-- Any ready client digest encodes in at most `outBits κ` bits. -/
  ready : ∀ y, s.ready = some y → (encNat y).length ≤ outBits κ
  /-- Every cached off-group random-oracle value satisfies `VOPRFROReplyFits`. -/
  roOther : ∀ q v, s.roOther q = some v → VOPRFROReplyFits F (outBits κ) q v
  /-- Every cached `H₂` digest encodes in at most `outBits κ` bits. -/
  h2 : ∀ p y, s.h2 p = some y → (encNat y).length ≤ outBits κ
  /-- Every cached `fvoprf` table digest encodes in at most `outBits κ` bits. -/
  table : ∀ p y, s.table p = some y → (encNat y).length ≤ outBits κ

private theorem stepVROOtherFn_vfits {F : DecodablePrimeOrderGroupFamily} {outBits : ℕ → ℕ} {κ : ℕ}
    {roQ : VOPRFROQuery F} {ro : VOPRFROQuery F → Option VOPRFROValue}
    (hro : ∀ q v, ro q = some v → VOPRFROReplyFits F (outBits κ) q v)
    {x : VOPRFROValue × (VOPRFROQuery F → Option VOPRFROValue)}
    (hx : x ∈ (stepVROOtherFn F outBits κ roQ ro).support) :
    VOPRFROReplyFits F (outBits κ) roQ x.1 ∧
      ∀ q v, x.2 q = some v → VOPRFROReplyFits F (outBits κ) q v := by
  classical
  refine mem_support_answer_pred hro (fun v hv => ?_) hx
  cases roQ with
  | hashGroup d' _ =>
    supp_cases hv [voprfROSample, sampleUnitElem, pmf_norm] with ⟨u, -, rfl⟩
    exact F.length_encode_le_elemLenBound d' (u • F.generator d')
  | hashOut _ _ =>
    supp_cases hv [voprfROSample, pmf_norm] with ⟨_, hy, rfl⟩
    exact mem_support_dyadicSample_length outBits κ hy
  | hashChal d' _ =>
    supp_cases hv [voprfROSample, pmf_norm] with ⟨c, -, rfl⟩
    exact length_encNat_mono c.val_lt.le

private theorem voprfFits_of_pure {F : DecodablePrimeOrderGroupFamily} {outBits : ℕ → ℕ} {κ : ℕ}
    {d : F.Desc} {q : (Fin 2 × VOPRFInput) ⊕ RoutedNetQ 2 VOPRFInput (VOPRFRealNetQ F)}
    {rep r₀ : VOPRFExecSpec F q} {s' s₀ : VOPRFUnifiedState F d} {b b₀ : Bool}
    (hx : (rep, (s', b)) ∈ (PMF.pure (r₀, (s₀, b₀))).support)
    (hr : VOPRFReplyFits F d (outBits κ) q r₀) (hs : VOPRFUnifiedFits F outBits κ d s₀) :
    VOPRFReplyFits F d (outBits κ) q rep ∧ VOPRFUnifiedFits F outBits κ d s' := by
  rcases (PMF.mem_support_pure_iff _ _).mp hx with ⟨⟩
  exact ⟨hr, hs⟩

/-- Every supported transition of `voprfUnifiedROStep` (at `isReal = false`) emits a
`VOPRFROReplyFits` value and preserves `VOPRFUnifiedFits`. -/
private theorem voprfUnifiedROStep_replyFits (F : DecodablePrimeOrderGroupFamily)
    (outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc) (k : (ZMod (F.order d))ˣ)
    (roQ : VOPRFROQuery F) (s : VOPRFUnifiedState F d) (hs : VOPRFUnifiedFits F outBits κ d s)
    {v : VOPRFROValue} {s' : VOPRFUnifiedState F d} {b : Bool}
    (hx : (v, (s', b)) ∈ (voprfUnifiedROStep F outBits κ C d k false roQ s).support) :
    VOPRFROReplyFits F (outBits κ) roQ v ∧ VOPRFUnifiedFits F outBits κ d s' := by
  have hother {q} (h : (v, (s', b)) ∈ ((stepVROOtherFn F outBits κ q s.roOther).map
      fun p => (p.1, ({ s with roOther := p.2 }, false))).support) :
      VOPRFROReplyFits F (outBits κ) q v ∧ VOPRFUnifiedFits F outBits κ d s' := by
    supp_cases h with ⟨⟨_, _⟩, hro, rfl, rfl, rfl⟩
    obtain ⟨hv, hro'⟩ := stepVROOtherFn_vfits hs.roOther hro
    exact ⟨hv, { hs with roOther := hro' }⟩
  cases roQ with
  | hashGroup _ _ =>
    simp only [voprfUnifiedROStep] at hx
    split_ifs at hx with hdd <;> try exact hother hx
    supp_cases hx with ⟨⟨_, _⟩, -, rfl, rfl, rfl⟩
    exact ⟨(F.encDesc.injective (beq_iff_eq.mp hdd)).symm ▸
      F.length_encode_le_elemLenBound d _, { hs with }⟩
  | hashChal _ _ =>
    simp only [voprfUnifiedROStep] at hx
    split_ifs at hx with hdd <;> try exact hother hx
    supp_cases hx with ⟨⟨⟨cz, _⟩, _⟩, -, rfl, rfl, rfl⟩
    exact ⟨(F.encDesc.injective (beq_iff_eq.mp hdd)).symm ▸
      length_encNat_mono cz.val_lt.le, { hs with }⟩
  | hashOut msg u =>
    have hupd {y : ℕ} (hy : (encNat y).length ≤ outBits κ) (p : List Bool × List Bool) (y' : ℕ)
        (hp : Function.update s.h2 (msg, u) (some y) p = some y') :
        (encNat y').length ≤ outBits κ := by
      rcases eq_or_ne p (msg, u) with rfl | hne
      · exact Option.some.inj (by simpa only [Function.update_self] using hp) ▸ hy
      · exact hs.h2 p y' (by rwa [Function.update_of_ne hne] at hp)
    simp only [voprfUnifiedROStep] at hx
    cases hlu : s.h2 (msg, u) with
    | some y =>
      supp_cases hx [hlu]
      exact ⟨hs.h2 (msg, u) y hlu, hs⟩
    | none =>
      let G := VOPRFROReplyFits F (outBits κ) (.hashOut msg u) v ∧
        VOPRFUnifiedFits F outBits κ d s'
      have hdy {h1' fl} (h : (v, (s', b)) ∈ ((dyadicSample outBits κ).eval.map fun y =>
          (VOPRFROValue.digest y,
            ({ s with h1 := h1', h2 := Function.update s.h2 (msg, u) (some y) }, fl))).support) :
          G := by
        rcases (PMF.mem_support_map_iff _ _ _).mp h with ⟨_, hy, ⟨⟩⟩
        exact ⟨mem_support_dyadicSample_length outBits κ hy,
          { hs with h2 := hupd (mem_support_dyadicSample_length outBits κ hy) }⟩
      have htb {key h1' u'} (h : (v, (s', b)) ∈ ((stepTableFn outBits κ key s.table).map
          fun (y, tab') => (VOPRFROValue.digest y, ({ s with
            used := u', h1 := h1', table := tab',
            h2 := Function.update s.h2 (msg, u) (some y) }, false))).support) : G := by
        rcases (PMF.mem_support_map_iff _ _ _).mp h with ⟨⟨_, _⟩, ht, ⟨⟩⟩
        obtain ⟨hy, ht'⟩ := stepTableFn_fits hs.table ht
        exact ⟨hy, { hs with h2 := hupd hy, table := ht' }⟩
      simp only [hlu, Bool.false_eq_true, ↓reduceIte] at hx
      split_ifs at hx
      all_goals first
        | exact hdy hx
        | (rcases (PMF.mem_support_bind_iff _ _ _).mp hx with ⟨⟨_, _⟩, -, hrest⟩
           dsimp only at hrest
           try split_ifs at hrest
           all_goals first | exact htb hrest | exact hdy hrest)

private theorem voprfUnifiedNetStep_replyFits (F : DecodablePrimeOrderGroupFamily)
    (outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc) (k : (ZMod (F.order d))ˣ)
    (nq : VOPRFNetQ) (s : VOPRFUnifiedState F d) (hs : VOPRFUnifiedFits F outBits κ d s)
    {rep : VOPRFExecSpec F (.inr (.inr (.inl nq)))} {s' : VOPRFUnifiedState F d} {b : Bool}
    (hx : (rep, (s', b)) ∈
      (voprfUnifiedStep F outBits κ C d k false (.inr (.inr (.inl nq))) s).support) :
    VOPRFReplyFits F d (outBits κ) (.inr (.inr (.inl nq))) rep ∧
      VOPRFUnifiedFits F outBits κ d s' := by
  simp only [voprfUnifiedStep] at hx
  cases nq with
  | readParams => exact voprfFits_of_pure hx ⟨rfl, hs.pk⟩ hs
  | readResponse => exact voprfFits_of_pure hx hs.resp hs
  | readBlinded =>
    refine voprfFits_of_pure hx (fun w hw => ?_) hs
    cases hp : s.pending <;> simp only [hp, Option.map_none, Option.map_some] at hw
    · cases hw
    · exact Option.some.inj hw ▸ F.length_encode_le_elemLenBound d _
  | publishPK =>
    dsimp only at hx
    split_ifs at hx <;> try exact voprfFits_of_pure hx trivial hs
    exact voprfFits_of_pure hx trivial { hs with
      pk := fun _ hw => Option.some.inj hw ▸ F.length_encode_le_elemLenBound d _ }
  | registerPK _ =>
    dsimp only at hx
    split_ifs at hx with hcond <;> try exact voprfFits_of_pure hx trivial hs
    obtain ⟨P, -, rfl⟩ := F.exists_decode_eq_some_of_isElem hcond.2.2.1
    exact voprfFits_of_pure hx trivial { hs with
      pk := fun _ hw => Option.some.inj hw ▸ F.length_encode_le_elemLenBound d P }
  | deliverToServer _ =>
    dsimp only at hx
    cases hpk : s.committedKey <;> simp only [hpk] at hx <;>
      try exact voprfFits_of_pure hx trivial hs
    split_ifs at hx with hall <;> try exact voprfFits_of_pure hx trivial hs
    supp_cases hx [Prod.mk.injEq] with ⟨_, ⟨cz, _⟩, -, rfl, rfl, _⟩
    refine ⟨trivial, { hs with pk := hpk ▸ hs.pk, resp := fun _ hr => ?_ }⟩
    cases hr
    exact ⟨length_smul_le_elemLenBound_of_isElem F (allowVDeliverToServer_honest hall).2,
      length_encNat_mono cz.val_lt.le, length_encNat_mono (ZMod.val_lt _).le⟩
  | deliverToClient resp =>
    dsimp only at hx
    cases hpk : s.committedKey <;> cases hp : s.pending <;> simp only [hpk, hp] at hx <;>
      try exact voprfFits_of_pure hx trivial hs
    by_cases hall : allowVDeliverToClient F C d s.resp resp = true <;>
      simp only [hall, ↓reduceIte] at hx <;> try exact voprfFits_of_pure hx trivial hs
    rcases (PMF.mem_support_bind_iff _ _ _).mp hx with ⟨⟨⟨_, _⟩, _⟩, -, hrest⟩
    simp only [Bool.false_eq_true, ↓reduceIte] at hrest
    split_ifs at hrest <;> try exact voprfFits_of_pure hrest trivial { hs with pk := hpk ▸ hs.pk }
    all_goals
      rcases (PMF.mem_support_map_iff _ _ _).mp hrest with ⟨⟨_, _⟩, ht, ⟨⟩⟩
      obtain ⟨hy, ht'⟩ := stepTableFn_fits hs.table ht
      first
      | exact ⟨trivial, { hs with
          pk := hpk ▸ hs.pk, ready := fun _ h => Option.some.inj h ▸ hy, table := ht' }⟩
      | exact ⟨trivial, { hs with
          pk := hpk ▸ hs.pk, resp := nofun,
          ready := fun _ h => Option.some.inj h ▸ hy, table := ht' }⟩

/-- Every supported transition of `voprfUnifiedStep` (at `isReal = false`) emits a
`VOPRFReplyFits` reply and preserves `VOPRFUnifiedFits`. -/
private theorem voprfUnifiedStep_replyFits (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc) (k : (ZMod (F.order d))ˣ)
    (q : (Fin 2 × VOPRFInput) ⊕ RoutedNetQ 2 VOPRFInput (VOPRFRealNetQ F))
    (s : VOPRFUnifiedState F d) (hs : VOPRFUnifiedFits F outBits κ d s)
    {rep : VOPRFExecSpec F q} {s' : VOPRFUnifiedState F d} {b : Bool}
    (hx : (rep, (s', b)) ∈ (voprfUnifiedStep F outBits κ C d k false q s).support) :
    VOPRFReplyFits F d (outBits κ) q rep ∧ VOPRFUnifiedFits F outBits κ d s' := by
  have hpkFit : VOPRFPartyReplyFits F d (outBits κ) .params (s.committedKey.map (.params d)) := by
    cases h : s.committedKey with | none => trivial | some w => exact ⟨rfl, hs.pk w h⟩
  rcases q with ⟨_, inp⟩ | (_ | (nq | (⟨_, roQ⟩ | roQ)))
  · simp only [voprfUnifiedStep] at hx
    split_ifs at hx
    · exact voprfFits_of_pure hx trivial hs
    · cases inp with
      | serverEval _ =>
        supp_cases hx with ⟨⟨_, _⟩, -, ⟨_, _⟩, ht, rfl, rfl, rfl⟩
        obtain ⟨hy, ht'⟩ := stepTableFn_fits hs.table ht
        exact ⟨hy, { hs with table := ht' }⟩
      | params => exact voprfFits_of_pure hx hpkFit hs
      | _ => exact voprfFits_of_pure hx trivial { hs with }
    · cases inp with
      | eval _ =>
        cases hp : s.pending <;> simp only [hp] at hx
        · rcases (PMF.mem_support_bind_iff _ _ _).mp hx with ⟨⟨_, _⟩, -, hx⟩
          rcases (PMF.mem_support_map_iff _ _ _).mp hx with ⟨_, -, ⟨⟩⟩
          exact ⟨trivial, { hs with ready := nofun }⟩
        · exact voprfFits_of_pure hx trivial hs
      | params => exact voprfFits_of_pure hx hpkFit hs
      | poll =>
        exact voprfFits_of_pure hx
          (by cases h : s.ready with | none => trivial | some y => exact hs.ready y h) hs
      | _ => exact voprfFits_of_pure hx trivial hs
  · exact voprfFits_of_pure hx trivial hs
  · exact voprfUnifiedNetStep_replyFits F outBits κ C d k nq s hs hx
  · simp only [voprfUnifiedStep] at hx
    split_ifs at hx
    · supp_cases hx with ⟨⟨_, _, _⟩, hv, rfl, rfl, rfl⟩
      exact voprfUnifiedROStep_replyFits F outBits κ C d k roQ s hs hv
    · exact voprfFits_of_pure hx trivial hs
  · supp_cases hx [voprfUnifiedStep] with ⟨⟨_, _, _⟩, hv, rfl, rfl, rfl⟩
    exact voprfUnifiedROStep_replyFits F outBits κ C d k roQ s hs hv

/-- For every static corruption set `C`, group `d`, and unit key `k`, running `voprfWindowProg`
against `OracleComp.withBadFlag (voprfUnifiedStep F outBits κ C d k false)` matches the untruncated
run whenever `P` satisfies `VOPRFElemBoundedAt`. -/
theorem runWith_voprfUnified_windowProg_eq (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) (outBits : ℕ → ℕ) (elemCap : ℕ → F.Desc → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc) (k : (ZMod (F.order d))ˣ) {α : Type}
    {P : ProbOracleComp (VOPRFExecSpec F) α}
    (hP : VOPRFElemBoundedAt F d (elemCap κ d) (outBits κ) P) :
    ProbOracleComp.runWith
        (OracleComp.withBadFlag (voprfUnifiedStep F outBits κ C d k false))
        (voprfWindowProg F descDecoder (voprfReplyCap F outBits elemCap κ d) P)
        (voprfInitUnifiedState F d, false) =
      ProbOracleComp.runWith
        (OracleComp.withBadFlag (voprfUnifiedStep F outBits κ C d k false))
        P (voprfInitUnifiedState F d, false) :=
  runWith_voprfWindowProg_eq_of_elemBounded descDecoder outBits elemCap κ d _
    (fun s => VOPRFUnifiedFits F outBits κ d s.1)
    (fun q s hs x hx => by
      rcases x with ⟨_, _, _⟩
      rcases (PMF.mem_support_map_iff _ _ _).mp hx with ⟨⟨_, _, _⟩, hy, hEq⟩
      cases hEq
      exact voprfUnifiedStep_replyFits F outBits κ C d k q s.1 hs hy)
    hP (voprfInitUnifiedState F d, false)
    ⟨nofun, nofun, nofun, (fun _ _ h => nomatch h), (fun _ _ h => nomatch h),
      (fun _ _ h => nomatch h)⟩

end Cslib.Crypto.Protocols.UC.VOPRF

end
