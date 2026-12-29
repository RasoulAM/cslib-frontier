/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Probabilistic.Memoize
public import CslibFrontier.Crypto.Protocols.UC.Constructions.PAKEtoAPAKE.Protocol
public import CslibFrontier.Crypto.Protocols.UC.PPT.HetMultiSession
public import CslibFrontier.Crypto.Protocols.UC.PortCodec
import CslibFrontier.Computability.Probabilistic.Sampling.BitString
import CslibFrontier.Tactic.RealizePPT

/-!
# Binary Word Ports for `PAKE-to-aPAKE`

This module equips the local `(fpakeBundle, froBits)`-hybrid `PAKE-to-aPAKE` compiler
(`Protocol.lean`), its ideal functionalities (`fapakeUniform`, `fapakeStaticUniform`), and its
subroutines (`fpakeBundle`, `froBits`) with total polynomial-time binary encodings, decoders, and
`WordPort` presentations, using `WordPort.hetMultiNet` for the heterogeneous two-subroutine
composed network port `PAKEtoAPAKELocalNetQ` / `PAKEtoAPAKELocalNetR`.

It also collects the parameter-efficiency bundle `PAKEtoAPAKEParamsEfficient` and strict-PPT and
support-length facts for `sampleKeyBundle`. Encoded-length bounds and shared reply constructors
live in `PortBounds.lean`, and the shared unary-reserve state codec lives in
`CslibFrontier/Crypto/Protocols/UC/PPT/ReserveCodec.lean`.

Every definition and result here is library infrastructure for this library's two-party,
static-corruption, pull-based word-port UC model; no equivalence with the interactive Turing
machine formulation of [Canetti2020] is claimed.

## Main definitions

* `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.pakeSessionIdEquiv`,
  `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.apakeUserIdEquiv`,
  `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.pakeStatusEquiv`,
  `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.pakePartyViewEquiv`,
  `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.pakeSessionKeyEquiv`,
  `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.apakeSessionViewEquiv`,
  `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.pakeKeyBundleEquiv`,
  `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.pakeToApakeHashQueryEquiv`: payload equivalences for the
  shared scalar and record types, paired with their encodings and cross-module decoders.
* `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.apakeIOPort`,
  `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.apakePartyPort`,
  `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.apakeBackPort`,
  `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.apakeIdealNetPort`: party, backdoor, and routed ideal
  network word ports for `fapakeUniform` and `fapakeStaticUniform`.
* `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.pakeBundleIOPort`,
  `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.pakeBundlePartyPort`,
  `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.pakeBundleBackPort`,
  `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.pakeBundleNetPort`,
  `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.froBitsPort`,
  `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.froBitsPartyPort`,
  `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.froBitsNetPort`: subroutine word ports for `fpakeBundle`
  and `froBits`.
* `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.pakeToApakeOuterNetPort`,
  `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.pakeToApakeSubNetPort`,
  `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.pakeToApakeLocalNetPort`,
  `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.pakeToApakeRealNetPort`: outer, per-subroutine,
  `WordPort.hetMultiNet`-composed, and statically routed real network word ports.
* `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.PAKEtoAPAKEParamsEfficient`: unary polynomial-time
  computability bundle for `(saltLen, outLen, keyLen, kcLen)`.

## Main results

* `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.PAKEtoAPAKEParamsEfficient.id`: witness that the identity
  length schedule is efficient.
* `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.isPPTOn_sampleKeyBundle`,
  `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.lengths_of_mem_support_sampleKeyBundle`: strict-PPT
  certificate and exact component lengths for `sampleKeyBundle`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 3.2: context for UC
  polynomial time. The word ports here are library constructions.
-/

public section

namespace Cslib.Crypto.Protocols.UC.PAKEtoAPAKE

open Cslib.Probability Turing.MultiTapeTM
open Cslib.Crypto.Protocols.UC
open Cslib.Crypto.Protocols.UC.PAKE
open Cslib.Crypto.Protocols.UC.APAKE

/-! ### 1. Shared scalar and record encodings -/

/-- Unary encoding of a two-party index `Fin 2`. -/
abbrev encParty2 : Fin 2 ↪ List Bool := encFinEnum (Fin 2)

/-- Silent-option encoding of an optional bitstring. -/
abbrev encOptBits : Option (List Bool) ↪ List Bool := encSilentOption encBits

/-- Equivalence identifying `PAKESessionId` with its raw bitstring. -/
@[expose] port_equiv pakeSessionIdEquiv : PAKESessionId ≃ List Bool where
  | ⟨raw⟩ <=> raw

/-- Unframed bitstring encoding of `PAKESessionId`. -/
abbrev encPAKESessionId : PAKESessionId ↪ List Bool :=
  pakeSessionIdEquiv.toEmbedding.trans encBits

/-- Total decoder for `encPAKESessionId`. -/
@[expose] def decPAKESessionId : Decoder encPAKESessionId :=
  Decoder.bits.mapEquiv pakeSessionIdEquiv

/-- Equivalence identifying `APAKEUserId` with its raw bitstring. -/
@[expose] port_equiv apakeUserIdEquiv : APAKEUserId ≃ List Bool where
  | ⟨raw⟩ <=> raw

/-- Unframed bitstring encoding of `APAKEUserId`. -/
abbrev encAPAKEUserId : APAKEUserId ↪ List Bool :=
  apakeUserIdEquiv.toEmbedding.trans encBits

/-- Total decoder for `encAPAKEUserId`. -/
@[expose] def decAPAKEUserId : Decoder encAPAKEUserId :=
  Decoder.bits.mapEquiv apakeUserIdEquiv

/-- Equivalence mapping `PAKEStatus` to `Option Bool` (`fresh ↦ none`, `compromised ↦ some true`,
`interrupted ↦ some false`). -/
@[expose] port_equiv pakeStatusEquiv : PAKEStatus ≃ Option Bool where
  | .fresh <=> none
  | .compromised <=> some true
  | .interrupted <=> some false

/-- Compact encoding of `PAKEStatus` (at most `2` bits). -/
abbrev encPAKEStatus : PAKEStatus ↪ List Bool :=
  pakeStatusEquiv.toEmbedding.trans (encSilentOption encBool)

/-- Total decoder for `encPAKEStatus`. -/
@[expose] def decPAKEStatus : Decoder encPAKEStatus :=
  (Decoder.option Decoder.bool).mapEquiv pakeStatusEquiv

/-- `PAKEStatus` is finite (three constructors). -/
instance instFinitePAKEStatus : Finite PAKEStatus :=
  Finite.of_equiv (Option Bool) pakeStatusEquiv.symm

/-- Equivalence unpacking `PAKEPartyView` into `(status, completed)`. -/
@[expose] port_equiv pakePartyViewEquiv : PAKEPartyView ≃ PAKEStatus × Bool where
  | ⟨status, completed⟩ <=> (status, completed)

/-- Framed pair encoding of `PAKEPartyView`. -/
abbrev encPAKEPartyView : PAKEPartyView ↪ List Bool :=
  pakePartyViewEquiv.toEmbedding.trans (encProd encPAKEStatus encBool)

/-- Equivalence unpacking `PAKESessionKey` into `(party, sid)`. -/
@[expose] port_equiv pakeSessionKeyEquiv : PAKESessionKey ≃ Fin 2 × PAKESessionId where
  | ⟨party, sid⟩ <=> (party, sid)

/-- Framed pair encoding of `PAKESessionKey`. -/
abbrev encPAKESessionKey : PAKESessionKey ↪ List Bool :=
  pakeSessionKeyEquiv.toEmbedding.trans (encProd encParty2 encPAKESessionId)

/-- Total decoder for `encPAKESessionKey`. -/
@[expose] def decPAKESessionKey : Decoder encPAKESessionKey :=
  ((WordPort.finDecoder 2).pair decPAKESessionId).mapEquiv pakeSessionKeyEquiv

/-- Equivalence unpacking `APAKESessionView` into `(uid, status, completed)`. -/
@[expose] port_equiv apakeSessionViewEquiv :
    APAKESessionView ≃ APAKEUserId × PAKEStatus × Bool where
  | ⟨uid, status, completed⟩ <=> (uid, status, completed)

/-- Framed triple encoding of `APAKESessionView`. -/
abbrev encAPAKESessionView : APAKESessionView ↪ List Bool :=
  apakeSessionViewEquiv.toEmbedding.trans
    (encProd encAPAKEUserId (encProd encPAKEStatus encBool))

/-- Equivalence unpacking `PAKEKeyBundle` into `(key, kcS, kcC)`. -/
@[expose] port_equiv pakeKeyBundleEquiv :
    PAKEKeyBundle ≃ List Bool × List Bool × List Bool where
  | ⟨key, kcS, kcC⟩ <=> (key, kcS, kcC)

/-- Framed triple encoding of `PAKEKeyBundle`. -/
abbrev encPAKEKeyBundle : PAKEKeyBundle ↪ List Bool :=
  pakeKeyBundleEquiv.toEmbedding.trans (encProd encBits (encProd encBits encBits))

/-- Total decoder for `encPAKEKeyBundle`. -/
@[expose] def decPAKEKeyBundle : Decoder encPAKEKeyBundle :=
  (Decoder.bits.pair (Decoder.bits.pair Decoder.bits)).mapEquiv pakeKeyBundleEquiv

/-- Silent-option encoding of an optional `PAKEKeyBundle`. -/
abbrev encOptBundle : Option PAKEKeyBundle ↪ List Bool := encSilentOption encPAKEKeyBundle

/-- Equivalence unpacking `PAKEtoAPAKEHashQuery` into `(uid, salt, pw)`. -/
@[expose] port_equiv pakeToApakeHashQueryEquiv :
    PAKEtoAPAKEHashQuery ≃ APAKEUserId × List Bool × List Bool where
  | ⟨uid, salt, pw⟩ <=> (uid, salt, pw)

/-- Framed triple encoding of `PAKEtoAPAKEHashQuery`. -/
abbrev encPAKEtoAPAKEHashQuery : PAKEtoAPAKEHashQuery ↪ List Bool :=
  pakeToApakeHashQueryEquiv.toEmbedding.trans
    (encProd encAPAKEUserId (encProd encBits encBits))

/-- Total decoder for `encPAKEtoAPAKEHashQuery`. -/
@[expose] def decPAKEtoAPAKEHashQuery : Decoder encPAKEtoAPAKEHashQuery :=
  (decAPAKEUserId.pair (Decoder.bits.pair Decoder.bits)).mapEquiv pakeToApakeHashQueryEquiv

/-- Framed list encoding of `(APAKEUserId, Bool)` metadata snapshots. -/
abbrev encAPAKEUserFlags : List (APAKEUserId × Bool) ↪ List Bool :=
  encList (encProd encAPAKEUserId encBool)

/-- Framed list encoding of `fpake` session-view snapshots. -/
abbrev encPAKESessionViews : List (PAKESessionKey × PAKEPartyView) ↪ List Bool :=
  encList (encProd encPAKESessionKey encPAKEPartyView)

/-- Framed list encoding of `fapake` session-view snapshots. -/
abbrev encAPAKESessionViews : List (PAKESessionKey × APAKESessionView) ↪ List Bool :=
  encList (encProd encPAKESessionKey encAPAKESessionView)

/-- Framed association-list encoding of the local random-oracle cache. -/
abbrev encPAKEtoAPAKEROCache : List (PAKEtoAPAKEHashQuery × List Bool) ↪ List Bool :=
  encMemoCache encPAKEtoAPAKEHashQuery encBits

/-- Equivalence unpacking `APAKEPendingReg` into `(password, delivered)`. -/
@[expose] port_equiv apakePendingRegEquiv : APAKEPendingReg ≃ List Bool × Bool where
  | ⟨password, delivered⟩ <=> (password, delivered)

/-- Framed pair encoding of `APAKEPendingReg`. -/
abbrev encAPAKEPendingReg : APAKEPendingReg ↪ List Bool :=
  apakePendingRegEquiv.toEmbedding.trans (encProd encBits encBool)

/-- Total decoder for `encAPAKEPendingReg`. -/
@[expose] def decAPAKEPendingReg : Decoder encAPAKEPendingReg :=
  (Decoder.bits.pair Decoder.bool).mapEquiv apakePendingRegEquiv

/-- Framed association-list encoding of staged client registrations. -/
abbrev encAPAKEPendingRegs : List (APAKEUserId × APAKEPendingReg) ↪ List Bool :=
  encList (encProd encAPAKEUserId encAPAKEPendingReg)

/-! ### 2. Port message equivalences, encodings, and decoders -/

/-- Sum equivalence for `PAKEInput`. -/
@[expose] port_equiv pakeInputEquiv :
    PAKEInput ≃ (PAKESessionId × List Bool) ⊕ PAKESessionId where
  | .newSession sid pw <=> .inl (sid, pw)
  | .poll sid <=> .inr sid

/-- Equivalence unpacking `PAKEOutput PAKEKeyBundle` to its `PAKEKeyBundle`. -/
@[expose] port_equiv pakeOutputBundleEquiv : PAKEOutput PAKEKeyBundle ≃ PAKEKeyBundle where
  | .key k <=> k

/-- Sum equivalence for `PAKEBackQ PAKEKeyBundle` in constructor order. -/
@[expose] port_equiv pakeBackQBundleEquiv :
    PAKEBackQ PAKEKeyBundle ≃
      Unit ⊕ (PAKESessionId × Fin 2) ⊕ (PAKESessionId × Fin 2 × List Bool) ⊕
        (PAKESessionId × Fin 2 × Option PAKEKeyBundle) where
  | .listSessions <=> .inl ()
  | .readSession sid p <=> .inr (.inl (sid, p))
  | .testPwd sid p pw <=> .inr (.inr (.inl (sid, p, pw)))
  | .newKey sid p k? <=> .inr (.inr (.inr (sid, p, k?)))

/-- Right-nested sum payload type of `PAKEBackR`. -/
abbrev PAKEBackRSum : Type :=
  List (PAKESessionKey × PAKEPartyView) ⊕ Option PAKEPartyView ⊕ Bool ⊕ Option PAKEPartyView

/-- Sum equivalence for `PAKEBackR` in constructor order. -/
@[expose] port_equiv pakeBackREquiv : PAKEBackR ≃ PAKEBackRSum where
  | .sessionList vs <=> .inl vs
  | .sessionView v <=> .inr (.inl v)
  | .testResult b <=> .inr (.inr (.inl b))
  | .keyDelivered v <=> .inr (.inr (.inr v))

/-- Sum equivalence for `APAKEInput` in constructor order. -/
@[expose] port_equiv apakeInputEquiv :
    APAKEInput ≃
      (APAKEUserId × List Bool) ⊕ (APAKEUserId × List Bool) ⊕ APAKEUserId ⊕
        (PAKESessionId × APAKEUserId) ⊕ (PAKESessionId × APAKEUserId × List Bool) ⊕
        PAKESessionId where
  | .storePwdFile uid pw <=> .inl (uid, pw)
  | .register uid pw <=> .inr (.inl (uid, pw))
  | .compromiseFile uid <=> .inr (.inr (.inl uid))
  | .serverSession sid uid <=> .inr (.inr (.inr (.inl (sid, uid))))
  | .clientSession sid uid pw <=> .inr (.inr (.inr (.inr (.inl (sid, uid, pw)))))
  | .poll sid <=> .inr (.inr (.inr (.inr (.inr sid))))

/-- Equivalence mapping `APAKEOutput (List Bool)` to `Option (List Bool)` (`abort ↦ none`,
`key k ↦ some k`). -/
@[expose] port_equiv apakeOutputBitsEquiv : APAKEOutput (List Bool) ≃ Option (List Bool) where
  | .abort <=> none
  | .key k <=> some k

/-- Encoding of `APAKEOutput (List Bool)` via `apakeOutputBitsEquiv`. -/
abbrev encAPAKEOutputBits : APAKEOutput (List Bool) ↪ List Bool :=
  apakeOutputBitsEquiv.toEmbedding.trans encOptBits

/-- Total decoder for `encAPAKEOutputBits`. -/
@[expose] def decAPAKEOutputBits : Decoder encAPAKEOutputBits :=
  (Decoder.option Decoder.bits).mapEquiv apakeOutputBitsEquiv

/-- Right-nested sum payload type of `APAKEBackQ (List Bool)`. -/
abbrev APAKEBackQBitsSum : Type :=
  Unit ⊕ Unit ⊕ Unit ⊕ APAKEUserId ⊕ APAKEUserId ⊕ APAKEUserId ⊕
    (PAKESessionId × Fin 2) ⊕ APAKEUserId ⊕ (APAKEUserId × List Bool) ⊕
    (PAKESessionId × Fin 2 × List Bool) ⊕ (PAKESessionId × APAKEUserId) ⊕
    (PAKESessionId × Fin 2) ⊕ (PAKESessionId × Fin 2 × Option (List Bool))

/-- Sum equivalence for `APAKEBackQ (List Bool)` in constructor order. -/
@[expose] port_equiv apakeBackQBitsEquiv : APAKEBackQ (List Bool) ≃ APAKEBackQBitsSum where
  | .listFiles <=> .inl ()
  | .listPendingRegs <=> .inr (.inl ())
  | .listSessions <=> .inr (.inr (.inl ()))
  | .readFile u <=> .inr (.inr (.inr (.inl u)))
  | .readPendingReg u <=> .inr (.inr (.inr (.inr (.inl u))))
  | .deliverRegister u <=> .inr (.inr (.inr (.inr (.inr (.inl u)))))
  | .readSession s p <=> .inr (.inr (.inr (.inr (.inr (.inr (.inl (s, p)))))))
  | .stealPwdFile u <=> .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl u)))))))
  | .offlineTestPwd u pw <=> .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (u, pw)))))))))
  | .testPwd s p pw <=>
      .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (s, p, pw))))))))))
  | .impersonate s u <=>
      .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (s, u)))))))))))
  | .abort s p <=>
      .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (s, p))))))))))))
  | .newKey s p k? <=>
      .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (s, p, k?))))))))))))

/-- Right-nested sum payload type of `APAKEBackR`. -/
abbrev APAKEBackRSum : Type :=
  List (APAKEUserId × Bool) ⊕ List (APAKEUserId × Bool) ⊕
    List (PAKESessionKey × APAKESessionView) ⊕ Option Bool ⊕ Option Bool ⊕ Bool ⊕
    Option APAKESessionView ⊕ Bool ⊕ Option APAKESessionView

/-- Sum equivalence for `APAKEBackR` in constructor order. -/
@[expose] port_equiv apakeBackREquiv : APAKEBackR ≃ APAKEBackRSum where
  | .fileList fs <=> .inl fs
  | .pendingRegList rs <=> .inr (.inl rs)
  | .sessionList vs <=> .inr (.inr (.inl vs))
  | .fileStatus c <=> .inr (.inr (.inr (.inl c)))
  | .pendingRegStatus d <=> .inr (.inr (.inr (.inr (.inl d))))
  | .regDelivered b <=> .inr (.inr (.inr (.inr (.inr (.inl b)))))
  | .sessionView v <=> .inr (.inr (.inr (.inr (.inr (.inr (.inl v))))))
  | .testResult b <=> .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl b)))))))
  | .keyDelivered v <=> .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr v)))))))

/-- Sum equivalence for `PAKEtoAPAKENetQ` in constructor order. -/
@[expose] port_equiv pakeToApakeNetQEquiv :
    PAKEtoAPAKENetQ ≃
      APAKEUserId ⊕ APAKEUserId ⊕ PAKESessionId ⊕ (PAKESessionId × List Bool) ⊕
        PAKESessionId ⊕ PAKESessionId ⊕ (PAKESessionId × List Bool) ⊕
        (PAKESessionId × List Bool) where
  | .deliverRegister u <=> .inl u
  | .readPwdFile u <=> .inr (.inl u)
  | .readServerSalt s <=> .inr (.inr (.inl s))
  | .deliverSalt s salt <=> .inr (.inr (.inr (.inl (s, salt))))
  | .readServerConfirm s <=> .inr (.inr (.inr (.inr (.inl s))))
  | .readClientConfirm s <=> .inr (.inr (.inr (.inr (.inr (.inl s)))))
  | .deliverServerConfirm s t <=> .inr (.inr (.inr (.inr (.inr (.inr (.inl (s, t)))))))
  | .deliverClientConfirm s t <=> .inr (.inr (.inr (.inr (.inr (.inr (.inr (s, t)))))))

/-- Right-nested sum payload type of `PAKEtoAPAKENetR`. -/
abbrev PAKEtoAPAKENetRSum : Type :=
  Option (List Bool × List Bool) ⊕ Option (APAKEUserId × List Bool) ⊕ Option (List Bool) ⊕ Bool

/-- Sum equivalence for `PAKEtoAPAKENetR` in constructor order. -/
@[expose] port_equiv pakeToApakeNetREquiv : PAKEtoAPAKENetR ≃ PAKEtoAPAKENetRSum where
  | .pwdFile f <=> .inl f
  | .serverSalt m <=> .inr (.inl m)
  | .confirmTag t <=> .inr (.inr (.inl t))
  | .ack b <=> .inr (.inr (.inr b))

/-! ### 3. Word ports -/

/-- Single-party word port for `APAKEInput` and `APAKEOutput (List Bool)`. -/
@[expose] def apakeIOPort : WordPort APAKEInput (APAKEOutput (List Bool)) :=
  .ofDecoder
    ((Decoder.sum (decAPAKEUserId.pair .bits)
      (.sum (decAPAKEUserId.pair .bits)
      (.sum decAPAKEUserId
      (.sum (decPAKESessionId.pair decAPAKEUserId)
      (.sum (decPAKESessionId.pair (decAPAKEUserId.pair .bits))
        decPAKESessionId))))).mapEquiv apakeInputEquiv)
    decAPAKEOutputBits

/-- Two-party word port for `fapakeUniform`, `fapakeStaticUniform`, and `PAKE-to-aPAKE`. -/
abbrev apakePartyPort : WordPort (Fin 2 × APAKEInput) (Option (APAKEOutput (List Bool))) :=
  WordPort.party apakeIOPort

/-- Backdoor word port for `fapakeUniform` and `fapakeStaticUniform`. -/
@[expose] def apakeBackPort : WordPort (APAKEBackQ (List Bool)) APAKEBackR :=
  let d2 : Decoder encParty2 := WordPort.finDecoder 2
  let dV : Decoder encAPAKESessionView :=
    (decAPAKEUserId.pair (decPAKEStatus.pair Decoder.bool)).mapEquiv apakeSessionViewEquiv
  .ofEquiv apakeBackQBitsEquiv
    (Decoder.sum .unit (.sum .unit (.sum .unit
      (.sum decAPAKEUserId (.sum decAPAKEUserId (.sum decAPAKEUserId
      (.sum (decPAKESessionId.pair d2)
      (.sum decAPAKEUserId
      (.sum (decAPAKEUserId.pair .bits)
      (.sum (decPAKESessionId.pair (d2.pair .bits))
      (.sum (decPAKESessionId.pair decAPAKEUserId)
      (.sum (decPAKESessionId.pair d2)
        (decPAKESessionId.pair (d2.pair (.option .bits)))))))))))))))
    apakeBackREquiv
    (Decoder.sum (.list (decAPAKEUserId.pair .bool))
      (.sum (.list (decAPAKEUserId.pair .bool))
      (.sum (.list (decPAKESessionKey.pair dV))
      (.sum (.option .bool) (.sum (.option .bool) (.sum .bool
      (.sum (.option dV) (.sum .bool (.option dV)))))))))

/-- Statically routed ideal network word port for `fapakeUniform` and `fapakeStaticUniform`. -/
abbrev apakeIdealNetPort :
    WordPort (RoutedNetQ 2 APAKEInput (APAKEBackQ (List Bool)))
      (RoutedNetR (APAKEOutput (List Bool)) APAKEBackR) :=
  WordPort.sum apakePartyPort apakeBackPort

/-- Single-party word port for `fpakeBundle`. -/
@[expose] def pakeBundleIOPort : WordPort PAKEInput (PAKEOutput PAKEKeyBundle) :=
  .ofEquiv pakeInputEquiv
    (Decoder.sum (decPAKESessionId.pair .bits) decPAKESessionId)
    pakeOutputBundleEquiv decPAKEKeyBundle

/-- Two-party word port for `fpakeBundle`. -/
abbrev pakeBundlePartyPort :
    WordPort (Fin 2 × PAKEInput) (Option (PAKEOutput PAKEKeyBundle)) :=
  WordPort.party pakeBundleIOPort

/-- Backdoor word port for `fpakeBundle`. -/
@[expose] def pakeBundleBackPort : WordPort (PAKEBackQ PAKEKeyBundle) PAKEBackR :=
  let d2 : Decoder encParty2 := WordPort.finDecoder 2
  let dV : Decoder encPAKEPartyView :=
    (decPAKEStatus.pair Decoder.bool).mapEquiv pakePartyViewEquiv
  .ofEquiv pakeBackQBundleEquiv
    (Decoder.sum .unit
      (.sum (decPAKESessionId.pair d2)
      (.sum (decPAKESessionId.pair (d2.pair .bits))
        (decPAKESessionId.pair (d2.pair (.option decPAKEKeyBundle))))))
    pakeBackREquiv
    (Decoder.sum (.list (decPAKESessionKey.pair dV))
      (.sum (.option dV)
      (.sum .bool (.option dV))))

/-- Statically routed network word port for `fpakeBundle`. -/
abbrev pakeBundleNetPort :
    WordPort (RoutedNetQ 2 PAKEInput (PAKEBackQ PAKEKeyBundle))
      (RoutedNetR (PAKEOutput PAKEKeyBundle) PAKEBackR) :=
  WordPort.sum pakeBundlePartyPort pakeBundleBackPort

/-- Single-query word port for `froBits` (`PAKEtoAPAKEHashQuery` to `List Bool`). -/
@[expose] def froBitsPort : WordPort PAKEtoAPAKEHashQuery (List Bool) :=
  .ofDecoder decPAKEtoAPAKEHashQuery .bits

/-- Two-party word port for `froBits`. -/
abbrev froBitsPartyPort : WordPort (Fin 2 × PAKEtoAPAKEHashQuery) (Option (List Bool)) :=
  WordPort.party froBitsPort

/-- Statically routed network word port for `froBits`. -/
abbrev froBitsNetPort :
    WordPort (RoutedNetQ 2 PAKEtoAPAKEHashQuery PAKEtoAPAKEHashQuery)
      (RoutedNetR (List Bool) (List Bool)) :=
  WordPort.sum froBitsPartyPort froBitsPort

/-- Outer network word port of `PAKE-to-aPAKE` (`PAKEtoAPAKENetQ` / `PAKEtoAPAKENetR`). -/
@[expose] def pakeToApakeOuterNetPort : WordPort PAKEtoAPAKENetQ PAKEtoAPAKENetR :=
  .ofEquiv pakeToApakeNetQEquiv
    (Decoder.sum decAPAKEUserId (.sum decAPAKEUserId (.sum decPAKESessionId
      (.sum (decPAKESessionId.pair .bits) (.sum decPAKESessionId (.sum decPAKESessionId
      (.sum (decPAKESessionId.pair .bits) (decPAKESessionId.pair .bits))))))))
    pakeToApakeNetREquiv
    (Decoder.sum (.option (Decoder.bits.pair .bits))
      (.sum (.option (decAPAKEUserId.pair .bits))
      (.sum (.option .bits) .bool)))

/-- Per-subroutine statically routed network word ports for `(fpakeBundle, froBits)`. -/
@[expose] def pakeToApakeSubNetPort :
    (j : Fin 2) → WordPort
      (RoutedNetQ 2 (pakeToApakeSubIn j) (pakeToApakeSubBackQ j))
      (RoutedNetR (pakeToApakeSubOut j) (pakeToApakeSubBackR j))
  | 0 => pakeBundleNetPort
  | 1 => froBitsNetPort

/-- Canonical `WordPort.hetMultiNet` network word port for the composed `(fpakeBundle, froBits)`
local-RO protocol (`PAKEtoAPAKELocalNetQ` / `PAKEtoAPAKELocalNetR`). -/
@[expose] noncomputable def pakeToApakeLocalNetPort :
    WordPort PAKEtoAPAKELocalNetQ PAKEtoAPAKELocalNetR :=
  WordPort.hetMultiNet pakeToApakeOuterNetPort pakeToApakeSubNetPort

/-- Statically routed real network word port for `pakeToApakeLocalProtocol` and
`pakeToApakeStaticProtocol`. -/
noncomputable abbrev pakeToApakeRealNetPort :
    WordPort (RoutedNetQ 2 APAKEInput PAKEtoAPAKELocalNetQ)
      (RoutedNetR (APAKEOutput (List Bool)) PAKEtoAPAKELocalNetR) :=
  WordPort.sum apakePartyPort pakeToApakeLocalNetPort

/-! ### 4. Polynomial-time record constructors and projections -/

section RecordPolyTime

variable {α : Type} {ea : α ↪ List Bool}

/-- Extracting `PAKESessionId.raw` is polynomial-time. -/
@[fun_prop] theorem computable_pakeSessionId_raw {f : α → PAKESessionId}
    (hf : ComputableInPolyTime f ea encPAKESessionId) :
    ComputableInPolyTime (fun x => (f x).raw) ea encBits :=
  hf.of_enc_eq fun _ => rfl

/-- Constructing `PAKESessionId.mk` is polynomial-time. -/
@[fun_prop] theorem computable_pakeSessionId_mk {f : α → List Bool}
    (hf : ComputableInPolyTime f ea encBits) :
    ComputableInPolyTime (fun x => PAKESessionId.mk (f x)) ea encPAKESessionId :=
  hf.of_enc_eq fun _ => rfl

/-- Extracting `APAKEUserId.raw` is polynomial-time. -/
@[fun_prop] theorem computable_apakeUserId_raw {f : α → APAKEUserId}
    (hf : ComputableInPolyTime f ea encAPAKEUserId) :
    ComputableInPolyTime (fun x => (f x).raw) ea encBits :=
  hf.of_enc_eq fun _ => rfl

/-- Constructing `APAKEUserId.mk` is polynomial-time. -/
@[fun_prop] theorem computable_apakeUserId_mk {f : α → List Bool}
    (hf : ComputableInPolyTime f ea encBits) :
    ComputableInPolyTime (fun x => APAKEUserId.mk (f x)) ea encAPAKEUserId :=
  hf.of_enc_eq fun _ => rfl

/-- Applying `partner` on `Fin 2` is polynomial-time. -/
@[fun_prop] theorem computable_partner {f : α → Fin 2}
    (hf : ComputableInPolyTime f ea encParty2) :
    ComputableInPolyTime (fun x => partner (f x)) ea encParty2 :=
  (ComputableInPolyTime.of_finite partner).comp hf

/-- Constructing `PAKEPartyView.mk` is polynomial-time. -/
@[fun_prop] theorem computable_pakePartyView_mk {st : α → PAKEStatus} {c : α → Bool}
    (hst : ComputableInPolyTime st ea encPAKEStatus) (hc : ComputableInPolyTime c ea encBool) :
    ComputableInPolyTime (fun x => PAKEPartyView.mk (st x) (c x)) ea encPAKEPartyView :=
  (hst.prod hc).of_enc_eq fun _ => rfl

/-- Constructing `PAKESessionKey.mk` is polynomial-time. -/
@[fun_prop] theorem computable_pakeSessionKey_mk {p : α → Fin 2} {s : α → PAKESessionId}
    (hp : ComputableInPolyTime p ea encParty2) (hs : ComputableInPolyTime s ea encPAKESessionId) :
    ComputableInPolyTime (fun x => PAKESessionKey.mk (p x) (s x)) ea encPAKESessionKey :=
  (hp.prod hs).of_enc_eq fun _ => rfl

/-- Extracting `PAKESessionKey.party` is polynomial-time. -/
@[fun_prop] theorem computable_pakeSessionKey_party {f : α → PAKESessionKey}
    (hf : ComputableInPolyTime f ea encPAKESessionKey) :
    ComputableInPolyTime (fun x => (f x).party) ea encParty2 :=
  (ComputableInPolyTime.fst encParty2 encPAKESessionId).comp
    ((ComputableInPolyTime.of_eq (f := pakeSessionKeyEquiv) fun _ => rfl).comp hf)

/-- Extracting `PAKESessionKey.sid` is polynomial-time. -/
@[fun_prop] theorem computable_pakeSessionKey_sid {f : α → PAKESessionKey}
    (hf : ComputableInPolyTime f ea encPAKESessionKey) :
    ComputableInPolyTime (fun x => (f x).sid) ea encPAKESessionId :=
  (ComputableInPolyTime.snd encParty2 encPAKESessionId).comp
    ((ComputableInPolyTime.of_eq (f := pakeSessionKeyEquiv) fun _ => rfl).comp hf)

/-- Constructing `APAKESessionView.mk` is polynomial-time. -/
@[fun_prop] theorem computable_apakeSessionView_mk {u : α → APAKEUserId}
    {st : α → PAKEStatus} {c : α → Bool}
    (hu : ComputableInPolyTime u ea encAPAKEUserId)
    (hst : ComputableInPolyTime st ea encPAKEStatus) (hc : ComputableInPolyTime c ea encBool) :
    ComputableInPolyTime (fun x => APAKESessionView.mk (u x) (st x) (c x)) ea encAPAKESessionView :=
  (hu.prod (hst.prod hc)).of_enc_eq fun _ => rfl

/-- Extracting `APAKESessionView.uid` is polynomial-time. -/
@[fun_prop] theorem computable_apakeSessionView_uid {f : α → APAKESessionView}
    (hf : ComputableInPolyTime f ea encAPAKESessionView) :
    ComputableInPolyTime (fun x => (f x).uid) ea encAPAKEUserId :=
  (ComputableInPolyTime.fst encAPAKEUserId (encProd encPAKEStatus encBool)).comp
    ((ComputableInPolyTime.of_eq (f := apakeSessionViewEquiv) fun _ => rfl).comp hf)

/-- Constructing `PAKEKeyBundle.mk` is polynomial-time. -/
@[fun_prop] theorem computable_pakeKeyBundle_mk {k s c : α → List Bool}
    (hk : ComputableInPolyTime k ea encBits) (hs : ComputableInPolyTime s ea encBits)
    (hc : ComputableInPolyTime c ea encBits) :
    ComputableInPolyTime (fun x => PAKEKeyBundle.mk (k x) (s x) (c x)) ea encPAKEKeyBundle :=
  (hk.prod (hs.prod hc)).of_enc_eq fun _ => rfl

private theorem computable_pakeKeyBundle_to {f : α → PAKEKeyBundle}
    (hf : ComputableInPolyTime f ea encPAKEKeyBundle) :
    ComputableInPolyTime (fun x => pakeKeyBundleEquiv (f x)) ea
      (encProd encBits (encProd encBits encBits)) :=
  (ComputableInPolyTime.of_eq (f := pakeKeyBundleEquiv) fun _ => rfl).comp hf

/-- Extracting `PAKEKeyBundle.key` is polynomial-time. -/
@[fun_prop] theorem computable_pakeKeyBundle_key {f : α → PAKEKeyBundle}
    (hf : ComputableInPolyTime f ea encPAKEKeyBundle) :
    ComputableInPolyTime (fun x => (f x).key) ea encBits :=
  (computable_pakeKeyBundle_to hf).fst'

/-- Extracting `PAKEKeyBundle.kcS` is polynomial-time. -/
@[fun_prop] theorem computable_pakeKeyBundle_kcS {f : α → PAKEKeyBundle}
    (hf : ComputableInPolyTime f ea encPAKEKeyBundle) :
    ComputableInPolyTime (fun x => (f x).kcS) ea encBits :=
  (computable_pakeKeyBundle_to hf).snd'.fst'

/-- Extracting `PAKEKeyBundle.kcC` is polynomial-time. -/
@[fun_prop] theorem computable_pakeKeyBundle_kcC {f : α → PAKEKeyBundle}
    (hf : ComputableInPolyTime f ea encPAKEKeyBundle) :
    ComputableInPolyTime (fun x => (f x).kcC) ea encBits :=
  (computable_pakeKeyBundle_to hf).snd'.snd'

/-- Constructing `PAKEtoAPAKEHashQuery.mk` is polynomial-time. -/
@[fun_prop] theorem computable_hashQuery_mk {u : α → APAKEUserId} {s p : α → List Bool}
    (hu : ComputableInPolyTime u ea encAPAKEUserId) (hs : ComputableInPolyTime s ea encBits)
    (hp : ComputableInPolyTime p ea encBits) :
    ComputableInPolyTime (fun x => PAKEtoAPAKEHashQuery.mk (u x) (s x) (p x))
      ea encPAKEtoAPAKEHashQuery :=
  (hu.prod (hs.prod hp)).of_enc_eq fun _ => rfl

private theorem computable_hashQuery_to {f : α → PAKEtoAPAKEHashQuery}
    (hf : ComputableInPolyTime f ea encPAKEtoAPAKEHashQuery) :
    ComputableInPolyTime (fun x => pakeToApakeHashQueryEquiv (f x)) ea
      (encProd encAPAKEUserId (encProd encBits encBits)) :=
  (ComputableInPolyTime.of_eq (f := pakeToApakeHashQueryEquiv) fun _ => rfl).comp hf

/-- Extracting `PAKEtoAPAKEHashQuery.uid` is polynomial-time. -/
@[fun_prop] theorem computable_hashQuery_uid {f : α → PAKEtoAPAKEHashQuery}
    (hf : ComputableInPolyTime f ea encPAKEtoAPAKEHashQuery) :
    ComputableInPolyTime (fun x => (f x).uid) ea encAPAKEUserId :=
  (computable_hashQuery_to hf).fst'

/-- Extracting `PAKEtoAPAKEHashQuery.salt` is polynomial-time. -/
@[fun_prop] theorem computable_hashQuery_salt {f : α → PAKEtoAPAKEHashQuery}
    (hf : ComputableInPolyTime f ea encPAKEtoAPAKEHashQuery) :
    ComputableInPolyTime (fun x => (f x).salt) ea encBits :=
  (computable_hashQuery_to hf).snd'.fst'

/-- Extracting `PAKEtoAPAKEHashQuery.pw` is polynomial-time. -/
@[fun_prop] theorem computable_hashQuery_pw {f : α → PAKEtoAPAKEHashQuery}
    (hf : ComputableInPolyTime f ea encPAKEtoAPAKEHashQuery) :
    ComputableInPolyTime (fun x => (f x).pw) ea encBits :=
  (computable_hashQuery_to hf).snd'.snd'

/-- Constructing `APAKEOutput.key` is polynomial-time. -/
@[fun_prop] theorem computable_apakeOutput_key {k : α → List Bool}
    (hk : ComputableInPolyTime k ea encBits) :
    ComputableInPolyTime (fun x => APAKEOutput.key (k x)) ea encAPAKEOutputBits :=
  (by realize_ppt : ComputableInPolyTime (fun x => some (k x)) ea encOptBits).of_enc_eq fun _ => rfl

/-- Converting `APAKEOutput (List Bool)` to `Option (List Bool)` is polynomial-time. -/
@[fun_prop] theorem computable_apakeOutput_toOption {f : α → APAKEOutput (List Bool)}
    (hf : ComputableInPolyTime f ea encAPAKEOutputBits) :
    ComputableInPolyTime (fun x => apakeOutputBitsEquiv (f x)) ea encOptBits :=
  hf.of_enc_eq fun _ => rfl

/-- Constructing `APAKEPendingReg.mk` is polynomial-time. -/
@[fun_prop] theorem computable_apakePendingReg_mk {pw : α → List Bool} {d : α → Bool}
    (hpw : ComputableInPolyTime pw ea encBits) (hd : ComputableInPolyTime d ea encBool) :
    ComputableInPolyTime (fun x => APAKEPendingReg.mk (pw x) (d x)) ea encAPAKEPendingReg :=
  (hpw.prod hd).of_enc_eq fun _ => rfl

/-- Extracting `APAKEPendingReg.password` is polynomial-time. -/
@[fun_prop] theorem computable_apakePendingReg_password {f : α → APAKEPendingReg}
    (hf : ComputableInPolyTime f ea encAPAKEPendingReg) :
    ComputableInPolyTime (fun x => (f x).password) ea encBits :=
  ((ComputableInPolyTime.of_eq (f := apakePendingRegEquiv) fun _ => rfl).comp hf).fst'

/-- Extracting `APAKEPendingReg.delivered` is polynomial-time. -/
@[fun_prop] theorem computable_apakePendingReg_delivered {f : α → APAKEPendingReg}
    (hf : ComputableInPolyTime f ea encAPAKEPendingReg) :
    ComputableInPolyTime (fun x => (f x).delivered) ea encBool :=
  ((ComputableInPolyTime.of_eq (f := apakePendingRegEquiv) fun _ => rfl).comp hf).snd'

end RecordPolyTime

/-! ### 5. Parameter efficiency and `sampleKeyBundle` -/

/-- Unary polynomial-time computability of the four `PAKE-to-aPAKE` length schedules. -/
structure PAKEtoAPAKEParamsEfficient (saltLen outLen keyLen kcLen : ℕ → ℕ) : Prop where
  /-- `saltLen` is computable in polynomial time in unary. -/
  saltLen_poly : ComputableInPolyTime saltLen encUnary encUnary
  /-- `outLen` is computable in polynomial time in unary. -/
  outLen_poly : ComputableInPolyTime outLen encUnary encUnary
  /-- `keyLen` is computable in polynomial time in unary. -/
  keyLen_poly : ComputableInPolyTime keyLen encUnary encUnary
  /-- `kcLen` is computable in polynomial time in unary. -/
  kcLen_poly : ComputableInPolyTime kcLen encUnary encUnary

/-- The identity length schedule satisfies `PAKEtoAPAKEParamsEfficient`. -/
theorem PAKEtoAPAKEParamsEfficient.id :
    PAKEtoAPAKEParamsEfficient _root_.id _root_.id _root_.id _root_.id :=
  ⟨.id', .id', .id', .id'⟩

/-- Sampling `sampleKeyBundle keyLen kcLen (κ x)` is uniform strict PPT whenever `keyLen` and
`kcLen` are unary polynomial-time and `κ` is computed in unary. -/
theorem isPPTOn_sampleKeyBundle {α : Type} {ea : α ↪ List Bool}
    {keyLen kcLen : ℕ → ℕ} {κ : α → ℕ}
    (hKey : ComputableInPolyTime keyLen encUnary encUnary)
    (hKc : ComputableInPolyTime kcLen encUnary encUnary)
    (hκ : ComputableInPolyTime κ ea encUnary) :
    IsPPTOn ea encPAKEKeyBundle fun x => sampleKeyBundle keyLen kcLen (κ x) := by
  have hk := (hKey.comp hκ).uniformBits
  have hc := (hKc.comp hκ).uniformBits
  unfold sampleKeyBundle
  refine hk.bind_with ?_
  refine (hc.preprocess (ComputableInPolyTime.fst ea encBits)).bind_with ?_
  refine (hc.preprocess ((ComputableInPolyTime.fst ea encBits).comp
    (ComputableInPolyTime.fst _ encBits))).bind_with ?_
  exact (computable_pakeKeyBundle_mk
    (by realize_ppt) (by realize_ppt) (by realize_ppt)).isPPTOn

/-- Every bundle in the support of `sampleKeyBundle keyLen kcLen κ` has exact component lengths
`(keyLen κ, kcLen κ, kcLen κ)`. -/
theorem lengths_of_mem_support_sampleKeyBundle {keyLen kcLen : ℕ → ℕ} {κ : ℕ}
    {b : PAKEKeyBundle} (hb : b ∈ (sampleKeyBundle keyLen kcLen κ).eval.support) :
    b.key.length = keyLen κ ∧ b.kcS.length = kcLen κ ∧ b.kcC.length = kcLen κ := by
  simp only [sampleKeyBundle, ProbComp.eval_bind, ProbComp.eval_pure, BitString.eval_uniformBits,
    PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hb
  rcases hb with ⟨k, hk, s, hs, c, hc, rfl⟩
  exact ⟨BitString.length_of_mem_support_uniformList hk,
    BitString.length_of_mem_support_uniformList hs,
    BitString.length_of_mem_support_uniformList hc⟩

end Cslib.Crypto.Protocols.UC.PAKEtoAPAKE

end
