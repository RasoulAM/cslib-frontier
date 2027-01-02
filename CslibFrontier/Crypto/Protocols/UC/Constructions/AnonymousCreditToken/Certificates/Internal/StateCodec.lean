/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Finite
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Pi
public import CslibFrontier.Crypto.Protocols.UC.Constructions.AnonymousCreditToken.Ports
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.DPi
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Lookup
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Computability.Probabilistic.CoinTape
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT

/-!
# Internal State Codec and Helper Certificates for VOLE-ACT

Internal encoding, length-bound, and polynomial-time state-helper machinery under
`Cslib.Crypto.Protocols.UC.VOLEACT.Internal` (imported by sibling internal modules that are
privately imported by `Certificates.lean`; not part of the public `VOLEACT` API).

The `VOLEACTState n` codec is parameterized by an `IdealFunctionality.PPTCertificate` `certA` for
the embedded `fanon` channel and reuses `certA.stateCodec` directly via
`computable_of_isPPTOn_pure`, avoiding any re-encoding of `AnonEntry` or `AnonState`.

## Main definitions

* `AnonCert`, `anonEnc`, `anonDecoder`: `fanon` certificate alias and derived total decoder.
* `encVOLEACTState`, `voleACTStateDecoder`, `PartyCtx`, `NetCtx`: internal `VOLEACTState n` codec
  and handler-context records.
* `voleACTStateBits` (with `noteBits`, `ciBits`, `iiBits`, `csBits`, `isBits`, `srBits`, `rsBits`):
  non-`fanon` bit-size measure on `VOLEACTState n`.
* `anonSendReply`, `resolveOpenFold`, `resolveOpenMap`, `replaySpentState`, `rejectSpendState`,
  `walletOf`, `nizkProveHandle?`, `nizkProof?`, `nizkVerifyHandle?`, `nizkVerified?`: shared
  deterministic state and port helpers.

## Main results

* `length_encVOLEACTState_le`: linear encoded-state length bound in
  `voleACTStateBits s + (anonEnc certA s.anon).length + 1`.
* `length_anonPartyPort_sendReply_le`, `resolveSpentEntries_eq`, `resolveRejectedEntries_eq`:
  shared `fanon` query-length and open-spend fold/map decompositions.
* Scoped `fun_prop` polynomial-time certificates for `fanon` transitions, `fanonCanSendReply`,
  `resolveSpentEntries`, `resolveRejectedEntries`, `promoteQueuedNullifier`,
  `findVOLEACTNoteIdx`, `VOLEACTState.findSpentRecord`, `VOLEACTState.isRejectedSpend`,
  `VOLEACTState.hasPendingNullifier`, `replaySpentState`, `rejectSpendState`, `settleClientIssue`,
  and `settleClientSpend`.
-/

public section

namespace Cslib.Crypto.Protocols.UC.VOLEACT.Internal

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Probability
open Cslib.Crypto.AnonymousToken Cslib.Crypto.AnonymousToken.Unlinkability
open Turing.MultiTapeTM

/-! ### 1. Embedded `fanon` certificate adapter and state bit-size measure -/

/-- Alias for a strict-PPT certificate of the embedded `(n + 1)`-party `fanon` channel. -/
abbrev AnonCert (cfg : VOLEACTConfig) (n : ℕ) : Type :=
  IdealFunctionality.PPTCertificate
    (fanon n (actAnonReqDom cfg) (actAnonRepDom cfg)) (anonPartyPort n) anonBackPort

/-- State encoding of `AnonState n` exposed from `certA.stateCodec` at the concrete type
`AnonState n`. -/
abbrev anonEnc {cfg : VOLEACTConfig} {n : ℕ} (certA : AnonCert cfg n) :
    AnonState n ↪ List Bool :=
  certA.stateCodec.enc

/-- Total polynomial-time decoder for `anonEnc certA`, derived from `certA.normalize`. -/
@[expose] def anonDecoder {cfg : VOLEACTConfig} {n : ℕ} (certA : AnonCert cfg n) :
    Decoder (anonEnc certA) where
  decode := certA.stateCodec.decode
  decode_enc := certA.stateCodec.decode_enc
  computable :=
    (certA.normalize.of_enc_eq (encD := anonEnc certA)
      (g := certA.stateCodec.decode) fun _ => rfl).exists_degree

/-- Bit-size measure of a `VOLEACTNote` (plus `1`). -/
@[expose] def noteBits (x : VOLEACTNote) : ℕ :=
  1 + ((encNat x.id).length + x.nf.length + x.ctx.length + (encNat x.credit).length +
    (encNat x.refund).length + x.opening.length + x.com.length + x.sig.length)

/-- Bit-size measure of a `ClientIssueEntry n` (plus `1`). -/
@[expose] def ciBits {n : ℕ} (e : ClientIssueEntry n) : ℕ :=
  1 + match e.phase with
    | .awaitProof h ctx amt nf op com =>
      (encNat h).length + ctx.length + (encNat amt).length + nf.length + op.length + com.length
    | .sentWire ctx amt nf op com pf =>
      ctx.length + (encNat amt).length + nf.length + op.length + com.length + pf.length
    | .deliveredWire ctx amt nf op com =>
      ctx.length + (encNat amt).length + nf.length + op.length + com.length
    | .finalized nid? => nid?.elim 0 fun m => (encNat m).length

/-- Bit-size measure of an `IssuerIssueEntry n` (plus `1`). -/
@[expose] def iiBits {n : ℕ} (e : IssuerIssueEntry n) : ℕ :=
  1 + (e.clientReqId.elim 0 (fun m => (encNat m).length) + e.ctx.length +
    (encNat e.amt).length + e.com.length + match e.phase with
    | .verifying h => (encNat h).length
    | .pending => 0
    | .decided sig? => sig?.elim 0 List.length)

/-- Bit-size measure of a `ClientSpendEntry n` (plus `1`). -/
@[expose] def csBits {n : ℕ} (e : ClientSpendEntry n) : ℕ :=
  1 + match e.phase with
    | .awaitProof h nid ctx d onf nnf nc no ncom =>
      (encNat h).length + (encNat nid).length + ctx.length + (encNat d).length + onf.length +
        nnf.length + (encNat nc).length + no.length + ncom.length
    | .awaitReply h nid ctx d nnf nc no ncom =>
      (encNat h).length + (encNat nid).length + ctx.length + (encNat d).length +
        nnf.length + (encNat nc).length + no.length + ncom.length
    | .finalized res? => res?.elim 0 fun r => (encNat r.noteId).length + (encNat r.refund).length

/-- Bit-size measure of an `IssuerSpendPhase` (plus `1`). -/
@[expose] def isBits (ph : IssuerSpendPhase) : ℕ :=
  1 + match ph with
    | .verifying h d => (encNat h).length + (encNat d.hAnon).length + d.ctx.length +
        d.nf.length + (encNat d.debit).length + d.changeCom.length
    | .queued d | .pending d => (encNat d.hAnon).length + d.ctx.length +
        d.nf.length + (encNat d.debit).length + d.changeCom.length
    | .decided r? => r?.elim 0 fun m => (encNat m).length

/-- Bit-size measure of a `SpentRecord` (plus `1`). -/
@[expose] def srBits (r : SpentRecord) : ℕ :=
  1 + (r.ctx.length + r.nf.length + (encNat r.debit).length + r.changeCom.length +
    (encNat r.refund).length + r.sig.length)

/-- Bit-size measure of a `RejectedSpend` (plus `1`). -/
@[expose] def rsBits (r : RejectedSpend) : ℕ :=
  1 + (r.ctx.length + r.nf.length + (encNat r.debit).length + r.changeCom.length)

/-- Non-`fanon` bit-size measure of `VOLEACTState n`. -/
@[expose] def voleACTStateBits {n : ℕ} (s : VOLEACTState n) : ℕ :=
  s.secParam + s.ck.length + s.issuerPK.elim 0 List.length + s.issuerSK.elim 0 List.length +
    (s.clientIssues.map ciBits).sum + (s.issuerIssues.map iiBits).sum +
    (s.clientSpends.map csBits).sum + (s.issuerSpends.map isBits).sum +
    (s.seenAnonHandles.map fun h => 1 + (encNat h).length).sum +
    (∑ i : Fin (n + 1), ((s.wallets i).map noteBits).sum) +
    (s.spentLedger.map srBits).sum + (s.rejectedSpends.map rsBits).sum

/-! ### 2. Record, phase, and `VOLEACTState` codecs -/

/-- Binary encoding of `VOLEACTNote`. -/
dec_structure encVOLEACTNote voleACTNoteDecoder : VOLEACTNote where
  id : Decoder.nat, nf : Decoder.bits, ctx : Decoder.bits, credit : Decoder.nat,
  refund : Decoder.nat, opening : Decoder.bits, com : Decoder.bits, sig : Decoder.bits

/-- Binary encoding of `SpentRecord`. -/
dec_structure encSpentRecord spentRecordDecoder : SpentRecord where
  ctx : Decoder.bits, nf : Decoder.bits, debit : Decoder.nat, changeCom : Decoder.bits,
  refund : Decoder.nat, sig : Decoder.bits

/-- Binary encoding of `RejectedSpend`. -/
dec_structure encRejectedSpend rejectedSpendDecoder : RejectedSpend where
  ctx : Decoder.bits, nf : Decoder.bits, debit : Decoder.nat, changeCom : Decoder.bits

/-- Binary encoding of `IssuerSpendData`. -/
dec_structure encIssuerSpendData issuerSpendDataDecoder : IssuerSpendData where
  hAnon : Decoder.nat, ctx : Decoder.bits, nf : Decoder.bits, debit : Decoder.nat,
  changeCom : Decoder.bits

/-- Shared payload of non-finalized `ClientIssuePhase` entries. -/
structure ClientIssueCore where
  /-- Application context. -/
  ctx : List Bool
  /-- Credit amount. -/
  amt : ℕ
  /-- Client nullifier. -/
  nf : List Bool
  /-- Commitment opening randomness. -/
  opening : List Bool
  /-- Commitment word. -/
  com : List Bool

/-- Binary encoding of `ClientIssueCore`. -/
dec_structure encClientIssueCore clientIssueCoreDecoder : ClientIssueCore where
  ctx : Decoder.bits, amt : Decoder.nat, nf : Decoder.bits, opening : Decoder.bits,
  com : Decoder.bits

/-- Sum payload of `ClientIssuePhase`. -/
abbrev ClientIssuePhaseSum : Type :=
  (ℕ × ClientIssueCore) ⊕ (ClientIssueCore × List Bool) ⊕ ClientIssueCore ⊕ Option ℕ

/-- Bijection between `ClientIssuePhase` and `ClientIssuePhaseSum`. -/
@[expose] port_equiv clientIssuePhaseEquiv : ClientIssuePhase ≃ ClientIssuePhaseSum where
  | .awaitProof h ctx amt nf op com <=> .inl (h, ⟨ctx, amt, nf, op, com⟩)
  | .sentWire ctx amt nf op com pf <=> .inr (.inl (⟨ctx, amt, nf, op, com⟩, pf))
  | .deliveredWire ctx amt nf op com <=> .inr (.inr (.inl ⟨ctx, amt, nf, op, com⟩))
  | .finalized nid? <=> .inr (.inr (.inr nid?))

/-- Binary encoding of `ClientIssuePhaseSum`. -/
abbrev encClientIssuePhaseSum : ClientIssuePhaseSum ↪ List Bool :=
  encSum (encProd encNat encClientIssueCore)
    (encSum (encProd encClientIssueCore encBits)
      (encSum encClientIssueCore (encSilentOption encNat)))

/-- Binary encoding of `ClientIssuePhase`. -/
abbrev encClientIssuePhase : ClientIssuePhase ↪ List Bool :=
  clientIssuePhaseEquiv.toEmbedding.trans encClientIssuePhaseSum

/-- Total decoder for `encClientIssuePhase`. -/
@[expose] def clientIssuePhaseDecoder : Decoder encClientIssuePhase :=
  (Decoder.sum (Decoder.pair Decoder.nat clientIssueCoreDecoder)
    (Decoder.sum (Decoder.pair clientIssueCoreDecoder Decoder.bits)
      (Decoder.sum clientIssueCoreDecoder (Decoder.option Decoder.nat)))).mapEquiv
    clientIssuePhaseEquiv

/-- Binary encoding of `ClientIssueEntry n`. -/
dec_structure encClientIssueEntry clientIssueEntryDecoder (n : ℕ) :
    ClientIssueEntry n where
  client : (WordPort.finDecoder (n + 1)), phase : clientIssuePhaseDecoder

/-- Sum payload of `IssuerIssuePhase`. -/
abbrev IssuerIssuePhaseSum : Type := ℕ ⊕ Unit ⊕ Option (List Bool)

/-- Bijection between `IssuerIssuePhase` and `IssuerIssuePhaseSum`. -/
@[expose] port_equiv issuerIssuePhaseEquiv : IssuerIssuePhase ≃ IssuerIssuePhaseSum where
  | .verifying h <=> .inl h
  | .pending <=> .inr (.inl ())
  | .decided sig? <=> .inr (.inr sig?)

/-- Binary encoding of `IssuerIssuePhaseSum`. -/
abbrev encIssuerIssuePhaseSum : IssuerIssuePhaseSum ↪ List Bool :=
  encSum encNat (encSum encUnit (encSilentOption encBits))

/-- Binary encoding of `IssuerIssuePhase`. -/
abbrev encIssuerIssuePhase : IssuerIssuePhase ↪ List Bool :=
  issuerIssuePhaseEquiv.toEmbedding.trans encIssuerIssuePhaseSum

/-- Total decoder for `encIssuerIssuePhase`. -/
@[expose] def issuerIssuePhaseDecoder : Decoder encIssuerIssuePhase :=
  (Decoder.sum Decoder.nat (Decoder.sum Decoder.unit (Decoder.option Decoder.bits))).mapEquiv
    issuerIssuePhaseEquiv

/-- Binary encoding of `IssuerIssueEntry n`. -/
dec_structure encIssuerIssueEntry issuerIssueEntryDecoder (n : ℕ) :
    IssuerIssueEntry n where
  clientReqId : (Decoder.option Decoder.nat), client : (WordPort.finDecoder (n + 1)),
  ctx : Decoder.bits, amt : Decoder.nat, com : Decoder.bits, phase : issuerIssuePhaseDecoder

/-- Shared payload of non-finalized `ClientSpendPhase` entries. -/
structure ClientSpendCore where
  /-- Spent note handle. -/
  noteId : ℕ
  /-- Application context. -/
  ctx : List Bool
  /-- Debit amount. -/
  debit : ℕ
  /-- Fresh change-note nullifier. -/
  newNf : List Bool
  /-- Change-note credit. -/
  newCredit : ℕ
  /-- Fresh change-note opening randomness. -/
  newOpening : List Bool
  /-- Fresh change-note commitment. -/
  newCom : List Bool

/-- Binary encoding of `ClientSpendCore`. -/
dec_structure encClientSpendCore clientSpendCoreDecoder : ClientSpendCore where
  noteId : Decoder.nat, ctx : Decoder.bits, debit : Decoder.nat, newNf : Decoder.bits,
  newCredit : Decoder.nat, newOpening : Decoder.bits, newCom : Decoder.bits

/-- Sum payload of `ClientSpendPhase`. -/
abbrev ClientSpendPhaseSum : Type :=
  (ℕ × List Bool × ClientSpendCore) ⊕ (ℕ × ClientSpendCore) ⊕ Option ACTSpendResult

/-- Bijection between `ClientSpendPhase` and `ClientSpendPhaseSum`. -/
@[expose] port_equiv clientSpendPhaseEquiv : ClientSpendPhase ≃ ClientSpendPhaseSum where
  | .awaitProof h nid ctx d onf nnf nc no ncom <=>
    .inl (h, onf, ⟨nid, ctx, d, nnf, nc, no, ncom⟩)
  | .awaitReply h nid ctx d nnf nc no ncom <=>
    .inr (.inl (h, ⟨nid, ctx, d, nnf, nc, no, ncom⟩))
  | .finalized res? <=> .inr (.inr res?)

/-- Binary encoding of `ClientSpendPhaseSum`. -/
abbrev encClientSpendPhaseSum : ClientSpendPhaseSum ↪ List Bool :=
  encSum (encProd encNat (encProd encBits encClientSpendCore))
    (encSum (encProd encNat encClientSpendCore) (encSilentOption encACTSpendResult))

/-- Binary encoding of `ClientSpendPhase`. -/
abbrev encClientSpendPhase : ClientSpendPhase ↪ List Bool :=
  clientSpendPhaseEquiv.toEmbedding.trans encClientSpendPhaseSum

/-- Total decoder for `encClientSpendPhase`. -/
@[expose] def clientSpendPhaseDecoder : Decoder encClientSpendPhase :=
  (Decoder.sum (Decoder.pair Decoder.nat (Decoder.pair Decoder.bits clientSpendCoreDecoder))
    (Decoder.sum (Decoder.pair Decoder.nat clientSpendCoreDecoder)
      (Decoder.option actSpendResultDecoder))).mapEquiv clientSpendPhaseEquiv

/-- Binary encoding of `ClientSpendEntry n`. -/
dec_structure encClientSpendEntry clientSpendEntryDecoder (n : ℕ) :
    ClientSpendEntry n where
  client : (WordPort.finDecoder (n + 1)), phase : clientSpendPhaseDecoder

/-- Sum payload of `IssuerSpendPhase`. -/
abbrev IssuerSpendPhaseSum : Type :=
  (ℕ × IssuerSpendData) ⊕ IssuerSpendData ⊕ IssuerSpendData ⊕ Option ℕ

/-- Bijection between `IssuerSpendPhase` and `IssuerSpendPhaseSum`. -/
@[expose] port_equiv issuerSpendPhaseEquiv : IssuerSpendPhase ≃ IssuerSpendPhaseSum where
  | .verifying h d <=> .inl (h, d)
  | .queued d <=> .inr (.inl d)
  | .pending d <=> .inr (.inr (.inl d))
  | .decided r? <=> .inr (.inr (.inr r?))

/-- Binary encoding of `IssuerSpendPhaseSum`. -/
abbrev encIssuerSpendPhaseSum : IssuerSpendPhaseSum ↪ List Bool :=
  encSum (encProd encNat encIssuerSpendData)
    (encSum encIssuerSpendData (encSum encIssuerSpendData (encSilentOption encNat)))

/-- Binary encoding of `IssuerSpendPhase`. -/
abbrev encIssuerSpendPhase : IssuerSpendPhase ↪ List Bool :=
  issuerSpendPhaseEquiv.toEmbedding.trans encIssuerSpendPhaseSum

/-- Total decoder for `encIssuerSpendPhase`. -/
@[expose] def issuerSpendPhaseDecoder : Decoder encIssuerSpendPhase :=
  (Decoder.sum (Decoder.pair Decoder.nat issuerSpendDataDecoder)
    (Decoder.sum issuerSpendDataDecoder
      (Decoder.sum issuerSpendDataDecoder (Decoder.option Decoder.nat)))).mapEquiv
    issuerSpendPhaseEquiv

/-- Party-activation input context `(rb, party, state)`. -/
structure PartyCtx (n : ℕ) where
  /-- Imported `fnizk` reply truncation bound (unary). -/
  rb : ℕ
  /-- Calling party index. -/
  party : Fin (n + 1)
  /-- Current protocol state. -/
  state : VOLEACTState n

/-- Network-activation input context `(rb, state)`. -/
structure NetCtx (n : ℕ) where
  /-- Imported `fnizk` reply truncation bound (unary). -/
  rb : ℕ
  /-- Current protocol state. -/
  state : VOLEACTState n

/-- Party-activation output pair. -/
abbrev PartyOut (n : ℕ) : Type := Option (ACTOutput n) × VOLEACTState n

/-- Network-activation output pair. -/
abbrev NetOut (n : ℕ) : Type := ACTNetR n × VOLEACTState n

noncomputable section

/-- Binary encoding of `VOLEACTState n`, reusing `anonDecoder certA` for `anon` and
`Decoder.finite` for `corrupt` (matching `encPPTParam`). -/
dec_structure encVOLEACTState voleACTStateDecoder
    (cfg : VOLEACTConfig) (n : ℕ) (certA : AnonCert cfg n) : VOLEACTState n where
  secParam : Decoder.unary,
  corrupt : (Decoder.finite (Finset (Fin (n + 1)))),
  ck : Decoder.bits,
  issuerPK : (Decoder.option Decoder.bits),
  issuerSK : (Decoder.option Decoder.bits),
  anon : (anonDecoder certA),
  clientIssues : (Decoder.list (clientIssueEntryDecoder n)),
  issuerIssues : (Decoder.list (issuerIssueEntryDecoder n)),
  clientSpends : (Decoder.list (clientSpendEntryDecoder n)),
  issuerSpends : (Decoder.list issuerSpendPhaseDecoder),
  seenAnonHandles : (Decoder.list Decoder.nat),
  wallets : (Decoder.finFn (n + 1) (Decoder.list voleACTNoteDecoder)),
  spentLedger : (Decoder.list spentRecordDecoder),
  rejectedSpends : (Decoder.list rejectedSpendDecoder)

/-- Binary encoding of `PartyCtx n`. -/
enc_structure encPartyCtx (cfg : VOLEACTConfig) (n : ℕ) (certA : AnonCert cfg n) :
    PartyCtx n where
  rb : encUnary, party : (encFinEnum (Fin (n + 1))), state : (encVOLEACTState cfg n certA)

/-- Binary encoding of `NetCtx n`. -/
enc_structure encNetCtx (cfg : VOLEACTConfig) (n : ℕ) (certA : AnonCert cfg n) :
    NetCtx n where
  rb : encUnary, state : (encVOLEACTState cfg n certA)

/-- Binary encoding of `PartyOut n`. -/
abbrev encPartyOut {cfg : VOLEACTConfig} {n : ℕ} (certA : AnonCert cfg n) :
    PartyOut n ↪ List Bool :=
  encProd (actPartyPort n).reply (encVOLEACTState cfg n certA)

/-- Binary encoding of `NetOut n`. -/
abbrev encNetOut {cfg : VOLEACTConfig} {n : ℕ} (certA : AnonCert cfg n) :
    NetOut n ↪ List Bool :=
  encProd (actNetPort n).reply (encVOLEACTState cfg n certA)

/-! ### 3. Encoded-state length bound -/

private theorem length_encList_le_sum {α : Type} (enc : α ↪ List Bool) (f : α → ℕ) (c : ℕ)
    (l : List α) (h : ∀ a ∈ l, (enc a).length ≤ c * f a ∧ 1 ≤ f a) :
    (encList enc l).length ≤ (2 * c + 1) * (l.map f).sum := by
  rw [length_encList]
  induction l with
  | nil => simp
  | cons a rest ih =>
    obtain ⟨ha, h1⟩ := h a List.mem_cons_self
    have hr := ih fun x hx => h x (List.mem_cons_of_mem a hx)
    simp only [List.map_cons, List.sum_cons]
    nlinarith

private theorem length_fin_le {n : ℕ} (i : Fin (n + 1)) :
    (encFinEnum (Fin (n + 1)) i).length ≤ n :=
  Nat.lt_succ_iff.mp (by simpa [Nat.card_fin] using length_encFinEnum_lt i)

/-- Encoded-length bound for `encClientIssueEntry n`. -/
private theorem length_encClientIssueEntry_le {n : ℕ} (e : ClientIssueEntry n) :
    (encClientIssueEntry n e).length ≤ (2 * n + 20) * ciBits e ∧ 1 ≤ ciBits e := by
  have h1 : 1 ≤ ciBits e := Nat.le_add_right 1 _
  have hlin : (encClientIssueEntry n e).length ≤ 2 * n + 20 * ciBits e := by
    rcases e with ⟨cl, _ | _ | _ | (_ | _)⟩ <;>
      have hcl := length_fin_le cl <;>
      enc_len [encClientIssueEntry_apply, encClientIssuePhase, encClientIssuePhaseSum,
        clientIssuePhaseEquiv, encClientIssueCore_apply, ciBits, Option.elim_none,
        Option.elim_some, Function.Embedding.trans_apply, Equiv.coe_toEmbedding, Equiv.coe_fn_mk]
  exact ⟨by nlinarith, h1⟩

/-- Encoded-length bound for `encIssuerIssueEntry n`. -/
private theorem length_encIssuerIssueEntry_le {n : ℕ} (e : IssuerIssueEntry n) :
    (encIssuerIssueEntry n e).length ≤ (2 * n + 20) * iiBits e ∧ 1 ≤ iiBits e := by
  have h1 : 1 ≤ iiBits e := Nat.le_add_right 1 _
  have hlin : (encIssuerIssueEntry n e).length ≤ 2 * n + 20 * iiBits e := by
    rcases e with ⟨_ | _, cl, _, _, _, _ | _ | (_ | _)⟩ <;>
      have hcl := length_fin_le cl <;>
      enc_len [encIssuerIssueEntry_apply, encIssuerIssuePhase, encIssuerIssuePhaseSum,
        issuerIssuePhaseEquiv, iiBits, encUnit_apply, Option.elim_none, Option.elim_some,
        Function.Embedding.trans_apply, Equiv.coe_toEmbedding, Equiv.coe_fn_mk]
  exact ⟨by nlinarith, h1⟩

/-- Encoded-length bound for `encClientSpendEntry n`. -/
private theorem length_encClientSpendEntry_le {n : ℕ} (e : ClientSpendEntry n) :
    (encClientSpendEntry n e).length ≤ (2 * n + 20) * csBits e ∧ 1 ≤ csBits e := by
  have h1 : 1 ≤ csBits e := Nat.le_add_right 1 _
  have hlin : (encClientSpendEntry n e).length ≤ 2 * n + 20 * csBits e := by
    rcases e with ⟨cl, _ | _ | (_ | ⟨_, _⟩)⟩ <;>
      have hcl := length_fin_le cl <;>
      enc_len [encClientSpendEntry_apply, encClientSpendPhase, encClientSpendPhaseSum,
        clientSpendPhaseEquiv, encClientSpendCore_apply, encACTSpendResult_apply, csBits,
        Option.elim_none, Option.elim_some, Function.Embedding.trans_apply,
        Equiv.coe_toEmbedding, Equiv.coe_fn_mk]
  exact ⟨by nlinarith, h1⟩

/-- Encoded-length bound for `encIssuerSpendPhase`. -/
private theorem length_encIssuerSpendPhase_le (ph : IssuerSpendPhase) :
    (encIssuerSpendPhase ph).length ≤ 16 * isBits ph ∧ 1 ≤ isBits ph := by
  refine ⟨?_, Nat.le_add_right 1 _⟩
  rcases ph with ⟨_, ⟨_, _, _, _, _⟩⟩ | ⟨⟨_, _, _, _, _⟩⟩ | ⟨⟨_, _, _, _, _⟩⟩ | (_ | _) <;>
    enc_len [encIssuerSpendPhase, encIssuerSpendPhaseSum, issuerSpendPhaseEquiv,
      encIssuerSpendData_apply, isBits, Option.elim_none, Option.elim_some,
      Function.Embedding.trans_apply, Equiv.coe_toEmbedding, Equiv.coe_fn_mk]

/-- Encoded-length bound for the per-party wallet table. -/
private theorem length_encWallets_le {n : ℕ} (w : Fin (n + 1) → List VOLEACTNote) :
    (encFinFn (n + 1) (encList encVOLEACTNote) w).length ≤
      34 * (∑ i : Fin (n + 1), ((w i).map noteBits).sum) + (n + 1) := by
  rw [length_encFinFn, Finset.mul_sum]
  calc ∑ i : Fin (n + 1), (2 * (encList encVOLEACTNote (w i)).length + 1)
      ≤ ∑ i : Fin (n + 1), (34 * ((w i).map noteBits).sum + 1) :=
        Finset.sum_le_sum fun i _ => by
          have hi := length_encList_le_sum encVOLEACTNote noteBits 8 (w i) fun _ _ =>
            ⟨by enc_len [encVOLEACTNote_apply, noteBits], Nat.le_add_right 1 _⟩
          omega
    _ = _ := by simp [Finset.sum_add_distrib]

/-- Linear encoded-state length bound for `encVOLEACTState cfg n certA`. -/
theorem length_encVOLEACTState_le {cfg : VOLEACTConfig} {n : ℕ} (certA : AnonCert cfg n)
    (s : VOLEACTState n) :
    (encVOLEACTState cfg n certA s).length ≤
      (16 * n + 4 * Nat.card (Finset (Fin (n + 1))) + 128) *
        (voleACTStateBits s + (anonEnc certA s.anon).length + 1) := by
  have hcor := (length_encFinite_lt s.corrupt).le
  have hpk := length_encOption_le encBits (o := s.issuerPK)
    (b := s.issuerPK.elim 0 List.length) fun _ ha => by simp [ha]
  have hsk := length_encOption_le encBits (o := s.issuerSK)
    (b := s.issuerSK.elim 0 List.length) fun _ ha => by simp [ha]
  have hci := length_encList_le_sum (encClientIssueEntry n) ciBits (2 * n + 20) s.clientIssues
    fun e _ => length_encClientIssueEntry_le e
  have hii := length_encList_le_sum (encIssuerIssueEntry n) iiBits (2 * n + 20) s.issuerIssues
    fun e _ => length_encIssuerIssueEntry_le e
  have hcs := length_encList_le_sum (encClientSpendEntry n) csBits (2 * n + 20) s.clientSpends
    fun e _ => length_encClientSpendEntry_le e
  have his := length_encList_le_sum encIssuerSpendPhase isBits 16 s.issuerSpends
    fun ph _ => length_encIssuerSpendPhase_le ph
  have hseen := length_encList_le_sum encNat (fun h => 1 + (encNat h).length) 1 s.seenAnonHandles
    fun _ _ => ⟨by omega, by omega⟩
  have hsr := length_encList_le_sum encSpentRecord srBits 10 s.spentLedger fun _ _ =>
    ⟨by enc_len [encSpentRecord_apply, srBits], Nat.le_add_right 1 _⟩
  have hrs := length_encList_le_sum encRejectedSpend rsBits 8 s.rejectedSpends fun _ _ =>
    ⟨by enc_len [encRejectedSpend_apply, rsBits], Nat.le_add_right 1 _⟩
  have hwal := length_encWallets_le s.wallets
  have hst : (encVOLEACTState cfg n certA s).length =
      2 * s.secParam + 2 * (encFinite (Finset (Fin (n + 1))) s.corrupt).length +
      2 * s.ck.length + 2 * (encOption encBits s.issuerPK).length +
      2 * (encOption encBits s.issuerSK).length + 2 * (anonEnc certA s.anon).length +
      2 * (encList (encClientIssueEntry n) s.clientIssues).length +
      2 * (encList (encIssuerIssueEntry n) s.issuerIssues).length +
      2 * (encList (encClientSpendEntry n) s.clientSpends).length +
      2 * (encList encIssuerSpendPhase s.issuerSpends).length +
      2 * (encList encNat s.seenAnonHandles).length +
      2 * (encFinFn (n + 1) (encList encVOLEACTNote) s.wallets).length +
      2 * (encList encSpentRecord s.spentLedger).length +
      (encList encRejectedSpend s.rejectedSpends).length + 13 := by
    enc_len [encVOLEACTState_apply]
  set K := 16 * n + 4 * Nat.card (Finset (Fin (n + 1))) + 128
  have h2 : ∀ {x y : ℕ}, x ≤ (2 * (2 * n + 20) + 1) * y → 2 * x ≤ K * y := fun hx =>
    (Nat.mul_le_mul_left 2 hx).trans
      ((Nat.mul_assoc _ _ _).symm.le.trans (Nat.mul_le_mul_right _ (by omega)))
  have hci' := h2 hci
  have hii' := h2 hii
  have hcs' := h2 hcs
  set R := s.secParam + s.ck.length + s.issuerPK.elim 0 List.length +
    s.issuerSK.elim 0 List.length + (s.issuerSpends.map isBits).sum +
    (s.seenAnonHandles.map fun h => 1 + (encNat h).length).sum +
    (∑ i : Fin (n + 1), ((s.wallets i).map noteBits).sum) +
    (s.spentLedger.map srBits).sum + (s.rejectedSpends.map rsBits).sum +
    (anonEnc certA s.anon).length
  have hR : 68 * R ≤ K * R := Nat.mul_le_mul_right R (by omega)
  have htot : voleACTStateBits s + (anonEnc certA s.anon).length + 1 =
      (s.clientIssues.map ciBits).sum + (s.issuerIssues.map iiBits).sum +
      (s.clientSpends.map csBits).sum + R + 1 := by
    dsimp only [voleACTStateBits, R]
    omega
  rw [htot]
  simp only [Nat.mul_add, Nat.mul_one]
  omega

/-! ### 4. Scoped `fun_prop` port, phase, wallet, and extractor rules -/

/-- Forward transport of an equivalence-encoded value is polynomial-time. -/
@[scoped fun_prop]
theorem computable_equiv_trans_to {α β γ : Type} {encIn : γ ↪ List Bool}
    {e : α ≃ β} {encB : β ↪ List Bool} {f : γ → α}
    (hf : ComputableInPolyTime f encIn (e.toEmbedding.trans encB)) :
    ComputableInPolyTime (fun x => e (f x)) encIn encB :=
  hf.of_enc_eq fun _ => rfl

/-- Inverse transport into an equivalence-encoded value is polynomial-time. -/
@[scoped fun_prop]
theorem computable_equiv_trans_symm {α β γ : Type} {encIn : γ ↪ List Bool}
    {e : α ≃ β} {encB : β ↪ List Bool} {f : γ → β}
    (hf : ComputableInPolyTime f encIn encB) :
    ComputableInPolyTime (fun x => e.symm (f x)) encIn (e.toEmbedding.trans encB) :=
  hf.of_enc_eq fun _ => by simp

/-- Constructing `AnonInput` via `anonInputEquiv.symm` is polynomial-time. -/
@[scoped fun_prop]
theorem computable_anonIn_symm {γ : Type} {encIn : γ ↪ List Bool}
    {f : γ → List Bool ⊕ ℕ ⊕ Unit ⊕ (ℕ × List Bool)}
    (hf : ComputableInPolyTime f encIn
      (encSum encBits (encSum encNat (encSum encUnit (encProd encNat encBits))))) :
    ComputableInPolyTime (fun x => anonInputEquiv.symm (f x)) encIn anonInputPort.query :=
  computable_equiv_trans_symm hf

/-- Projecting `AnonOutput` via `anonOutputEquiv` is polynomial-time. -/
@[scoped fun_prop]
theorem computable_anonOut_to {γ : Type} {encIn : γ ↪ List Bool}
    {f : γ → AnonOutput} (hf : ComputableInPolyTime f encIn anonInputPort.reply) :
    ComputableInPolyTime (fun x => anonOutputEquiv (f x)) encIn
      (encSum encNat (encSum (encProd encNat encBits) encBits)) :=
  computable_equiv_trans_to hf

/-- Constructing `NIZKInput` via `nizkInputEquiv.symm` is polynomial-time. -/
@[scoped fun_prop]
theorem computable_nizkIn_symm {γ : Type} {encIn : γ ↪ List Bool}
    {f : γ → (List Bool × List Bool) ⊕ ℕ ⊕ (List Bool × List Bool) ⊕ ℕ}
    (hf : ComputableInPolyTime f encIn
      (encSum (encProd encBits encBits)
        (encSum encNat (encSum (encProd encBits encBits) encNat)))) :
    ComputableInPolyTime (fun x => nizkInputEquiv.symm (f x)) encIn nizkInputPort.query :=
  computable_equiv_trans_symm hf

/-- Projecting `NIZKOutput` via `nizkOutputEquiv` is polynomial-time. -/
@[scoped fun_prop]
theorem computable_nizkOut_to {γ : Type} {encIn : γ ↪ List Bool}
    {f : γ → NIZKOutput} (hf : ComputableInPolyTime f encIn nizkInputPort.reply) :
    ComputableInPolyTime (fun x => nizkOutputEquiv (f x)) encIn
      (encSum encNat (encSum encBits (encSum encNat encBool))) :=
  computable_equiv_trans_to hf

/-- Constructing `ACTOutput n` via `(actOutputEquiv n).symm` is polynomial-time (with
`encACTOutSum n` unfolded for `fun_prop`). -/
@[scoped fun_prop]
theorem computable_actOut_symm {γ : Type} {encIn : γ ↪ List Bool} {n : ℕ}
    {f : γ → ACTOutSum n}
    (hf : ComputableInPolyTime f encIn
      (encSum encNat (encSum (encSilentOption encNat) (encSum encNat
        (encSum (encSilentOption encACTSpendResult)
          (encSum (encProd encNat (encProd (encFinEnum (Fin (n + 1))) (encProd encBits encNat)))
            (encProd encNat (encProd encBits encNat)))))))) :
    ComputableInPolyTime (fun x => (actOutputEquiv n).symm (f x)) encIn (actInputPort n).reply :=
  computable_equiv_trans_symm hf

/-- Constructing `ACTNetR n` via `(actNetREquiv n).symm` is polynomial-time. -/
@[scoped fun_prop]
theorem computable_actNetR_symm {γ : Type} {encIn : γ ↪ List Bool} {n : ℕ}
    {f : γ → ACTNetRSum n} (hf : ComputableInPolyTime f encIn (encACTNetRSum n)) :
    ComputableInPolyTime (fun x => (actNetREquiv n).symm (f x)) encIn (actNetPort n).reply :=
  computable_equiv_trans_symm hf

/-- Projecting `ClientIssuePhase` via `clientIssuePhaseEquiv` is polynomial-time. -/
@[scoped fun_prop]
theorem computable_clientIssuePhase_to {γ : Type} {encIn : γ ↪ List Bool}
    {f : γ → ClientIssuePhase} (hf : ComputableInPolyTime f encIn encClientIssuePhase) :
    ComputableInPolyTime (fun x => clientIssuePhaseEquiv (f x)) encIn
      (encSum (encProd encNat encClientIssueCore)
        (encSum (encProd encClientIssueCore encBits)
          (encSum encClientIssueCore (encSilentOption encNat)))) :=
  computable_equiv_trans_to hf

/-- Constructing `ClientIssuePhase` via `clientIssuePhaseEquiv.symm` is polynomial-time. -/
@[scoped fun_prop]
theorem computable_clientIssuePhase_symm {γ : Type} {encIn : γ ↪ List Bool}
    {f : γ → ClientIssuePhaseSum}
    (hf : ComputableInPolyTime f encIn
      (encSum (encProd encNat encClientIssueCore)
        (encSum (encProd encClientIssueCore encBits)
          (encSum encClientIssueCore (encSilentOption encNat))))) :
    ComputableInPolyTime (fun x => clientIssuePhaseEquiv.symm (f x)) encIn encClientIssuePhase :=
  computable_equiv_trans_symm hf

/-- Projecting `IssuerIssuePhase` via `issuerIssuePhaseEquiv` is polynomial-time. -/
@[scoped fun_prop]
theorem computable_issuerIssuePhase_to {γ : Type} {encIn : γ ↪ List Bool}
    {f : γ → IssuerIssuePhase} (hf : ComputableInPolyTime f encIn encIssuerIssuePhase) :
    ComputableInPolyTime (fun x => issuerIssuePhaseEquiv (f x)) encIn
      (encSum encNat (encSum encUnit (encSilentOption encBits))) :=
  computable_equiv_trans_to hf

/-- Constructing `IssuerIssuePhase` via `issuerIssuePhaseEquiv.symm` is polynomial-time. -/
@[scoped fun_prop]
theorem computable_issuerIssuePhase_symm {γ : Type} {encIn : γ ↪ List Bool}
    {f : γ → IssuerIssuePhaseSum}
    (hf : ComputableInPolyTime f encIn
      (encSum encNat (encSum encUnit (encSilentOption encBits)))) :
    ComputableInPolyTime (fun x => issuerIssuePhaseEquiv.symm (f x)) encIn encIssuerIssuePhase :=
  computable_equiv_trans_symm hf

/-- Projecting `ClientSpendPhase` via `clientSpendPhaseEquiv` is polynomial-time. -/
@[scoped fun_prop]
theorem computable_clientSpendPhase_to {γ : Type} {encIn : γ ↪ List Bool}
    {f : γ → ClientSpendPhase} (hf : ComputableInPolyTime f encIn encClientSpendPhase) :
    ComputableInPolyTime (fun x => clientSpendPhaseEquiv (f x)) encIn
      (encSum (encProd encNat (encProd encBits encClientSpendCore))
        (encSum (encProd encNat encClientSpendCore) (encSilentOption encACTSpendResult))) :=
  computable_equiv_trans_to hf

/-- Constructing `ClientSpendPhase` via `clientSpendPhaseEquiv.symm` is polynomial-time. -/
@[scoped fun_prop]
theorem computable_clientSpendPhase_symm {γ : Type} {encIn : γ ↪ List Bool}
    {f : γ → ClientSpendPhaseSum}
    (hf : ComputableInPolyTime f encIn
      (encSum (encProd encNat (encProd encBits encClientSpendCore))
        (encSum (encProd encNat encClientSpendCore) (encSilentOption encACTSpendResult)))) :
    ComputableInPolyTime (fun x => clientSpendPhaseEquiv.symm (f x)) encIn encClientSpendPhase :=
  computable_equiv_trans_symm hf

/-- Projecting `IssuerSpendPhase` via `issuerSpendPhaseEquiv` is polynomial-time. -/
@[scoped fun_prop]
theorem computable_issuerSpendPhase_to {γ : Type} {encIn : γ ↪ List Bool}
    {f : γ → IssuerSpendPhase} (hf : ComputableInPolyTime f encIn encIssuerSpendPhase) :
    ComputableInPolyTime (fun x => issuerSpendPhaseEquiv (f x)) encIn
      (encSum (encProd encNat encIssuerSpendData)
        (encSum encIssuerSpendData (encSum encIssuerSpendData (encSilentOption encNat)))) :=
  computable_equiv_trans_to hf

/-- Constructing `IssuerSpendPhase` via `issuerSpendPhaseEquiv.symm` is polynomial-time. -/
@[scoped fun_prop]
theorem computable_issuerSpendPhase_symm {γ : Type} {encIn : γ ↪ List Bool}
    {f : γ → IssuerSpendPhaseSum}
    (hf : ComputableInPolyTime f encIn
      (encSum (encProd encNat encIssuerSpendData)
        (encSum encIssuerSpendData (encSum encIssuerSpendData (encSilentOption encNat))))) :
    ComputableInPolyTime (fun x => issuerSpendPhaseEquiv.symm (f x)) encIn encIssuerSpendPhase :=
  computable_equiv_trans_symm hf

/-- Constructing `ClientIssuePhase.finalized` is polynomial-time. -/
@[scoped fun_prop]
theorem computable_clientIssuePhase_finalized {γ : Type} {encIn : γ ↪ List Bool}
    {f : γ → Option ℕ} (hf : ComputableInPolyTime f encIn (encSilentOption encNat)) :
    ComputableInPolyTime (fun x => ClientIssuePhase.finalized (f x)) encIn encClientIssuePhase :=
  (computable_clientIssuePhase_symm (f := fun x => .inr (.inr (.inr (f x))))
    (by realize_ppt)).of_enc_eq fun _ => rfl

/-- Constructing `IssuerSpendPhase.decided` is polynomial-time. -/
@[scoped fun_prop]
theorem computable_issuerSpendPhase_decided {γ : Type} {encIn : γ ↪ List Bool}
    {f : γ → Option ℕ} (hf : ComputableInPolyTime f encIn (encSilentOption encNat)) :
    ComputableInPolyTime (fun x => IssuerSpendPhase.decided (f x)) encIn encIssuerSpendPhase :=
  (computable_issuerSpendPhase_symm (f := fun x => .inr (.inr (.inr (f x))))
    (by realize_ppt)).of_enc_eq fun _ => rfl

/-- Named lookup of party `i`'s wallet in `s` (gives `fun_prop` a constant head). -/
@[expose] def walletOf {n : ℕ} (s : VOLEACTState n) (i : Fin (n + 1)) : List VOLEACTNote :=
  s.wallets i

/-- `walletOf` is polynomial-time. -/
@[scoped fun_prop]
theorem computable_walletOf {γ : Type} {encIn : γ ↪ List Bool}
    {cfg : VOLEACTConfig} {n : ℕ} {certA : AnonCert cfg n}
    {s : γ → VOLEACTState n} {i : γ → Fin (n + 1)}
    (hs : ComputableInPolyTime s encIn (encVOLEACTState cfg n certA))
    (hi : ComputableInPolyTime i encIn (encFinEnum (Fin (n + 1)))) :
    ComputableInPolyTime (fun x => walletOf (s x) (i x)) encIn (encList encVOLEACTNote) :=
  ComputableInPolyTime.finFn_apply' (values := fun x => (s x).wallets) (by realize_ppt) hi

/-- Serializing `encSpendRepWire` to raw bits is polynomial-time. -/
@[scoped fun_prop]
theorem computable_encSpendRepWire {γ : Type} {encIn : γ ↪ List Bool}
    {f : γ → Option (ℕ × List Bool)} (hf : ComputableInPolyTime f encIn encSpendRepWire) :
    ComputableInPolyTime (fun x => encSpendRepWire (f x)) encIn encBits :=
  hf.encoding_comp

/-- Serializing `encSpendReqWire` to raw bits is polynomial-time. -/
@[scoped fun_prop]
theorem computable_encSpendReqWire {γ : Type} {encIn : γ ↪ List Bool}
    {f : γ → SpendReqWire} (hf : ComputableInPolyTime f encIn encSpendReqWire) :
    ComputableInPolyTime (fun x => encSpendReqWire (f x)) encIn encBits :=
  hf.encoding_comp

/-- Serializing `encActNIZKStmt` to raw bits is polynomial-time. -/
@[scoped fun_prop]
theorem computable_encActNIZKStmt {γ : Type} {encIn : γ ↪ List Bool}
    {f : γ → List Bool × ProofStatement (List Bool) (List Bool) (List Bool) (List Bool)}
    (hf : ComputableInPolyTime f encIn encActNIZKStmt) :
    ComputableInPolyTime (fun x => encActNIZKStmt (f x)) encIn encBits :=
  hf.encoding_comp

/-- Serializing `encProofWitness` to raw bits is polynomial-time. -/
@[scoped fun_prop]
theorem computable_encProofWitness {γ : Type} {encIn : γ ↪ List Bool}
    {f : γ → ProofWitness (List Bool) (List Bool) (List Bool)}
    (hf : ComputableInPolyTime f encIn encProofWitness) :
    ComputableInPolyTime (fun x => encProofWitness (f x)) encIn encBits :=
  hf.encoding_comp

/-- Serializing `encCommitMsg` to raw bits is polynomial-time. -/
@[scoped fun_prop]
theorem computable_encCommitMsg {γ : Type} {encIn : γ ↪ List Bool}
    {f : γ → CommitMsg (List Bool) (List Bool)} (hf : ComputableInPolyTime f encIn encCommitMsg) :
    ComputableInPolyTime (fun x => encCommitMsg (f x)) encIn encBits :=
  hf.encoding_comp

/-- Extract `some h` from `some (.proveHandle h)`. -/
@[expose] def nizkProveHandle? (o : Option NIZKOutput) : Option ℕ :=
  o.bind fun x => Sum.elim some (fun _ => none) (nizkOutputEquiv x)

/-- Extract `some π` from `some (.proof π)`. -/
@[expose] def nizkProof? (o : Option NIZKOutput) : Option (List Bool) :=
  o.bind fun x => Sum.elim (fun _ => none) (Sum.elim some (fun _ => none)) (nizkOutputEquiv x)

/-- Extract `some h` from `some (.verifyHandle h)`. -/
@[expose] def nizkVerifyHandle? (o : Option NIZKOutput) : Option ℕ :=
  o.bind fun x => Sum.elim (fun _ => none)
    (Sum.elim (fun _ => none) (Sum.elim some (fun _ => none))) (nizkOutputEquiv x)

/-- Extract `some ok` from `some (.verified ok)`. -/
@[expose] def nizkVerified? (o : Option NIZKOutput) : Option Bool :=
  o.bind fun x => Sum.elim (fun _ => none)
    (Sum.elim (fun _ => none) (Sum.elim (fun _ => none) some)) (nizkOutputEquiv x)

/-- `nizkProveHandle?` is polynomial-time. -/
@[scoped fun_prop]
theorem computable_nizkProveHandle? {γ : Type} {encIn : γ ↪ List Bool}
    {f : γ → Option NIZKOutput}
    (hf : ComputableInPolyTime f encIn (encSilentOption nizkInputPort.reply)) :
    ComputableInPolyTime (fun x => nizkProveHandle? (f x)) encIn (encSilentOption encNat) := by
  realize_ppt [nizkProveHandle?]

/-- `nizkProof?` is polynomial-time. -/
@[scoped fun_prop]
theorem computable_nizkProof? {γ : Type} {encIn : γ ↪ List Bool}
    {f : γ → Option NIZKOutput}
    (hf : ComputableInPolyTime f encIn (encSilentOption nizkInputPort.reply)) :
    ComputableInPolyTime (fun x => nizkProof? (f x)) encIn (encSilentOption encBits) := by
  realize_ppt [nizkProof?]

/-- `nizkVerifyHandle?` is polynomial-time. -/
@[scoped fun_prop]
theorem computable_nizkVerifyHandle? {γ : Type} {encIn : γ ↪ List Bool}
    {f : γ → Option NIZKOutput}
    (hf : ComputableInPolyTime f encIn (encSilentOption nizkInputPort.reply)) :
    ComputableInPolyTime (fun x => nizkVerifyHandle? (f x)) encIn (encSilentOption encNat) := by
  realize_ppt [nizkVerifyHandle?]

/-- `nizkVerified?` is polynomial-time. -/
@[scoped fun_prop]
theorem computable_nizkVerified? {γ : Type} {encIn : γ ↪ List Bool}
    {f : γ → Option NIZKOutput}
    (hf : ComputableInPolyTime f encIn (encSilentOption nizkInputPort.reply)) :
    ComputableInPolyTime (fun x => nizkVerified? (f x)) encIn (encSilentOption encBool) := by
  realize_ppt [nizkVerified?]

/-- `IssuerSpendPhase.openData?` is polynomial-time. -/
@[scoped fun_prop]
theorem computable_openData? {γ : Type} {encIn : γ ↪ List Bool}
    {f : γ → IssuerSpendPhase} (hf : ComputableInPolyTime f encIn encIssuerSpendPhase) :
    ComputableInPolyTime (fun x => (f x).openData?) encIn
      (encSilentOption encIssuerSpendData) :=
  (show ComputableInPolyTime (fun x =>
      Sum.elim (fun p => some p.2)
        (Sum.elim some (Sum.elim some (fun _ => none))) (issuerSpendPhaseEquiv (f x)))
      encIn (encSilentOption encIssuerSpendData) by realize_ppt).of_enc_eq fun x => by
    cases f x <;> rfl

/-! ### 5. Embedded `fanon` transitions, `resolve*`, `promoteQueuedNullifier`, and settlements -/

private theorem computable_wordStep_pure {Q R S : Type} (port : WordPort Q R)
    (codec : WordCodec S) (f : Q → S → R × S)
    (h : IsPPTOn (encProd encBits encBits) (encProd encBits encBits)
      (IdealFunctionality.wordStep port codec fun q s => pure (f q s))) :
    ComputableInPolyTime (fun p : Q × S => f p.1 p.2)
      (encProd port.query codec.enc) (encProd port.reply codec.enc) := by
  have hpure : IsPPTOn (encProd encBits encBits) (encProd encBits encBits)
      (fun p => pure (let r := f (port.queryDecoder.decode p.1) (codec.decode p.2)
        (port.reply r.1, codec.enc r.2))) :=
    h.congr fun _ => by simp [IdealFunctionality.wordStep, StateT.run]
  have hw := computable_of_isPPTOn_pure hpure
  have hprep : ComputableInPolyTime (fun p : Q × S => (port.query p.1, codec.enc p.2))
      (encProd port.query codec.enc) (encProd encBits encBits) := .of_eq fun _ => rfl
  refine (hw.comp hprep).of_enc_eq fun ⟨q, s⟩ => ?_
  simp [Function.comp_apply, port.queryDecoder.decode_enc, codec.decode_enc]

/-- Initializing `AnonState n` at `κ` is polynomial-time under `anonEnc certA`. -/
theorem computable_fanonInit {cfg : VOLEACTConfig} {n : ℕ} (certA : AnonCert cfg n) :
    ComputableInPolyTime (fun κ : ℕ => ({ secParam := κ } : AnonState n))
      encUnary (anonEnc certA) := by
  have hpure : IsPPTOn (encProd encUnary (encFinite (Finset (Fin (n + 1))))) encBits
      (fun p => pure (anonEnc certA { secParam := p.1 })) :=
    certA.init.congr fun _ => by
      simp only [fanon, anonEnc, ProbComp.eval_map, ProbComp.eval_pure, PMF.pure_map]
      rfl
  exact ((computable_of_isPPTOn_pure hpure).comp
    (ComputableInPolyTime.id'.prod (.const ∅))).of_enc_eq fun _ => rfl

/-- Curried `fun_prop` certificate for `fanonOnInput` under `anonEnc certA`. -/
@[scoped fun_prop]
theorem computable_fanonIn {γ : Type} {encIn : γ ↪ List Bool}
    {cfg : VOLEACTConfig} {n : ℕ} {certA : AnonCert cfg n}
    {i : γ → Fin (n + 1)} {x : γ → AnonInput} {a : γ → AnonState n}
    (hi : ComputableInPolyTime i encIn (encFinEnum (Fin (n + 1))))
    (hx : ComputableInPolyTime x encIn anonInputPort.query)
    (ha : ComputableInPolyTime a encIn (anonEnc certA)) :
    ComputableInPolyTime
      (fun z => fanonOnInput (actAnonReqDom cfg) (actAnonRepDom cfg) (i z) (x z) (a z))
      encIn (encProd (encSilentOption anonInputPort.reply) (anonEnc certA)) :=
  (computable_wordStep_pure (anonPartyPort n) certA.stateCodec
    (fun q s => fanonOnInput (actAnonReqDom cfg) (actAnonRepDom cfg) q.1 q.2 s)
    certA.onInput).comp
    (by realize_ppt : ComputableInPolyTime (fun z => ((i z, x z), a z)) encIn
      (encProd (encProd (encFinEnum (Fin (n + 1))) anonInputPort.query) (anonEnc certA)))

/-- Curried `fun_prop` certificate for `fanonOnBackdoor` under `anonEnc certA`. -/
@[scoped fun_prop]
theorem computable_fanonBack {γ : Type} {encIn : γ ↪ List Bool}
    {cfg : VOLEACTConfig} {n : ℕ} {certA : AnonCert cfg n}
    {q : γ → AnonBackQ} {a : γ → AnonState n}
    (hq : ComputableInPolyTime q encIn anonBackPort.query)
    (ha : ComputableInPolyTime a encIn (anonEnc certA)) :
    ComputableInPolyTime (fun z => fanonOnBackdoor (q z) (a z))
      encIn (encProd anonBackPort.reply (anonEnc certA)) :=
  (computable_wordStep_pure anonBackPort certA.stateCodec fanonOnBackdoor
    certA.onBackdoor).comp (hq.prod ha)

/-- Updated `AnonState n` after issuer `0` sends `repWord` on handle `hAnon`. -/
@[expose] def anonSendReply (cfg : VOLEACTConfig) {n : ℕ} (hAnon : ℕ) (repWord : List Bool)
    (a : AnonState n) : AnonState n :=
  (fanonOnInput (actAnonReqDom cfg) (actAnonRepDom cfg) 0 (.sendReply hAnon repWord) a).2

/-- `anonSendReply` is polynomial-time under `anonEnc certA`. -/
@[scoped fun_prop]
theorem computable_anonSendReply {γ : Type} {encIn : γ ↪ List Bool}
    {cfg : VOLEACTConfig} {n : ℕ} {certA : AnonCert cfg n}
    {h : γ → ℕ} {rep : γ → List Bool} {a : γ → AnonState n}
    (hh : ComputableInPolyTime h encIn encNat)
    (hr : ComputableInPolyTime rep encIn encBits)
    (ha : ComputableInPolyTime a encIn (anonEnc certA)) :
    ComputableInPolyTime (fun z => anonSendReply cfg (h z) (rep z) (a z))
      encIn (anonEnc certA) :=
  (show ComputableInPolyTime (fun z =>
      (fanonOnInput (actAnonReqDom cfg) (actAnonRepDom cfg) 0
        (anonInputEquiv.symm (.inr (.inr (.inr (h z, rep z))))) (a z)).2)
      encIn (anonEnc certA) by realize_ppt).of_enc_eq fun _ => rfl

/-- Single-step `certA.growth` bound for `anonSendReply`. -/
private theorem anonSendReply_enc_le {cfg : VOLEACTConfig} {n : ℕ} (certA : AnonCert cfg n)
    (hAnon : ℕ) (repWord : List Bool) (a : AnonState n) :
    (anonEnc certA (anonSendReply cfg hAnon repWord a)).length ≤
      (anonEnc certA a).length +
        certA.growth ((anonPartyPort n).query (0, .sendReply hAnon repWord)) := by
  have hp := certA.preserve_onInput
    ((anonPartyPort n).query (0, .sendReply hAnon repWord)) a
  dsimp only at hp
  rw [(anonPartyPort n).queryDecoder.decode_enc] at hp
  exact hp (fanonOnInput (actAnonReqDom cfg) (actAnonRepDom cfg) 0 (.sendReply hAnon repWord) a)
    (by
      simp only [fanon, StateT.run, ProbComp.eval_pure, PMF.support_pure]
      exact Set.mem_singleton_self _)

/-- Encoded query-length bound for an issuer `sendReply` on `anonPartyPort n`. -/
theorem length_anonPartyPort_sendReply_le (n hAnon : ℕ) (repWord : List Bool) :
    ((anonPartyPort n).query (0, .sendReply hAnon repWord)).length ≤
      2 * n + 2 * (encNat hAnon).length + repWord.length + 5 := by
  have h0 := length_fin_le (0 : Fin (n + 1))
  enc_len [anonPartyPort, WordPort.party, anonInputPort, WordPort.ofEquiv, WordPort.ofDecoder,
    anonInputEquiv, Function.Embedding.trans_apply, Equiv.coe_toEmbedding, Equiv.coe_fn_mk]

private theorem fanonCanSendReply_eq_ne (cfg : VOLEACTConfig) {n : ℕ} (hAnon : ℕ)
    (repWord : List Bool) (a : AnonState n) :
    fanonCanSendReply cfg hAnon repWord a = !decide (anonSendReply cfg hAnon repWord a = a) := by
  dsimp only [fanonCanSendReply, anonSendReply, fanonOnInput]
  simp only [↓reduceIte]
  cases actAnonRepDom cfg a.secParam repWord
  · simp
  · simp only [Bool.true_and, ↓reduceIte]
    cases hget : a.entries[hAnon]? with
    | none => simp
    | some e =>
      by_cases hok : (e.reqDelivered && !e.reply.isSome) = true
      · simp only [hok, ↓reduceIte]
        have hne : { a with entries := a.entries.set hAnon { e with reply := some repWord } } ≠ a :=
          fun heq => by
            have hlt := (List.getElem?_eq_some_iff.mp hget).1
            have h1 := congrArg (fun s : AnonState n => s.entries[hAnon]?) heq
            simp only [List.getElem?_set_self hlt, hget, Option.some.injEq] at h1
            simp only [Bool.and_eq_true, Bool.not_eq_true', Option.isSome_eq_false_iff,
              Option.isNone_iff_eq_none] at hok
            have h2 := congrArg AnonEntry.reply h1
            simp [hok.2] at h2
        simp [hne]
      · have hf : (e.reqDelivered && !e.reply.isSome) = false := Bool.eq_false_iff.mpr hok
        simp only [hf, Bool.false_eq_true, ↓reduceIte, decide_true, Bool.not_true]

/-- `fanonCanSendReply` is polynomial-time under `anonEnc certA` (via state-change comparison). -/
@[scoped fun_prop]
theorem computable_fanonCanSendReply {γ : Type} {encIn : γ ↪ List Bool}
    {cfg : VOLEACTConfig} {n : ℕ} {certA : AnonCert cfg n}
    {h : γ → ℕ} {rep : γ → List Bool} {a : γ → AnonState n}
    (hh : ComputableInPolyTime h encIn encNat)
    (hr : ComputableInPolyTime rep encIn encBits)
    (ha : ComputableInPolyTime a encIn (anonEnc certA)) :
    ComputableInPolyTime (fun z => fanonCanSendReply cfg (h z) (rep z) (a z)) encIn encBool :=
  (show ComputableInPolyTime (fun z => !decide (anonSendReply cfg (h z) (rep z) (a z) = a z))
      encIn encBool by realize_ppt).of_enc_eq fun z =>
    congrArg encBool (fanonCanSendReply_eq_ne cfg (h z) (rep z) (a z))

/-- Shared `fanon`-state fold step for `resolveSpentEntries` and `resolveRejectedEntries`. -/
@[expose] def resolveOpenFold (cfg : VOLEACTConfig) {n : ℕ} {π : Type}
    (matchFn : π → IssuerSpendData → Option (Option (ℕ × List Bool)))
    (par : π) (a : AnonState n) (ph : IssuerSpendPhase) : AnonState n :=
  ph.openData?.elim a fun d =>
    (matchFn par d).elim a fun rep? => anonSendReply cfg d.hAnon (encSpendRepWire rep?) a

/-- Shared phase-list map step for `resolveSpentEntries` and `resolveRejectedEntries`. -/
@[expose] def resolveOpenMap {π : Type}
    (matchFn : π → IssuerSpendData → Option (Option (ℕ × List Bool)))
    (par : π) (ph : IssuerSpendPhase) : IssuerSpendPhase :=
  ph.openData?.elim ph fun d =>
    (matchFn par d).elim ph fun rep? =>
      IssuerSpendPhase.decided (rep?.elim none fun p => some p.1)

private theorem length_encIssuerSpendData_le_phase {ph : IssuerSpendPhase} {d : IssuerSpendData}
    (h : ph.openData? = some d) :
    (encIssuerSpendData d).length ≤ (encIssuerSpendPhase ph).length := by
  cases ph with
  | verifying _ _ | queued _ | pending _ =>
    simp only [IssuerSpendPhase.openData?, Option.some.injEq] at h
    subst h
    enc_len [encIssuerSpendPhase, encIssuerSpendPhaseSum, issuerSpendPhaseEquiv,
      Function.Embedding.trans_apply, Equiv.coe_toEmbedding, Equiv.coe_fn_mk]
  | decided _ => cases h

private theorem resolveOpenFold_enc_le {cfg : VOLEACTConfig} {n : ℕ} {π : Type}
    (certA : AnonCert cfg n) {encP : π ↪ List Bool}
    {matchFn : π → IssuerSpendData → Option (Option (ℕ × List Bool))}
    {cG dG cM dM M : ℕ}
    (hG : ∀ w, certA.growth w ≤ cG * (w.length + 1) ^ dG)
    (hM : ∀ p : π × IssuerSpendData,
      (encSilentOption encSpendRepWire (matchFn p.1 p.2)).length ≤
        cM * ((encProd encP encIssuerSpendData p).length + 1) ^ dM)
    {par : π} {a : AnonState n} {ph : IssuerSpendPhase}
    (hpar : (encP par).length ≤ M) (hph : (encIssuerSpendPhase ph).length ≤ M) :
    (anonEnc certA (resolveOpenFold cfg matchFn par a ph)).length ≤
      (anonEnc certA a).length + cG * (2 * n + 2 * M + cM * (3 * M + 2) ^ dM + 6) ^ dG := by
  dsimp only [resolveOpenFold]
  cases hod : ph.openData? with
  | none => exact Nat.le_add_right _ _
  | some d =>
    dsimp only [Option.elim_some]
    cases hm : matchFn par d with
    | none => exact Nat.le_add_right _ _
    | some rep? =>
      have hd := (length_encIssuerSpendData_le_phase hod).trans hph
      have hh : (encNat d.hAnon).length ≤ (encIssuerSpendData d).length := by
        enc_len [encIssuerSpendData_apply]
      have h1 := hM (par, d)
      dsimp only at h1
      rw [hm] at h1
      have hrp : (encSpendRepWire rep?).length ≤ cM * (3 * M + 2) ^ dM :=
        (by enc_len : (encSpendRepWire rep?).length ≤
          (encSilentOption encSpendRepWire (some rep?)).length).trans
          (h1.trans (Nat.mul_le_mul_left cM (Nat.pow_le_pow_left (by enc_len) dM)))
      have hq := length_anonPartyPort_sendReply_le n d.hAnon (encSpendRepWire rep?)
      exact (anonSendReply_enc_le certA d.hAnon (encSpendRepWire rep?) a).trans
        (Nat.add_le_add_left ((hG _).trans
          (Nat.mul_le_mul_left cG (Nat.pow_le_pow_left (by omega) dG))) _)

private theorem computable_resolveOpen {cfg : VOLEACTConfig} {n : ℕ} {π : Type}
    (certA : AnonCert cfg n) {encP : π ↪ List Bool}
    {matchFn : π → IssuerSpendData → Option (Option (ℕ × List Bool))}
    (hmatch : ComputableInPolyTime (fun p : π × IssuerSpendData => matchFn p.1 p.2)
      (encProd encP encIssuerSpendData) (encSilentOption encSpendRepWire)) :
    ComputableInPolyTime
      (fun ⟨par, anon, l⟩ =>
        (l.foldl (resolveOpenFold cfg matchFn par) anon, l.map (resolveOpenMap matchFn par)))
      (encProd encP (encProd (anonEnc certA) (encList encIssuerSpendPhase)))
      (encProd (anonEnc certA) (encList encIssuerSpendPhase)) := by
  let encIn := encProd encP (encProd (anonEnc certA) (encList encIssuerSpendPhase))
  obtain ⟨cG, dG, hG⟩ := certA.growth_poly.exists_le
  obtain ⟨cM, dM, hM⟩ := hmatch.polyBounded_length.exists_le
  let stepB (m : ℕ) : ℕ := cG * (2 * n + 2 * m + cM * (3 * m + 2) ^ dM + 6) ^ dG
  have hfold := (ComputableInPolyTime.foldlWith_spec
    (encIn := encIn) (encP := encP) (encA := encIssuerSpendPhase)
    (encL := encList encIssuerSpendPhase) (encB := anonEnc certA)
    (par := fun ⟨par, _, _⟩ => par) (list := fun ⟨_, _, l⟩ => l) (init := fun ⟨_, a, _⟩ => a)
    (by realize_ppt [encIn]) (by realize_ppt [encIn]) (by realize_ppt [encIn])
    (show ComputableInPolyTime
        (fun p : (π × AnonState n) × IssuerSpendPhase =>
          resolveOpenFold cfg matchFn p.1.1 p.1.2 p.2)
        (encProd (encProd encP (anonEnc certA)) encIssuerSpendPhase) (anonEnc certA) by
      realize_ppt [resolveOpenFold])
    (fun ⟨par, anon, l⟩ consumed a =>
      (anonEnc certA a).length ≤
        (anonEnc certA anon).length + consumed.length * stepB (encIn (par, anon, l)).length)
    (fun ⟨_, _, _⟩ => by simp)
    (fun ⟨par, anon, l⟩ consumed a ph hpre hinv => by
      have hph : (encIssuerSpendPhase ph).length ≤ (encIn (par, anon, l)).length :=
        ((List.single_le_sum (fun _ _ => Nat.zero_le _) _
          (List.mem_map_of_mem (hpre.subset (by simp)))).trans
          (sum_length_le_length_encList _ l)).trans (by enc_len [encIn])
      have hgrow := resolveOpenFold_enc_le certA hG hM (par := par) (a := a)
        (by enc_len [encIn]) hph
      dsimp only [stepB] at hinv ⊢
      simp only [List.length_append, List.length_singleton, Nat.add_mul, one_mul]
      omega)
    (size := fun x => (encIn x).length + (encIn x).length * stepB (encIn x).length)
    (by growth_poly)
    (fun ⟨par, anon, l⟩ consumed a hpre hinv =>
      hinv.trans (Nat.add_le_add (by enc_len [encIn])
        (Nat.mul_le_mul_right _ (hpre.length_le.trans
          ((length_le_length_encList encIssuerSpendPhase l).trans (by enc_len [encIn]))))))).1
  exact (hfold.prod (show ComputableInPolyTime
      (fun x : π × AnonState n × List IssuerSpendPhase => x.2.2.map (resolveOpenMap matchFn x.1))
      encIn (encList encIssuerSpendPhase) by
    dsimp only [encSpendRepWire] at hmatch
    realize_ppt [encIn, resolveOpenMap])).of_enc_eq fun ⟨_, _, _⟩ => rfl

/-- Fold/map decomposition of `resolveSpentEntries`. -/
theorem resolveSpentEntries_eq (cfg : VOLEACTConfig) {n : ℕ} (rec : SpentRecord)
    (a : AnonState n) (l : List IssuerSpendPhase) :
    let m : SpentRecord → IssuerSpendData → Option (Option (ℕ × List Bool)) := fun r d =>
      if d.ctx == r.ctx && d.nf == r.nf then some (spentReplyFor r d.debit d.changeCom) else none
    resolveSpentEntries cfg rec a l =
      (l.foldl (resolveOpenFold cfg m rec) a, l.map (resolveOpenMap m rec)) := by
  intro m
  induction l generalizing a with
  | nil => rfl
  | cons ph rest ih =>
    simp only [resolveSpentEntries, List.foldl_cons, List.map_cons, resolveOpenFold, resolveOpenMap]
    cases ph.openData? with
    | none => simp only [Option.elim_none, ih]
    | some d =>
      by_cases hc : (d.ctx == rec.ctx && d.nf == rec.nf) = true
      · have hm : m rec d = some (spentReplyFor rec d.debit d.changeCom) := ite_eq_left hc
        simp only [hc, ↓reduceIte, Option.elim_some, hm, ih, anonSendReply]
        cases spentReplyFor rec d.debit d.changeCom <;> rfl
      · have hm : m rec d = none := ite_eq_right hc
        simp only [hc, Bool.false_eq_true, ↓reduceIte, Option.elim_some, hm, Option.elim_none, ih]

/-- Fold/map decomposition of `resolveRejectedEntries`. -/
theorem resolveRejectedEntries_eq (cfg : VOLEACTConfig) {n : ℕ} (rej : RejectedSpend)
    (a : AnonState n) (l : List IssuerSpendPhase) :
    let m : RejectedSpend → IssuerSpendData → Option (Option (ℕ × List Bool)) := fun r d =>
      if d.ctx == r.ctx && d.nf == r.nf && d.debit == r.debit && d.changeCom == r.changeCom then
        some none
      else none
    resolveRejectedEntries cfg rej a l =
      (l.foldl (resolveOpenFold cfg m rej) a, l.map (resolveOpenMap m rej)) := by
  intro m
  induction l generalizing a with
  | nil => rfl
  | cons ph rest ih =>
    simp only [resolveRejectedEntries, List.foldl_cons, List.map_cons, resolveOpenFold,
      resolveOpenMap]
    cases ph.openData? with
    | none => simp only [Option.elim_none, ih]
    | some d =>
      by_cases hc : (d.ctx == rej.ctx && d.nf == rej.nf && d.debit == rej.debit &&
          d.changeCom == rej.changeCom) = true
      · have hm : m rej d = some none := ite_eq_left hc
        simp only [hc, ↓reduceIte, Option.elim_some, hm, Option.elim_none, ih, anonSendReply]
      · have hm : m rej d = none := ite_eq_right hc
        simp only [hc, Bool.false_eq_true, ↓reduceIte, Option.elim_some, hm, Option.elim_none, ih]

/-- `spentReplyFor` is polynomial-time. -/
@[scoped fun_prop]
theorem computable_spentReplyFor {γ : Type} {encIn : γ ↪ List Bool}
    {r : γ → SpentRecord} {d : γ → ℕ} {c : γ → List Bool}
    (hr : ComputableInPolyTime r encIn encSpentRecord)
    (hd : ComputableInPolyTime d encIn encNat)
    (hc : ComputableInPolyTime c encIn encBits) :
    ComputableInPolyTime (fun x => spentReplyFor (r x) (d x) (c x)) encIn encSpendRepWire := by
  realize_ppt [spentReplyFor]

/-- `resolveSpentEntries` is polynomial-time under `anonEnc certA`. -/
@[scoped fun_prop]
theorem computable_resolveSpent {γ : Type} {encIn : γ ↪ List Bool}
    {cfg : VOLEACTConfig} {n : ℕ} {certA : AnonCert cfg n}
    {rec : γ → SpentRecord} {a : γ → AnonState n} {l : γ → List IssuerSpendPhase}
    (hr : ComputableInPolyTime rec encIn encSpentRecord)
    (ha : ComputableInPolyTime a encIn (anonEnc certA))
    (hl : ComputableInPolyTime l encIn (encList encIssuerSpendPhase)) :
    ComputableInPolyTime (fun z => resolveSpentEntries cfg (rec z) (a z) (l z))
      encIn (encProd (anonEnc certA) (encList encIssuerSpendPhase)) :=
  ((computable_resolveOpen certA
    (matchFn := fun (r : SpentRecord) d =>
      if d.ctx == r.ctx && d.nf == r.nf then some (spentReplyFor r d.debit d.changeCom) else none)
    (by realize_ppt)).comp (hr.prod (ha.prod hl))).of_enc_eq fun z =>
      congrArg _ (resolveSpentEntries_eq cfg (rec z) (a z) (l z))

/-- `resolveRejectedEntries` is polynomial-time under `anonEnc certA`. -/
@[scoped fun_prop]
theorem computable_resolveRejected {γ : Type} {encIn : γ ↪ List Bool}
    {cfg : VOLEACTConfig} {n : ℕ} {certA : AnonCert cfg n}
    {rej : γ → RejectedSpend} {a : γ → AnonState n} {l : γ → List IssuerSpendPhase}
    (hr : ComputableInPolyTime rej encIn encRejectedSpend)
    (ha : ComputableInPolyTime a encIn (anonEnc certA))
    (hl : ComputableInPolyTime l encIn (encList encIssuerSpendPhase)) :
    ComputableInPolyTime (fun z => resolveRejectedEntries cfg (rej z) (a z) (l z))
      encIn (encProd (anonEnc certA) (encList encIssuerSpendPhase)) :=
  ((computable_resolveOpen certA
    (matchFn := fun (r : RejectedSpend) d =>
      if d.ctx == r.ctx && d.nf == r.nf && d.debit == r.debit && d.changeCom == r.changeCom then
        some none
      else none)
    (by realize_ppt)).comp (hr.prod (ha.prod hl))).of_enc_eq fun z =>
      congrArg _ (resolveRejectedEntries_eq cfg (rej z) (a z) (l z))

private def isQueuedFor (ctx nf : List Bool) (ph : IssuerSpendPhase) : Bool :=
  Sum.elim (fun _ => false)
    (Sum.elim (fun d => d.ctx == ctx && d.nf == nf) (fun _ => false))
    (issuerSpendPhaseEquiv ph)

private theorem promoteQueuedNullifier_eq (ctx nf : List Bool) (l : List IssuerSpendPhase) :
    promoteQueuedNullifier ctx nf l =
      (l.zipIdx.find? fun p => isQueuedFor ctx nf p.1).elim l fun p =>
        Sum.elim (fun _ => l)
          (Sum.elim (fun d => l.set p.2 (issuerSpendPhaseEquiv.symm (.inr (.inr (.inl d)))))
            (fun _ => l))
          (issuerSpendPhaseEquiv p.1) := by
  have hshift : ∀ (xs : List IssuerSpendPhase) (k : ℕ),
      (xs.zipIdx (k + 1)).find? (fun p => isQueuedFor ctx nf p.1) =
        ((xs.zipIdx k).find? (fun p => isQueuedFor ctx nf p.1)).map
          (fun p => (p.1, p.2 + 1)) := fun xs k => by
    induction xs generalizing k with
    | nil => rfl
    | cons x rest ih =>
      simp only [List.zipIdx_cons, List.find?_cons]
      cases isQueuedFor ctx nf x <;> simp [ih (k + 1)]
  induction l with
  | nil => rfl
  | cons ph rest ih =>
    have hcons : ∀ (o : Option (IssuerSpendPhase × ℕ)),
        ph :: (o.elim rest fun p => Sum.elim (fun _ => rest)
          (Sum.elim (fun d => rest.set p.2 (issuerSpendPhaseEquiv.symm (.inr (.inr (.inl d)))))
            (fun _ => rest)) (issuerSpendPhaseEquiv p.1)) =
        (o.map fun p => (p.1, p.2 + 1)).elim (ph :: rest) fun p => Sum.elim (fun _ => ph :: rest)
          (Sum.elim (fun d =>
            (ph :: rest).set p.2 (issuerSpendPhaseEquiv.symm (.inr (.inr (.inl d)))))
            (fun _ => ph :: rest)) (issuerSpendPhaseEquiv p.1) := fun o => by
      rcases o with _ | ⟨_ | _ | _ | _, _⟩ <;> rfl
    simp only [promoteQueuedNullifier, List.zipIdx_cons, List.find?_cons, hshift rest 0]
    cases ph with
    | queued d =>
      have hq : isQueuedFor ctx nf (.queued d) = (d.ctx == ctx && d.nf == nf) := rfl
      rw [hq]
      by_cases hc : (d.ctx == ctx && d.nf == nf) = true
      · simp [hc, issuerSpendPhaseEquiv]
      · simp only [hc, ih]
        exact hcons _
    | verifying _ _ | pending _ | decided _ =>
      exact (congrArg (List.cons _) ih).trans (hcons _)

/-- `promoteQueuedNullifier` is polynomial-time. -/
@[scoped fun_prop]
theorem computable_promoteQueued {γ : Type} {encIn : γ ↪ List Bool}
    {ctx nf : γ → List Bool} {l : γ → List IssuerSpendPhase}
    (hc : ComputableInPolyTime ctx encIn encBits)
    (hn : ComputableInPolyTime nf encIn encBits)
    (hl : ComputableInPolyTime l encIn (encList encIssuerSpendPhase)) :
    ComputableInPolyTime (fun z => promoteQueuedNullifier (ctx z) (nf z) (l z))
      encIn (encList encIssuerSpendPhase) :=
  (show ComputableInPolyTime (fun z =>
      ((l z).zipIdx.find? fun p => isQueuedFor (ctx z) (nf z) p.1).elim (l z) fun p =>
        Sum.elim (fun _ => l z)
          (Sum.elim (fun d => (l z).set p.2 (issuerSpendPhaseEquiv.symm (.inr (.inr (.inl d)))))
            (fun _ => l z))
          (issuerSpendPhaseEquiv p.1))
      encIn (encList encIssuerSpendPhase) by realize_ppt [isQueuedFor]).of_enc_eq fun z =>
    congrArg _ (promoteQueuedNullifier_eq (ctx z) (nf z) (l z))

/-- `findVOLEACTNoteIdx` is polynomial-time (returning a unary list index). -/
@[scoped fun_prop]
theorem computable_findVOLEACTNoteIdx {γ : Type} {encIn : γ ↪ List Bool}
    {notes : γ → List VOLEACTNote} {nid : γ → ℕ} {ctx : γ → List Bool}
    (hN : ComputableInPolyTime notes encIn (encList encVOLEACTNote))
    (hId : ComputableInPolyTime nid encIn encNat)
    (hCtx : ComputableInPolyTime ctx encIn encBits) :
    ComputableInPolyTime (fun x => findVOLEACTNoteIdx (notes x) (nid x) (ctx x))
      encIn (encSilentOption (encProd encVOLEACTNote encUnary)) := by
  realize_ppt [findVOLEACTNoteIdx]

/-- `VOLEACTState.findSpentRecord` is polynomial-time. -/
@[scoped fun_prop]
theorem computable_findSpentRecord {γ : Type} {encIn : γ ↪ List Bool}
    {cfg : VOLEACTConfig} {n : ℕ} {certA : AnonCert cfg n}
    {ctx nf : γ → List Bool} {s : γ → VOLEACTState n}
    (hc : ComputableInPolyTime ctx encIn encBits) (hn : ComputableInPolyTime nf encIn encBits)
    (hs : ComputableInPolyTime s encIn (encVOLEACTState cfg n certA)) :
    ComputableInPolyTime (fun x => (s x).findSpentRecord (ctx x) (nf x))
      encIn (encSilentOption encSpentRecord) := by
  realize_ppt [VOLEACTState.findSpentRecord]

/-- `VOLEACTState.isRejectedSpend` is polynomial-time. -/
@[scoped fun_prop]
theorem computable_isRejectedSpend {γ : Type} {encIn : γ ↪ List Bool}
    {cfg : VOLEACTConfig} {n : ℕ} {certA : AnonCert cfg n}
    {ctx nf cc : γ → List Bool} {d : γ → ℕ} {s : γ → VOLEACTState n}
    (hc : ComputableInPolyTime ctx encIn encBits) (hn : ComputableInPolyTime nf encIn encBits)
    (hd : ComputableInPolyTime d encIn encNat) (hcc : ComputableInPolyTime cc encIn encBits)
    (hs : ComputableInPolyTime s encIn (encVOLEACTState cfg n certA)) :
    ComputableInPolyTime (fun x => (s x).isRejectedSpend (ctx x) (nf x) (d x) (cc x))
      encIn encBool := by
  realize_ppt [VOLEACTState.isRejectedSpend]

/-- `VOLEACTState.hasPendingNullifier` is polynomial-time. -/
@[scoped fun_prop]
theorem computable_hasPendingNullifier {γ : Type} {encIn : γ ↪ List Bool}
    {cfg : VOLEACTConfig} {n : ℕ} {certA : AnonCert cfg n}
    {ctx nf : γ → List Bool} {s : γ → VOLEACTState n}
    (hc : ComputableInPolyTime ctx encIn encBits) (hn : ComputableInPolyTime nf encIn encBits)
    (hs : ComputableInPolyTime s encIn (encVOLEACTState cfg n certA)) :
    ComputableInPolyTime (fun x => (s x).hasPendingNullifier (ctx x) (nf x)) encIn encBool :=
  (show ComputableInPolyTime (fun x => (s x).issuerSpends.any fun ph =>
      Sum.elim (fun _ => false) (Sum.elim (fun _ => false)
        (Sum.elim (fun d => d.ctx == ctx x && d.nf == nf x) (fun _ => false)))
        (issuerSpendPhaseEquiv ph)) encIn encBool by realize_ppt).of_enc_eq fun x =>
    congrArg encBool <|
      congrArg (List.any (s x).issuerSpends) (funext fun ph => by cases ph <;> rfl)

/-- Shared state update replaying a cached `SpentRecord` reply on `sid`. -/
@[expose] def replaySpentState (cfg : VOLEACTConfig) {n : ℕ} (s : VOLEACTState n) (sid : ℕ)
    (d : IssuerSpendData) (rec : SpentRecord) : VOLEACTState n :=
  let rep? := spentReplyFor rec d.debit d.changeCom
  { s with
    anon := anonSendReply cfg d.hAnon (encSpendRepWire rep?) s.anon
    issuerSpends := s.issuerSpends.set sid
      (IssuerSpendPhase.decided (rep?.elim none fun p => some p.1)) }

/-- `replaySpentState` is polynomial-time. -/
@[scoped fun_prop]
theorem computable_replaySpentState {γ : Type} {encIn : γ ↪ List Bool}
    {cfg : VOLEACTConfig} {n : ℕ} {certA : AnonCert cfg n}
    {s : γ → VOLEACTState n} {sid : γ → ℕ} {d : γ → IssuerSpendData} {rec : γ → SpentRecord}
    (hs : ComputableInPolyTime s encIn (encVOLEACTState cfg n certA))
    (hsid : ComputableInPolyTime sid encIn encNat)
    (hd : ComputableInPolyTime d encIn encIssuerSpendData)
    (hr : ComputableInPolyTime rec encIn encSpentRecord) :
    ComputableInPolyTime (fun z => replaySpentState cfg (s z) (sid z) (d z) (rec z))
      encIn (encVOLEACTState cfg n certA) := by
  realize_ppt [replaySpentState, encSpendRepWire]

/-- Shared state update rejecting spend `sid`, resolving duplicate open entries, promoting the next
queued entry, and optionally recording `rej` in `rejectedSpends`. -/
@[expose] def rejectSpendState (cfg : VOLEACTConfig) {n : ℕ} (s : VOLEACTState n) (sid : ℕ)
    (d : IssuerSpendData) (recordRej : Bool) : VOLEACTState n :=
  let anon₁ := anonSendReply cfg d.hAnon (encSpendRepWire none) s.anon
  let rej : RejectedSpend := ⟨d.ctx, d.nf, d.debit, d.changeCom⟩
  let spends₁ := s.issuerSpends.set sid (issuerSpendPhaseEquiv.symm (.inr (.inr (.inr none))))
  let res := resolveRejectedEntries cfg rej anon₁ spends₁
  { s with
    anon := res.1
    issuerSpends := promoteQueuedNullifier d.ctx d.nf res.2
    rejectedSpends := if recordRej then rej :: s.rejectedSpends else s.rejectedSpends }

/-- `rejectSpendState` is polynomial-time. -/
@[scoped fun_prop]
theorem computable_rejectSpendState {γ : Type} {encIn : γ ↪ List Bool}
    {cfg : VOLEACTConfig} {n : ℕ} {certA : AnonCert cfg n}
    {s : γ → VOLEACTState n} {sid : γ → ℕ} {d : γ → IssuerSpendData} {rec : γ → Bool}
    (hs : ComputableInPolyTime s encIn (encVOLEACTState cfg n certA))
    (hsid : ComputableInPolyTime sid encIn encNat)
    (hd : ComputableInPolyTime d encIn encIssuerSpendData)
    (hr : ComputableInPolyTime rec encIn encBool) :
    ComputableInPolyTime (fun z => rejectSpendState cfg (s z) (sid z) (d z) (rec z))
      encIn (encVOLEACTState cfg n certA) := by
  realize_ppt [rejectSpendState]

/-- `settleClientIssue` is polynomial-time. -/
@[scoped fun_prop]
theorem computable_settleClientIssue {γ : Type} {encIn : γ ↪ List Bool}
    {cfg : VOLEACTConfig} {n : ℕ} {certA : AnonCert cfg n}
    {s : γ → VOLEACTState n} {rid : γ → ℕ} {cl : γ → Fin (n + 1)}
    {c : γ → ClientIssueCore} {sig? : γ → Option (List Bool)}
    (hs : ComputableInPolyTime s encIn (encVOLEACTState cfg n certA))
    (hrid : ComputableInPolyTime rid encIn encNat)
    (hcl : ComputableInPolyTime cl encIn (encFinEnum (Fin (n + 1))))
    (hc : ComputableInPolyTime c encIn encClientIssueCore)
    (hsig : ComputableInPolyTime sig? encIn (encSilentOption encBits)) :
    ComputableInPolyTime
      (fun z => settleClientIssue cfg (s z) (rid z) (cl z) (c z).ctx (c z).amt (c z).nf
        (c z).opening (c z).com (sig? z))
      encIn (encVOLEACTState cfg n certA) := by
  have _ := Conservation.computableInPolyTime_wordTag
  refine (show ComputableInPolyTime (fun z =>
      let fail : VOLEACTState n := { s z with
        clientIssues := (s z).clientIssues.set (rid z)
          ⟨cl z, clientIssuePhaseEquiv.symm (.inr (.inr (.inr none)))⟩ }
      (s z).issuerPK.elim fail fun pk => (sig? z).elim fail fun σ =>
        if cfg.sig.verify pk (Conservation.wordTag (c z).com 0) σ then
          let nid := rid z + rid z
          let note : VOLEACTNote :=
            ⟨nid, (c z).nf, (c z).ctx, (c z).amt, 0, (c z).opening, (c z).com, σ⟩
          { s z with
            clientIssues := (s z).clientIssues.set (rid z)
              ⟨cl z, ClientIssuePhase.finalized (some nid)⟩
            wallets := Function.update (s z).wallets (cl z) (note :: walletOf (s z) (cl z)) }
        else fail) encIn (encVOLEACTState cfg n certA) by realize_ppt).of_enc_eq fun z => by
      dsimp only [settleClientIssue, walletOf]
      simp only [← two_mul]
      cases (s z).issuerPK <;> cases sig? z <;> rfl

/-- `settleClientSpend` is polynomial-time given binary-encoded `cfg.maxCredit`. -/
theorem computable_settleClientSpend {cfg : VOLEACTConfig} {n : ℕ}
    (certA : AnonCert cfg n) (hmax : ComputableInPolyTime cfg.maxCredit encUnary encNat) :
    ComputableInPolyTime
      (fun ⟨s, sid, cl, c, rep?⟩ =>
        settleClientSpend cfg s sid cl c.noteId c.ctx c.newNf c.newCredit c.newOpening c.newCom
          rep?)
      (encProd (encVOLEACTState cfg n certA) (encProd encNat
        (encProd (encFinEnum (Fin (n + 1)))
          (encProd encClientSpendCore encSpendRepWire))))
      (encVOLEACTState cfg n certA) := by
  have _ := Conservation.computableInPolyTime_wordTag
  refine (show ComputableInPolyTime (fun ⟨s, sid, cl, c, rep?⟩ =>
      let fail : VOLEACTState n := { s with
        clientSpends := s.clientSpends.set sid
          ⟨cl, clientSpendPhaseEquiv.symm (.inr (.inr none))⟩ }
      s.issuerPK.elim fail fun pk => rep?.elim fail fun ⟨r, σ'⟩ =>
        (findVOLEACTNoteIdx (walletOf s cl) c.noteId c.ctx).elim fail fun ⟨_, idx⟩ =>
          if decide (r < cfg.maxCredit s.secParam) &&
              cfg.sig.verify pk (Conservation.wordTag c.newCom r) σ' then
            let nid := 2 * sid + 1
            let note : VOLEACTNote :=
              ⟨nid, c.newNf, c.ctx, c.newCredit, r, c.newOpening, c.newCom, σ'⟩
            { s with
              clientSpends := s.clientSpends.set sid
                ⟨cl, clientSpendPhaseEquiv.symm (.inr (.inr (some ⟨nid, r⟩)))⟩
              wallets := Function.update s.wallets cl ((walletOf s cl).set idx note) }
          else fail) _ (encVOLEACTState cfg n certA) by realize_ppt).of_enc_eq
    fun ⟨s, _, cl, c, rep?⟩ => by
      dsimp only [settleClientSpend, walletOf]
      cases s.issuerPK <;> rcases rep? with _ | ⟨_, _⟩ <;>
        rcases findVOLEACTNoteIdx (s.wallets cl) c.noteId c.ctx with _ | ⟨_, _⟩ <;> rfl

end

end Cslib.Crypto.Protocols.UC.VOLEACT.Internal
