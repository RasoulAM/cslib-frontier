/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCVSS.Ports
public import CslibFrontier.Crypto.Protocols.UC.Functionality.Channel.PPT
public import CslibFrontier.Crypto.Protocols.UC.PPT
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.DPi
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Finite
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT

/-!
# Shared `VSSNetState` Codec, Channel Bounds, and Polytime Dispatch for `UCVSS.ExecCut`

Internal proof machinery under `Cslib.Crypto.Protocols.UC.UCVSS.Internal` (privately imported by
`CslibFrontier/Crypto/Protocols/UC/Constructions/UCVSS/ExecCut.lean`), factoring `VSSNetState` into
its finite broadcast slice `VSSNetFin` and its `n`-entry `fsmt` table `Fin n → SmtState`:

* `Finite` instances for the fixed-instance `fvss` and `UCVSS` wire and state types, plus `finSup`.
* `VSSNetFin`, `ChanOp`, `encVSSNetState`, `vssNetStateDecoder`, `chanEncLen`, and
  `length_encFinNet_le`.
* `encCommitOpt`, `ChanBounded`, `CommitBounded`, `NetBounded`, `netBounded_init`, `maxCommitLen`,
  `le_maxCommitLen`, `SubQAdmits`, `subQAdmits_of_realNet_le`, `vssReplyConst`, `NetStepOk`,
  `netStepOk_of_chanOp`, and `netStepOk_of_stepRouted` (with `vssReplyConst` and `NetStepOk`
  independent of `[Finite G]`).
* Polynomial-time initialization `computable_net_init` and the shared oracle-PPT branch dispatchers
  `isOraclePPTOn_vssHyb_dispatch` and `isOraclePPTOn_vssSub_dispatch` (reused by both `vssSim` and
  `vssProtocol`).
-/

public section

namespace Cslib.Crypto.Protocols.UC.UCVSS.Internal

open Cslib.Crypto.Protocols.SecretSharing Cslib.Crypto.Protocols.UC
open Cslib.Probability Turing.MultiTapeTM

/-! ### 1. Abbreviations, `VSSNetFin`, `ChanOp`, and finiteness instances -/

private abbrev VSSSubInFin (n : ℕ) (F G : Type) (t : ℕ) : Type :=
  Option (Fin (t + 1) → G) ⊕ Option (Fin n) ⊕ (Bool ⊕ Fin n) ⊕
    Option (Fin n → Option F) ⊕ (F ⊕ Fin n)

private abbrev VSSSubOutRest (n : ℕ) (F : Type) : Type :=
  Option Bool ⊕ Option (Fin n → Option F) ⊕ Option F

private abbrev VSSSubOutFin (n : ℕ) (F G : Type) (t : ℕ) : Type :=
  Option (Fin (t + 1) → G) ⊕ VSSSubOutRest n F

private abbrev VSSNetBackRRest (n : ℕ) (F : Type) : Type :=
  SmtStatus ⊕ BroadcastBackR n Bool ⊕ BroadcastBackR n (Fin n → Option F) ⊕ BroadcastBackR n F

/-- Encoding of an optional Feldman commitment vector `Option (Fin (t + 1) → G)`. -/
abbrev encCommitOpt (t : ℕ) {G : Type} (encG : G ↪ List Bool) :
    Option (Fin (t + 1) → G) ↪ List Bool :=
  encSilentOption (encFinFn (t + 1) encG)

/-- Routed subroutine-network query type of `fvssNet`. -/
abbrev VSSSubRoutedQ (n : ℕ) (F G : Type) (t : ℕ) : Type :=
  RoutedNetQ n (VSSSubIn n F G t) (VSSNetBackQ n F G t)

/-- Routed subroutine-network reply type of `fvssNet`. -/
abbrev VSSSubRoutedR (n : ℕ) (F G : Type) (t : ℕ) : Type :=
  RoutedNetR (VSSSubOut n F G t) (VSSNetBackR n F G t)

/-- Routed real-network query type of `vssProtocol`. -/
abbrev VSSRealQ (n : ℕ) (F G : Type) (t : ℕ) : Type :=
  RoutedNetQ n (VSSInput F) (VSSFullNetQ n F G t)

/-- Routed real-network reply type of `vssProtocol`. -/
abbrev VSSRealR (n : ℕ) (F G : Type) (t : ℕ) : Type :=
  RoutedNetR (VSSOutput F) (VSSFullNetR n F G t)

/-- Routed subroutine-network word port of `fvssNet`. -/
abbrev vssSubRoutedPort (n : ℕ) [NeZero n] (t : ℕ) {F G : Type}
    {encF : F ↪ List Bool} {encG : G ↪ List Bool} (decF : Decoder encF) (decG : Decoder encG) :
    WordPort (VSSSubRoutedQ n F G t) (VSSSubRoutedR n F G t) :=
  WordPort.sum (WordPort.party (n := n) (vssSubInputPort n t decF decG))
    (vssNetBackPort n t decF decG)

private abbrev encSubInFin (n : ℕ) (t : ℕ) {F G : Type}
    (encF : F ↪ List Bool) (encG : G ↪ List Bool) : VSSSubInFin n F G t ↪ List Bool :=
  let eFin := encFinEnum (Fin n)
  encSum (encSilentOption (encFinFn (t + 1) encG))
    (encSum (encSilentOption eFin) (encSum (encSum encBool eFin)
      (encSum (encSilentOption (encFinFn n (encSilentOption encF))) (encSum encF eFin))))

private abbrev encSubOutRest (n : ℕ) {F : Type} (encF : F ↪ List Bool) :
    VSSSubOutRest n F ↪ List Bool :=
  encSum (encSilentOption encBool)
    (encSum (encSilentOption (encFinFn n (encSilentOption encF))) (encSilentOption encF))

private abbrev encSubOutFin (n : ℕ) (t : ℕ) {F G : Type}
    (encF : F ↪ List Bool) (encG : G ↪ List Bool) : VSSSubOutFin n F G t ↪ List Bool :=
  encSum (encCommitOpt t encG) (encSubOutRest n encF)

private abbrev encNetBackRRest (n : ℕ) [NeZero n] {F : Type} {encF : F ↪ List Bool}
    (decF : Decoder encF) : VSSNetBackRRest n F ↪ List Bool :=
  encSum smtBack.reply (encSum (broadcastBackPort n .bool).reply
    (encSum (broadcastBackPort n (Decoder.finFn n decF.option)).reply
      (broadcastBackPort n decF).reply))

/-- Finite broadcast-channel slice of `VSSNetState`, omitting `shareChan`. -/
structure VSSNetFin (n : ℕ) (F G : Type) (t : ℕ) : Type where
  /-- Dealer's commitment broadcast state. -/
  commitBcast : BroadcastState n (Fin (t + 1) → G)
  /-- Per-party complaint broadcast states. -/
  complainBcast : Fin n → BroadcastState n Bool
  /-- Dealer's complaint-resolution broadcast state. -/
  resolveBcast : BroadcastState n (Fin n → Option F)
  /-- Per-party opening broadcast states. -/
  openBcast : Fin n → BroadcastState n F

/-- Project a `VSSNetState` to its broadcast slice. -/
@[expose] def VSSNetFin.ofNet {n : ℕ} {F G : Type} {t : ℕ} (s : VSSNetState n F G t) :
    VSSNetFin n F G t := ⟨s.commitBcast, s.complainBcast, s.resolveBcast, s.openBcast⟩

/-- Recombine a broadcast slice with a `shareChan` table. -/
@[expose] def VSSNetFin.withChan {n : ℕ} {F G : Type} {t : ℕ} (nf : VSSNetFin n F G t)
    (ch : Fin n → SmtState) : VSSNetState n F G t :=
  ⟨nf.commitBcast, ch, nf.complainBcast, nf.resolveBcast, nf.openBcast⟩

/-- Placeholder empty `shareChan` table for channel-independent transitions. -/
@[expose] def dummyChan (n : ℕ) : Fin n → SmtState := fun _ => { secParam := 0 }

/-- Finite descriptor of the `shareChan` effect of any `VSSHybridNetQ` activation. -/
inductive ChanOp (n : ℕ) (F : Type) : Type
  | id | flush | recv (i : Fin n) | sendAll (σ : Fin n → F)

scoped instance {n : ℕ} {F : Type} [Finite F] : Finite (ChanOp n F) :=
  Finite.of_injective (fun
    | .id => Sum.inl false
    | .flush => Sum.inl true
    | .recv i => Sum.inr (Sum.inl i)
    | .sendAll σ => Sum.inr (Sum.inr σ)) fun a b h => by cases a <;> cases b <;> simp_all

scoped instance {S : Type} [Finite S] : Finite (VSSInput S) :=
  Finite.of_injective (fun
    | .deal s => Sum.inl s | .openReq => Sum.inr false | .poll => Sum.inr true)
    fun a b h => by cases a <;> cases b <;> simp_all

scoped instance {S : Type} [Finite S] : Finite (VSSOutput S) :=
  Finite.of_injective (fun
    | .reconstructed s => Sum.inl s | .dealt => Sum.inr true | .aborted => Sum.inr false)
    fun a b h => by cases a <;> cases b <;> simp_all

scoped instance {n : ℕ} {S : Type} [Finite S] : Finite (VSSBackQ n S) :=
  Finite.of_injective (fun
    | .poll => Sum.inl false
    | .finalizeDeal => Sum.inl true
    | .corruptDeal v => Sum.inr (Sum.inl v)
    | .deliverDeal i => Sum.inr (Sum.inr (false, i))
    | .deliverOpen i => Sum.inr (Sum.inr (true, i)))
    fun a b h => by cases a <;> cases b <;> simp_all

scoped instance {n : ℕ} {S L : Type} [Finite S] [Finite L] : Finite (VSSStatus n S L) :=
  Finite.of_injective (fun s =>
    (s.submittedLeak, s.dealt, s.openedSecret, s.openReqs, s.dealtDelivered, s.openDelivered))
    fun ⟨_, _, _, _, _, _⟩ ⟨_, _, _, _, _, _⟩ h => by simp_all

scoped instance {n : ℕ} {S L : Type} [Finite S] [Finite L] : Finite (VSSBackR n S L) :=
  Finite.of_injective (fun | .ack => none | .status st => some st)
    fun a b h => by cases a <;> cases b <;> simp_all

scoped instance {n : ℕ} {S : Type} [Finite S] : Finite (VSSState n S) :=
  Finite.of_injective (fun s => (s.corrupt, s.submitted, s.dealOutcome, s.honestOpen, s.openReqs,
    s.dealtDelivered, s.openDelivered))
    fun ⟨_, _, _, _, _, _, _⟩ ⟨_, _, _, _, _, _, _⟩ h => by simp_all

scoped instance {n : ℕ} {M : Type} [Finite M] : Finite (BroadcastState n M) :=
  Finite.of_injective (fun s => (s.senderCorrupt, s.submitted, s.outcome, s.delivered))
    fun ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ h => by simp_all

scoped instance {n : ℕ} {M : Type} [Finite M] : Finite (BroadcastBackQ n M) :=
  Finite.of_equiv _ (BroadcastBackQ.equivSum n M).symm

scoped instance {n : ℕ} {M : Type} [Finite M] : Finite (BroadcastBackR n M) :=
  Finite.of_equiv _ (BroadcastBackR.equivOption n M).symm

scoped instance : Finite SmtBackdoor := Finite.of_equiv _ SmtBackdoor.equivOptionBool.symm
scoped instance : Finite SmtStatus := Finite.of_equiv _ SmtStatus.equivProd.symm
scoped instance : Finite VSSHybridNetR :=
  Finite.of_injective (fun .ack => ()) fun .ack .ack _ => rfl

scoped instance {n : ℕ} : Finite (VSSHybridNetQ n) :=
  Finite.of_injective (fun
    | .stepDealer => Sum.inl false
    | .stepDealerResolve => Sum.inl true
    | .stepPartyCheck i => Sum.inr ((false, false), i)
    | .stepFinishDeal i => Sum.inr ((false, true), i)
    | .stepOpen i => Sum.inr ((true, false), i)
    | .stepFinishOpen i => Sum.inr ((true, true), i))
    fun a b h => by cases a <;> cases b <;> simp_all

scoped instance {n : ℕ} {F G : Type} {t : ℕ} [Finite F] [Finite G] :
    Finite (VSSNetBackQ n F G t) :=
  Finite.of_injective (fun
    | .commitB q => Sum.inl q
    | .shareB j q => Sum.inr (Sum.inl (j, q))
    | .complainB j q => Sum.inr (Sum.inr (Sum.inl (j, q)))
    | .resolveB q => Sum.inr (Sum.inr (Sum.inr (Sum.inl q)))
    | .openB j q => Sum.inr (Sum.inr (Sum.inr (Sum.inr (j, q)))))
    fun a b h => by cases a <;> cases b <;> simp_all

scoped instance {n : ℕ} {F G : Type} {t : ℕ} [Finite F] [Finite G] :
    Finite (VSSNetFin n F G t) :=
  Finite.of_injective (fun s => (s.commitBcast, s.complainBcast, s.resolveBcast, s.openBcast))
    fun ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ h => by simp_all

scoped instance {n : ℕ} {F G : Type} {t : ℕ} : Nonempty (VSSNetFin n F G t) :=
  ⟨⟨{ senderCorrupt := false }, fun _ => { senderCorrupt := false },
    { senderCorrupt := false }, fun _ => { senderCorrupt := false }⟩⟩

scoped instance {n : ℕ} {F G : Type} [Field F] [Finite F] [Finite G]
    {params : Shamir.Params F (Fin n)} : Finite (VSSHybridState n F G params) :=
  Finite.of_injective (fun s => (s.dealerInput, s.dealerRand, s.dealerSent, s.dealerResolved,
    s.checked, s.partyShare, s.dealOut, s.dealCommit, s.openReq, s.openSent, s.openOut))
    fun ⟨_, _, _, _, _, _, _, _, _, _, _⟩ ⟨_, _, _, _, _, _, _, _, _, _, _⟩ h => by simp_all

scoped instance {n : ℕ} {F G : Type} [Field F] {params : Shamir.Params F (Fin n)} :
    Nonempty (VSSHybridState n F G params) := ⟨{}⟩

/-- Supremum of a `ℕ`-valued function on a finite type. -/
noncomputable def finSup {α : Type} [Finite α] (f : α → ℕ) : ℕ :=
  letI : Fintype α := Fintype.ofFinite α
  Finset.univ.sup f

/-- Every value of `f` on a finite type is at most `finSup f`. -/
theorem le_finSup {α : Type} [Finite α] (f : α → ℕ) (a : α) : f a ≤ finSup f := by
  let _ : Fintype α := Fintype.ofFinite α
  exact Finset.le_sup (f := f) (Finset.mem_univ a)

/-! ### 2. `VSSNetState` encoding, `ChanOp`, and length/invariant bounds -/

private def vssNetEquiv (n : ℕ) (F G : Type) (t : ℕ) :
    VSSNetState n F G t ≃ VSSNetFin n F G t × (Fin n → SmtState) where
  toFun s := (VSSNetFin.ofNet s, s.shareChan)
  invFun p := p.1.withChan p.2
  left_inv := fun ⟨_, _, _, _, _⟩ => rfl
  right_inv := fun ⟨⟨_, _, _, _⟩, _⟩ => rfl

/-- Encoded bit length of a `Fin n → SmtState` share-channel table. -/
def chanEncLen {n : ℕ} (ch : Fin n → SmtState) : ℕ :=
  (encFinFn n encSmtState ch).length

/-- Binary encoding of `VSSNetState` pairing `encFinite` on `VSSNetFin` with a framed `SmtState`
table on `shareChan`. -/
noncomputable def encVSSNetState (n : ℕ) (F G : Type) (t : ℕ)
    [Finite F] [Finite G] : VSSNetState n F G t ↪ List Bool :=
  (vssNetEquiv n F G t).toEmbedding.trans
    (encProd (encFinite (VSSNetFin n F G t)) (encFinFn n encSmtState))

/-- Total polynomial-time decoder for `encVSSNetState`. -/
noncomputable def vssNetStateDecoder (n : ℕ) (F G : Type) (t : ℕ)
    [Finite F] [Finite G] : Decoder (encVSSNetState n F G t) :=
  ((Decoder.finite (VSSNetFin n F G t)).pair (Decoder.finFn n smtStateDecoder)).mapEquiv
    (vssNetEquiv n F G t)

/-- Additive length-growth bound on `encProd (encFinite H) (encVSSNetState ...)` from
`chanEncLen` growth. -/
theorem length_encFinNet_le {n : ℕ} {F G H : Type} {t : ℕ} [Finite F] [Finite G] [Finite H]
    (h h' : H) (s s' : VSSNetState n F G t) {d : ℕ}
    (hch : chanEncLen s'.shareChan ≤ chanEncLen s.shareChan + d) :
    (encProd (encFinite H) (encVSSNetState n F G t) (h', s')).length ≤
      (encProd (encFinite H) (encVSSNetState n F G t) (h, s)).length +
        (d + 2 * Nat.card H + 2 * Nat.card (VSSNetFin n F G t)) := by
  have hh' := length_encFinite_lt h'
  have hnf' := length_encFinite_lt (VSSNetFin.ofNet s')
  have hlen (b : VSSNetState n F G t) : (encVSSNetState n F G t b).length =
      2 * (encFinite (VSSNetFin n F G t) (VSSNetFin.ofNet b)).length + 1 +
        chanEncLen b.shareChan :=
    length_encProd (encFinite (VSSNetFin n F G t)) (encFinFn n encSmtState)
      (VSSNetFin.ofNet b, b.shareChan)
  enc_len [hlen s, hlen s']

/-- Sender-side `fsmt` state update for `.send w` under `shareDom codec`. -/
@[expose] def smtSend {F : Type} (codec : ShareCodec F) (w : List Bool) (s : SmtState) : SmtState :=
  (SmtState.input (shareDom codec) 0 (.send w) s).2

/-- Sender-side `fsmt` flush update (`.recv` on party `0`). -/
@[expose] def smtFlush (s : SmtState) : SmtState :=
  if s.armed && s.msg.isSome then { s with live := true } else s

/-- Receiver-side `fsmt` poll update (`.recv` on party `1`). -/
@[expose] def smtRecv (s : SmtState) : Option (List Bool) × SmtState :=
  (if s.delivered then s.msg else none, { s with receiverActive := true })

/-- Finite per-party decoded-share tag visible to `stepPartyCheck`. -/
@[expose] def recvTags {n : ℕ} {F : Type} (codec : ShareCodec F) (ch : Fin n → SmtState) :
    Fin n → Option (Option F) := fun i => (smtRecv (ch i)).1.map codec.dec

/-- Interpret a `ChanOp` on a `shareChan` table. -/
@[expose] def ChanOp.apply {n : ℕ} {F : Type} (codec : ShareCodec F) :
    ChanOp n F → (Fin n → SmtState) → (Fin n → SmtState)
  | .id, ch => ch
  | .flush, ch => (List.finRange n).foldl (fun c j => Function.update c j (smtFlush (c j))) ch
  | .recv i, ch => Function.update ch i (smtRecv (ch i)).2
  | .sendAll σ, ch => (List.finRange n).foldl
      (fun c j => Function.update c j (smtSend codec (codec.enc (σ j)) (c j))) ch

/-- `sendSharesNet` preserves the broadcast slice and updates only `shareChan`. -/
theorem sendSharesNet_withChan {n : ℕ} {F G : Type} {t : ℕ} (dealer : Fin n)
    (codec : ShareCodec F) (σ : Fin n → F) (ps : List (Fin n)) (nf : VSSNetFin n F G t)
    (ch : Fin n → SmtState) :
    sendSharesNet dealer codec σ ps (nf.withChan ch) = nf.withChan
      (ps.foldl (fun c j => Function.update c j (smtSend codec (codec.enc (σ j)) (c j))) ch) := by
  induction ps generalizing ch with
  | nil => rfl
  | cons j rest ih =>
    simpa [sendSharesNet, VSSNetState.onInput, smtSend, VSSNetFin.withChan] using
      ih (Function.update ch j (smtSend codec (codec.enc (σ j)) (ch j)))

/-- `flushSharesNet` preserves the broadcast slice and updates only `shareChan`. -/
theorem flushSharesNet_withChan {n : ℕ} {F G : Type} {t : ℕ} (dealer : Fin n)
    (codec : ShareCodec F) (ps : List (Fin n)) (nf : VSSNetFin n F G t) (ch : Fin n → SmtState) :
    flushSharesNet dealer codec ps (nf.withChan ch) = nf.withChan
      (ps.foldl (fun c j => Function.update c j (smtFlush (c j))) ch) := by
  induction ps generalizing ch with
  | nil => rfl
  | cons j rest ih =>
    simpa [flushSharesNet, VSSNetState.onInput, SmtState.input, smtFlush, VSSNetFin.withChan] using
      ih (Function.update ch j (smtFlush (ch j)))

/-- Every stored message in `ch` has bit length at most `B`. -/
@[expose] def ChanBounded {n : ℕ} (B : ℕ) (ch : Fin n → SmtState) : Prop :=
  ∀ j w, (ch j).msg = some w → w.length ≤ B

/-- Both the submitted and latched payloads of `cb` encode under `encCommitOpt t encG` in at most
`B` bits. -/
@[expose] def CommitBounded {n t : ℕ} {G : Type} (encG : G ↪ List Bool) (B : ℕ)
    (cb : BroadcastState n (Fin (t + 1) → G)) : Prop :=
  (encCommitOpt t encG cb.submitted).length ≤ B ∧
    (encCommitOpt t encG (cb.outcome.getD none)).length ≤ B

/-- Combined `ChanBounded` and `CommitBounded` invariant on a `VSSNetState`. -/
@[expose] def NetBounded {n t : ℕ} {F G : Type} (encG : G ↪ List Bool) (B : ℕ)
    (s : VSSNetState n F G t) : Prop :=
  ChanBounded B s.shareChan ∧ CommitBounded encG B s.commitBcast

/-- `VSSNetState.init` satisfies `NetBounded` for every bound `B`. -/
theorem netBounded_init (n : ℕ) (dealer : Fin n) (F G : Type) (t κ : ℕ) (C : Finset (Fin n))
    (encG : G ↪ List Bool) (B : ℕ) :
    NetBounded encG B (VSSNetState.init n dealer F G t κ C) :=
  ⟨fun _ _ hw => by simp [VSSNetState.init] at hw, Nat.zero_le _, Nat.zero_le _⟩

/-- Broadcasting a commitment vector whose `some`-encoding fits in `B` bits preserves
`CommitBounded`. -/
theorem CommitBounded.onInput_broadcast {n t : ℕ} {G : Type} {encG : G ↪ List Bool} {B : ℕ}
    {cb : BroadcastState n (Fin (t + 1) → G)} (hcb : CommitBounded encG B cb)
    (sender i : Fin n) (c : Fin (t + 1) → G) (hc : (encCommitOpt t encG (some c)).length ≤ B) :
    CommitBounded encG B (cb.onInput sender i (.broadcast c)).2 := by
  dsimp only [BroadcastState.onInput]
  split_ifs
  · exact ⟨hc, hcb.2⟩
  · exact hcb

/-- Maximum bit length of `codec.enc x` over a finite field `F`. -/
noncomputable def maxEncLen {F : Type} [Finite F] (codec : ShareCodec F) : ℕ :=
  finSup fun x : F => (codec.enc x).length

/-- Maximum encoded bit length of an optional commitment vector when `G` is finite. -/
noncomputable def maxCommitLen (t : ℕ) {G : Type} [Finite G] (encG : G ↪ List Bool) : ℕ :=
  finSup fun m : Option (Fin (t + 1) → G) => (encCommitOpt t encG m).length

/-- Every optional commitment vector encodes in at most `maxCommitLen t encG` bits. -/
theorem le_maxCommitLen (t : ℕ) {G : Type} [Finite G] (encG : G ↪ List Bool)
    (m : Option (Fin (t + 1) → G)) :
    (encCommitOpt t encG m).length ≤ maxCommitLen t encG :=
  le_finSup (fun x : Option (Fin (t + 1) → G) => (encCommitOpt t encG x).length) m

/-- Payload word length of a `VSSSubIn` query (`w.length` on `sendShare _ w`, else `0`). -/
@[expose] def subInWordLen {n : ℕ} {F G : Type} {t : ℕ} : VSSSubIn n F G t → ℕ
  | .sendShare _ w => w.length
  | _ => 0

/-- Payload word length of a routed real-network query. -/
@[expose] def realQWordLen {n : ℕ} {F G : Type} {t : ℕ} : VSSRealQ n F G t → ℕ
  | .inr (.inr (.inl (_, x))) => subInWordLen x
  | _ => 0

/-- Every valid `sendShare` payload and every incoming `commitBcast` payload in `subQ` encodes in at
most `B` bits. -/
@[expose] def SubQAdmits {n : ℕ} {F G : Type} {t : ℕ} (codec : ShareCodec F)
    (encG : G ↪ List Bool) (B : ℕ) (subQ : VSSSubRoutedQ n F G t) : Prop :=
  (∀ i j w, subQ = .inl (i, .sendShare j w) → (codec.dec w).isSome = true → w.length ≤ B) ∧
    (∀ i c, subQ = .inl (i, .sendCommit c) → (encCommitOpt t encG (some c)).length ≤ B) ∧
    (∀ m, subQ = .inr (.commitB (.corruptBroadcast m)) → (encCommitOpt t encG m).length ≤ B)

/-- Constant overhead bounding all non-`shareOut`, non-commitment branches and framing bits of
`vssRealNetPort` replies (independent of `G` and `t`). -/
noncomputable def vssReplyConst (n : ℕ) [NeZero n] {F : Type} [Finite F]
    {encF : F ↪ List Bool} (decF : Decoder encF) : ℕ :=
  max (finSup fun r : Option (VSSOutput F) => ((vssPartyPort n decF).reply r).length + 1)
    (max (finSup fun r : VSSSubOutRest n F => (encSubOutRest n encF r).length + 6)
      (max (finSup fun r : VSSNetBackRRest n F => (encNetBackRRest n decF r).length + 4)
        (3 * n + 9)))

/-- Every `vssPartyPort` reply plus one tag bit fits inside `vssReplyConst`. -/
theorem length_vssParty_reply_le (n : ℕ) [NeZero n] {F : Type} [Finite F]
    {encF : F ↪ List Bool} (decF : Decoder encF) (o : Option (VSSOutput F)) :
    ((vssPartyPort n decF).reply o).length + 1 ≤ vssReplyConst n decF :=
  (le_finSup (fun r => ((vssPartyPort n decF).reply r).length + 1) o).trans (le_max_left _ _)

/-- `realQWordLen (.inr nq)` is bounded by the encoded `vssProtocolNetPort` query length. -/
theorem realQWordLen_inr_le_protocolNet (n : ℕ) [NeZero n] (t : ℕ) {F G : Type}
    {encF : F ↪ List Bool} {encG : G ↪ List Bool} (decF : Decoder encF) (decG : Decoder encG)
    (nq : VSSFullNetQ n F G t) :
    realQWordLen (.inr nq) ≤ ((vssProtocolNetPort n t decF decG).query nq).length := by
  rcases nq with _ | ⟨i, x⟩ | _
  · exact Nat.zero_le _
  · cases x with
    | sendShare j w =>
      have hx : ((vssSubInputPort n t decF decG).query (.sendShare j w)).length =
          2 * (encFinEnum (Fin n) j).length + 1 + w.length + 1 := by
        change (encSum (encProd (encFinEnum (Fin n)) encBits) (encSubInFin n t encF encG)
          (.inl (j, w))).length = _
        simp only [encSum_inl, List.length_cons, length_encProd, encBits_apply]
      change w.length ≤ (encProd (encFinEnum (Fin n)) (vssSubInputPort n t decF decG).query
        (i, .sendShare j w)).length + 2
      enc_len [hx]
    | _ => exact Nat.zero_le _
  · exact Nat.zero_le _

/-- `realQWordLen q` is bounded by the encoded `vssRealNetPort` query length. -/
theorem realQWordLen_le_realNet (n : ℕ) [NeZero n] (t : ℕ) {F G : Type}
    {encF : F ↪ List Bool} {encG : G ↪ List Bool} (decF : Decoder encF) (decG : Decoder encG)
    (q : VSSRealQ n F G t) :
    realQWordLen q ≤ ((vssRealNetPort n t decF decG).query q).length := by
  rcases q with _ | nq
  · exact Nat.zero_le _
  · refine (realQWordLen_inr_le_protocolNet n t decF decG nq).trans ?_
    change _ ≤ (encSum (vssPartyPort n decF).query (vssProtocolNetPort n t decF decG).query
      (.inr nq)).length
    enc_len

/-- Any routed subroutine query whose encoded `vssRealNetPort` request has length at most `B`
satisfies `SubQAdmits codec encG B`. -/
theorem subQAdmits_of_realNet_le (n : ℕ) [NeZero n] (t : ℕ) {F G : Type}
    {encF : F ↪ List Bool} {encG : G ↪ List Bool} (decF : Decoder encF) (decG : Decoder encG)
    (codec : ShareCodec F) {B : ℕ} {subQ : VSSSubRoutedQ n F G t}
    (hq : ((vssRealNetPort n t decF decG).query (.inr (.inr subQ))).length ≤ B) :
    SubQAdmits codec encG B subQ := by
  refine ⟨fun i j w h _ => ?_, fun i c h => ?_, fun m h => ?_⟩
  · subst h
    exact (realQWordLen_le_realNet n t decF decG (.inr (.inr (.inl (i, .sendShare j w))))).trans hq
  · subst h
    refine le_trans ?_ hq
    have hx : ((vssSubInputPort n t decF decG).query (.sendCommit c)).length =
        (encCommitOpt t encG (some c)).length + 2 := rfl
    change _ ≤ (encProd (encFinEnum (Fin n)) (vssSubInputPort n t decF decG).query
      (i, .sendCommit c)).length + 3
    enc_len [hx]
  · subst h
    refine le_trans ?_ hq
    change _ ≤ (encCommitOpt t encG m).length + 6
    omega

/-- Any `vssRealNetPort` reply whose `shareOut`, `commitOut`, and `commitR` payloads fit in `B`
bits encodes in at most `4 * B + vssReplyConst n decF` bits. -/
theorem length_vssRealNet_reply_le (n : ℕ) [NeZero n] (t : ℕ) {F G : Type}
    [Finite F] {encF : F ↪ List Bool} {encG : G ↪ List Bool}
    (decF : Decoder encF) (decG : Decoder encG) {B : ℕ} (r : VSSRealR n F G t)
    (hw : ∀ w, r = .inr (.inr (.inl (some (.shareOut w)))) → w.length ≤ B)
    (hc : ∀ m, r = .inr (.inr (.inl (some (.commitOut (.delivered m))))) →
      (encCommitOpt t encG m).length ≤ B)
    (hb : ∀ sub out del, r = .inr (.inr (.inr (.commitR (.status sub out del)))) →
      (encCommitOpt t encG sub).length ≤ B ∧
        (encCommitOpt t encG (out.getD none)).length ≤ B) :
    ((vssRealNetPort n t decF decG).reply r).length ≤ 4 * B + vssReplyConst n decF := by
  have h9 : 3 * n + 9 ≤ vssReplyConst n decF :=
    (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hS (y : VSSSubOutRest n F) :
      (encSubOutRest n encF y).length + 6 ≤ 4 * B + vssReplyConst n decF :=
    ((le_finSup (fun z => (encSubOutRest n encF z).length + 6) y).trans
      ((le_max_left _ _).trans (le_max_right _ _))).trans (Nat.le_add_left _ _)
  have hB (y : VSSNetBackRRest n F) :
      (encNetBackRRest n decF y).length + 4 ≤ 4 * B + vssReplyConst n decF :=
    ((le_finSup (fun z => (encNetBackRRest n decF z).length + 4) y).trans
      ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))).trans
      (Nat.le_add_left _ _)
  rcases r with o | ⟨⟩ | (o | br)
  · exact (length_vssParty_reply_le n decF o).trans (Nat.le_add_left _ _)
  · change 2 ≤ _
    omega
  · rcases o with _ | (⟨⟨m⟩⟩ | w | ⟨⟨m⟩⟩ | ⟨⟨m⟩⟩ | ⟨⟨m⟩⟩)
    · change 3 ≤ _
      omega
    · have := hc m rfl
      change (encCommitOpt t encG m).length + 6 ≤ _
      omega
    · have := hw w rfl
      change w.length + 5 ≤ _
      omega
    · exact hS (.inl m)
    · exact hS (.inr (.inl m))
    · exact hS (.inr (.inr m))
  · rcases br with (⟨sub, out, del⟩ | ⟨⟩) | sr | cr | rr | or_
    · obtain ⟨hs, ho⟩ := hb sub out del rfl
      have hset := length_broadcastPartySetDecoder del
      change (encSilentOption (encProd (encCommitOpt t encG)
        (encProd (encSilentOption (encCommitOpt t encG)) (encBroadcastPartySet n)))
        (some (sub, out, del))).length + 4 ≤ _
      cases out <;> dsimp only [Option.getD_some, Option.getD_none] at ho <;> enc_len [hset]
    · change 4 ≤ _
      omega
    · exact hB (.inl sr)
    · exact hB (.inr (.inl cr))
    · exact hB (.inr (.inr (.inl rr)))
    · exact hB (.inr (.inr (.inr or_)))

private theorem chan_update_same {n : ℕ} (ch : Fin n → SmtState) (j : Fin n) (c : SmtState)
    (hsec : c.secParam = (ch j).secParam) (hmsg : c.msg = (ch j).msg) :
    chanEncLen (Function.update ch j c) ≤ chanEncLen ch ∧
      ∀ B, ChanBounded B ch → ChanBounded B (Function.update ch j c) := by
  refine ⟨?_, fun B hB k w hw => ?_⟩
  · simpa only [chanEncLen, Nat.mul_zero, Nat.add_zero] using
      length_encFinFn_update_le encSmtState ch j c (growth := 0)
        (by rw [length_encSmtState, length_encSmtState, hsec, hmsg, Nat.add_zero])
  · by_cases hk : k = j
    · subst hk
      rw [Function.update_self, hmsg] at hw
      exact hB k w hw
    · exact hB k w (by rwa [Function.update_of_ne hk] at hw)

private theorem chan_update_send {n : ℕ} {F : Type} (codec : ShareCodec F) (ch : Fin n → SmtState)
    (j : Fin n) (w : List Bool) :
    chanEncLen (Function.update ch j (smtSend codec w (ch j))) ≤
        chanEncLen ch + 4 * (w.length + 1) ∧
      ∀ B, ChanBounded B ch → ((codec.dec w).isSome = true → w.length ≤ B) →
        ChanBounded B (Function.update ch j (smtSend codec w (ch j))) := by
  have hsm : (encSmtState (smtSend codec w (ch j))).length ≤
        (encSmtState (ch j)).length + 2 * (w.length + 1) ∧
      ∀ u, (smtSend codec w (ch j)).msg = some u →
        (ch j).msg = some u ∨ (u = w ∧ (codec.dec w).isSome = true) := by
    dsimp only [smtSend, SmtState.input, shareDom]
    simp only [↓reduceIte]
    by_cases hc : ((ch j).msg.isNone && (codec.dec w).isSome) = true
    · have hd := (Bool.and_eq_true_iff.mp hc).2
      simp only [hc, ↓reduceIte]
      split_ifs <;> refine ⟨?_, fun u hu => .inr ⟨Option.some.inj hu.symm, hd⟩⟩ <;>
        enc_len [length_encSmtState]
    · simp only [hc, Bool.false_eq_true, ↓reduceIte]
      split_ifs <;> refine ⟨?_, fun u hu => .inl hu⟩ <;> simp only [length_encSmtState] <;> omega
  refine ⟨?_, fun B hB hw k u hu => ?_⟩
  · have h := length_encFinFn_update_le encSmtState ch j _ hsm.1
    dsimp only [chanEncLen]
    omega
  · by_cases hk : k = j
    · subst hk
      rw [Function.update_self] at hu
      exact (hsm.2 u hu).elim (hB k u) fun ⟨heq, hd⟩ => heq ▸ hw hd
    · exact hB k u (by rwa [Function.update_of_ne hk] at hu)

private theorem smtFlush_sec_msg (s : SmtState) :
    (smtFlush s).secParam = s.secParam ∧ (smtFlush s).msg = s.msg := by
  obtain ⟨hsec, hkeep, hnew, _⟩ := SmtState.input_facts (fun _ _ => false) 0 .recv s
  have heq : smtFlush s = (SmtState.input (fun _ _ => false) 0 .recv s).2 := rfl
  rw [heq]
  refine ⟨hsec, ?_⟩
  cases hm : s.msg with
  | some m => exact hkeep m hm
  | none =>
    cases hm' : (SmtState.input (fun _ _ => false) 0 .recv s).2.msg with
    | none => rfl
    | some m => rcases hnew m hm' with hs | ⟨_, hrx, _⟩ <;> simp_all

private theorem onInput_net_bounds {n : ℕ} {F G : Type} {t : ℕ} (dealer : Fin n)
    (codec : ShareCodec F) (encG : G ↪ List Bool) (i : Fin n) (x : VSSSubIn n F G t)
    (s : VSSNetState n F G t) :
    chanEncLen (s.onInput dealer codec i x).2.shareChan ≤
        chanEncLen s.shareChan + 4 * (subInWordLen x + 1) ∧
      ∀ B, NetBounded encG B s → SubQAdmits codec encG B (.inl (i, x)) →
        NetBounded encG B (s.onInput dealer codec i x).2 ∧
          (∀ w, (s.onInput dealer codec i x).1 = some (.shareOut w) → w.length ≤ B) ∧
          (∀ m, (s.onInput dealer codec i x).1 = some (.commitOut (.delivered m)) →
            (encCommitOpt t encG m).length ≤ B) := by
  cases x with
  | sendCommit c =>
    refine ⟨Nat.le_add_right _ _, fun B ⟨hch, hcb⟩ hq =>
      ⟨⟨hch, hcb.onInput_broadcast dealer i c (hq.2.1 i c rfl)⟩, ?_, ?_⟩⟩ <;>
      simp [VSSNetState.onInput, BroadcastState.onInput, apply_ite Prod.fst]
  | pollCommit =>
    refine ⟨Nat.le_add_right _ _, fun B hB _ => ⟨hB, by simp [VSSNetState.onInput], fun m hm => ?_⟩⟩
    obtain ⟨out, hout, heq⟩ := Option.map_eq_some_iff.mp hm
    obtain ⟨v, hv, rfl⟩ := outcome_of_poll_eq_some hout
    cases VSSSubOut.commitOut.inj heq
    simpa [hv] using hB.2.2
  | sendShare j w =>
    dsimp only [VSSNetState.onInput, subInWordLen]
    by_cases hd : i = dealer <;> simp only [hd, ↓reduceIte]
    · obtain ⟨hl, hb⟩ := chan_update_send codec s.shareChan j w
      exact ⟨hl, fun B ⟨hch, hcb⟩ hq => ⟨⟨hb B hch (hq.1 dealer j w rfl), hcb⟩, by simp, by simp⟩⟩
    · exact ⟨Nat.le_add_right _ _, fun _ hB _ => ⟨hB, by simp, by simp⟩⟩
  | flushShare j =>
    dsimp only [VSSNetState.onInput, SmtState.input]
    by_cases hd : i = dealer <;> simp only [hd, ↓reduceIte]
    · obtain ⟨hl, hb⟩ := chan_update_same s.shareChan j (smtFlush (s.shareChan j))
        (smtFlush_sec_msg _).1 (smtFlush_sec_msg _).2
      exact ⟨hl.trans (Nat.le_add_right _ _),
        fun B ⟨hch, hcb⟩ _ => ⟨⟨hb B hch, hcb⟩, by simp, by simp⟩⟩
    · exact ⟨Nat.le_add_right _ _, fun _ hB _ => ⟨hB, by simp, by simp⟩⟩
  | recvShare =>
    dsimp only [VSSNetState.onInput, SmtState.input]
    simp only [Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, ↓reduceIte]
    obtain ⟨hl, hb⟩ := chan_update_same s.shareChan i
      { s.shareChan i with receiverActive := true } rfl rfl
    refine ⟨hl.trans (Nat.le_add_right _ _), fun B ⟨hch, hcb⟩ _ =>
      ⟨⟨hb B hch, hcb⟩, fun w hw => ?_, by simp⟩⟩
    obtain ⟨m, hm, heq⟩ := Option.map_eq_some_iff.mp hw
    split_ifs at hm
    exact hch i w (VSSSubOut.shareOut.inj heq ▸ hm)
  | _ =>
    exact ⟨Nat.le_add_right _ _, fun _ hB _ => ⟨hB,
      by simp [VSSNetState.onInput], by simp [VSSNetState.onInput]⟩⟩

/-- Combined `chanEncLen` growth, reply-length, and `NetBounded` specification for one step of
`vssSim` or `vssProtocol`, parameterized by a commitment-length floor `K` (no `[Finite G]`). -/
@[expose] def NetStepOk {n : ℕ} [NeZero n] {F G : Type} {t : ℕ} [Finite F]
    {encF : F ↪ List Bool} {encG : G ↪ List Bool} (decF : Decoder encF) (decG : Decoder encG)
    (codec : ShareCodec F) (K : ℕ) (q : VSSRealQ n F G t) (s s' : VSSNetState n F G t)
    (r : VSSRealR n F G t) : Prop :=
  chanEncLen s'.shareChan ≤ chanEncLen s.shareChan +
      (4 * (realQWordLen q + 1) + n * (4 * (maxEncLen codec + 1))) ∧
    ∀ B, maxEncLen codec ≤ B → K ≤ B → NetBounded encG B s →
      (∀ subQ, q = .inr (.inr subQ) → SubQAdmits codec encG B subQ) →
      ((vssRealNetPort n t decF decG).reply r).length ≤ 4 * B + vssReplyConst n decF ∧
        NetBounded encG B s'

/-- Every `ChanOp` step returning a non-subroutine reply and preserving `CommitBounded` above `K`
satisfies `NetStepOk`. -/
theorem netStepOk_of_chanOp {n : ℕ} [NeZero n] {F G : Type} {t : ℕ} [Finite F]
    {encF : F ↪ List Bool} {encG : G ↪ List Bool} (decF : Decoder encF) (decG : Decoder encG)
    (codec : ShareCodec F) (K : ℕ) (q : VSSRealQ n F G t) (s : VSSNetState n F G t)
    (nf' : VSSNetFin n F G t) (op : ChanOp n F) (r : VSSRealR n F G t)
    (hr : ∀ sr, r ≠ .inr (.inr sr))
    (hcb : ∀ B, K ≤ B → CommitBounded encG B s.commitBcast →
      CommitBounded encG B nf'.commitBcast) :
    NetStepOk decF decG codec K q s (nf'.withChan (op.apply codec s.shareChan)) r := by
  let ch := s.shareChan
  have hfold (f : (Fin n → SmtState) → Fin n → Fin n → SmtState) (d : ℕ)
      (hf : ∀ c j, chanEncLen (f c j) ≤ chanEncLen c + d ∧
        ∀ B, maxEncLen codec ≤ B → ChanBounded B c → ChanBounded B (f c j))
      (ps : List (Fin n)) (c : Fin n → SmtState) :
      chanEncLen (ps.foldl f c) ≤ chanEncLen c + ps.length * d ∧
        ∀ B, maxEncLen codec ≤ B → ChanBounded B c → ChanBounded B (ps.foldl f c) := by
    induction ps generalizing c with
    | nil => exact ⟨by simp, fun _ _ hB => hB⟩
    | cons j _ ih =>
      obtain ⟨hl1, hb1⟩ := hf c j
      obtain ⟨hl2, hb2⟩ := ih (f c j)
      refine ⟨?_, fun B hm hB => hb2 B hm (hb1 B hm hB)⟩
      simp only [List.foldl_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
      omega
  have hop : chanEncLen (op.apply codec ch) ≤ chanEncLen ch + n * (4 * (maxEncLen codec + 1)) ∧
      ∀ B, maxEncLen codec ≤ B → ChanBounded B ch → ChanBounded B (op.apply codec ch) := by
    cases op with
    | id => exact ⟨Nat.le_add_right _ _, fun _ _ hB => hB⟩
    | recv i =>
      obtain ⟨hl, hb⟩ := chan_update_same ch i { ch i with receiverActive := true } rfl rfl
      exact ⟨hl.trans (Nat.le_add_right _ _), fun B _ hB => hb B hB⟩
    | flush =>
      obtain ⟨hl, hb⟩ := hfold (fun c j => Function.update c j (smtFlush (c j))) 0
        (fun c j =>
          let ⟨a, b⟩ := chan_update_same c j _ (smtFlush_sec_msg _).1 (smtFlush_sec_msg _).2
          ⟨by omega, fun B _ hB => b B hB⟩) (List.finRange n) ch
      dsimp only [ChanOp.apply]
      exact ⟨by omega, hb⟩
    | sendAll σ =>
      obtain ⟨hl, hb⟩ := hfold
        (fun c j => Function.update c j (smtSend codec (codec.enc (σ j)) (c j)))
        (4 * (maxEncLen codec + 1)) (fun c j => by
          obtain ⟨a, b⟩ := chan_update_send codec c j (codec.enc (σ j))
          have he : (codec.enc (σ j)).length ≤ maxEncLen codec :=
            le_finSup (fun x : F => (codec.enc x).length) (σ j)
          exact ⟨by omega, fun B hm hB => b B hB fun _ => he.trans hm⟩) (List.finRange n) ch
      rw [List.length_finRange] at hl
      exact ⟨hl, hb⟩
  exact ⟨hop.1.trans (Nat.add_le_add_left (Nat.le_add_left _ _) _), fun B hm hK hB _ =>
    ⟨length_vssRealNet_reply_le n t decF decG r (fun _ h => (hr _ h).elim)
      (fun _ h => (hr _ h).elim) (fun _ _ _ h => (hr _ h).elim),
      hop.2 B hm hB.1, hcb B hK hB.2⟩⟩

/-- Every `VSSNetState.stepRouted` step satisfies `NetStepOk` for any `K` (no `[Finite G]`). -/
theorem netStepOk_of_stepRouted {n : ℕ} [NeZero n] {F G : Type} {t : ℕ} [Finite F]
    {encF : F ↪ List Bool} {encG : G ↪ List Bool} (decF : Decoder encF) (decG : Decoder encG)
    (dealer : Fin n) (codec : ShareCodec F) (K : ℕ) (C : Finset (Fin n))
    (subQ : VSSSubRoutedQ n F G t) (s : VSSNetState n F G t) :
    NetStepOk decF decG codec K (.inr (.inr subQ)) s
      (s.stepRouted dealer codec C subQ).2
      (.inr (.inr (s.stepRouted dealer codec C subQ).1)) := by
  rcases subQ with ⟨i, x⟩ | bq
  · rw [VSSNetState.stepRouted_inl]
    by_cases hi : i ∈ C <;> simp only [hi, ↓reduceIte]
    · obtain ⟨hl, hb⟩ := onInput_net_bounds dealer codec encG i x s
      refine ⟨hl.trans (Nat.add_le_add_left (Nat.le_add_right _ _) _), fun B _ _ hB hq => ?_⟩
      obtain ⟨hB', hw, hc⟩ := hb B hB (hq _ rfl)
      exact ⟨length_vssRealNet_reply_le n t decF decG _
        (fun w h => hw w (by simpa using h)) (fun m h => hc m (by simpa using h)) (by simp), hB'⟩
    · exact ⟨Nat.le_add_right _ _, fun _ _ _ hB _ =>
        ⟨length_vssRealNet_reply_le n t decF decG _ (by simp) (by simp) (by simp), hB⟩⟩
  · rw [VSSNetState.stepRouted_inr]
    cases bq with
    | commitB cq =>
      refine ⟨Nat.le_add_right _ _, fun B _ _ ⟨hch, hsub, hout⟩ hq =>
        ⟨length_vssRealNet_reply_le n t decF decG _ (by simp) (by simp) fun _ _ _ h => ?_,
          hch, by rwa [VSSNetState.onBackdoor, BroadcastState.onBackdoor_submitted_eq], ?_⟩⟩
      · cases cq <;> dsimp only [VSSNetState.onBackdoor, BroadcastState.onBackdoor] at h
        · obtain ⟨rfl, rfl, _⟩ := by simpa using h
          exact ⟨hsub, hout⟩
        · split at h <;> (try split_ifs at h) <;> simp at h
        all_goals split_ifs at h <;> simp at h
      · cases cq with
        | poll => exact hout
        | finalize =>
          dsimp only [VSSNetState.onBackdoor, BroadcastState.onBackdoor]
          cases hs : s.commitBcast.submitted <;> dsimp only <;> (try split_ifs) <;>
            first | exact hs ▸ hsub | exact hout
        | corruptBroadcast m =>
          dsimp only [VSSNetState.onBackdoor, BroadcastState.onBackdoor]
          split_ifs <;> first | exact hq _ rfl |>.2.2 m rfl | exact hout
        | deliver _ =>
          dsimp only [VSSNetState.onBackdoor, BroadcastState.onBackdoor]
          split_ifs <;> exact hout
    | shareB j sq =>
      obtain ⟨hl, hb⟩ := chan_update_same s.shareChan j _
        (SmtState.backdoor_facts sq (s.shareChan j)).1
        (SmtState.backdoor_facts sq (s.shareChan j)).2
      exact ⟨hl.trans (Nat.le_add_right _ _), fun B _ _ ⟨hch, hcb⟩ _ =>
        ⟨length_vssRealNet_reply_le n t decF decG _ (by simp) (by simp)
          (by simp [VSSNetState.onBackdoor]), hb B hch, hcb⟩⟩
    | _ =>
      exact ⟨Nat.le_add_right _ _, fun _ _ _ hB _ =>
        ⟨length_vssRealNet_reply_le n t decF decG _ (by simp) (by simp)
          (by simp [VSSNetState.onBackdoor]), hB⟩⟩

/-! ### 3. Polynomial-time `VSSNetState` transitions and shared branch dispatchers -/

private theorem computable_net_ofNet (n : ℕ) (F G : Type) (t : ℕ) [Finite F] [Finite G] :
    ComputableInPolyTime (VSSNetFin.ofNet (n := n) (F := F) (G := G) (t := t))
      (encVSSNetState n F G t) (encFinite (VSSNetFin n F G t)) :=
  (ComputableInPolyTime.fst (encFinite (VSSNetFin n F G t)) (encFinFn n encSmtState)).comp
    (ComputableInPolyTime.of_eq (f := vssNetEquiv n F G t) fun _ => rfl)

private theorem computable_net_shareChan (n : ℕ) (F G : Type) (t : ℕ) [Finite F] [Finite G] :
    ComputableInPolyTime (VSSNetState.shareChan (n := n) (F := F) (G := G) (t := t))
      (encVSSNetState n F G t) (encFinFn n encSmtState) :=
  (ComputableInPolyTime.snd (encFinite (VSSNetFin n F G t)) (encFinFn n encSmtState)).comp
    (ComputableInPolyTime.of_eq (f := vssNetEquiv n F G t) fun _ => rfl)

private theorem computable_net_withChan {n : ℕ} {F G : Type} {t : ℕ} [Finite F] [Finite G]
    {α : Type} {ea : α ↪ List Bool} {nf : α → VSSNetFin n F G t} {ch : α → Fin n → SmtState}
    (hnf : ComputableInPolyTime nf ea (encFinite (VSSNetFin n F G t)))
    (hch : ComputableInPolyTime ch ea (encFinFn n encSmtState)) :
    ComputableInPolyTime (fun a => (nf a).withChan (ch a)) ea (encVSSNetState n F G t) :=
  (hnf.prod hch).of_enc_eq fun _ => rfl

private theorem computable_net_keep {n : ℕ} {F G R α : Type} {t : ℕ} [Finite F] [Finite G]
    {ea : α ↪ List Bool} {eR : R ↪ List Bool} (r : R) (nf : VSSNetFin n F G t)
    {ch : α → Fin n → SmtState} (hch : ComputableInPolyTime ch ea (encFinFn n encSmtState)) :
    ComputableInPolyTime (fun a => (r, nf.withChan (ch a))) ea
      (encProd eR (encVSSNetState n F G t)) :=
  (ComputableInPolyTime.const r).prod (computable_net_withChan (.const nf) hch)

/-- `VSSNetState.init` is polynomial-time computable from `PPTParam n`. -/
theorem computable_net_init (n : ℕ) (dealer : Fin n) (F G : Type) (t : ℕ)
    [Finite F] [Finite G] :
    ComputableInPolyTime
      (fun p : PPTParam n => VSSNetState.init n dealer F G t p.secParam p.corrupted)
      (encPPTParam n) (encVSSNetState n F G t) :=
  (computable_net_withChan
    ((ComputableInPolyTime.of_finite fun C =>
      VSSNetFin.ofNet (VSSNetState.init n dealer F G t 0 C)).comp
      (show ComputableInPolyTime PPTParam.corrupted (encPPTParam n)
        (encFinite (Finset (Fin n))) by realize_ppt))
    (ComputableInPolyTime.finFn fun _ => by realize_ppt)).of_enc_eq fun _ => rfl

private theorem computable_smtSend {F : Type} (codec : ShareCodec F)
    (hdec : ComputableInPolyTime (shareDom codec 0) encBits encBool) :
    ComputableInPolyTime (fun p : List Bool × SmtState => smtSend codec p.1 p.2)
      (encProd encBits encSmtState) encSmtState := by
  have h : ComputableInPolyTime (fun p : List Bool × SmtState =>
      let s₁ := if p.2.msg.isNone && shareDom codec 0 p.1 then { p.2 with msg := some p.1 }
        else p.2
      if s₁.armed && s₁.msg.isSome then { s₁ with live := true } else s₁)
      (encProd encBits encSmtState) encSmtState := by realize_ppt
  refine h.of_enc_eq fun ⟨w, ⟨sp, msg, ar, lv, ra, dl⟩⟩ => congrArg encSmtState ?_
  dsimp only [smtSend, SmtState.input, shareDom]
  simp only [↓reduceIte]
  rfl

private theorem computable_ch_update_at {n : ℕ} (j : Fin n) {α : Type} {ea : α ↪ List Bool}
    {ch : α → Fin n → SmtState} {f : SmtState → SmtState}
    (hch : ComputableInPolyTime ch ea (encFinFn n encSmtState))
    (hf : ComputableInPolyTime f encSmtState encSmtState) :
    ComputableInPolyTime (fun a => Function.update (ch a) j (f (ch a j)))
      ea (encFinFn n encSmtState) :=
  ComputableInPolyTime.finFn_update' hch
    (ComputableInPolyTime.const (encOut := encFinite (Fin n)) j)
    (hf.comp ((ComputableInPolyTime.finFn_apply encSmtState j).comp hch))

private theorem computable_smtFlush : ComputableInPolyTime smtFlush encSmtState encSmtState := by
  unfold smtFlush
  realize_ppt

private theorem computable_smtRecv_fst :
    ComputableInPolyTime (fun s => (smtRecv s).1) encSmtState (encSilentOption encBits) := by
  unfold smtRecv
  realize_ppt

private theorem computable_smtRecv_snd :
    ComputableInPolyTime (fun s => (smtRecv s).2) encSmtState encSmtState := by
  unfold smtRecv
  realize_ppt

private theorem computable_foldl_ch {n : ℕ} (f : (Fin n → SmtState) → Fin n → Fin n → SmtState)
    (hf : ∀ j, ComputableInPolyTime (fun c => f c j)
      (encFinFn n encSmtState) (encFinFn n encSmtState)) (ps : List (Fin n)) :
    ComputableInPolyTime (fun c => ps.foldl f c)
      (encFinFn n encSmtState) (encFinFn n encSmtState) := by
  induction ps with
  | nil => exact .id'
  | cons j _ ih => exact (ih.comp (hf j)).of_enc_eq fun _ => rfl

private theorem computable_chanOp_apply {n : ℕ} {F : Type}
    (codec : ShareCodec F) (hdec : ComputableInPolyTime (shareDom codec 0) encBits encBool)
    (op : ChanOp n F) :
    ComputableInPolyTime (op.apply codec) (encFinFn n encSmtState) (encFinFn n encSmtState) := by
  cases op with
  | id => exact .id'
  | flush => exact computable_foldl_ch _ (fun j =>
      computable_ch_update_at j .id' computable_smtFlush) _
  | recv i => exact computable_ch_update_at i .id' computable_smtRecv_snd
  | sendAll σ => exact computable_foldl_ch _ (fun j => computable_ch_update_at j .id'
      ((computable_smtSend codec hdec).comp ((ComputableInPolyTime.const _).prod .id'))) _

section NetTransitions

open ComputableInPolyTime

private theorem computable_vssNet_onInput {n : ℕ} [NeZero n] {F G : Type} {t : ℕ}
    [Finite F] [Finite G] {encF : F ↪ List Bool} {encG : G ↪ List Bool}
    (decF : Decoder encF) (decG : Decoder encG) (dealer : Fin n) (codec : ShareCodec F)
    (hdec : ComputableInPolyTime (shareDom codec 0) encBits encBool) :
    ComputableInPolyTime
      (fun p : (Fin n × VSSSubIn n F G t) × VSSNetState n F G t =>
        p.2.onInput dealer codec p.1.1 p.1.2)
      (encProd (WordPort.party (n := n) (vssSubInputPort n t decF decG)).query
        (encVSSNetState n F G t))
      (encProd (WordPort.party (n := n) (vssSubInputPort n t decF decG)).reply
        (encVSSNetState n F G t)) := by
  let eSub := vssSubInputPort n t decF decG
  let eN := encVSSNetState n F G t
  let eIn := encProd (eSub.party (n := n)).query eN
  have hch0 := (computable_net_shareChan n F G t).comp (.snd (eSub.party (n := n)).query eN)
  have htag := ((ComputableInPolyTime.fst (encFinEnum (Fin n)) eSub.query).comp
    (.fst _ eN)).prod ((computable_net_ofNet n F G t).comp (.snd (eSub.party (n := n)).query eN))
  have hx0 := (of_eq (f := vssSubInEquiv n F G t)
    (encOut := encSum (encProd (encFinEnum (Fin n)) encBits) (encSubInFin n t encF encG))
    fun _ => rfl).comp ((snd (encFinEnum (Fin n)) eSub.query).comp (fst _ eN))
  refine (htag.finite_cases (branch := fun (inf : Fin n × VSSNetFin n F G t) p =>
      (inf.2.withChan p.2.shareChan).onInput dealer codec inf.1 p.1.2) fun ⟨i, nf⟩ =>
    (hx0.sumElimWithInput
      (left := fun p q => (nf.withChan p.2.shareChan).onInput dealer codec i (.sendShare q.1 q.2))
      (right := fun p xf => (nf.withChan p.2.shareChan).onInput dealer codec i
        ((vssSubInEquiv n F G t).symm (.inr xf))) ?_ ?_).of_enc_eq
      fun ⟨⟨_, x⟩, _⟩ => congrArg _ (by cases x <;> rfl)).of_enc_eq fun _ => rfl
  · have hch := hch0.comp (.fst eIn (encProd (encFinEnum (Fin n)) encBits))
    by_cases hi : i = dealer
    · have hj := (ComputableInPolyTime.fst (encFinEnum (Fin n)) encBits).comp (.snd eIn _)
      have hv := (computable_smtSend codec hdec).comp
        (((ComputableInPolyTime.snd _ encBits).comp (.snd eIn _)).prod (.finFn_apply' hch hj))
      exact (computable_net_keep none nf (.finFn_update' hch hj hv)).of_enc_eq fun _ =>
        congrArg _ (by simp [VSSNetState.onInput, hi, smtSend, VSSNetFin.withChan])
    · exact (computable_net_keep none nf hch).of_enc_eq fun _ =>
        congrArg _ (by simp [VSSNetState.onInput, hi])
  · have hch := hch0.comp (.fst eIn (encSubInFin n t encF encG))
    refine (ComputableInPolyTime.snd eIn (encSubInFin n t encF encG)).finite_cases
      (branch := fun xf p => (nf.withChan p.1.2.shareChan).onInput dealer codec i
        ((vssSubInEquiv n F G t).symm (.inr xf))) fun xf => ?_
    let r0 := (nf.withChan (dummyChan n)).onInput dealer codec i
      ((vssSubInEquiv n F G t).symm (.inr xf))
    rcases xf with c | (_ | j) | c | c | c <;> try
      (cases c <;> exact (computable_net_keep r0.1 (.ofNet r0.2) hch).of_enc_eq fun _ => rfl)
    · have hr := computable_smtRecv_fst.comp ((finFn_apply _ i).comp hch)
      have hinl := ((sumInl encBits (encSubOutFin n t encF encG)).comp
        (snd (encProd eIn (encSubInFin n t encF encG)) encBits)).of_enc_eq
        (encD := eSub.reply) (g := fun z => VSSSubOut.shareOut z.2) fun _ => rfl
      refine ((hr.optionMapWithInput (f := fun _ => VSSSubOut.shareOut) hinl).prod
        (computable_net_withChan (const nf) (computable_ch_update_at i hch
          computable_smtRecv_snd))).of_enc_eq fun ⟨⟨_, s⟩, _⟩ => ?_
      exact congrArg _ (by cases h : (s.shareChan i).delivered <;>
        simp [vssSubInEquiv, VSSNetState.onInput, SmtState.input, smtRecv, VSSNetFin.withChan, h])
    · by_cases hi : i = dealer
      · refine (computable_net_keep none nf (computable_ch_update_at j hch
          computable_smtFlush)).of_enc_eq fun _ => congrArg _ ?_
        simp [vssSubInEquiv, VSSNetState.onInput, hi, SmtState.input, smtFlush, VSSNetFin.withChan]
      · exact (computable_net_keep none nf hch).of_enc_eq fun _ =>
          congrArg _ (by simp [vssSubInEquiv, VSSNetState.onInput, hi])

private theorem computable_vssNet_onBackdoor {n : ℕ} [NeZero n] {F G : Type} {t : ℕ}
    [Finite F] [Finite G] {encF : F ↪ List Bool} {encG : G ↪ List Bool}
    (decF : Decoder encF) (decG : Decoder encG) :
    ComputableInPolyTime
      (fun p : VSSNetBackQ n F G t × VSSNetState n F G t => p.2.onBackdoor p.1)
      (encProd (vssNetBackPort n t decF decG).query (encVSSNetState n F G t))
      (encProd (vssNetBackPort n t decF decG).reply (encVSSNetState n F G t)) := by
  let pB := vssNetBackPort n t decF decG
  have hch := (computable_net_shareChan n F G t).comp (.snd pB.query _)
  refine ((fst pB.query _).prod ((computable_net_ofNet n F G t).comp (snd pB.query _))
    |>.finite_cases (branch := fun (qn : VSSNetBackQ n F G t × VSSNetFin n F G t) p =>
      (qn.2.withChan p.2.shareChan).onBackdoor qn.1) fun ⟨bq, nf⟩ => ?_).of_enc_eq fun _ => rfl
  let r0 := (nf.withChan (dummyChan n)).onBackdoor bq
  cases bq with
  | shareB j sq =>
    have hs1 : ComputableInPolyTime (fun c => (SmtState.backdoor sq c).2)
        encSmtState encSmtState := by cases sq <;> dsimp only [SmtState.backdoor] <;> realize_ppt
    have hrep := (ComputableInPolyTime.of_finite (encOut := pB.reply)
      fun (⟨x, y, z⟩ : Bool × Bool × Bool) => VSSNetBackR.shareR ⟨x, y, z⟩).comp
      (show ComputableInPolyTime (fun c : SmtState => (c.msg.isSome, c.live, c.receiverActive))
        encSmtState (encProd encBool (encProd encBool encBool)) by realize_ppt)
    exact ((hrep.comp (hs1.comp ((finFn_apply _ j).comp hch))).prod (computable_net_withChan
      (const nf) (computable_ch_update_at j hch hs1))).of_enc_eq fun _ => rfl
  | _ => exact (computable_net_keep r0.1 (VSSNetFin.ofNet r0.2) hch).of_enc_eq fun _ => rfl

end NetTransitions

/-- Shared oracle-PPT dispatcher for the `VSSHybridNetQ` branch of a machine whose state factors as
`H × VSSNetState n F G t` with finite `H` and whose channel effect is a `ChanOp n F`. -/
theorem isOraclePPTOn_vssHyb_dispatch {n : ℕ} [NeZero n] {F G H S R Op : Type} {t : ℕ}
    [Finite F] [Finite G] [Finite H] [DecidableEq Op] [Finite Op]
    {encF : F ↪ List Bool} {eS : S ↪ List Bool} {eR : R ↪ List Bool}
    (codec : ShareCodec F) (hdec : ComputableInPolyTime codec.dec encBits (encSilentOption encF))
    (toPair : S ≃ H × VSSNetState n F G t)
    (heS : ∀ s, eS s = encProd (encFinite H) (encVSSNetState n F G t) (toPair s)) (ack : R)
    (hyb : Finset (Fin n) → H → VSSNetFin n F G t → (Fin n → Option (Option F)) →
      VSSHybridNetQ n → ℕ → FunctionOracleComp Op (H × VSSNetFin n F G t × ChanOp n F))
    (hhyb : ∀ C h nf tag hq, IsOraclePPTOn encUnary
      (encFinite (H × VSSNetFin n F G t × ChanOp n F)) (hyb C h nf tag hq)) :
    IsOraclePPTOn (Operation := Op)
      (encProd (encProd (encPPTParam n) eS) (vssHybridNetPort n).query) (encProd eR eS) fun x =>
        (fun res : H × VSSNetFin n F G t × ChanOp n F =>
          (ack, toPair.symm (res.1, res.2.1.withChan
            (res.2.2.apply codec (toPair x.1.2).2.shareChan)))) <$>
          hyb x.1.1.corrupted (toPair x.1.2).1 (VSSNetFin.ofNet (toPair x.1.2).2)
            (recvTags codec (toPair x.1.2).2.shareChan) x.2 x.1.1.replyBound := by
  let eN := encVSSNetState n F G t
  let ePS := encProd (encPPTParam n) eS
  let eQ := encProd ePS (vssHybridNetPort n).query
  let eRes := encFinite (H × VSSNetFin n F G t × ChanOp n F)
  have hto : ComputableInPolyTime toPair eS (encProd (encFinite H) eN) :=
    .of_eq fun s => (heS s).symm
  have hC : ComputableInPolyTime PPTParam.corrupted (encPPTParam n)
      (encFinite (Finset (Fin n))) := by realize_ppt
  have hlim : ComputableInPolyTime PPTParam.replyBound (encPPTParam n) encUnary := by realize_ppt
  have hp := (ComputableInPolyTime.fst (encPPTParam n) eS).comp
    (.fst ePS (vssHybridNetPort n).query)
  have hpr := hto.comp ((ComputableInPolyTime.snd (encPPTParam n) eS).comp
    (.fst ePS (vssHybridNetPort n).query))
  have hstN := (ComputableInPolyTime.snd (encFinite H) eN).comp hpr
  have hch := (computable_net_shareChan n F G t).comp hstN
  have hrt : ComputableInPolyTime (recvTags (n := n) codec) (encFinFn n encSmtState)
      (encFinFn n (encSilentOption (encSilentOption encF))) :=
    ComputableInPolyTime.finFn fun i =>
      (computable_smtRecv_fst.comp
        (ComputableInPolyTime.finFn_apply encSmtState i)).optionMapWithInput
        (f := fun _ w => codec.dec w) (hdec.comp (.snd (encFinFn n encSmtState) encBits))
  have htag := (hC.comp hp).prod (((ComputableInPolyTime.fst (encFinite H) eN).comp hpr).prod
    (((computable_net_ofNet n F G t).comp hstN).prod
      ((hrt.comp hch).prod (ComputableInPolyTime.snd ePS (vssHybridNetPort n).query))))
  have hrun := IsOraclePPTOn.finite_cases htag
    (branch := fun (⟨C, h, nf, tag, hq⟩ : Finset (Fin n) × H × VSSNetFin n F G t ×
        (Fin n → Option (Option F)) × VSSHybridNetQ n)
        (x : (PPTParam n × S) × VSSHybridNetQ n) => hyb C h nf tag hq x.1.1.replyBound)
    fun ⟨C, h, nf, tag, hq⟩ => (hhyb C h nf tag hq).preprocess (hlim.comp hp)
  have happ := (ComputableInPolyTime.snd eQ eRes).finite_cases
    (branch := fun (⟨h', nf', op⟩ : H × VSSNetFin n F G t × ChanOp n F)
        (z : ((PPTParam n × S) × VSSHybridNetQ n) × (H × VSSNetFin n F G t × ChanOp n F)) =>
      (ack, toPair.symm (h', nf'.withChan (op.apply codec (toPair z.1.1.2).2.shareChan))))
    fun ⟨h', nf', op⟩ =>
      (ComputableInPolyTime.const (encOut := eR) ack).prod
        (((ComputableInPolyTime.const (encOut := encFinite H) h').prod
          (computable_net_withChan (.const nf')
            ((computable_chanOp_apply codec hdec.optionIsSome op).comp
              (hch.comp (.fst eQ eRes))))).of_enc_eq
          (encD := eS) fun _ => by
            rw [heS, Equiv.apply_symm_apply]
            rfl)
  exact hrun.map_with happ

/-- Shared oracle-PPT dispatcher for the routed `fvssNet` branch of a machine whose state factors as
`H × VSSNetState n F G t` with finite `H`. -/
theorem isOraclePPTOn_vssSub_dispatch {n : ℕ} [NeZero n] {F G H S R Op : Type} {t : ℕ}
    [Finite F] [Finite G] [Finite H] [DecidableEq Op] [Finite Op]
    {encF : F ↪ List Bool} {encG : G ↪ List Bool} {eS : S ↪ List Bool} {eR : R ↪ List Bool}
    (decF : Decoder encF) (decG : Decoder encG) (dealer : Fin n) (codec : ShareCodec F)
    (hdec : ComputableInPolyTime codec.dec encBits (encSilentOption encF))
    (toPair : S ≃ H × VSSNetState n F G t)
    (heS : ∀ s, eS s = encProd (encFinite H) (encVSSNetState n F G t) (toPair s))
    (injSub : VSSSubRoutedR n F G t → R)
    (hinj : ComputableInPolyTime injSub (vssSubRoutedPort n t decF decG).reply eR) :
    IsOraclePPTOn (Operation := Op)
      (encProd (encProd (encPPTParam n) eS) (vssSubRoutedPort n t decF decG).query)
      (encProd eR eS) fun x =>
        let r := (toPair x.1.2).2.stepRouted dealer codec x.1.1.corrupted x.2
        pure (injSub r.1, toPair.symm ((toPair x.1.2).1, r.2)) := by
  let eN := encVSSNetState n F G t
  have _ : ComputableInPolyTime toPair eS (encProd (encFinite H) eN) := .of_eq fun s => (heS s).symm
  have _ : ComputableInPolyTime toPair.symm (encProd (encFinite H) eN) eS :=
    .of_eq fun _ => by rw [heS, Equiv.apply_symm_apply]
  have _ := computable_vssNet_onInput (t := t) decF decG dealer codec hdec.optionIsSome
  have _ := computable_vssNet_onBackdoor (n := n) (t := t) decF decG
  have _ : ComputableInPolyTime (fun ci : Finset (Fin n) × Fin n => decide (ci.2 ∈ ci.1))
      (encProd (encFinite (Finset (Fin n))) (encFinEnum (Fin n))) encBool := .of_finite _
  have hstep : ComputableInPolyTime
      (fun x : (PPTParam n × S) × VSSSubRoutedQ n F G t => x.2.elim
        (fun pq => if decide (pq.1 ∈ x.1.1.corrupted) then
          (injSub (.inl ((toPair x.1.2).2.onInput dealer codec pq.1 pq.2).1),
            toPair.symm ((toPair x.1.2).1, ((toPair x.1.2).2.onInput dealer codec pq.1 pq.2).2))
          else (injSub (.inl none), x.1.2))
        (fun bq => (injSub (.inr ((toPair x.1.2).2.onBackdoor bq).1),
          toPair.symm ((toPair x.1.2).1, ((toPair x.1.2).2.onBackdoor bq).2))))
      (encProd (encProd (encPPTParam n) eS) (vssSubRoutedPort n t decF decG).query)
      (encProd eR eS) := by realize_ppt
  refine (hstep.of_enc_eq fun ⟨⟨p, _⟩, q⟩ => congrArg (encProd eR eS) ?_).isOraclePPTOn
  rcases q with ⟨i, _⟩ | _
  · by_cases hi : i ∈ p.corrupted <;> simp [VSSNetState.stepRouted_inl, hi]
  · simp [VSSNetState.stepRouted_inr]

end Cslib.Crypto.Protocols.UC.UCVSS.Internal

end
