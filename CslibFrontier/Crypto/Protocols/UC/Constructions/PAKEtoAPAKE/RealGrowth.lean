/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.PAKEtoAPAKE.RealClean
public import CslibFrontier.Crypto.Protocols.UC.Constructions.PAKEtoAPAKE.WordPorts
public import CslibFrontier.Crypto.Protocols.UC.PPT.ReserveCodec
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.LookupUpdate
import CslibFrontier.Crypto.Protocols.UC.Constructions.PAKEtoAPAKE.PortBounds
import CslibFrontier.Foundations.Data.List.SortedAssoc
import CslibFrontier.Tactic.EncLen

/-!
# State Codec and Additive Reserve-Growth Bounds for `pakeToApakeLocalClean`

This module defines the framed binary encoding, total decoder, and unary reserve potential for
`RealLocalState` (placing `ro` last in `encRealLocalState` so its length carries coefficient `1`),
and proves additive bounds on `realResLen` for every transition of `pakeToApakeLocalClean`:

* `realReserve` stores `8 * reg.password.length` on each undelivered staged registration in
  `proto.pendingRegs` (released on `deliverRegister` to pay for hashing `reg.password` into `ro`)
  and `8 * (r.uid.raw.length + r.pw.length)` on each unsalted client session (`r.salt.isNone`) in
  `proto.clientSessions` (released on `deliverSalt` to pay for hashing `(r.uid, salt, r.pw)` into
  `ro`).
* The companion module `RealCertificate.lean` proves the `IsPPTOn` transition certificates and
  assembles `pakeToApakeLocalClean_isPPT`.

Library infrastructure (no cited result) for this library's word-port UC model.

## Main definitions

* `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.encProtoState`,
  `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.encPAKEState`,
  `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.encRealLocalState`,
  `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.decRealLocalState`: framed binary encodings for
  `PAKEtoAPAKEState`, `PAKEState PAKEKeyBundle`, and `RealLocalState`, and the total decoder for
  `RealLocalState`.
* `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.realReserve`,
  `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.realResLen`: unary reserve potential and reserve-encoded
  bit length of `RealLocalState`.

## Main results

* `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.length_cleanRealLocalState_le`: sanitization growth bound
  (`≤ + 4 * κ`).
* `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.realLocalCleanParty_growth`,
  `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.realLocalCleanOuterNet_growth`,
  `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.realLocalCleanSub_growth`: additive reserve-encoded
  state-growth bounds for every transition of `pakeToApakeLocalClean`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 3.2: context for UC
  polynomial time.
-/

public section

namespace Cslib.Crypto.Protocols.UC.PAKEtoAPAKE

open Cslib.Probability Turing.MultiTapeTM
open Cslib.Crypto.Protocols.UC
open Cslib.Crypto.Protocols.UC.PAKE
open Cslib.Crypto.Protocols.UC.APAKE
open Cslib.ForMathlib.List (assocWeightSum assocWeightSum_upsertAssoc_of_none
  assocWeightSum_upsertAssoc_of_some)

/-! ### 1. State encodings, total decoders, and unary reserve -/

/-- Equivalence unpacking `PwdFileEntry` into `(salt, rw, compromised)`. -/
@[expose] port_equiv pwdFileEntryEquiv : PwdFileEntry ≃ List Bool × List Bool × Bool where
  | ⟨sa, rw, cp⟩ <=> (sa, rw, cp)

/-- Framed tuple encoding of `PwdFileEntry`. -/
abbrev encPwdFileEntry : PwdFileEntry ↪ List Bool :=
  pwdFileEntryEquiv.toEmbedding.trans (encProd encBits (encProd encBits encBool))

private def decPwdFileEntry : Decoder encPwdFileEntry :=
  (Decoder.bits.pair (Decoder.bits.pair Decoder.bool)).mapEquiv pwdFileEntryEquiv

/-- Equivalence unpacking `ServerSessionRec` into `(uid, salt, outcome)`. -/
@[expose] port_equiv serverSessionRecEquiv :
    ServerSessionRec ≃ APAKEUserId × List Bool × Option (APAKEOutput (List Bool)) where
  | ⟨u, sa, o⟩ <=> (u, sa, o)

/-- Framed tuple encoding of `ServerSessionRec`. -/
abbrev encServerSessionRec : ServerSessionRec ↪ List Bool :=
  serverSessionRecEquiv.toEmbedding.trans
    (encProd encAPAKEUserId (encProd encBits (encSilentOption encAPAKEOutputBits)))

private def decServerSessionRec : Decoder encServerSessionRec :=
  (decAPAKEUserId.pair (Decoder.bits.pair (Decoder.option decAPAKEOutputBits))).mapEquiv
    serverSessionRecEquiv

/-- Equivalence unpacking `ClientSessionRec` into `(uid, pw, salt, outcome)`. -/
@[expose] port_equiv clientSessionRecEquiv :
    ClientSessionRec ≃
      APAKEUserId × List Bool × Option (List Bool) × Option (APAKEOutput (List Bool)) where
  | ⟨u, pw, sa, o⟩ <=> (u, pw, sa, o)

/-- Framed tuple encoding of `ClientSessionRec`. -/
abbrev encClientSessionRec : ClientSessionRec ↪ List Bool :=
  clientSessionRecEquiv.toEmbedding.trans
    (encProd encAPAKEUserId (encProd encBits
      (encProd encOptBits (encSilentOption encAPAKEOutputBits))))

private def decClientSessionRec : Decoder encClientSessionRec :=
  (decAPAKEUserId.pair (Decoder.bits.pair
    ((Decoder.option Decoder.bits).pair (Decoder.option decAPAKEOutputBits)))).mapEquiv
    clientSessionRecEquiv

/-- Framed association-list encoding of `PAKEtoAPAKEState.files`. -/
abbrev encProtoFiles : List (APAKEUserId × PwdFileEntry) ↪ List Bool :=
  encList (encProd encAPAKEUserId encPwdFileEntry)

/-- Framed association-list encoding of `PAKEtoAPAKEState.serverSessions`. -/
abbrev encProtoServers : List (PAKESessionId × ServerSessionRec) ↪ List Bool :=
  encList (encProd encPAKESessionId encServerSessionRec)

/-- Framed association-list encoding of `PAKEtoAPAKEState.clientSessions`. -/
abbrev encProtoClients : List (PAKESessionId × ClientSessionRec) ↪ List Bool :=
  encList (encProd encPAKESessionId encClientSessionRec)

/-- Equivalence unpacking `PAKEtoAPAKEState` in field order. -/
@[expose] port_equiv protoStateEquiv :
    PAKEtoAPAKEState ≃
      ℕ × Bool × Bool × List (APAKEUserId × PwdFileEntry) ×
        List (APAKEUserId × APAKEPendingReg) ×
        List (PAKESessionId × ServerSessionRec) ×
        List (PAKESessionId × ClientSessionRec) where
  | ⟨sp, sc, cc, fs, pr, ss, cs⟩ <=> (sp, sc, cc, fs, pr, ss, cs)

/-- Framed tuple encoding of the unpacked `PAKEtoAPAKEState` fields. -/
abbrev encProtoStateTuple :
    ℕ × Bool × Bool × List (APAKEUserId × PwdFileEntry) ×
      List (APAKEUserId × APAKEPendingReg) ×
      List (PAKESessionId × ServerSessionRec) ×
      List (PAKESessionId × ClientSessionRec) ↪ List Bool :=
  encProd encUnary (encProd encBool (encProd encBool (encProd encProtoFiles
    (encProd encAPAKEPendingRegs (encProd encProtoServers encProtoClients)))))

/-- Framed tuple encoding of `PAKEtoAPAKEState` (`secParam` in unary). -/
abbrev encProtoState : PAKEtoAPAKEState ↪ List Bool :=
  protoStateEquiv.toEmbedding.trans encProtoStateTuple

private def decProtoState : Decoder encProtoState :=
  (Decoder.unary.pair (Decoder.bool.pair (Decoder.bool.pair
    ((Decoder.list (decAPAKEUserId.pair decPwdFileEntry)).pair
      ((Decoder.list (decAPAKEUserId.pair decAPAKEPendingReg)).pair
        ((Decoder.list (decPAKESessionId.pair decServerSessionRec)).pair
          (Decoder.list (decPAKESessionId.pair decClientSessionRec)))))))).mapEquiv protoStateEquiv

/-- Equivalence unpacking `PAKEPartyRecord PAKEKeyBundle`. -/
@[expose] port_equiv pakePartyRecordEquiv :
    PAKEPartyRecord PAKEKeyBundle ≃ List Bool × PAKEStatus × Option PAKEKeyBundle where
  | ⟨pw, st, k⟩ <=> (pw, st, k)

/-- Framed tuple encoding of `PAKEPartyRecord PAKEKeyBundle`. -/
abbrev encPAKEPartyRecord : PAKEPartyRecord PAKEKeyBundle ↪ List Bool :=
  pakePartyRecordEquiv.toEmbedding.trans (encProd encBits (encProd encPAKEStatus encOptBundle))

private def decPAKEPartyRecord : Decoder encPAKEPartyRecord :=
  (Decoder.bits.pair (decPAKEStatus.pair (Decoder.option decPAKEKeyBundle))).mapEquiv
    pakePartyRecordEquiv

/-- Framed association-list encoding of `PAKEState.sessions` for `PAKEKeyBundle`. -/
abbrev encPAKESessions : List (PAKESessionKey × PAKEPartyRecord PAKEKeyBundle) ↪ List Bool :=
  encList (encProd encPAKESessionKey encPAKEPartyRecord)

/-- Equivalence unpacking `PAKEState PAKEKeyBundle` in field order. -/
@[expose] port_equiv pakeStateEquiv :
    PAKEState PAKEKeyBundle ≃
      ℕ × Bool × Bool × List (PAKESessionKey × PAKEPartyRecord PAKEKeyBundle) where
  | ⟨sp, c0, c1, ss⟩ <=> (sp, c0, c1, ss)

/-- Framed tuple encoding of the unpacked `PAKEState PAKEKeyBundle` fields. -/
abbrev encPAKEStateTuple :
    ℕ × Bool × Bool × List (PAKESessionKey × PAKEPartyRecord PAKEKeyBundle) ↪ List Bool :=
  encProd encUnary (encProd encBool (encProd encBool encPAKESessions))

/-- Framed tuple encoding of `PAKEState PAKEKeyBundle` (`secParam` in unary). -/
abbrev encPAKEState : PAKEState PAKEKeyBundle ↪ List Bool :=
  pakeStateEquiv.toEmbedding.trans encPAKEStateTuple

private def decPAKEState : Decoder encPAKEState :=
  (Decoder.unary.pair (Decoder.bool.pair (Decoder.bool.pair
    (Decoder.list (decPAKESessionKey.pair decPAKEPartyRecord))))).mapEquiv pakeStateEquiv

/-- Equivalence unpacking `RealLocalState` into `(proto, pake, ro)`. -/
@[expose] port_equiv realLocalStateEquiv :
    RealLocalState ≃
      PAKEtoAPAKEState × PAKEState PAKEKeyBundle × List (PAKEtoAPAKEHashQuery × List Bool) where
  | ⟨pr, pk, ro⟩ <=> (pr, pk, ro)

/-- Framed tuple encoding of the unpacked `RealLocalState` fields (`ro` last, carrying length
coefficient `1`). -/
abbrev encRealLocalStateTuple :
    PAKEtoAPAKEState × PAKEState PAKEKeyBundle × List (PAKEtoAPAKEHashQuery × List Bool) ↪
      List Bool :=
  encProd encProtoState (encProd encPAKEState encPAKEtoAPAKEROCache)

/-- Framed tuple encoding of `RealLocalState`. -/
abbrev encRealLocalState : RealLocalState ↪ List Bool :=
  realLocalStateEquiv.toEmbedding.trans encRealLocalStateTuple

/-- Total decoder for `encRealLocalState`. -/
def decRealLocalState : Decoder encRealLocalState :=
  (decProtoState.pair (decPAKEState.pair
    (Decoder.list (decPAKEtoAPAKEHashQuery.pair Decoder.bits)))).mapEquiv realLocalStateEquiv

/-- Unary reserve potential of `RealLocalState`: `8` bits per password bit of each undelivered
staged registration plus `8` bits per `(uid, pw)` bit of each unsalted client session. -/
@[expose] def realReserve (st : RealLocalState) : ℕ :=
  8 * assocWeightSum (fun _ r => if r.delivered then 0 else r.password.length)
      st.proto.pendingRegs +
    8 * assocWeightSum (fun _ r => if r.salt.isNone then r.uid.raw.length + r.pw.length else 0)
      st.proto.clientSessions

/-- Reserve-encoded bit length of a `RealLocalState`. -/
abbrev realResLen (st : RealLocalState) : ℕ :=
  (encWithReserve encRealLocalState realReserve st).length

/-! ### 2. Encoded-length identities and sanitization bound -/

private theorem length_encProtoState (s : PAKEtoAPAKEState) :
    (encProtoState s).length =
      2 * s.secParam + 2 * (encProtoFiles s.files).length +
        2 * (encAPAKEPendingRegs s.pendingRegs).length +
        2 * (encProtoServers s.serverSessions).length +
        (encProtoClients s.clientSessions).length + 10 := by
  change (encProtoStateTuple (s.secParam, s.serverCorrupt, s.clientCorrupt, s.files,
    s.pendingRegs, s.serverSessions, s.clientSessions)).length = _
  enc_len

private theorem length_encPAKEState (pk : PAKEState PAKEKeyBundle) :
    (encPAKEState pk).length = 2 * pk.secParam + (encPAKESessions pk.sessions).length + 7 := by
  change (encPAKEStateTuple (pk.secParam, pk.corrupt0, pk.corrupt1, pk.sessions)).length = _
  enc_len

private theorem length_encRealLocalState (st : RealLocalState) :
    (encRealLocalState st).length =
      2 * (encProtoState st.proto).length + 2 * (encPAKEState st.pake).length +
        (encPAKEtoAPAKEROCache st.ro).length + 2 := by
  change (encRealLocalStateTuple (st.proto, st.pake, st.ro)).length = _
  enc_len

private theorem length_encPAKEPartyRecord (r : PAKEPartyRecord PAKEKeyBundle) :
    (encPAKEPartyRecord r).length =
      2 * r.password.length + 2 * (encPAKEStatus r.status).length +
        (encOptBundle r.key).length + 2 := by
  change (encProd encBits (encProd encPAKEStatus encOptBundle) (r.password, r.status, r.key)).length
    = _
  enc_len

private theorem length_encServerSessionRec (r : ServerSessionRec) :
    (encServerSessionRec r).length =
      2 * r.uid.raw.length + 2 * r.salt.length +
        (encSilentOption encAPAKEOutputBits r.outcome).length + 2 := by
  have : (encAPAKEUserId r.uid).length = r.uid.raw.length := rfl
  change (encProd encAPAKEUserId (encProd encBits (encSilentOption encAPAKEOutputBits))
    (r.uid, r.salt, r.outcome)).length = _
  enc_len

private theorem length_encClientSessionRec (r : ClientSessionRec) :
    (encClientSessionRec r).length =
      2 * r.uid.raw.length + 2 * r.pw.length + 2 * (encOptBits r.salt).length +
        (encSilentOption encAPAKEOutputBits r.outcome).length + 3 := by
  have : (encAPAKEUserId r.uid).length = r.uid.raw.length := rfl
  change (encProd encAPAKEUserId (encProd encBits
    (encProd encOptBits (encSilentOption encAPAKEOutputBits)))
    (r.uid, r.pw, r.salt, r.outcome)).length = _
  enc_len

/-- `cleanRealLocalState` increases `realResLen` by at most `4 * κ`. -/
theorem length_cleanRealLocalState_le (saltLen outLen keyLen kcLen : ℕ → ℕ) (κ : ℕ)
    (st : RealLocalState) :
    realResLen (cleanRealLocalState saltLen outLen keyLen kcLen κ st) ≤ realResLen st + 4 * κ := by
  have hfs : (encProtoFiles
      (cleanRealLocalState saltLen outLen keyLen kcLen κ st).proto.files).length ≤
      (encProtoFiles st.proto.files).length :=
    length_encList_map_le _ _ fun ⟨u, f⟩ _ => by
      have h1 := length_clampWord_le_self (saltLen κ) f.salt
      have h2 := length_clampWord_le_self (outLen κ) f.rw
      change (encProd encAPAKEUserId (encProd encBits (encProd encBits encBool))
        (u, (clampWord (saltLen κ) f.salt, clampWord (outLen κ) f.rw, f.compromised))).length ≤
        (encProd encAPAKEUserId (encProd encBits (encProd encBits encBool))
          (u, (f.salt, f.rw, f.compromised))).length
      enc_len
  have hps : (encPAKESessions
      (cleanRealLocalState saltLen outLen keyLen kcLen κ st).pake.sessions).length ≤
      (encPAKESessions st.pake.sessions).length :=
    length_encList_map_le _ _ fun ⟨k, r⟩ _ => by
      dsimp only
      split_ifs
      · have hk : (encOptBundle (r.key.map (cleanPAKEKeyBundle (keyLen κ) (kcLen κ)))).length ≤
            (encOptBundle r.key).length := by
          cases r.key with
          | none => exact le_rfl
          | some b =>
            have l1 := length_clampWord_le_self (keyLen κ) b.key
            have l2 := length_clampWord_le_self (kcLen κ) b.kcS
            have l3 := length_clampWord_le_self (kcLen κ) b.kcC
            simp only [Option.map_some, encOptBundle, encSilentOption_some, List.length_cons,
              length_encPAKEKeyBundle, cleanPAKEKeyBundle]
            omega
        have h1 := length_encPAKEPartyRecord
          { r with key := r.key.map (cleanPAKEKeyBundle (keyLen κ) (kcLen κ)) }
        have h2 := length_encPAKEPartyRecord r
        dsimp only at h1
        enc_len
      · exact le_rfl
  have hro : (encPAKEtoAPAKEROCache
      (cleanRealLocalState saltLen outLen keyLen kcLen κ st).ro).length ≤
      (encPAKEtoAPAKEROCache st.ro).length :=
    length_encList_map_le _ _ fun ⟨q, v⟩ _ => by
      have := length_clampWord_le_self (outLen κ) v
      enc_len
  have hres : realReserve (cleanRealLocalState saltLen outLen keyLen kcLen κ st) =
      realReserve st := rfl
  simp only [realResLen, length_encWithReserve, hres, length_encRealLocalState,
    length_encProtoState, length_encPAKEState]
  dsimp only [cleanRealLocalState] at hfs hps hro ⊢
  omega

/-! ### 3. Shared single-table growth helpers -/

private theorem ro_memoize_growth {k : ℕ} {hq : PAKEtoAPAKEHashQuery}
    {ro : List (PAKEtoAPAKEHashQuery × List Bool)} (hro : ∀ e ∈ ro, e.2.length ≤ k)
    {res : List Bool × List (PAKEtoAPAKEHashQuery × List Bool)}
    (hm : res ∈ (memoize (fun _ => BitString.uniformBits k) hq ro).eval.support) :
    res.1.length ≤ k ∧
      (encPAKEtoAPAKEROCache res.2).length ≤
        (encPAKEtoAPAKEROCache ro).length + 8 * hq.uid.raw.length + 8 * hq.salt.length +
          4 * hq.pw.length + 2 * k + 11 := by
  simp only [ProbComp.eval_memoize, BitString.eval_uniformBits] at hm
  obtain ⟨hv, -, hlen⟩ := memoize_call_size_le encPAKEtoAPAKEHashQuery encBits
    (fun _ => BitString.uniformList k) hq ro k hro
    (fun _ h => (BitString.length_of_mem_support_uniformList h).le) res hm
  rw [length_encPAKEtoAPAKEHashQuery] at hlen
  exact ⟨hv, by
    dsimp only [encPAKEtoAPAKEROCache]
    omega⟩

private theorem proto_setFile_none_eq {pr : PAKEtoAPAKEState} {u : APAKEUserId}
    (e : PwdFileEntry) (hf : pr.getFile u = none) :
    (encProtoState (pr.setFile u e)).length =
      (encProtoState pr).length + 8 * u.raw.length + 8 * e.salt.length + 8 * e.rw.length + 18 := by
  have hl := length_encList_upsertAssoc_of_none (encProd encAPAKEUserId encPwdFileEntry) e hf
  have he : (encProd encAPAKEUserId encPwdFileEntry (u, e)).length =
      2 * u.raw.length + 2 * e.salt.length + 2 * e.rw.length + 4 := by
    have : (encAPAKEUserId u).length = u.raw.length := rfl
    change (encProd encAPAKEUserId (encProd encBits (encProd encBits encBool))
      (u, (e.salt, e.rw, e.compromised))).length = _
    enc_len
  simp only [length_encProtoState, PAKEtoAPAKEState.setFile, encProtoFiles] at hl ⊢
  omega

private theorem pake_newSession_le (pk : PAKEState PAKEKeyBundle) (p : Fin 2)
    (sid : PAKESessionId) (pw : List Bool) :
    (encPAKEState (fpakeOnInput p (.newSession sid pw) pk).2).length ≤
      (encPAKEState pk).length + 4 * sid.raw.length + 4 * pw.length + 27 := by
  dsimp only [fpakeOnInput]
  cases pk.isCorrupt p <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> try omega
  cases hr : pk.getRecord p sid with
  | some _ =>
    dsimp only
    omega
  | none =>
    have hl := length_encList_upsertAssoc_of_none (encProd encPAKESessionKey encPAKEPartyRecord)
      { password := pw } hr
    have hk := length_encPAKESessionKey_le { party := p, sid := sid }
    have hrec := length_encPAKEPartyRecord { password := pw }
    have hst := length_encPAKEStatus_le .fresh
    simp only [encOptBundle, encSilentOption_none, List.length_nil] at hrec
    dsimp only at hk hrec
    have he : (encProd encPAKESessionKey encPAKEPartyRecord
        ({ party := p, sid := sid }, { password := pw })).length ≤
        2 * sid.raw.length + 2 * pw.length + 13 := by enc_len
    simp only [length_encPAKEState, PAKEState.setRecord, encPAKESessions] at hl ⊢
    omega

private theorem pake_setRecord_some_le {pk : PAKEState PAKEKeyBundle} {p : Fin 2}
    {sid : PAKESessionId} {r : PAKEPartyRecord PAKEKeyBundle}
    (r' : PAKEPartyRecord PAKEKeyBundle) (d : ℕ) (hr : pk.getRecord p sid = some r)
    (hd : (encPAKEPartyRecord r').length ≤ (encPAKEPartyRecord r).length + d) :
    (encPAKEState (pk.setRecord p sid r')).length ≤ (encPAKEState pk).length + 2 * d := by
  have hl := length_encList_upsertAssoc_of_some (encProd encPAKESessionKey encPAKEPartyRecord)
    r' hr
  let k : PAKESessionKey := { party := p, sid := sid }
  have hp : (encProd encPAKESessionKey encPAKEPartyRecord (k, r')).length ≤
      (encProd encPAKESessionKey encPAKEPartyRecord (k, r)).length + d := by enc_len
  simp only [length_encPAKEState, PAKEState.setRecord, encPAKESessions, k] at hl hp ⊢
  omega

private theorem real_setFile_ro_le {st : RealLocalState} {u : APAKEUserId} {e : PwdFileEntry}
    {ro' : List (PAKEtoAPAKEHashQuery × List Bool)} (hf : st.proto.getFile u = none) :
    realResLen { st with proto := st.proto.setFile u e, ro := ro' } +
        (encPAKEtoAPAKEROCache st.ro).length =
      realResLen st + (encPAKEtoAPAKEROCache ro').length +
        16 * u.raw.length + 16 * e.salt.length + 16 * e.rw.length + 36 := by
  have hpf := proto_setFile_none_eq e hf
  simp only [realResLen, length_encWithReserve, length_encRealLocalState, realReserve,
    PAKEtoAPAKEState.setFile] at hpf ⊢
  omega

private theorem real_pure_le {α : Type} {y : α × RealLocalState} {a : α} {s' : RealLocalState}
    {B : ℕ} (hy : y ∈ (pure (a, s') : ProbComp _).eval.support) (h : realResLen s' ≤ B) :
    realResLen y.2 ≤ B := by
  rw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hy
  exact hy ▸ h

/-! ### 4. Transition growth bounds -/

private theorem realLocalCleanParty_register_growth {allowEnvCompromise : Bool}
    {saltLen outLen : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)} (i : Fin 2)
    (u : APAKEUserId) (pw : List Bool) {st : RealLocalState}
    {y : Option (APAKEOutput (List Bool)) × RealLocalState}
    (hy : y ∈ (realLocalCleanParty allowEnvCompromise saltLen outLen κ C i
      (.register u pw) st).eval.support) :
    realResLen y.2 ≤ realResLen st + 16 * u.raw.length + 32 * pw.length + 28 := by
  dsimp only [realLocalCleanParty] at hy
  by_cases hi : i ∈ C <;> simp only [hi, ↓reduceIte] at hy <;> try exact real_pure_le hy (by omega)
  by_cases h1 : i = 1 <;> simp only [h1, ↓reduceIte] at hy <;> try exact real_pure_le hy (by omega)
  cases hp : st.proto.getPendingReg u <;> rw [hp] at hy <;> try exact real_pure_le hy (by omega)
  refine real_pure_le hy ?_
  let reg : APAKEPendingReg := { password := pw, delivered := false }
  have hl := length_encList_upsertAssoc_of_none (encProd encAPAKEUserId encAPAKEPendingReg) reg hp
  have hw := assocWeightSum_upsertAssoc_of_none
    (fun (_ : APAKEUserId) (r : APAKEPendingReg) =>
      if r.delivered then 0 else r.password.length) reg hp
  have hr : (encAPAKEPendingReg reg).length = 2 * pw.length + 2 := length_encAPAKEPendingReg reg
  have he : (encProd encAPAKEUserId encAPAKEPendingReg (u, reg)).length =
      2 * u.raw.length + 2 * pw.length + 3 := by
    have : (encAPAKEUserId u).length = u.raw.length := rfl
    enc_len
  simp only [realResLen, length_encWithReserve, length_encRealLocalState, length_encProtoState,
    realReserve, PAKEtoAPAKEState.setPendingReg, encAPAKEPendingRegs, reg, Bool.false_eq_true,
    ↓reduceIte] at hl hw he ⊢
  omega

private theorem realLocalCleanParty_clientSession_growth {allowEnvCompromise : Bool}
    {saltLen outLen : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)} (i : Fin 2)
    (sid : PAKESessionId) (u : APAKEUserId) (pw : List Bool) {st : RealLocalState}
    {y : Option (APAKEOutput (List Bool)) × RealLocalState}
    (hy : y ∈ (realLocalCleanParty allowEnvCompromise saltLen outLen κ C i
      (.clientSession sid u pw) st).eval.support) :
    realResLen y.2 ≤
      realResLen st + 8 * sid.raw.length + 24 * u.raw.length + 24 * pw.length + 18 := by
  dsimp only [realLocalCleanParty] at hy
  by_cases hi : i ∈ C <;> simp only [hi, ↓reduceIte] at hy <;> try exact real_pure_le hy (by omega)
  by_cases h1 : i = 1 <;> simp only [h1, ↓reduceIte] at hy <;> try exact real_pure_le hy (by omega)
  cases hc : st.proto.getClient sid <;> rw [hc] at hy <;> try exact real_pure_le hy (by omega)
  refine real_pure_le hy ?_
  let r : ClientSessionRec := { uid := u, pw := pw }
  have hl := length_encList_upsertAssoc_of_none (encProd encPAKESessionId encClientSessionRec) r hc
  have hw := assocWeightSum_upsertAssoc_of_none
    (fun (_ : PAKESessionId) (c : ClientSessionRec) =>
      if c.salt.isNone then c.uid.raw.length + c.pw.length else 0) r hc
  have hr := length_encClientSessionRec r
  simp only [r, encOptBits, encSilentOption_none, List.length_nil] at hr
  have he : (encProd encPAKESessionId encClientSessionRec (sid, r)).length =
      2 * sid.raw.length + 2 * u.raw.length + 2 * pw.length + 4 := by
    have : (encPAKESessionId sid).length = sid.raw.length := rfl
    dsimp only [r]
    enc_len
  simp only [realResLen, length_encWithReserve, length_encRealLocalState, length_encProtoState,
    realReserve, PAKEtoAPAKEState.setClient, encProtoClients, r, Option.isNone_none,
    ↓reduceIte] at hl hw he ⊢
  omega

private theorem realLocalCleanParty_compromiseFile_eq {allowEnvCompromise : Bool}
    {saltLen outLen : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)} (i : Fin 2)
    (u : APAKEUserId) {st : RealLocalState}
    {y : Option (APAKEOutput (List Bool)) × RealLocalState}
    (hy : y ∈ (realLocalCleanParty allowEnvCompromise saltLen outLen κ C i
      (.compromiseFile u) st).eval.support) :
    realResLen y.2 = realResLen st := by
  have hp : ∀ {s'}, y ∈ (pure (none, s') : ProbComp _).eval.support → y.2 = s' := fun h => by
    rw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at h
    exact congrArg Prod.snd h
  dsimp only [realLocalCleanParty] at hy
  by_cases hi : i ∈ C <;> simp only [hi, ↓reduceIte] at hy <;> try rw [hp hy]
  cases hcd : allowEnvCompromise && decide (i = 0) <;>
    simp only [hcd, Bool.false_eq_true, ↓reduceIte] at hy <;> try rw [hp hy]
  cases hf : st.proto.getFile u <;> rw [hf] at hy <;> rw [hp hy]
  rename_i f
  have hl := length_encList_upsertAssoc_of_some (encProd encAPAKEUserId encPwdFileEntry)
    { f with compromised := true } hf
  have he : (encProd encAPAKEUserId encPwdFileEntry (u, { f with compromised := true })).length =
      (encProd encAPAKEUserId encPwdFileEntry (u, f)).length := by
    change (encProd encAPAKEUserId (encProd encBits (encProd encBits encBool))
      (u, (f.salt, f.rw, true))).length =
      (encProd encAPAKEUserId (encProd encBits (encProd encBits encBool))
        (u, (f.salt, f.rw, f.compromised))).length
    enc_len
  simp only [realResLen, length_encWithReserve, length_encRealLocalState, length_encProtoState,
    realReserve, PAKEtoAPAKEState.setFile, encProtoFiles] at hl ⊢
  omega

/-- Additive reserve-encoded growth bound for `realLocalCleanParty` on all party inputs from any
`RealCleanInv` state. -/
theorem realLocalCleanParty_growth {allowEnvCompromise : Bool}
    {saltLen outLen keyLen kcLen : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    (i : Fin 2) (x : APAKEInput) {st : RealLocalState}
    (hinv : RealCleanInv saltLen outLen keyLen kcLen κ st)
    {y : Option (APAKEOutput (List Bool)) × RealLocalState}
    (hy : y ∈ (realLocalCleanParty allowEnvCompromise saltLen outLen κ C i x st).eval.support) :
    realResLen y.2 ≤ realResLen st + 32 * (apakePartyPort.query (i, x)).length +
      24 * saltLen κ + 18 * outLen κ + 82 := by
  have hq := apakeInputSize_le_partyQuery i x
  rcases hinv with ⟨hfs, -, -, hro⟩
  cases x with
  | register u pw =>
    dsimp only [apakeInputSize] at hq
    exact (realLocalCleanParty_register_growth i u pw hy).trans (by omega)
  | clientSession sid u pw =>
    dsimp only [apakeInputSize] at hq
    exact (realLocalCleanParty_clientSession_growth i sid u pw hy).trans (by omega)
  | compromiseFile u =>
    exact (realLocalCleanParty_compromiseFile_eq i u hy).le.trans (by omega)
  | storePwdFile u pw =>
    dsimp only [realLocalCleanParty, apakeInputSize] at hy hq
    by_cases hi : i ∈ C <;> simp only [hi, ↓reduceIte] at hy <;>
      try exact real_pure_le hy (by omega)
    by_cases h0 : i = 0 <;> simp only [h0, ↓reduceIte] at hy <;>
      try exact real_pure_le hy (by omega)
    cases hf : st.proto.getFile u <;> rw [hf] at hy <;> try exact real_pure_le hy (by omega)
    simp only [ProbComp.eval_bind, ProbComp.eval_pure, BitString.eval_uniformBits,
      PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hy
    rcases hy with ⟨sa, hsa, ⟨rw, ro'⟩, hm, rfl⟩
    have lsa := BitString.length_of_mem_support_uniformList hsa
    obtain ⟨lrw, lro⟩ := ro_memoize_growth hro hm
    have hsf := real_setFile_ro_le (st := st)
      (e := { salt := sa, rw := rw, compromised := st.proto.serverCorrupt }) (ro' := ro') hf
    dsimp only at lrw lro hsf ⊢
    omega
  | serverSession sid u =>
    dsimp only [realLocalCleanParty, apakeInputSize] at hy hq
    by_cases hi : i ∈ C <;> simp only [hi, ↓reduceIte] at hy <;>
      try exact real_pure_le hy (by omega)
    by_cases h0 : i = 0 <;> simp only [h0, ↓reduceIte] at hy <;>
      try exact real_pure_le hy (by omega)
    cases hf : st.proto.getFile u <;> cases hs : st.proto.getServer sid <;>
      rw [hf, hs] at hy <;> try exact real_pure_le hy (by omega)
    rename_i f
    refine real_pure_le hy ?_
    obtain ⟨lfs, lfr⟩ := hfs (u, f) (List.mem_of_lookup_eq_some hf)
    have hl := length_encList_upsertAssoc_of_none (encProd encPAKESessionId encServerSessionRec)
      { uid := u, salt := f.salt } hs
    have hr := length_encServerSessionRec { uid := u, salt := f.salt }
    simp only [encSilentOption_none, List.length_nil] at hr
    have he : (encProd encPAKESessionId encServerSessionRec
        (sid, { uid := u, salt := f.salt })).length =
        2 * sid.raw.length + 2 * u.raw.length + 2 * f.salt.length + 3 := by
      have : (encPAKESessionId sid).length = sid.raw.length := rfl
      enc_len
    have hpk := pake_newSession_le st.pake 0 sid f.rw
    simp only [realResLen, length_encWithReserve, length_encRealLocalState, length_encProtoState,
      realReserve, PAKEtoAPAKEState.setServer, encProtoServers] at hl ⊢
    dsimp only at lfs lfr
    omega
  | poll _ =>
    dsimp only [realLocalCleanParty] at hy
    split_ifs at hy <;> exact real_pure_le hy (by omega)

private theorem realLocalCleanOuterNet_deliverRegister_growth {saltLen outLen keyLen kcLen : ℕ → ℕ}
    {κ : ℕ} {C : Finset (Fin 2)} (u : APAKEUserId) {st : RealLocalState}
    (hinv : RealCleanInv saltLen outLen keyLen kcLen κ st)
    {y : PAKEtoAPAKENetR × RealLocalState}
    (hy : y ∈ (realLocalCleanOuterNet saltLen outLen keyLen κ C
      (.deliverRegister u) st).eval.support) :
    realResLen y.2 ≤ realResLen st + 24 * u.raw.length + 24 * saltLen κ + 18 * outLen κ + 47 := by
  dsimp only [realLocalCleanOuterNet] at hy
  by_cases h1 : (1 : Fin 2) ∈ C <;> simp only [h1, ↓reduceIte] at hy <;>
    try exact real_pure_le hy (by omega)
  cases hp : st.proto.getPendingReg u <;> rw [hp] at hy <;> try exact real_pure_le hy (by omega)
  rename_i reg
  dsimp only at hy
  cases hd : reg.delivered <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hy <;>
    try exact real_pure_le hy (by omega)
  set pr₁ := st.proto.setPendingReg u { reg with delivered := true } with hpr₁
  have hlp := length_encList_upsertAssoc_of_some (encProd encAPAKEUserId encAPAKEPendingReg)
    { reg with delivered := true } hp
  have hep : (encProd encAPAKEUserId encAPAKEPendingReg (u, { reg with delivered := true })).length
      = (encProd encAPAKEUserId encAPAKEPendingReg (u, reg)).length := by
    have l1 : (encAPAKEPendingReg { reg with delivered := true }).length =
        2 * reg.password.length + 2 := length_encAPAKEPendingReg _
    have l2 := length_encAPAKEPendingReg reg
    enc_len
  have hwp := assocWeightSum_upsertAssoc_of_some
    (fun (_ : APAKEUserId) (r : APAKEPendingReg) =>
      if r.delivered then 0 else r.password.length) { reg with delivered := true } hp
  simp only [hd, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hwp
  have hs₁ : realResLen { st with proto := pr₁ } + 16 * reg.password.length = realResLen st := by
    simp only [hpr₁, realResLen, length_encWithReserve, length_encRealLocalState,
      length_encProtoState, realReserve, PAKEtoAPAKEState.setPendingReg,
      encAPAKEPendingRegs] at hlp ⊢
    omega
  cases hf : pr₁.getFile u <;> rw [hf] at hy
  · simp only [ProbComp.eval_bind, ProbComp.eval_pure, BitString.eval_uniformBits,
      PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hy
    rcases hy with ⟨sa, hsa, ⟨rw, ro'⟩, hm, rfl⟩
    have lsa := BitString.length_of_mem_support_uniformList hsa
    rcases hinv with ⟨-, -, -, hro⟩
    obtain ⟨lrw, lro⟩ := ro_memoize_growth hro hm
    have hsf := real_setFile_ro_le (st := { st with proto := pr₁ })
      (e := { salt := sa, rw := rw, compromised := pr₁.serverCorrupt }) (ro' := ro') hf
    dsimp only at lrw lro hsf ⊢
    omega
  · exact real_pure_le hy (by omega)

private theorem realLocalCleanOuterNet_deliverSalt_growth {saltLen outLen keyLen kcLen : ℕ → ℕ}
    {κ : ℕ} {C : Finset (Fin 2)} (sid : PAKESessionId) (salt : List Bool) {st : RealLocalState}
    (hinv : RealCleanInv saltLen outLen keyLen kcLen κ st)
    {y : PAKEtoAPAKENetR × RealLocalState}
    (hy : y ∈ (realLocalCleanOuterNet saltLen outLen keyLen κ C
      (.deliverSalt sid salt) st).eval.support) :
    realResLen y.2 ≤
      realResLen st + 8 * sid.raw.length + 16 * salt.length + 10 * outLen κ + 73 := by
  dsimp only [realLocalCleanOuterNet] at hy
  by_cases h1 : (1 : Fin 2) ∈ C <;> simp only [h1, ↓reduceIte] at hy <;>
    try exact real_pure_le hy (by omega)
  cases hc : st.proto.getClient sid <;> rw [hc] at hy <;> try exact real_pure_le hy (by omega)
  rename_i r
  dsimp only at hy
  cases hsa : r.salt <;> rw [hsa] at hy <;> try exact real_pure_le hy (by omega)
  simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
    PMF.mem_support_pure_iff] at hy
  rcases hy with ⟨⟨rw, ro'⟩, hm, rfl⟩
  rcases hinv with ⟨-, -, -, hro⟩
  obtain ⟨lrw, lro⟩ := ro_memoize_growth hro hm
  have hpk := pake_newSession_le st.pake 1 sid rw
  have hlc := length_encList_upsertAssoc_of_some (encProd encPAKESessionId encClientSessionRec)
    { r with salt := some salt } hc
  have hrc1 := length_encClientSessionRec { r with salt := some salt }
  have hrc2 := length_encClientSessionRec r
  simp only [hsa, encOptBits, encSilentOption_some, encSilentOption_none, List.length_cons,
    List.length_nil, encBits_apply] at hrc1 hrc2
  have hec : (encProd encPAKESessionId encClientSessionRec
      (sid, { r with salt := some salt })).length =
      (encProd encPAKESessionId encClientSessionRec (sid, r)).length + 2 * salt.length + 2 := by
    enc_len
  have hwc := assocWeightSum_upsertAssoc_of_some
    (fun (_ : PAKESessionId) (c : ClientSessionRec) =>
      if c.salt.isNone then c.uid.raw.length + c.pw.length else 0) { r with salt := some salt } hc
  simp only [hsa, Option.isNone_none, Option.isNone_some, Bool.false_eq_true, ↓reduceIte,
    Nat.add_zero] at hwc
  simp only [realResLen, length_encWithReserve, length_encRealLocalState, length_encProtoState,
    realReserve, PAKEtoAPAKEState.setClient, encProtoClients] at hlc ⊢
  dsimp only at lrw lro
  omega

private theorem length_enc_confirmDec (tag exp key : List Bool) (L : ℕ) :
    (encAPAKEOutputBits (if tag = exp ∧ key.length = L then .key key else .abort)).length ≤
      L + 1 :=
  length_encAPAKEOutputBits_le fun _ hk => by
    split_ifs at hk with h
    cases hk
    exact h.2.le

private theorem realLocalCleanOuterNet_deliverServerConfirm_growth
    {saltLen outLen keyLen : ℕ → ℕ}
    {κ : ℕ} {C : Finset (Fin 2)} (sid : PAKESessionId) (tagS : List Bool) {st : RealLocalState}
    {y : PAKEtoAPAKENetR × RealLocalState}
    (hy : y ∈ (realLocalCleanOuterNet saltLen outLen keyLen κ C
      (.deliverServerConfirm sid tagS) st).eval.support) :
    realResLen y.2 ≤ realResLen st + 4 * keyLen κ + 8 := by
  dsimp only [realLocalCleanOuterNet] at hy
  by_cases h1 : (1 : Fin 2) ∈ C <;> simp only [h1, ↓reduceIte] at hy <;>
    try exact real_pure_le hy (by omega)
  cases hc : st.proto.getClient sid <;> rw [hc] at hy <;> try exact real_pure_le hy (by omega)
  rename_i r
  dsimp only at hy
  cases hgd : r.salt.isSome && r.outcome.isNone <;>
    simp only [hgd, Bool.false_eq_true, ↓reduceIte] at hy <;> try exact real_pure_le hy (by omega)
  cases heb : extractBundle (fpakeOnInput 1 (.poll sid) st.pake).1 <;> rw [heb] at hy <;>
    try exact real_pure_le hy (by omega)
  rename_i b
  refine real_pure_le hy ?_
  let dec : APAKEOutput (List Bool) :=
    if tagS = b.kcS ∧ b.key.length = keyLen κ then .key b.key else .abort
  have hdec := length_enc_confirmDec tagS b.kcS b.key (keyLen κ)
  have hl := length_encList_upsertAssoc_of_some (encProd encPAKESessionId encClientSessionRec)
    { r with outcome := some dec } hc
  have hw := assocWeightSum_upsertAssoc_of_some
    (fun (_ : PAKESessionId) (c : ClientSessionRec) =>
      if c.salt.isNone then c.uid.raw.length + c.pw.length else 0)
    { r with outcome := some dec } hc
  have h1r := length_encClientSessionRec { r with outcome := some dec }
  have h2r := length_encClientSessionRec r
  simp only [encSilentOption_some, List.length_cons] at h1r
  have he : (encProd encPAKESessionId encClientSessionRec
      (sid, { r with outcome := some dec })).length ≤
      (encProd encPAKESessionId encClientSessionRec (sid, r)).length + keyLen κ + 2 := by
    dsimp only [dec] at h1r ⊢
    enc_len
  simp only [realResLen, length_encWithReserve, length_encRealLocalState, length_encProtoState,
    realReserve, PAKEtoAPAKEState.setClient, encProtoClients, dec] at hl hw he ⊢
  omega

private theorem realLocalCleanOuterNet_deliverClientConfirm_growth
    {saltLen outLen keyLen : ℕ → ℕ}
    {κ : ℕ} {C : Finset (Fin 2)} (sid : PAKESessionId) (tagC : List Bool) {st : RealLocalState}
    {y : PAKEtoAPAKENetR × RealLocalState}
    (hy : y ∈ (realLocalCleanOuterNet saltLen outLen keyLen κ C
      (.deliverClientConfirm sid tagC) st).eval.support) :
    realResLen y.2 ≤ realResLen st + 8 * keyLen κ + 16 := by
  dsimp only [realLocalCleanOuterNet] at hy
  by_cases h0 : (0 : Fin 2) ∈ C <;> simp only [h0, ↓reduceIte] at hy <;>
    try exact real_pure_le hy (by omega)
  cases hs : st.proto.getServer sid <;> rw [hs] at hy <;> try exact real_pure_le hy (by omega)
  rename_i r
  dsimp only at hy
  cases hgd : r.outcome.isNone <;> simp only [hgd, Bool.false_eq_true, ↓reduceIte] at hy <;>
    try exact real_pure_le hy (by omega)
  cases heb : extractBundle (fpakeOnInput 0 (.poll sid) st.pake).1 <;> rw [heb] at hy <;>
    try exact real_pure_le hy (by omega)
  rename_i b
  refine real_pure_le hy ?_
  let dec : APAKEOutput (List Bool) :=
    if tagC = b.kcC ∧ b.key.length = keyLen κ then .key b.key else .abort
  have hdec := length_enc_confirmDec tagC b.kcC b.key (keyLen κ)
  have hl := length_encList_upsertAssoc_of_some (encProd encPAKESessionId encServerSessionRec)
    { r with outcome := some dec } hs
  have h1r := length_encServerSessionRec { r with outcome := some dec }
  have h2r := length_encServerSessionRec r
  simp only [encSilentOption_some, List.length_cons] at h1r
  have he : (encProd encPAKESessionId encServerSessionRec
      (sid, { r with outcome := some dec })).length ≤
      (encProd encPAKESessionId encServerSessionRec (sid, r)).length + keyLen κ + 2 := by
    dsimp only [dec] at h1r ⊢
    enc_len
  simp only [realResLen, length_encWithReserve, length_encRealLocalState, length_encProtoState,
    realReserve, PAKEtoAPAKEState.setServer, encProtoServers, dec] at hl he ⊢
  omega

/-- Additive reserve-encoded growth bound for `realLocalCleanOuterNet` from any `RealCleanInv`
state. -/
theorem realLocalCleanOuterNet_growth {saltLen outLen keyLen kcLen : ℕ → ℕ}
    {κ : ℕ} {C : Finset (Fin 2)} (nq : PAKEtoAPAKENetQ) {st : RealLocalState}
    (hinv : RealCleanInv saltLen outLen keyLen kcLen κ st)
    {y : PAKEtoAPAKENetR × RealLocalState}
    (hy : y ∈ (realLocalCleanOuterNet saltLen outLen keyLen κ C nq st).eval.support) :
    realResLen y.2 ≤ realResLen st + 32 * (pakeToApakeOuterNetPort.query nq).length +
      24 * saltLen κ + 18 * outLen κ + 8 * keyLen κ + 82 := by
  have hq := outerNetQSize_le_query nq
  cases nq with
  | deliverRegister u =>
    dsimp only [outerNetQSize] at hq
    exact (realLocalCleanOuterNet_deliverRegister_growth u hinv hy).trans (by omega)
  | deliverSalt sid salt =>
    dsimp only [outerNetQSize] at hq
    exact (realLocalCleanOuterNet_deliverSalt_growth sid salt hinv hy).trans (by omega)
  | deliverServerConfirm sid tagS =>
    exact (realLocalCleanOuterNet_deliverServerConfirm_growth sid tagS hy).trans (by omega)
  | deliverClientConfirm sid tagC =>
    exact (realLocalCleanOuterNet_deliverClientConfirm_growth sid tagC hy).trans (by omega)
  | _ =>
    dsimp only [realLocalCleanOuterNet] at hy
    repeat' split at hy
    all_goals exact real_pure_le hy (by omega)

private theorem fpakeOnBackdoor_length_growth {keyLen kcLen : ℕ → ℕ} {κ : ℕ}
    (bq : PAKEBackQ PAKEKeyBundle) {pk : PAKEState PAKEKeyBundle} (hsp : pk.secParam = κ)
    (hps : ∀ e ∈ pk.sessions, e.2.status = .fresh → ∀ b, e.2.key = some b →
      b.key.length ≤ keyLen κ ∧ b.kcS.length ≤ kcLen κ ∧ b.kcC.length ≤ kcLen κ)
    {z : PAKEBackR × PAKEState PAKEKeyBundle}
    (hz : z ∈ (fpakeOnBackdoor (sampleKeyBundle keyLen kcLen) bq pk).eval.support) :
    (encPAKEState z.2).length ≤ (encPAKEState pk).length +
      2 * (pakeBundleBackPort.query bq).length + 4 * keyLen κ + 6 * kcLen κ + 8 := by
  have hq := pakeBackQSize_le_query bq
  let B := (encPAKEState pk).length + 2 * (pakeBundleBackPort.query bq).length +
    4 * keyLen κ + 6 * kcLen κ + 8
  have hp : ∀ {w}, z ∈ (pure w : ProbComp _).eval.support → z = w := fun h => by
    rwa [ProbComp.eval_pure, PMF.mem_support_pure_iff] at h
  have hle : (encPAKEState pk).length ≤ B := by omega
  have hsame : ∀ {r}, z ∈ (pure (r, pk) : ProbComp _).eval.support →
      (encPAKEState z.2).length ≤ B := fun h => hp h ▸ hle
  cases bq with
  | listSessions | readSession _ _ => exact hsame hz
  | testPwd sid p g =>
    rw [hp hz]
    cases hr : pk.getRecord p sid <;> dsimp only <;> try omega
    split_ifs <;> dsimp only <;> try omega
    all_goals
      refine (pake_setRecord_some_le _ 4 hr ?_).trans (by omega)
      have h1 := length_encPAKEStatus_le .compromised
      have h2 := length_encPAKEStatus_le .interrupted
      simp only [length_encPAKEPartyRecord]
      omega
  | newKey sid p c? =>
    dsimp only [fpakeOnBackdoor, pakeBackQSize] at hz hq
    cases hr : pk.getRecord p sid <;> rw [hr] at hz <;> try exact hsame hz
    rename_i rec
    dsimp only at hz
    cases hks : rec.key.isSome <;> simp only [hks, Bool.false_eq_true, ↓reduceIte] at hz <;>
      try exact hsame hz
    have hupd : ∀ k : PAKEKeyBundle, (encPAKEKeyBundle k).length ≤
        (c?.map fun b => (encPAKEKeyBundle b).length).getD 0 + 2 * keyLen κ + 3 * kcLen κ + 2 →
        (encPAKEState (pk.setRecord p sid { rec with key := some k })).length ≤ B := fun k hkL =>
      (pake_setRecord_some_le { rec with key := some k } ((encPAKEKeyBundle k).length + 1) hr (by
        simp only [length_encPAKEPartyRecord, encOptBundle, encSilentOption_some, List.length_cons]
        omega)).trans (by
          dsimp only [B]
          omega)
    split at hz
    · rename_i k hk
      rw [hp hz]
      refine hupd k ?_
      cases hst : rec.status <;> simp only [hst] at hk
      · dsimp only [PAKEState.freshPartnerKey] at hk
        repeat' split at hk
        all_goals first | cases hk | (
          rename_i hpr hcond
          obtain ⟨l1, l2, l3⟩ := hps _ (List.mem_of_lookup_eq_some hpr)
            (beq_iff_eq.mp (Bool.and_eq_true_iff.mp hcond).1) k hk
          rw [length_encPAKEKeyBundle]
          omega)
      · simp only [hk, Option.map_some, Option.getD_some]
        omega
      · cases hk
    · simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
        PMF.mem_support_pure_iff] at hz
      rcases hz with ⟨k, hk, rfl⟩
      obtain ⟨l1, l2, l3⟩ := lengths_of_mem_support_sampleKeyBundle (hsp ▸ hk)
      refine hupd k ?_
      rw [length_encPAKEKeyBundle]
      omega

/-- Additive reserve-encoded growth bound for `realLocalCleanSub` from any `RealCleanInv` state. -/
theorem realLocalCleanSub_growth {saltLen outLen keyLen kcLen : ℕ → ℕ}
    {κ : ℕ} {C : Finset (Fin 2)} (j : Fin 2)
    (sq : RoutedNetQ 2 (pakeToApakeSubIn j) (pakeToApakeSubBackQ j))
    {st : RealLocalState} (hinv : RealCleanInv saltLen outLen keyLen kcLen κ st)
    {y : PAKEtoAPAKELocalNetR × RealLocalState}
    (hy : y ∈ (realLocalCleanSub outLen keyLen kcLen κ C j sq st).eval.support) :
    realResLen y.2 ≤ realResLen st + 4 * ((pakeToApakeSubNetPort j).query sq).length +
      2 * outLen κ + 8 * keyLen κ + 12 * kcLen κ + 16 := by
  rcases hinv with ⟨-, hsp, hps, -⟩
  have hroStep : ∀ (hq : PAKEtoAPAKEHashQuery) (res : List Bool × _),
      res ∈ (memoize (fun _ => BitString.uniformBits (outLen κ)) hq st.ro).eval.support →
      realResLen { st with ro := res.2 } ≤
        realResLen st + 4 * (encPAKEtoAPAKEHashQuery hq).length + 2 * outLen κ + 3 := by
    intro hq res hm
    simp only [ProbComp.eval_memoize, BitString.eval_uniformBits] at hm
    have hg := memoize_cache_growth_le encPAKEtoAPAKEHashQuery encBits
      (fun _ => BitString.uniformList (outLen κ)) hq st.ro (outLen κ)
      (fun _ h => (BitString.length_of_mem_support_uniformList h).le) res hm
    simp only [realResLen, length_encWithReserve, length_encRealLocalState, realReserve,
      encPAKEtoAPAKEROCache] at hg ⊢
    omega
  match j, sq with
  | 0, .inl _ => exact real_pure_le hy (by omega)
  | 0, .inr bq =>
    simp only [realLocalCleanSub, ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
      PMF.mem_support_pure_iff] at hy
    rcases hy with ⟨z, hz, rfl⟩
    have hg := fpakeOnBackdoor_length_growth bq hsp hps hz
    have hql : (pakeBundleBackPort.query bq).length ≤
        ((pakeToApakeSubNetPort 0).query (.inr bq)).length := by
      change _ ≤ (true :: pakeBundleBackPort.query bq).length
      simp only [List.length_cons]
      omega
    simp only [realResLen, length_encWithReserve, length_encRealLocalState, realReserve]
    omega
  | 1, .inl (i, x) =>
    dsimp only [realLocalCleanSub] at hy
    split_ifs at hy
    · simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
        PMF.mem_support_pure_iff] at hy
      rcases hy with ⟨res, hm, rfl⟩
      have hql : (encPAKEtoAPAKEHashQuery x).length ≤
          ((pakeToApakeSubNetPort 1).query (.inl (i, x))).length := by
        change _ ≤ (false :: encProd encParty2 encPAKEtoAPAKEHashQuery (i, x)).length
        enc_len
      exact (hroStep x res hm).trans (by omega)
    · exact real_pure_le hy (by omega)
  | 1, .inr bq =>
    simp only [realLocalCleanSub, ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
      PMF.mem_support_pure_iff] at hy
    rcases hy with ⟨res, hm, rfl⟩
    have hql : (encPAKEtoAPAKEHashQuery bq).length ≤
        ((pakeToApakeSubNetPort 1).query (.inr bq)).length := by
      change _ ≤ (true :: encPAKEtoAPAKEHashQuery bq).length
      simp only [List.length_cons]
      omega
    exact (hroStep bq res hm).trans (by omega)

end Cslib.Crypto.Protocols.UC.PAKEtoAPAKE

end
