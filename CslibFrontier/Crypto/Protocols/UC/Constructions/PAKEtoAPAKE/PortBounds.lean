/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.PAKEtoAPAKE.WordPorts
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT

/-!
# Encoded-Length Bounds and Reply Constructors for `PAKE-to-aPAKE`

Shared library infrastructure (no cited result) supporting the strict-PPT certificates and
reachable reply-cap proofs for `PAKE-to-aPAKE` over the binary word ports of `WordPorts.lean`:

* Encoded-length bounds for the shared records, metadata snapshots, queries, and composed
  `pakeToApakeLocalNetPort` words.
* Polynomial-time `fun_prop` reply constructors for `PAKEBackR` and `PAKEtoAPAKENetR`.

Generic `assocWeightSum` hit/miss balance laws live in
`CslibFrontier/Foundations/Data/List/LookupUpdate.lean`, and the unary-reserve state codec and
`protocol_isPPT_of_reserve` builder live in
`CslibFrontier/Crypto/Protocols/UC/PPT/ReserveCodec.lean`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.apakeInputSize`,
  `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.outerNetQSize`,
  `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.pakeBackQSize`,
  `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.apakeBackQSize`: raw payload-length measures bounded by
  the corresponding encoded query lengths.

## Main results

* `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.apakeInputSize_le_partyQuery`,
  `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.outerNetQSize_le_query`,
  `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.pakeBackQSize_le_query`,
  `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.apakeBackQSize_le_query`: query-length lower bounds.
* `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.length_encAPAKEUserFlags_le`,
  `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.length_encPAKESessionViews_le`,
  `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.length_encAPAKESessionViews_le`: linear snapshot-length
  bounds in terms of `assocWeightSum`.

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
open Cslib.ForMathlib.List (assocWeightSum)

/-! ### 1. Record, snapshot, and port encoded-length bounds -/

/-- `encPAKEStatus` uses at most `2` bits. -/
theorem length_encPAKEStatus_le (st : PAKEStatus) : (encPAKEStatus st).length ≤ 2 := by
  cases st <;> simp [encPAKEStatus, pakeStatusEquiv]

private theorem length_encParty2_le (p : Fin 2) : (encParty2 p).length ≤ 1 := by
  fin_cases p <;> simp [encParty2, encFinEnum_fin_apply]

/-- `encPAKEPartyView` uses at most `6` bits. -/
theorem length_encPAKEPartyView_le (v : PAKEPartyView) : (encPAKEPartyView v).length ≤ 6 := by
  have h := length_encPAKEStatus_le v.status
  change (encProd encPAKEStatus encBool (v.status, v.completed)).length ≤ 6
  enc_len

/-- `encPAKESessionKey` has length at most `k.sid.raw.length + 3`. -/
theorem length_encPAKESessionKey_le (k : PAKESessionKey) :
    (encPAKESessionKey k).length ≤ k.sid.raw.length + 3 := by
  have h := length_encParty2_le k.party
  have hs : (encPAKESessionId k.sid).length = k.sid.raw.length := rfl
  change (encProd encParty2 encPAKESessionId (k.party, k.sid)).length ≤ k.sid.raw.length + 3
  enc_len

/-- `encAPAKESessionView` has length at most `2 * v.uid.raw.length + 7`. -/
theorem length_encAPAKESessionView_le (v : APAKESessionView) :
    (encAPAKESessionView v).length ≤ 2 * v.uid.raw.length + 7 := by
  have h := length_encPAKEStatus_le v.status
  have hu : (encAPAKEUserId v.uid).length = v.uid.raw.length := rfl
  change (encProd encAPAKEUserId (encProd encPAKEStatus encBool)
    (v.uid, v.status, v.completed)).length ≤ 2 * v.uid.raw.length + 7
  enc_len

/-- Exact encoded length of `PAKEKeyBundle`. -/
theorem length_encPAKEKeyBundle (b : PAKEKeyBundle) :
    (encPAKEKeyBundle b).length = 2 * b.key.length + 2 * b.kcS.length + b.kcC.length + 2 := by
  change (encProd encBits (encProd encBits encBits) (b.key, b.kcS, b.kcC)).length = _
  enc_len

/-- Exact encoded length of `PAKEtoAPAKEHashQuery`. -/
theorem length_encPAKEtoAPAKEHashQuery (q : PAKEtoAPAKEHashQuery) :
    (encPAKEtoAPAKEHashQuery q).length =
      2 * q.uid.raw.length + 2 * q.salt.length + q.pw.length + 2 := by
  have hu : (encAPAKEUserId q.uid).length = q.uid.raw.length := rfl
  change (encProd encAPAKEUserId (encProd encBits encBits) (q.uid, q.salt, q.pw)).length = _
  enc_len

/-- Exact encoded length of `APAKEPendingReg`. -/
theorem length_encAPAKEPendingReg (r : APAKEPendingReg) :
    (encAPAKEPendingReg r).length = 2 * r.password.length + 2 := by
  change (encProd encBits encBool (r.password, r.delivered)).length = _
  enc_len

/-- Upper bound on `encAPAKEOutputBits` when any `.key k` has length at most `B`. -/
theorem length_encAPAKEOutputBits_le {o : APAKEOutput (List Bool)} {B : ℕ}
    (h : ∀ k, o = .key k → k.length ≤ B) : (encAPAKEOutputBits o).length ≤ B + 1 := by
  cases o with
  | abort => simp [encAPAKEOutputBits, apakeOutputBitsEquiv, encOptBits]
  | key k =>
    have hk := h k rfl
    change (encSilentOption encBits (some k)).length ≤ B + 1
    enc_len

/-- Linear bound on `encAPAKEUserFlags` in terms of user-identifier lengths. -/
theorem length_encAPAKEUserFlags_le (xs : List (APAKEUserId × Bool)) :
    (encAPAKEUserFlags xs).length ≤ 5 * assocWeightSum (fun u _ => u.raw.length + 1) xs := by
  induction xs with
  | nil => simp [encAPAKEUserFlags, assocWeightSum]
  | cons hd tl ih =>
    rcases hd with ⟨u, b⟩
    have hu : (encAPAKEUserId u).length = u.raw.length := rfl
    have he : (encProd encAPAKEUserId encBool (u, b)).length = 2 * u.raw.length + 2 := by enc_len
    simp only [encAPAKEUserFlags, length_encList, assocWeightSum, List.map_cons,
      List.sum_cons] at ih ⊢
    omega

/-- Linear bound on `encPAKESessionViews` in terms of session-identifier lengths. -/
theorem length_encPAKESessionViews_le (xs : List (PAKESessionKey × PAKEPartyView)) :
    (encPAKESessionViews xs).length ≤
      27 * assocWeightSum (fun k _ => k.sid.raw.length + 1) xs := by
  induction xs with
  | nil => simp [encPAKESessionViews, assocWeightSum]
  | cons hd tl ih =>
    rcases hd with ⟨k, v⟩
    have hk := length_encPAKESessionKey_le k
    have hv := length_encPAKEPartyView_le v
    have he : (encProd encPAKESessionKey encPAKEPartyView (k, v)).length ≤
        2 * k.sid.raw.length + 13 := by enc_len
    simp only [encPAKESessionViews, length_encList, assocWeightSum, List.map_cons,
      List.sum_cons] at ih ⊢
    omega

/-- Linear bound on `encAPAKESessionViews` in terms of session- and user-identifier lengths. -/
theorem length_encAPAKESessionViews_le (xs : List (PAKESessionKey × APAKESessionView)) :
    (encAPAKESessionViews xs).length ≤
      29 * assocWeightSum (fun k v => k.sid.raw.length + v.uid.raw.length + 1) xs := by
  induction xs with
  | nil => simp [encAPAKESessionViews, assocWeightSum]
  | cons hd tl ih =>
    rcases hd with ⟨k, v⟩
    have hk := length_encPAKESessionKey_le k
    have hv := length_encAPAKESessionView_le v
    have he : (encProd encPAKESessionKey encAPAKESessionView (k, v)).length ≤
        2 * k.sid.raw.length + 2 * v.uid.raw.length + 14 := by enc_len
    simp only [encAPAKESessionViews, length_encList, assocWeightSum, List.map_cons,
      List.sum_cons] at ih ⊢
    omega

/-- Exact encoded length of an outer query on `pakeToApakeLocalNetPort`. -/
theorem length_localNet_query_outer (q : PAKEtoAPAKENetQ) :
    (pakeToApakeLocalNetPort.query (.outer q)).length =
      (pakeToApakeOuterNetPort.query q).length + 1 := rfl

/-- A subroutine query's encoded length is at most its composed `pakeToApakeLocalNetPort` length. -/
theorem length_localNet_query_sub_ge (j : Fin 2)
    (q : RoutedNetQ 2 (pakeToApakeSubIn j) (pakeToApakeSubBackQ j)) :
    ((pakeToApakeSubNetPort j).query q).length ≤
      (pakeToApakeLocalNetPort.query (.sub j q)).length := by
  change _ ≤ (true :: encProd (encFinite (Fin 2)) encBits
    (j, (pakeToApakeSubNetPort j).query q)).length
  enc_len

/-- Exact encoded length of an outer reply on `pakeToApakeLocalNetPort`. -/
theorem length_localNet_reply_outer (r : PAKEtoAPAKENetR) :
    (pakeToApakeLocalNetPort.reply (.inl r)).length =
      (pakeToApakeOuterNetPort.reply r).length + 1 := rfl

/-- A subroutine reply on `pakeToApakeLocalNetPort` adds at most `4` framing bits. -/
theorem length_localNet_reply_sub_le (j : Fin 2)
    (r : RoutedNetR (pakeToApakeSubOut j) (pakeToApakeSubBackR j)) :
    (pakeToApakeLocalNetPort.reply (.inr ⟨j, r⟩)).length ≤
      ((pakeToApakeSubNetPort j).reply r).length + 4 := by
  have hj : (encFinite (Fin 2) j).length < 2 := by
    simpa [Nat.card_fin] using length_encFinite_lt j
  change (true :: encProd (encFinite (Fin 2)) encBits
    (j, (pakeToApakeSubNetPort j).reply r)).length ≤ _
  enc_len

/-- Sum of raw bitstring field lengths of an `APAKEInput`. -/
@[expose] def apakeInputSize : APAKEInput → ℕ
  | .storePwdFile u pw | .register u pw => u.raw.length + pw.length
  | .compromiseFile u => u.raw.length
  | .serverSession s u => s.raw.length + u.raw.length
  | .clientSession s u pw => s.raw.length + u.raw.length + pw.length
  | .poll s => s.raw.length

private theorem apakeInputSize_le_query (x : APAKEInput) :
    apakeInputSize x ≤ (apakeIOPort.query x).length := by
  cases x <;>
    simp [apakeInputSize, apakeIOPort, WordPort.ofDecoder, apakeInputEquiv,
      encAPAKEUserId, apakeUserIdEquiv, encPAKESessionId, pakeSessionIdEquiv] <;>
    omega

/-- `apakeInputSize x` is at most the encoded party query length on `apakePartyPort`. -/
theorem apakeInputSize_le_partyQuery (i : Fin 2) (x : APAKEInput) :
    apakeInputSize x ≤ (apakePartyPort.query (i, x)).length := by
  have h := apakeInputSize_le_query x
  change _ ≤ (encProd encParty2 apakeIOPort.query (i, x)).length
  enc_len

/-- Sum of raw bitstring field lengths of a `PAKEtoAPAKENetQ`. -/
@[expose] def outerNetQSize : PAKEtoAPAKENetQ → ℕ
  | .deliverRegister u | .readPwdFile u => u.raw.length
  | .readServerSalt s | .readServerConfirm s | .readClientConfirm s => s.raw.length
  | .deliverSalt s w | .deliverServerConfirm s w | .deliverClientConfirm s w =>
      s.raw.length + w.length

/-- `outerNetQSize q` is at most the encoded query length on `pakeToApakeOuterNetPort`. -/
theorem outerNetQSize_le_query (q : PAKEtoAPAKENetQ) :
    outerNetQSize q ≤ (pakeToApakeOuterNetPort.query q).length := by
  cases q <;>
    simp [outerNetQSize, pakeToApakeOuterNetPort, WordPort.ofEquiv, WordPort.ofDecoder,
      pakeToApakeNetQEquiv, encAPAKEUserId, apakeUserIdEquiv, encPAKESessionId,
      pakeSessionIdEquiv] <;>
    omega

/-- Sum of raw payload lengths of a `PAKEBackQ PAKEKeyBundle`. -/
@[expose] def pakeBackQSize : PAKEBackQ PAKEKeyBundle → ℕ
  | .listSessions => 0
  | .readSession s _ => s.raw.length
  | .testPwd s _ pw => s.raw.length + pw.length
  | .newKey s _ k? => s.raw.length + (k?.map fun b => (encPAKEKeyBundle b).length).getD 0

/-- `pakeBackQSize q` is at most the encoded query length on `pakeBundleBackPort`. -/
theorem pakeBackQSize_le_query (q : PAKEBackQ PAKEKeyBundle) :
    pakeBackQSize q ≤ (pakeBundleBackPort.query q).length := by
  cases q with
  | listSessions => exact Nat.zero_le _
  | readSession _ _ | testPwd _ _ _ =>
    simp [pakeBackQSize, pakeBundleBackPort, WordPort.ofEquiv, WordPort.ofDecoder,
      pakeBackQBundleEquiv, encPAKESessionId, pakeSessionIdEquiv]
    omega
  | newKey s p k? =>
    cases k? <;>
      simp [pakeBackQSize, pakeBundleBackPort, WordPort.ofEquiv, WordPort.ofDecoder,
        pakeBackQBundleEquiv, encPAKESessionId, pakeSessionIdEquiv] <;>
      omega

/-- Sum of raw payload lengths of an `APAKEBackQ (List Bool)` needed by growth bounds. -/
@[expose] def apakeBackQSize : APAKEBackQ (List Bool) → ℕ
  | .deliverRegister u => u.raw.length
  | _ => 0

/-- `apakeBackQSize q` is at most the encoded query length on `apakeBackPort`. -/
theorem apakeBackQSize_le_query (q : APAKEBackQ (List Bool)) :
    apakeBackQSize q ≤ (apakeBackPort.query q).length := by
  cases q with
  | deliverRegister u =>
    simp [apakeBackQSize, apakeBackPort, WordPort.ofEquiv, WordPort.ofDecoder,
      apakeBackQBitsEquiv, encAPAKEUserId, apakeUserIdEquiv]
    omega
  | _ => exact Nat.zero_le _

/-! ### 2. Shared reply constructors -/

private abbrev encPAKEBackRSum : PAKEBackRSum ↪ List Bool :=
  encSum encPAKESessionViews
    (encSum (encSilentOption encPAKEPartyView)
      (encSum encBool (encSilentOption encPAKEPartyView)))

private abbrev encOuterNetRSum : PAKEtoAPAKENetRSum ↪ List Bool :=
  encSum (encSilentOption (encProd encBits encBits))
    (encSum (encSilentOption (encProd encAPAKEUserId encBits))
      (encSum encOptBits encBool))

section ReplyCtors

variable {α : Type} {ea : α ↪ List Bool}

/-- Constructing `PAKEBackR.sessionList` is polynomial-time. -/
@[fun_prop] theorem computable_pakeBackR_sessionList
    {f : α → List (PAKESessionKey × PAKEPartyView)}
    (hf : ComputableInPolyTime f ea encPAKESessionViews) :
    ComputableInPolyTime (fun x => PAKEBackR.sessionList (f x)) ea pakeBundleBackPort.reply :=
  (by realize_ppt : ComputableInPolyTime (fun x => (.inl (f x) : PAKEBackRSum))
    ea encPAKEBackRSum).of_enc_eq fun _ => rfl

/-- Constructing `PAKEBackR.sessionView` is polynomial-time. -/
@[fun_prop] theorem computable_pakeBackR_sessionView {f : α → Option PAKEPartyView}
    (hf : ComputableInPolyTime f ea (encSilentOption encPAKEPartyView)) :
    ComputableInPolyTime (fun x => PAKEBackR.sessionView (f x)) ea pakeBundleBackPort.reply :=
  (by realize_ppt : ComputableInPolyTime (fun x => (.inr (.inl (f x)) : PAKEBackRSum))
    ea encPAKEBackRSum).of_enc_eq fun _ => rfl

/-- Constructing `PAKEBackR.testResult` is polynomial-time. -/
@[fun_prop] theorem computable_pakeBackR_testResult {f : α → Bool}
    (hf : ComputableInPolyTime f ea encBool) :
    ComputableInPolyTime (fun x => PAKEBackR.testResult (f x)) ea pakeBundleBackPort.reply :=
  (by realize_ppt : ComputableInPolyTime (fun x => (.inr (.inr (.inl (f x))) : PAKEBackRSum))
    ea encPAKEBackRSum).of_enc_eq fun _ => rfl

/-- Constructing `PAKEBackR.keyDelivered` is polynomial-time. -/
@[fun_prop] theorem computable_pakeBackR_keyDelivered {f : α → Option PAKEPartyView}
    (hf : ComputableInPolyTime f ea (encSilentOption encPAKEPartyView)) :
    ComputableInPolyTime (fun x => PAKEBackR.keyDelivered (f x)) ea pakeBundleBackPort.reply :=
  (by realize_ppt : ComputableInPolyTime (fun x => (.inr (.inr (.inr (f x))) : PAKEBackRSum))
    ea encPAKEBackRSum).of_enc_eq fun _ => rfl

/-- Constructing `PAKEtoAPAKENetR.pwdFile` is polynomial-time. -/
@[fun_prop] theorem computable_outerNetR_pwdFile {f : α → Option (List Bool × List Bool)}
    (hf : ComputableInPolyTime f ea (encSilentOption (encProd encBits encBits))) :
    ComputableInPolyTime (fun x => PAKEtoAPAKENetR.pwdFile (f x))
      ea pakeToApakeOuterNetPort.reply :=
  (by realize_ppt : ComputableInPolyTime (fun x => (.inl (f x) : PAKEtoAPAKENetRSum))
    ea encOuterNetRSum).of_enc_eq fun _ => rfl

/-- Constructing `PAKEtoAPAKENetR.serverSalt` is polynomial-time. -/
@[fun_prop] theorem computable_outerNetR_serverSalt {f : α → Option (APAKEUserId × List Bool)}
    (hf : ComputableInPolyTime f ea (encSilentOption (encProd encAPAKEUserId encBits))) :
    ComputableInPolyTime (fun x => PAKEtoAPAKENetR.serverSalt (f x))
      ea pakeToApakeOuterNetPort.reply :=
  (by realize_ppt : ComputableInPolyTime (fun x => (.inr (.inl (f x)) : PAKEtoAPAKENetRSum))
    ea encOuterNetRSum).of_enc_eq fun _ => rfl

/-- Constructing `PAKEtoAPAKENetR.confirmTag` is polynomial-time. -/
@[fun_prop] theorem computable_outerNetR_confirmTag {f : α → Option (List Bool)}
    (hf : ComputableInPolyTime f ea encOptBits) :
    ComputableInPolyTime (fun x => PAKEtoAPAKENetR.confirmTag (f x))
      ea pakeToApakeOuterNetPort.reply :=
  (by realize_ppt : ComputableInPolyTime (fun x => (.inr (.inr (.inl (f x))) : PAKEtoAPAKENetRSum))
    ea encOuterNetRSum).of_enc_eq fun _ => rfl

/-- Constructing `PAKEtoAPAKENetR.ack` is polynomial-time. -/
@[fun_prop] theorem computable_outerNetR_ack {f : α → Bool}
    (hf : ComputableInPolyTime f ea encBool) :
    ComputableInPolyTime (fun x => PAKEtoAPAKENetR.ack (f x)) ea pakeToApakeOuterNetPort.reply :=
  (by realize_ppt : ComputableInPolyTime (fun x => (.inr (.inr (.inr (f x))) : PAKEtoAPAKENetRSum))
    ea encOuterNetRSum).of_enc_eq fun _ => rfl

end ReplyCtors

end Cslib.Crypto.Protocols.UC.PAKEtoAPAKE

end
