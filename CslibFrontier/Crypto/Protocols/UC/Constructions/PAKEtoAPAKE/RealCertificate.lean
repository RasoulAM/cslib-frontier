/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.PAKEtoAPAKE.RealClean
public import CslibFrontier.Crypto.Protocols.UC.Constructions.PAKEtoAPAKE.WordPorts
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Lookup
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.LookupUpdate
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.ListSum
import CslibFrontier.Computability.Probabilistic.Sampling.BitString
import CslibFrontier.Crypto.Protocols.UC.Constructions.PAKEtoAPAKE.PortBounds
import CslibFrontier.Crypto.Protocols.UC.Constructions.PAKEtoAPAKE.RealGrowth
import CslibFrontier.Crypto.Protocols.UC.PPT.HetMultiNetCases
import CslibFrontier.Tactic.RealizePPT

/-!
# Strict-PPT Certificate for Sanitized Real `PAKE-to-aPAKE` (`pakeToApakeLocalClean`)

This module proves polynomial-time and strict-PPT certificates for `realReserve`,
`cleanRealLocalState`, `fpakeOnBackdoor (sampleKeyBundle keyLen kcLen)`, `realLocalCleanParty`,
`realLocalCleanOuterNet`, and `realLocalCleanNet` over the state codec from `RealGrowth.lean`, and
combines them with the reserve-growth bounds via `protocol_isPPT_of_reserve` to establish
`pakeToApakeLocalClean_isPPT` under `PAKEtoAPAKEParamsEfficient`.

Library infrastructure (no cited result) for this library's word-port UC model.

## Main results

* `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.pakeToApakeLocalClean_isPPT`: strict-PPT certificate for
  `pakeToApakeLocalClean`.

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

private noncomputable abbrev encRealParamState : PPTParam 2 × RealLocalState ↪ List Bool :=
  encParamState 2 encRealLocalState

section PolyTime

variable {α : Type} {ea : α ↪ List Bool}

/-! ### 1. Record and state polynomial-time rules -/

private theorem cpt_pfe_to {f : α → PwdFileEntry}
    (hf : ComputableInPolyTime f ea encPwdFileEntry) :
    ComputableInPolyTime (fun x => pwdFileEntryEquiv (f x)) ea
      (encProd encBits (encProd encBits encBool)) :=
  (ComputableInPolyTime.of_eq (f := pwdFileEntryEquiv) fun _ => rfl).comp hf

@[local fun_prop] private theorem cpt_pfe_mk {sa rw : α → List Bool} {cp : α → Bool}
    (hsa : ComputableInPolyTime sa ea encBits) (hrw : ComputableInPolyTime rw ea encBits)
    (hcp : ComputableInPolyTime cp ea encBool) :
    ComputableInPolyTime (fun x => PwdFileEntry.mk (sa x) (rw x) (cp x)) ea encPwdFileEntry :=
  (hsa.prod (hrw.prod hcp)).of_enc_eq fun _ => rfl

@[local fun_prop] private theorem cpt_pfe_salt {f : α → PwdFileEntry}
    (hf : ComputableInPolyTime f ea encPwdFileEntry) :
    ComputableInPolyTime (fun x => (f x).salt) ea encBits := (cpt_pfe_to hf).fst'

@[local fun_prop] private theorem cpt_pfe_rw {f : α → PwdFileEntry}
    (hf : ComputableInPolyTime f ea encPwdFileEntry) :
    ComputableInPolyTime (fun x => (f x).rw) ea encBits := (cpt_pfe_to hf).snd'.fst'

@[local fun_prop] private theorem cpt_pfe_comp {f : α → PwdFileEntry}
    (hf : ComputableInPolyTime f ea encPwdFileEntry) :
    ComputableInPolyTime (fun x => (f x).compromised) ea encBool := (cpt_pfe_to hf).snd'.snd'

private theorem cpt_ssr_to {f : α → ServerSessionRec}
    (hf : ComputableInPolyTime f ea encServerSessionRec) :
    ComputableInPolyTime (fun x => serverSessionRecEquiv (f x)) ea
      (encProd encAPAKEUserId (encProd encBits (encSilentOption encAPAKEOutputBits))) :=
  (ComputableInPolyTime.of_eq (f := serverSessionRecEquiv) fun _ => rfl).comp hf

@[local fun_prop] private theorem cpt_ssr_mk {u : α → APAKEUserId} {sa : α → List Bool}
    {o : α → Option (APAKEOutput (List Bool))}
    (hu : ComputableInPolyTime u ea encAPAKEUserId) (hsa : ComputableInPolyTime sa ea encBits)
    (ho : ComputableInPolyTime o ea (encSilentOption encAPAKEOutputBits)) :
    ComputableInPolyTime (fun x => ServerSessionRec.mk (u x) (sa x) (o x))
      ea encServerSessionRec :=
  (hu.prod (hsa.prod ho)).of_enc_eq fun _ => rfl

@[local fun_prop] private theorem cpt_ssr_uid {f : α → ServerSessionRec}
    (hf : ComputableInPolyTime f ea encServerSessionRec) :
    ComputableInPolyTime (fun x => (f x).uid) ea encAPAKEUserId := (cpt_ssr_to hf).fst'

@[local fun_prop] private theorem cpt_ssr_salt {f : α → ServerSessionRec}
    (hf : ComputableInPolyTime f ea encServerSessionRec) :
    ComputableInPolyTime (fun x => (f x).salt) ea encBits := (cpt_ssr_to hf).snd'.fst'

@[local fun_prop] private theorem cpt_ssr_out {f : α → ServerSessionRec}
    (hf : ComputableInPolyTime f ea encServerSessionRec) :
    ComputableInPolyTime (fun x => (f x).outcome) ea (encSilentOption encAPAKEOutputBits) :=
  (cpt_ssr_to hf).snd'.snd'

private theorem cpt_csr_to {f : α → ClientSessionRec}
    (hf : ComputableInPolyTime f ea encClientSessionRec) :
    ComputableInPolyTime (fun x => clientSessionRecEquiv (f x)) ea
      (encProd encAPAKEUserId (encProd encBits
        (encProd encOptBits (encSilentOption encAPAKEOutputBits)))) :=
  (ComputableInPolyTime.of_eq (f := clientSessionRecEquiv) fun _ => rfl).comp hf

@[local fun_prop] private theorem cpt_csr_mk {u : α → APAKEUserId} {pw : α → List Bool}
    {sa : α → Option (List Bool)} {o : α → Option (APAKEOutput (List Bool))}
    (hu : ComputableInPolyTime u ea encAPAKEUserId) (hpw : ComputableInPolyTime pw ea encBits)
    (hsa : ComputableInPolyTime sa ea encOptBits)
    (ho : ComputableInPolyTime o ea (encSilentOption encAPAKEOutputBits)) :
    ComputableInPolyTime (fun x => ClientSessionRec.mk (u x) (pw x) (sa x) (o x))
      ea encClientSessionRec :=
  (hu.prod (hpw.prod (hsa.prod ho))).of_enc_eq fun _ => rfl

@[local fun_prop] private theorem cpt_csr_uid {f : α → ClientSessionRec}
    (hf : ComputableInPolyTime f ea encClientSessionRec) :
    ComputableInPolyTime (fun x => (f x).uid) ea encAPAKEUserId := (cpt_csr_to hf).fst'

@[local fun_prop] private theorem cpt_csr_pw {f : α → ClientSessionRec}
    (hf : ComputableInPolyTime f ea encClientSessionRec) :
    ComputableInPolyTime (fun x => (f x).pw) ea encBits := (cpt_csr_to hf).snd'.fst'

@[local fun_prop] private theorem cpt_csr_salt {f : α → ClientSessionRec}
    (hf : ComputableInPolyTime f ea encClientSessionRec) :
    ComputableInPolyTime (fun x => (f x).salt) ea encOptBits := (cpt_csr_to hf).snd'.snd'.fst'

@[local fun_prop] private theorem cpt_csr_out {f : α → ClientSessionRec}
    (hf : ComputableInPolyTime f ea encClientSessionRec) :
    ComputableInPolyTime (fun x => (f x).outcome) ea (encSilentOption encAPAKEOutputBits) :=
  (cpt_csr_to hf).snd'.snd'.snd'

private theorem cpt_pr_to {f : α → PAKEtoAPAKEState}
    (hf : ComputableInPolyTime f ea encProtoState) :
    ComputableInPolyTime (fun x => protoStateEquiv (f x)) ea encProtoStateTuple :=
  (ComputableInPolyTime.of_eq (f := protoStateEquiv) fun _ => rfl).comp hf

@[local fun_prop] private theorem cpt_pr_mk {sp : α → ℕ} {sc cc : α → Bool}
    {fs : α → List (APAKEUserId × PwdFileEntry)} {pr : α → List (APAKEUserId × APAKEPendingReg)}
    {ss : α → List (PAKESessionId × ServerSessionRec)}
    {cs : α → List (PAKESessionId × ClientSessionRec)}
    (hsp : ComputableInPolyTime sp ea encUnary) (hsc : ComputableInPolyTime sc ea encBool)
    (hcc : ComputableInPolyTime cc ea encBool) (hfs : ComputableInPolyTime fs ea encProtoFiles)
    (hpr : ComputableInPolyTime pr ea encAPAKEPendingRegs)
    (hss : ComputableInPolyTime ss ea encProtoServers)
    (hcs : ComputableInPolyTime cs ea encProtoClients) :
    ComputableInPolyTime (fun x => PAKEtoAPAKEState.mk (sp x) (sc x) (cc x) (fs x) (pr x) (ss x)
      (cs x)) ea encProtoState :=
  (hsp.prod (hsc.prod (hcc.prod (hfs.prod (hpr.prod (hss.prod hcs)))))).of_enc_eq fun _ => rfl

@[local fun_prop] private theorem cpt_pr_sp {f : α → PAKEtoAPAKEState}
    (hf : ComputableInPolyTime f ea encProtoState) :
    ComputableInPolyTime (fun x => (f x).secParam) ea encUnary := (cpt_pr_to hf).fst'

@[local fun_prop] private theorem cpt_pr_sc {f : α → PAKEtoAPAKEState}
    (hf : ComputableInPolyTime f ea encProtoState) :
    ComputableInPolyTime (fun x => (f x).serverCorrupt) ea encBool := (cpt_pr_to hf).snd'.fst'

@[local fun_prop] private theorem cpt_pr_cc {f : α → PAKEtoAPAKEState}
    (hf : ComputableInPolyTime f ea encProtoState) :
    ComputableInPolyTime (fun x => (f x).clientCorrupt) ea encBool :=
  (cpt_pr_to hf).snd'.snd'.fst'

@[local fun_prop] private theorem cpt_pr_files {f : α → PAKEtoAPAKEState}
    (hf : ComputableInPolyTime f ea encProtoState) :
    ComputableInPolyTime (fun x => (f x).files) ea encProtoFiles :=
  (cpt_pr_to hf).snd'.snd'.snd'.fst'

@[local fun_prop] private theorem cpt_pr_pending {f : α → PAKEtoAPAKEState}
    (hf : ComputableInPolyTime f ea encProtoState) :
    ComputableInPolyTime (fun x => (f x).pendingRegs) ea encAPAKEPendingRegs :=
  (cpt_pr_to hf).snd'.snd'.snd'.snd'.fst'

@[local fun_prop] private theorem cpt_pr_servers {f : α → PAKEtoAPAKEState}
    (hf : ComputableInPolyTime f ea encProtoState) :
    ComputableInPolyTime (fun x => (f x).serverSessions) ea encProtoServers :=
  (cpt_pr_to hf).snd'.snd'.snd'.snd'.snd'.fst'

@[local fun_prop] private theorem cpt_pr_clients {f : α → PAKEtoAPAKEState}
    (hf : ComputableInPolyTime f ea encProtoState) :
    ComputableInPolyTime (fun x => (f x).clientSessions) ea encProtoClients :=
  (cpt_pr_to hf).snd'.snd'.snd'.snd'.snd'.snd'

@[local fun_prop] private theorem cpt_pr_getFile {s : α → PAKEtoAPAKEState} {u : α → APAKEUserId}
    (hs : ComputableInPolyTime s ea encProtoState) (hu : ComputableInPolyTime u ea encAPAKEUserId) :
    ComputableInPolyTime (fun x => (s x).getFile (u x)) ea (encSilentOption encPwdFileEntry) :=
  ComputableInPolyTime.listLookup_with (cpt_pr_files hs) hu

@[local fun_prop] private theorem cpt_pr_setFile {s : α → PAKEtoAPAKEState} {u : α → APAKEUserId}
    {v : α → PwdFileEntry} (hs : ComputableInPolyTime s ea encProtoState)
    (hu : ComputableInPolyTime u ea encAPAKEUserId)
    (hv : ComputableInPolyTime v ea encPwdFileEntry) :
    ComputableInPolyTime (fun x => (s x).setFile (u x) (v x)) ea encProtoState :=
  cpt_pr_mk (cpt_pr_sp hs) (cpt_pr_sc hs) (cpt_pr_cc hs)
    (ComputableInPolyTime.upsertAssoc_with hu hv (cpt_pr_files hs))
    (cpt_pr_pending hs) (cpt_pr_servers hs) (cpt_pr_clients hs)

@[local fun_prop] private theorem cpt_pr_getPending {s : α → PAKEtoAPAKEState}
    {u : α → APAKEUserId} (hs : ComputableInPolyTime s ea encProtoState)
    (hu : ComputableInPolyTime u ea encAPAKEUserId) :
    ComputableInPolyTime (fun x => (s x).getPendingReg (u x)) ea
      (encSilentOption encAPAKEPendingReg) :=
  ComputableInPolyTime.listLookup_with (cpt_pr_pending hs) hu

@[local fun_prop] private theorem cpt_pr_setPending {s : α → PAKEtoAPAKEState}
    {u : α → APAKEUserId} {v : α → APAKEPendingReg}
    (hs : ComputableInPolyTime s ea encProtoState) (hu : ComputableInPolyTime u ea encAPAKEUserId)
    (hv : ComputableInPolyTime v ea encAPAKEPendingReg) :
    ComputableInPolyTime (fun x => (s x).setPendingReg (u x) (v x)) ea encProtoState :=
  cpt_pr_mk (cpt_pr_sp hs) (cpt_pr_sc hs) (cpt_pr_cc hs) (cpt_pr_files hs)
    (ComputableInPolyTime.upsertAssoc_with hu hv (cpt_pr_pending hs))
    (cpt_pr_servers hs) (cpt_pr_clients hs)

@[local fun_prop] private theorem cpt_pr_getServer {s : α → PAKEtoAPAKEState}
    {sid : α → PAKESessionId} (hs : ComputableInPolyTime s ea encProtoState)
    (hsid : ComputableInPolyTime sid ea encPAKESessionId) :
    ComputableInPolyTime (fun x => (s x).getServer (sid x)) ea
      (encSilentOption encServerSessionRec) :=
  ComputableInPolyTime.listLookup_with (cpt_pr_servers hs) hsid

@[local fun_prop] private theorem cpt_pr_setServer {s : α → PAKEtoAPAKEState}
    {sid : α → PAKESessionId} {v : α → ServerSessionRec}
    (hs : ComputableInPolyTime s ea encProtoState)
    (hsid : ComputableInPolyTime sid ea encPAKESessionId)
    (hv : ComputableInPolyTime v ea encServerSessionRec) :
    ComputableInPolyTime (fun x => (s x).setServer (sid x) (v x)) ea encProtoState :=
  cpt_pr_mk (cpt_pr_sp hs) (cpt_pr_sc hs) (cpt_pr_cc hs) (cpt_pr_files hs) (cpt_pr_pending hs)
    (ComputableInPolyTime.upsertAssoc_with hsid hv (cpt_pr_servers hs)) (cpt_pr_clients hs)

@[local fun_prop] private theorem cpt_pr_getClient {s : α → PAKEtoAPAKEState}
    {sid : α → PAKESessionId} (hs : ComputableInPolyTime s ea encProtoState)
    (hsid : ComputableInPolyTime sid ea encPAKESessionId) :
    ComputableInPolyTime (fun x => (s x).getClient (sid x)) ea
      (encSilentOption encClientSessionRec) :=
  ComputableInPolyTime.listLookup_with (cpt_pr_clients hs) hsid

@[local fun_prop] private theorem cpt_pr_setClient {s : α → PAKEtoAPAKEState}
    {sid : α → PAKESessionId} {v : α → ClientSessionRec}
    (hs : ComputableInPolyTime s ea encProtoState)
    (hsid : ComputableInPolyTime sid ea encPAKESessionId)
    (hv : ComputableInPolyTime v ea encClientSessionRec) :
    ComputableInPolyTime (fun x => (s x).setClient (sid x) (v x)) ea encProtoState :=
  cpt_pr_mk (cpt_pr_sp hs) (cpt_pr_sc hs) (cpt_pr_cc hs) (cpt_pr_files hs) (cpt_pr_pending hs)
    (cpt_pr_servers hs) (ComputableInPolyTime.upsertAssoc_with hsid hv (cpt_pr_clients hs))

private theorem cpt_ppr_to {f : α → PAKEPartyRecord PAKEKeyBundle}
    (hf : ComputableInPolyTime f ea encPAKEPartyRecord) :
    ComputableInPolyTime (fun x => pakePartyRecordEquiv (f x)) ea
      (encProd encBits (encProd encPAKEStatus encOptBundle)) :=
  (ComputableInPolyTime.of_eq (f := pakePartyRecordEquiv) fun _ => rfl).comp hf

@[local fun_prop] private theorem cpt_ppr_mk {pw : α → List Bool} {st : α → PAKEStatus}
    {k : α → Option PAKEKeyBundle} (hpw : ComputableInPolyTime pw ea encBits)
    (hst : ComputableInPolyTime st ea encPAKEStatus) (hk : ComputableInPolyTime k ea encOptBundle) :
    ComputableInPolyTime (fun x => PAKEPartyRecord.mk (pw x) (st x) (k x)) ea encPAKEPartyRecord :=
  (hpw.prod (hst.prod hk)).of_enc_eq fun _ => rfl

@[local fun_prop] private theorem cpt_ppr_pw {f : α → PAKEPartyRecord PAKEKeyBundle}
    (hf : ComputableInPolyTime f ea encPAKEPartyRecord) :
    ComputableInPolyTime (fun x => (f x).password) ea encBits := (cpt_ppr_to hf).fst'

@[local fun_prop] private theorem cpt_ppr_status {f : α → PAKEPartyRecord PAKEKeyBundle}
    (hf : ComputableInPolyTime f ea encPAKEPartyRecord) :
    ComputableInPolyTime (fun x => (f x).status) ea encPAKEStatus := (cpt_ppr_to hf).snd'.fst'

@[local fun_prop] private theorem cpt_ppr_key {f : α → PAKEPartyRecord PAKEKeyBundle}
    (hf : ComputableInPolyTime f ea encPAKEPartyRecord) :
    ComputableInPolyTime (fun x => (f x).key) ea encOptBundle := (cpt_ppr_to hf).snd'.snd'

@[local fun_prop] private theorem cpt_ppr_toView {f : α → PAKEPartyRecord PAKEKeyBundle}
    (hf : ComputableInPolyTime f ea encPAKEPartyRecord) :
    ComputableInPolyTime (fun x => (f x).toView) ea encPAKEPartyView := by
  realize_ppt [PAKEPartyRecord.toView]

private theorem cpt_pk_to {f : α → PAKEState PAKEKeyBundle}
    (hf : ComputableInPolyTime f ea encPAKEState) :
    ComputableInPolyTime (fun x => pakeStateEquiv (f x)) ea encPAKEStateTuple :=
  (ComputableInPolyTime.of_eq (f := pakeStateEquiv) fun _ => rfl).comp hf

@[local fun_prop] private theorem cpt_pk_mk {sp : α → ℕ} {c0 c1 : α → Bool}
    {ss : α → List (PAKESessionKey × PAKEPartyRecord PAKEKeyBundle)}
    (hsp : ComputableInPolyTime sp ea encUnary) (hc0 : ComputableInPolyTime c0 ea encBool)
    (hc1 : ComputableInPolyTime c1 ea encBool) (hss : ComputableInPolyTime ss ea encPAKESessions) :
    ComputableInPolyTime (fun x => PAKEState.mk (sp x) (c0 x) (c1 x) (ss x)) ea encPAKEState :=
  (hsp.prod (hc0.prod (hc1.prod hss))).of_enc_eq fun _ => rfl

@[local fun_prop] private theorem cpt_pk_sp {f : α → PAKEState PAKEKeyBundle}
    (hf : ComputableInPolyTime f ea encPAKEState) :
    ComputableInPolyTime (fun x => (f x).secParam) ea encUnary := (cpt_pk_to hf).fst'

@[local fun_prop] private theorem cpt_pk_c0 {f : α → PAKEState PAKEKeyBundle}
    (hf : ComputableInPolyTime f ea encPAKEState) :
    ComputableInPolyTime (fun x => (f x).corrupt0) ea encBool := (cpt_pk_to hf).snd'.fst'

@[local fun_prop] private theorem cpt_pk_c1 {f : α → PAKEState PAKEKeyBundle}
    (hf : ComputableInPolyTime f ea encPAKEState) :
    ComputableInPolyTime (fun x => (f x).corrupt1) ea encBool := (cpt_pk_to hf).snd'.snd'.fst'

@[local fun_prop] private theorem cpt_pk_sessions {f : α → PAKEState PAKEKeyBundle}
    (hf : ComputableInPolyTime f ea encPAKEState) :
    ComputableInPolyTime (fun x => (f x).sessions) ea encPAKESessions :=
  (cpt_pk_to hf).snd'.snd'.snd'

@[local fun_prop] private theorem cpt_pk_isCorrupt {s : α → PAKEState PAKEKeyBundle}
    {p : α → Fin 2} (hs : ComputableInPolyTime s ea encPAKEState)
    (hp : ComputableInPolyTime p ea encParty2) :
    ComputableInPolyTime (fun x => (s x).isCorrupt (p x)) ea encBool := by
  realize_ppt [PAKEState.isCorrupt]

@[local fun_prop] private theorem cpt_pk_getRecord {s : α → PAKEState PAKEKeyBundle}
    {p : α → Fin 2} {sid : α → PAKESessionId}
    (hs : ComputableInPolyTime s ea encPAKEState) (hp : ComputableInPolyTime p ea encParty2)
    (hsid : ComputableInPolyTime sid ea encPAKESessionId) :
    ComputableInPolyTime (fun x => (s x).getRecord (p x) (sid x)) ea
      (encSilentOption encPAKEPartyRecord) :=
  ComputableInPolyTime.listLookup_with (cpt_pk_sessions hs) (computable_pakeSessionKey_mk hp hsid)

@[local fun_prop] private theorem cpt_pk_setRecord {s : α → PAKEState PAKEKeyBundle}
    {p : α → Fin 2} {sid : α → PAKESessionId} {r : α → PAKEPartyRecord PAKEKeyBundle}
    (hs : ComputableInPolyTime s ea encPAKEState) (hp : ComputableInPolyTime p ea encParty2)
    (hsid : ComputableInPolyTime sid ea encPAKESessionId)
    (hr : ComputableInPolyTime r ea encPAKEPartyRecord) :
    ComputableInPolyTime (fun x => (s x).setRecord (p x) (sid x) (r x)) ea encPAKEState :=
  cpt_pk_mk (cpt_pk_sp hs) (cpt_pk_c0 hs) (cpt_pk_c1 hs)
    (ComputableInPolyTime.upsertAssoc_with (computable_pakeSessionKey_mk hp hsid) hr
      (cpt_pk_sessions hs))

@[local fun_prop] private theorem cpt_pk_freshPartner {s : α → PAKEState PAKEKeyBundle}
    {p : α → Fin 2} {sid : α → PAKESessionId} {pw : α → List Bool}
    (hs : ComputableInPolyTime s ea encPAKEState) (hp : ComputableInPolyTime p ea encParty2)
    (hsid : ComputableInPolyTime sid ea encPAKESessionId)
    (hpw : ComputableInPolyTime pw ea encBits) :
    ComputableInPolyTime (fun x => (s x).freshPartnerKey (p x) (sid x) (pw x)) ea encOptBundle := by
  realize_ppt [PAKEState.freshPartnerKey]

@[local fun_prop] private theorem cpt_pk_newSession {s : α → PAKEState PAKEKeyBundle}
    {p : α → Fin 2} {sid : α → PAKESessionId} {pw : α → List Bool}
    (hs : ComputableInPolyTime s ea encPAKEState) (hp : ComputableInPolyTime p ea encParty2)
    (hsid : ComputableInPolyTime sid ea encPAKESessionId)
    (hpw : ComputableInPolyTime pw ea encBits) :
    ComputableInPolyTime (fun x => (fpakeOnInput (p x) (.newSession (sid x) (pw x)) (s x)).2)
      ea encPAKEState := by
  refine (by realize_ppt : ComputableInPolyTime (fun x =>
    if (s x).isCorrupt (p x) then s x
    else match (s x).getRecord (p x) (sid x) with
      | none => (s x).setRecord (p x) (sid x) { password := pw x }
      | some _ => s x) ea encPAKEState).of_enc_eq fun x => congrArg encPAKEState ?_
  dsimp only [fpakeOnInput]
  cases (s x).isCorrupt (p x) <;> simp only [Bool.false_eq_true, ↓reduceIte]
  cases (s x).getRecord (p x) (sid x) <;> rfl

@[local fun_prop] private theorem cpt_pk_pollBundle {s : α → PAKEState PAKEKeyBundle}
    {p : α → Fin 2} {sid : α → PAKESessionId}
    (hs : ComputableInPolyTime s ea encPAKEState) (hp : ComputableInPolyTime p ea encParty2)
    (hsid : ComputableInPolyTime sid ea encPAKESessionId) :
    ComputableInPolyTime (fun x => extractBundle (fpakeOnInput (p x) (.poll (sid x)) (s x)).1)
      ea encOptBundle := by
  refine (by realize_ppt : ComputableInPolyTime (fun x =>
    if (s x).isCorrupt (p x) then none
    else ((s x).getRecord (p x) (sid x)).bind PAKEPartyRecord.key)
    ea encOptBundle).of_enc_eq fun x => congrArg encOptBundle ?_
  dsimp only [fpakeOnInput]
  cases (s x).isCorrupt (p x) <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · cases (s x).getRecord (p x) (sid x) with
    | none => rfl
    | some r =>
      dsimp only [Option.bind_some]
      cases r.key <;> rfl
  · rfl

private theorem cpt_rl_to {f : α → RealLocalState}
    (hf : ComputableInPolyTime f ea encRealLocalState) :
    ComputableInPolyTime (fun x => realLocalStateEquiv (f x)) ea encRealLocalStateTuple :=
  (ComputableInPolyTime.of_eq (f := realLocalStateEquiv) fun _ => rfl).comp hf

@[local fun_prop] private theorem cpt_rl_mk {pr : α → PAKEtoAPAKEState}
    {pk : α → PAKEState PAKEKeyBundle} {ro : α → List (PAKEtoAPAKEHashQuery × List Bool)}
    (hpr : ComputableInPolyTime pr ea encProtoState) (hpk : ComputableInPolyTime pk ea encPAKEState)
    (hro : ComputableInPolyTime ro ea encPAKEtoAPAKEROCache) :
    ComputableInPolyTime (fun x => RealLocalState.mk (pr x) (pk x) (ro x)) ea encRealLocalState :=
  (hpr.prod (hpk.prod hro)).of_enc_eq fun _ => rfl

@[local fun_prop] private theorem cpt_rl_proto {f : α → RealLocalState}
    (hf : ComputableInPolyTime f ea encRealLocalState) :
    ComputableInPolyTime (fun x => (f x).proto) ea encProtoState := (cpt_rl_to hf).fst'

@[local fun_prop] private theorem cpt_rl_pake {f : α → RealLocalState}
    (hf : ComputableInPolyTime f ea encRealLocalState) :
    ComputableInPolyTime (fun x => (f x).pake) ea encPAKEState := (cpt_rl_to hf).snd'.fst'

@[local fun_prop] private theorem cpt_rl_ro {f : α → RealLocalState}
    (hf : ComputableInPolyTime f ea encRealLocalState) :
    ComputableInPolyTime (fun x => (f x).ro) ea encPAKEtoAPAKEROCache := (cpt_rl_to hf).snd'.snd'

/-! ### 2. Reserve, sanitization, and `fpakeOnBackdoor` -/

private theorem computable_realReserve :
    ComputableInPolyTime realReserve encRealLocalState encUnary := by
  have hm1 : ComputableInPolyTime (fun xs : List (APAKEUserId × APAKEPendingReg) =>
      xs.map fun e => if e.2.delivered then 0 else e.2.password.length)
      encAPAKEPendingRegs (encList encUnary) :=
    ComputableInPolyTime.map (by realize_ppt)
  have hm2 : ComputableInPolyTime (fun xs : List (PAKESessionId × ClientSessionRec) =>
      xs.map fun e => if e.2.salt.isNone then e.2.uid.raw.length + e.2.pw.length else 0)
      encProtoClients (encList encUnary) :=
    ComputableInPolyTime.map (by realize_ppt)
  have hs1 := ComputableInPolyTime.unary_sum.comp (hm1.comp (cpt_pr_pending (cpt_rl_proto .id')))
  have hs2 := ComputableInPolyTime.unary_sum.comp (hm2.comp (cpt_pr_clients (cpt_rl_proto .id')))
  exact ((ComputableInPolyTime.const 8).unary_mul' hs1).unary_add'
    ((ComputableInPolyTime.const 8).unary_mul' hs2)

private theorem computable_cleanRealLocalState {saltLen outLen keyLen kcLen : ℕ → ℕ}
    (hP : PAKEtoAPAKEParamsEfficient saltLen outLen keyLen kcLen) :
    ComputableInPolyTime
      (fun p : ℕ × RealLocalState => cleanRealLocalState saltLen outLen keyLen kcLen p.1 p.2)
      (encProd encUnary encRealLocalState) encRealLocalState := by
  have hκ := ComputableInPolyTime.fst encUnary encRealLocalState
  have hst := ComputableInPolyTime.snd encUnary encRealLocalState
  let eF := encProd encAPAKEUserId encPwdFileEntry
  have hfs : ComputableInPolyTime (fun p : ℕ × RealLocalState => p.2.proto.files.map fun e =>
      (e.1, { e.2 with
        salt := clampWord (saltLen p.1) e.2.salt
        rw := clampWord (outLen p.1) e.2.rw }))
      (encProd encUnary encRealLocalState) encProtoFiles :=
    ComputableInPolyTime.mapWith (encP := encProd encUnary encUnary) (encA := eF) (encB := eF)
      (f := fun q => (q.2.1, { q.2.2 with
        salt := clampWord q.1.1 q.2.2.salt
        rw := clampWord q.1.2 q.2.2.rw }))
      (par := fun p : ℕ × RealLocalState => (saltLen p.1, outLen p.1))
      (list := fun p : ℕ × RealLocalState => p.2.proto.files)
      (by realize_ppt [eF]) ((hP.saltLen_poly.comp hκ).prod (hP.outLen_poly.comp hκ))
      (cpt_pr_files (cpt_rl_proto hst))
  let eS := encProd encPAKESessionKey encPAKEPartyRecord
  have hps : ComputableInPolyTime (fun p : ℕ × RealLocalState => p.2.pake.sessions.map fun e =>
      (e.1, if e.2.status == .fresh then
        { e.2 with key := e.2.key.map (cleanPAKEKeyBundle (keyLen p.1) (kcLen p.1)) } else e.2))
      (encProd encUnary encRealLocalState) encPAKESessions :=
    ComputableInPolyTime.mapWith (encP := encProd encUnary encUnary) (encA := eS) (encB := eS)
      (f := fun q => (q.2.1, if q.2.2.status == .fresh then
        { q.2.2 with key := q.2.2.key.map (cleanPAKEKeyBundle q.1.1 q.1.2) } else q.2.2))
      (par := fun p : ℕ × RealLocalState => (keyLen p.1, kcLen p.1))
      (list := fun p : ℕ × RealLocalState => p.2.pake.sessions)
      (by
        have hk : ComputableInPolyTime
            (fun q : (ℕ × ℕ) × (PAKESessionKey × PAKEPartyRecord PAKEKeyBundle) =>
              q.2.2.key.map (cleanPAKEKeyBundle q.1.1 q.1.2))
            (encProd (encProd encUnary encUnary) eS) encOptBundle :=
          (ComputableInPolyTime.optionElimWithInput (encB := encPAKEKeyBundle)
            (value := fun q => q.2.2.key)
            (body := fun q b => some (cleanPAKEKeyBundle q.1.1 q.1.2 b))
            (by realize_ppt [eS]) (.const none)
            (by realize_ppt [eS, cleanPAKEKeyBundle])).of_enc_eq fun q => by
              cases q.2.2.key <;> rfl
        realize_ppt [eS])
      ((hP.keyLen_poly.comp hκ).prod (hP.kcLen_poly.comp hκ)) (cpt_pk_sessions (cpt_rl_pake hst))
  let eR := encProd encPAKEtoAPAKEHashQuery encBits
  have hro : ComputableInPolyTime (fun p : ℕ × RealLocalState =>
      p.2.ro.map fun e => (e.1, clampWord (outLen p.1) e.2))
      (encProd encUnary encRealLocalState) encPAKEtoAPAKEROCache :=
    ComputableInPolyTime.mapWith (encP := encUnary) (encA := eR) (encB := eR)
      (f := fun q => (q.2.1, clampWord q.1 q.2.2))
      (par := fun p : ℕ × RealLocalState => outLen p.1)
      (list := fun p : ℕ × RealLocalState => p.2.ro)
      (by realize_ppt [eR]) (hP.outLen_poly.comp hκ) (cpt_rl_ro hst)
  have hpr := cpt_rl_proto hst
  have hpk := cpt_rl_pake hst
  exact cpt_rl_mk
    (cpt_pr_mk (cpt_pr_sp hpr) (cpt_pr_sc hpr) (cpt_pr_cc hpr) hfs (cpt_pr_pending hpr)
      (cpt_pr_servers hpr) (cpt_pr_clients hpr))
    (cpt_pk_mk hκ (cpt_pk_c0 hpk) (cpt_pk_c1 hpk) hps) hro

private theorem isPPTOn_fpakeOnBackdoor {keyLen kcLen : ℕ → ℕ}
    (hKey : ComputableInPolyTime keyLen encUnary encUnary)
    (hKc : ComputableInPolyTime kcLen encUnary encUnary) :
    IsPPTOn (encProd encPAKEState pakeBundleBackPort.query)
      (encProd pakeBundleBackPort.reply encPAKEState)
      (fun x => fpakeOnBackdoor (sampleKeyBundle keyLen kcLen) x.2 x.1) := by
  have hsv : ComputableInPolyTime (PAKEState.sessionViews (Key := PAKEKeyBundle))
      encPAKEState encPAKESessionViews :=
    (ComputableInPolyTime.map (by realize_ppt)).comp (cpt_pk_sessions .id')
  apply IsOraclePPTOn.isPPTOn
  refine (fun {eb'} => IsOraclePPTOn.transport_snd
    (eb := pakeBackQBundleEquiv.toEmbedding.trans eb') (eb' := eb')
    pakeBackQBundleEquiv (.of_eq fun _ => rfl)) ?_
  repeat' apply IsOraclePPTOn.of_sum_snd
  all_goals refine IsPPTOn.isOraclePPTOn ?_
  on_goal 4 =>
    let E := encProd encPAKEState (encProd encPAKESessionId (encProd encParty2 encOptBundle))
    refine (IsPPTOn.optionElim (encIn := E) (encA := encPAKEPartyRecord)
      (opt := fun x =>
        let q := x.2
        x.1.getRecord q.2.1 q.1) (by realize_ppt)
      (onNone := fun x => pure (.keyDelivered none, x.1))
      (onSome := fun x rec =>
        let q := x.2
        if rec.key.isSome then pure (.keyDelivered (some rec.toView), x.1)
        else
          let fk : Option PAKEKeyBundle :=
            if rec.status == .compromised then q.2.2
            else if rec.status == .interrupted then none
            else x.1.freshPartnerKey q.2.1 q.1 rec.password
          fk.elim
            (do
              let k ← sampleKeyBundle keyLen kcLen x.1.secParam
              let rec' := { rec with key := some k }
              return (.keyDelivered (some rec'.toView), x.1.setRecord q.2.1 q.1 rec'))
            (fun k =>
              let rec' := { rec with key := some k }
              pure (.keyDelivered (some rec'.toView), x.1.setRecord q.2.1 q.1 rec')))
      (ComputableInPolyTime.isPPTOn (by realize_ppt)) ?_).congr fun ⟨pk, sid, p, c?⟩ => by
        dsimp only [pakeBackQBundleEquiv, Equiv.coe_fn_symm_mk, fpakeOnBackdoor]
        cases pk.getRecord p sid with
        | none => rfl
        | some rec =>
          dsimp only [Option.elim]
          cases rec.key.isSome <;> simp only [Bool.false_eq_true, ↓reduceIte]
          cases rec.status
          · simp only [show (PAKEStatus.fresh == .compromised) = false from rfl,
              show (PAKEStatus.fresh == .interrupted) = false from rfl,
              Bool.false_eq_true, ↓reduceIte]
            cases pk.freshPartnerKey p sid rec.password <;> rfl
          · simp only [beq_self_eq_true, ↓reduceIte]
            cases c? <;> rfl
          · simp only [show (PAKEStatus.interrupted == .compromised) = false from rfl,
              beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
    refine IsPPTOn.cond (by realize_ppt) (ComputableInPolyTime.isPPTOn (by realize_ppt)) ?_
    refine IsPPTOn.optionElim (encA := encPAKEKeyBundle) (by realize_ppt) ?_
      (ComputableInPolyTime.isPPTOn (by realize_ppt))
    exact (isPPTOn_sampleKeyBundle hKey hKc (by realize_ppt)).bind_with
      (ComputableInPolyTime.isPPTOn (by realize_ppt))
  all_goals
    dsimp only [pakeBackQBundleEquiv, Equiv.coe_fn_symm_mk, fpakeOnBackdoor, PAKEState.getView]
    exact ComputableInPolyTime.isPPTOn (by realize_ppt)

/-! ### 3. Party, outer-network, and composed-network strict-PPT certificates -/

private theorem isPPTOn_roMemo {outLen : ℕ → ℕ}
    (hOut : ComputableInPolyTime outLen encUnary encUnary)
    {κ : α → ℕ} {hq : α → PAKEtoAPAKEHashQuery}
    {ro : α → List (PAKEtoAPAKEHashQuery × List Bool)}
    (hκ : ComputableInPolyTime κ ea encUnary)
    (hhq : ComputableInPolyTime hq ea encPAKEtoAPAKEHashQuery)
    (hro : ComputableInPolyTime ro ea encPAKEtoAPAKEROCache) :
    IsPPTOn ea (encProd encBits encPAKEtoAPAKEROCache)
      (fun x => memoize (fun _ => BitString.uniformBits (outLen (κ x))) (hq x) (ro x)) :=
  IsPPTOn.memoize (hOut.comp hκ).uniformBits hhq hro

private theorem isPPTOn_realLocalCleanParty (allowEnvCompromise : Bool) {saltLen outLen : ℕ → ℕ}
    (hSalt : ComputableInPolyTime saltLen encUnary encUnary)
    (hOut : ComputableInPolyTime outLen encUnary encUnary) :
    IsPPTOn (encProd encRealParamState apakePartyPort.query)
      (encProd apakePartyPort.reply encRealLocalState)
      (fun x => realLocalCleanParty allowEnvCompromise saltLen outLen
        x.1.1.secParam x.1.1.corrupted x.2.1 x.2.2 x.1.2) := by
  have hre : ComputableInPolyTime
      (fun x : (PPTParam 2 × RealLocalState) × (Fin 2 × APAKEInput) => ((x.1, x.2.1), x.2.2))
      (encProd encRealParamState apakePartyPort.query)
      (encProd (encProd encRealParamState encParty2) apakeIOPort.query) := by
    change ComputableInPolyTime _
      (encProd encRealParamState (encProd encParty2 apakeIOPort.query)) _
    realize_ppt
  suffices hcore : IsPPTOn (encProd (encProd encRealParamState encParty2) apakeIOPort.query)
      (encProd apakePartyPort.reply encRealLocalState) (fun z =>
        let ps := z.1.1
        realLocalCleanParty allowEnvCompromise saltLen outLen
          ps.1.secParam ps.1.corrupted z.1.2 z.2 ps.2) from hcore.preprocess hre
  refine IsPPTOn.ite
    (computable_finset_mem (by realize_ppt) (by realize_ppt))
    (ComputableInPolyTime.isPPTOn (by realize_ppt)) ?_
  apply IsOraclePPTOn.isPPTOn
  refine (fun {eb'} => IsOraclePPTOn.transport_snd (eb := apakeInputEquiv.toEmbedding.trans eb')
    (eb' := eb') apakeInputEquiv (.of_eq fun _ => rfl)) ?_
  repeat' apply IsOraclePPTOn.of_sum_snd
  all_goals refine IsPPTOn.isOraclePPTOn ?_
  on_goal 1 =>
    dsimp only [apakeInputEquiv, Equiv.coe_fn_symm_mk]
    refine IsPPTOn.ite (by realize_ppt) ?_ (ComputableInPolyTime.isPPTOn (by realize_ppt))
    refine (IsPPTOn.optionElim (encA := encPwdFileEntry)
      (opt := fun z =>
        let ps := z.1.1
        ps.2.proto.getFile z.2.1) (by realize_ppt)
      (onNone := fun z =>
        let ps := z.1.1
        do
          let salt ← BitString.uniformBits (saltLen ps.1.secParam)
          let r ← memoize (fun _ => BitString.uniformBits (outLen ps.1.secParam))
            { uid := z.2.1, salt := salt, pw := z.2.2 } ps.2.ro
          return (none, { ps.2 with
            proto := ps.2.proto.setFile z.2.1
              { salt := salt, rw := r.1, compromised := ps.2.proto.serverCorrupt }
            ro := r.2 }))
      (onSome := fun z _ =>
        let ps := z.1.1
        pure (none, ps.2))
      ?_ (ComputableInPolyTime.isPPTOn (by realize_ppt))).congr fun ⟨⟨⟨_, st⟩, _⟩, u, _⟩ => by
        cases st.proto.getFile u <;> rfl
    refine (hSalt.comp (by realize_ppt)).uniformBits.bind_with ?_
    refine (isPPTOn_roMemo hOut (by realize_ppt) (by realize_ppt) (by realize_ppt)).bind_with ?_
    exact ComputableInPolyTime.isPPTOn (by realize_ppt)
  all_goals
    dsimp only [apakeInputEquiv, Equiv.coe_fn_symm_mk]
    realize_ppt

private theorem isPPTOn_realLocalCleanOuterNet {saltLen outLen keyLen : ℕ → ℕ}
    (hSalt : ComputableInPolyTime saltLen encUnary encUnary)
    (hOut : ComputableInPolyTime outLen encUnary encUnary)
    (hKey : ComputableInPolyTime keyLen encUnary encUnary) :
    IsPPTOn (encProd encRealParamState pakeToApakeOuterNetPort.query)
      (encProd pakeToApakeOuterNetPort.reply encRealLocalState)
      (fun x => realLocalCleanOuterNet saltLen outLen keyLen
        x.1.1.secParam x.1.1.corrupted x.2 x.1.2) := by
  apply IsOraclePPTOn.isPPTOn
  refine (fun {eb'} => IsOraclePPTOn.transport_snd
    (eb := pakeToApakeNetQEquiv.toEmbedding.trans eb') (eb' := eb')
    pakeToApakeNetQEquiv (.of_eq fun _ => rfl)) ?_
  repeat' apply IsOraclePPTOn.of_sum_snd
  all_goals refine IsPPTOn.isOraclePPTOn ?_
  on_goal 1 =>
    dsimp only [pakeToApakeNetQEquiv, Equiv.coe_fn_symm_mk, realLocalCleanOuterNet]
    refine IsPPTOn.ite (computable_finset_mem (by realize_ppt) (.const (encOut := encParty2) 1))
      (ComputableInPolyTime.isPPTOn (by realize_ppt)) ?_
    refine (IsPPTOn.optionElim (encA := encAPAKEPendingReg)
      (opt := fun z => z.1.2.proto.getPendingReg z.2) (by realize_ppt)
      (onNone := fun z => pure (.ack false, z.1.2))
      (onSome := fun z reg =>
        if reg.delivered then pure (.ack false, z.1.2)
        else
          let pr₁ := z.1.2.proto.setPendingReg z.2 { reg with delivered := true }
          (pr₁.getFile z.2).elim (do
              let salt ← BitString.uniformBits (saltLen z.1.1.secParam)
              let r ← memoize (fun _ => BitString.uniformBits (outLen z.1.1.secParam))
                { uid := z.2, salt := salt, pw := reg.password } z.1.2.ro
              return (.ack true, { z.1.2 with
                proto := pr₁.setFile z.2 ⟨salt, r.1, pr₁.serverCorrupt⟩, ro := r.2 }))
            (fun _ => pure (.ack false, { z.1.2 with proto := pr₁ })))
      (ComputableInPolyTime.isPPTOn (by realize_ppt)) ?_).congr fun ⟨⟨_, st⟩, u⟩ => by
        cases st.proto.getPendingReg u with
        | none => rfl
        | some reg =>
          rcases reg with ⟨pw, _ | _⟩ <;> simp only [Option.elim, Bool.false_eq_true, ↓reduceIte]
          cases (st.proto.setPendingReg u ⟨pw, true⟩).getFile u <;> rfl
    refine IsPPTOn.cond (by realize_ppt) (ComputableInPolyTime.isPPTOn (by realize_ppt)) ?_
    refine IsPPTOn.optionElim (encA := encPwdFileEntry) (by realize_ppt) ?_
      (ComputableInPolyTime.isPPTOn (by realize_ppt))
    refine (hSalt.comp (by realize_ppt)).uniformBits.bind_with ?_
    exact (isPPTOn_roMemo hOut (by realize_ppt) (by realize_ppt) (by realize_ppt)).bind_with
      (ComputableInPolyTime.isPPTOn (by realize_ppt))
  on_goal 3 =>
    dsimp only [pakeToApakeNetQEquiv, Equiv.coe_fn_symm_mk, realLocalCleanOuterNet]
    refine IsPPTOn.ite (computable_finset_mem (by realize_ppt) (.const (encOut := encParty2) 1))
      (ComputableInPolyTime.isPPTOn (by realize_ppt)) ?_
    refine (IsPPTOn.optionElim (encA := encClientSessionRec)
      (opt := fun z => z.1.2.proto.getClient z.2.1) (by realize_ppt)
      (onNone := fun z => pure (.ack false, z.1.2))
      (onSome := fun z r => r.salt.elim (do
          let m ← memoize (fun _ => BitString.uniformBits (outLen z.1.1.secParam))
            { uid := r.uid, salt := z.2.2, pw := r.pw } z.1.2.ro
          return (.ack true, ⟨z.1.2.proto.setClient z.2.1 { r with salt := some z.2.2 },
            (fpakeOnInput 1 (.newSession z.2.1 m.1) z.1.2.pake).2, m.2⟩))
        (fun _ => pure (.ack false, z.1.2)))
      (ComputableInPolyTime.isPPTOn (by realize_ppt)) ?_).congr fun ⟨⟨_, st⟩, sid, _⟩ => by
        rcases st.proto.getClient sid with _ | ⟨_, _, _ | _, _⟩ <;> rfl
    refine IsPPTOn.optionElim (encA := encBits) (by realize_ppt) ?_
      (ComputableInPolyTime.isPPTOn (by realize_ppt))
    exact (isPPTOn_roMemo hOut (by realize_ppt) (by realize_ppt) (by realize_ppt)).bind_with
      (ComputableInPolyTime.isPPTOn (by realize_ppt))
  all_goals
    dsimp only [pakeToApakeNetQEquiv, Equiv.coe_fn_symm_mk, realLocalCleanOuterNet]
    realize_ppt

private theorem isPPTOn_realLocalCleanNet {saltLen outLen keyLen kcLen : ℕ → ℕ}
    (hP : PAKEtoAPAKEParamsEfficient saltLen outLen keyLen kcLen) :
    IsPPTOn (encProd encRealParamState pakeToApakeLocalNetPort.query)
      (encProd pakeToApakeLocalNetPort.reply encRealLocalState)
      (fun x => realLocalCleanNet saltLen outLen keyLen kcLen
        x.1.1.secParam x.1.1.corrupted x.2 x.1.2) := by
  have hOutR := computable_hetMultiNet_reply_outer pakeToApakeOuterNetPort pakeToApakeSubNetPort
  have hSub0 := computable_hetMultiNet_reply_sub pakeToApakeOuterNetPort pakeToApakeSubNetPort 0
  have hSub1 := computable_hetMultiNet_reply_sub pakeToApakeOuterNetPort pakeToApakeSubNetPort 1
  refine IsOraclePPTOn.isPPTOn (isOraclePPTOn_of_hetMultiNet_snd ?_ fun j => ?_)
  · refine IsPPTOn.isOraclePPTOn (Operation := Empty) ?_
    refine (isPPTOn_realLocalCleanOuterNet hP.saltLen_poly hP.outLen_poly hP.keyLen_poly).bind_with
      ?_
    exact ((hOutR.comp (by realize_ppt)).prod (by realize_ppt)).isPPTOn
  · fin_cases j
    · change IsOraclePPTOn (encProd encRealParamState
        (encSum pakeBundlePartyPort.query pakeBundleBackPort.query)) _ _
      refine IsOraclePPTOn.of_sum_snd (IsPPTOn.isOraclePPTOn ?_) (IsPPTOn.isOraclePPTOn ?_)
      · exact ((ComputableInPolyTime.const _).prod (by realize_ppt)).isPPTOn
      · have hpkPre : ComputableInPolyTime
            (fun x : (PPTParam 2 × RealLocalState) × PAKEBackQ PAKEKeyBundle => (x.1.2.pake, x.2))
            (encProd encRealParamState pakeBundleBackPort.query)
            (encProd encPAKEState pakeBundleBackPort.query) := by realize_ppt
        have hpk := (isPPTOn_fpakeOnBackdoor hP.keyLen_poly hP.kcLen_poly).preprocess hpkPre
        refine hpk.bind_with ?_
        have htag : ComputableInPolyTime
            (fun r : PAKEBackR => (.inr r : RoutedNetR (PAKEOutput PAKEKeyBundle) PAKEBackR))
            pakeBundleBackPort.reply pakeBundleNetPort.reply := by
          unfold pakeBundleNetPort WordPort.sum
          realize_ppt
        exact (((hSub0.comp htag).comp (by realize_ppt)).prod (by realize_ppt)).isPPTOn
    · change IsOraclePPTOn (encProd encRealParamState
        (encSum froBitsPartyPort.query froBitsPort.query)) _ _
      refine IsOraclePPTOn.of_sum_snd (IsPPTOn.isOraclePPTOn ?_) (IsPPTOn.isOraclePPTOn ?_)
      · change IsPPTOn (encProd encRealParamState (encProd encParty2 encPAKEtoAPAKEHashQuery)) _ _
        refine IsPPTOn.ite (computable_finset_mem (by realize_ppt) (by realize_ppt)) ?_
          ((ComputableInPolyTime.const _).prod (by realize_ppt)).isPPTOn
        refine (isPPTOn_roMemo hP.outLen_poly (by realize_ppt) (by realize_ppt)
          (by realize_ppt)).bind_with ?_
        have htag : ComputableInPolyTime
            (fun v : List Bool => (.inl (some v) : RoutedNetR (List Bool) (List Bool)))
            encBits (encSum froBitsPartyPort.reply froBitsPort.reply) := by realize_ppt
        exact (((hSub1.comp htag).comp (by realize_ppt)).prod (by realize_ppt)).isPPTOn
      · refine (isPPTOn_roMemo hP.outLen_poly (by realize_ppt) (by realize_ppt)
          (by realize_ppt)).bind_with ?_
        have htag : ComputableInPolyTime
            (fun v : List Bool => (.inr v : RoutedNetR (List Bool) (List Bool)))
            encBits (encSum froBitsPartyPort.reply froBitsPort.reply) := by realize_ppt
        exact (((hSub1.comp htag).comp (by realize_ppt)).prod (by realize_ppt)).isPPTOn

/-- `pakeToApakeLocalClean allowEnvCompromise saltLen outLen keyLen kcLen` is uniform strict PPT
under `PAKEtoAPAKEParamsEfficient`. -/
theorem pakeToApakeLocalClean_isPPT (allowEnvCompromise : Bool)
    {saltLen outLen keyLen kcLen : ℕ → ℕ}
    (hP : PAKEtoAPAKEParamsEfficient saltLen outLen keyLen kcLen) :
    (pakeToApakeLocalClean allowEnvCompromise saltLen outLen keyLen kcLen).IsPPT
      apakePartyPort pakeToApakeLocalNetPort := by
  let cl := cleanRealLocalState saltLen outLen keyLen kcLen
  have hclPre : ∀ {Q : Type} (eQ : Q ↪ List Bool), ComputableInPolyTime
      (fun x : (PPTParam 2 × RealLocalState) × Q => ((x.1.1, cl x.1.1.secParam x.1.2), x.2))
      (encProd encRealParamState eQ) (encProd encRealParamState eQ) := fun {Q} eQ =>
    (((ComputableInPolyTime.fst _ _).comp (.fst _ _)).prod
      ((computable_cleanRealLocalState hP).comp (by realize_ppt : ComputableInPolyTime
        (fun x : (PPTParam 2 × RealLocalState) × Q => (x.1.1.secParam, x.1.2))
        (encProd encRealParamState eQ) (encProd encUnary encRealLocalState)))).prod (.snd _ _)
  have hc (i : Fin 2) : ComputableInPolyTime (fun p : PPTParam 2 => decide (i ∈ p.corrupted))
      (encPPTParam 2) encBool :=
    computable_finset_mem (by realize_ppt) (.const (encOut := encParty2) i)
  let bf (κ : ℕ) : ℕ :=
    4 * κ + 24 * saltLen κ + 18 * outLen κ + 8 * keyLen κ + 12 * kcLen κ + 100
  have hb : PolyBounded (fun p : PPTParam 2 => (encPPTParam 2 p).length) (fun p => bf p.secParam) :=
    polyBounded_param_of_unary (by
      have ⟨h1, h2, h3, h4⟩ := hP
      realize_ppt [bf])
  have hcert := protocol_isPPT_of_reserve decRealLocalState realReserve computable_realReserve
    apakePartyPort pakeToApakeLocalNetPort realLocalInit
    (fun κ C pq st => realLocalCleanParty allowEnvCompromise saltLen outLen κ C pq.1 pq.2 (cl κ st))
    (fun κ C nq st => realLocalCleanNet saltLen outLen keyLen kcLen κ C nq (cl κ st))
    (cpt_rl_mk
      (cpt_pr_mk (by realize_ppt) (hc 0) (hc 1) (.const []) (.const []) (.const []) (.const []))
      (cpt_pk_mk (by realize_ppt) (hc 0) (hc 1) (.const [])) (.const []))
    ((isPPTOn_realLocalCleanParty allowEnvCompromise hP.saltLen_poly hP.outLen_poly).preprocess
      (hclPre _))
    ((isPPTOn_realLocalCleanNet hP).preprocess (hclPre _))
    32 _ hb
    (fun p ⟨i, x⟩ st y hy => by
      have h1 := realLocalCleanParty_growth i x
        (cleanRealLocalState_inv saltLen outLen keyLen kcLen p.secParam st) hy
      have h2 := length_cleanRealLocalState_le saltLen outLen keyLen kcLen p.secParam st
      dsimp only [realResLen, bf] at h1 h2 ⊢
      omega)
    (fun p q st y hy => by
      have hinv := cleanRealLocalState_inv saltLen outLen keyLen kcLen p.secParam st
      have h2 := length_cleanRealLocalState_le saltLen outLen keyLen kcLen p.secParam st
      cases q with
      | outer nq =>
        simp only [realLocalCleanNet, ProbComp.eval_bind, ProbComp.eval_pure,
          PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hy
        rcases hy with ⟨z, hz, rfl⟩
        have h1 := realLocalCleanOuterNet_growth nq hinv hz
        have hql := length_localNet_query_outer nq
        dsimp only [realResLen, bf] at h1 h2 ⊢
        omega
      | sub j sq =>
        have h1 := realLocalCleanSub_growth j sq hinv hy
        have hql := length_localNet_query_sub_ge j sq
        dsimp only [realResLen, bf] at h1 h2 ⊢
        omega)
  refine Eq.mp (congrArg (fun π => Protocol.IsPPT π apakePartyPort pakeToApakeLocalNetPort) ?_)
    hcert
  funext κ C
  exact congrArg (Machine.mk RealLocalState _)
    (funext fun q => funext fun s => by cases q <;> rfl)

end PolyTime

end Cslib.Crypto.Protocols.UC.PAKEtoAPAKE

end
