/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.PAKEtoAPAKE.SimClean
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Lookup
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.LookupUpdate
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.ListSum
import CslibFrontier.Computability.Probabilistic.Sampling.BitString
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT

/-!
# Polynomial-Time Rules and Subroutines for `PAKE-to-aPAKE` Simulator

This module supplies the scoped `fun_prop` polynomial-time rules for `SimFileRec`, `SimServerRec`,
`SimClientRec`, `PAKEtoAPAKESimState`, `findHashPreimage`, and `APAKEBackQ`/`APAKEBackR`
constructors and extractors, together with polynomial-time certificates for `simReserve` and
`cleanSimState` and lowered `IsOraclePPTOn` certificates for `queryIdealBackdoor`, `simEnsureFile`,
and `simEnsureServer` over `WordInterface.net apakeIdealNetPort`. `SimCertificate.lean` consumes
these rules and subroutine certificates to prove `pakeToApakeSimClean_isPPT`.

Library infrastructure (no cited result) for this library's word-port UC model.

## Main definitions

* `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.encLimSimState`,
  `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.encOptAPAKEBackR`: paired and optional encodings used in
  lowered simulator subroutine signatures.
* `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.simGetSessionList`,
  `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.simGetRegDelivered`,
  `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.simGetTestResult`: total extractors on `Option APAKEBackR`.

## Main results

* `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.computable_simReserve`,
  `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.computable_cleanSimState`: polynomial-time reserve and
  state sanitization.
* `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.isOraclePPTOn_queryIdealBackdoor`,
  `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.isOraclePPTOn_simEnsureFile`,
  `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.isOraclePPTOn_simEnsureServer`: lowered strict oracle-PPT
  certificates for the shared simulator subroutines.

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

/-- Paired encoding of a unary reply bound `lim` and `PAKEtoAPAKESimState`. -/
abbrev encLimSimState : ℕ × PAKEtoAPAKESimState ↪ List Bool :=
  encProd encUnary encSimState

/-- Optional encoding of an ideal `APAKEBackR` reply. -/
abbrev encOptAPAKEBackR : Option APAKEBackR ↪ List Bool :=
  encSilentOption apakeBackPort.reply

/-- Extract the session-view list from an optional `APAKEBackR` reply. -/
@[expose] def simGetSessionList :
    Option APAKEBackR → Option (List (PAKESessionKey × APAKESessionView))
  | some (.sessionList vs) => some vs
  | _ => none

/-- Extract the registration-delivery flag from an optional `APAKEBackR` reply. -/
@[expose] def simGetRegDelivered : Option APAKEBackR → Bool
  | some (.regDelivered b) => b
  | _ => false

/-- Extract the password-test or impersonation boolean from an optional `APAKEBackR` reply. -/
@[expose] def simGetTestResult : Option APAKEBackR → Bool
  | some (.testResult b) => b
  | _ => false

private def isFileSome : Option APAKEBackR → Bool
  | some (.fileStatus (some _)) => true
  | _ => false

private abbrev simIface := WordInterface.net apakeIdealNetPort

private abbrev simLift (q : RoutedNetQ 2 APAKEInput (APAKEBackQ (List Bool))) :
    ProbOracleComp APAKEIdealNetSpec (APAKEIdealNetSpec q) :=
  ProbOracleComp.query q

private abbrev encAPAKEBackQSum : APAKEBackQBitsSum ↪ List Bool :=
  encSum encUnit (encSum encUnit (encSum encUnit
    (encSum encAPAKEUserId (encSum encAPAKEUserId (encSum encAPAKEUserId
    (encSum (encProd encPAKESessionId encParty2)
    (encSum encAPAKEUserId
    (encSum (encProd encAPAKEUserId encBits)
    (encSum (encProd encPAKESessionId (encProd encParty2 encBits))
    (encSum (encProd encPAKESessionId encAPAKEUserId)
    (encSum (encProd encPAKESessionId encParty2)
      (encProd encPAKESessionId (encProd encParty2 encOptBits)))))))))))))

private abbrev encAPAKEBackRSum : APAKEBackRSum ↪ List Bool :=
  encSum encAPAKEUserFlags (encSum encAPAKEUserFlags (encSum encAPAKESessionViews
    (encSum (encSilentOption encBool) (encSum (encSilentOption encBool) (encSum encBool
      (encSum (encSilentOption encAPAKESessionView)
        (encSum encBool (encSilentOption encAPAKESessionView))))))))

section PolyTime

variable {α : Type} {ea : α ↪ List Bool}

/-! ### 1. Simulator record, state, and ideal-backdoor polynomial-time rules -/

private theorem cpt_sf_to {f : α → SimFileRec} (hf : ComputableInPolyTime f ea encSimFileRec) :
    ComputableInPolyTime (fun x => simFileRecEquiv (f x)) ea (encProd encBits encBits) :=
  (ComputableInPolyTime.of_eq (f := simFileRecEquiv) fun _ => rfl).comp hf

@[local fun_prop] private theorem cpt_sf_mk {sa rw : α → List Bool}
    (hsa : ComputableInPolyTime sa ea encBits) (hrw : ComputableInPolyTime rw ea encBits) :
    ComputableInPolyTime (fun x => SimFileRec.mk (sa x) (rw x)) ea encSimFileRec :=
  (hsa.prod hrw).of_enc_eq fun _ => rfl

@[scoped fun_prop] theorem computable_simFileRec_salt {f : α → SimFileRec}
    (hf : ComputableInPolyTime f ea encSimFileRec) :
    ComputableInPolyTime (fun x => (f x).salt) ea encBits := (cpt_sf_to hf).fst'

@[scoped fun_prop] theorem computable_simFileRec_rw {f : α → SimFileRec}
    (hf : ComputableInPolyTime f ea encSimFileRec) :
    ComputableInPolyTime (fun x => (f x).rw) ea encBits := (cpt_sf_to hf).snd'

private theorem cpt_sv_to {f : α → SimServerRec} (hf : ComputableInPolyTime f ea encSimServerRec) :
    ComputableInPolyTime (fun x => simServerRecEquiv (f x)) ea encSimSessTuple :=
  (ComputableInPolyTime.of_eq (f := simServerRecEquiv) fun _ => rfl).comp hf

@[scoped fun_prop] theorem computable_simServerRec_mk {u : α → APAKEUserId} {sa : α → List Bool}
    {st : α → PAKEStatus} {b : α → Option PAKEKeyBundle} {c : α → Bool}
    (hu : ComputableInPolyTime u ea encAPAKEUserId) (hsa : ComputableInPolyTime sa ea encBits)
    (hst : ComputableInPolyTime st ea encPAKEStatus) (hb : ComputableInPolyTime b ea encOptBundle)
    (hc : ComputableInPolyTime c ea encBool) :
    ComputableInPolyTime (fun x => SimServerRec.mk (u x) (sa x) (st x) (b x) (c x))
      ea encSimServerRec :=
  (hu.prod (hsa.prod (hst.prod (hb.prod hc)))).of_enc_eq fun _ => rfl

@[scoped fun_prop] theorem computable_simServerRec_uid {f : α → SimServerRec}
    (hf : ComputableInPolyTime f ea encSimServerRec) :
    ComputableInPolyTime (fun x => (f x).uid) ea encAPAKEUserId := (cpt_sv_to hf).fst'

@[scoped fun_prop] theorem computable_simServerRec_salt {f : α → SimServerRec}
    (hf : ComputableInPolyTime f ea encSimServerRec) :
    ComputableInPolyTime (fun x => (f x).salt) ea encBits := (cpt_sv_to hf).snd'.fst'

@[scoped fun_prop] theorem computable_simServerRec_pakeStatus {f : α → SimServerRec}
    (hf : ComputableInPolyTime f ea encSimServerRec) :
    ComputableInPolyTime (fun x => (f x).pakeStatus) ea encPAKEStatus :=
  (cpt_sv_to hf).snd'.snd'.fst'

@[scoped fun_prop] theorem computable_simServerRec_pakeBundle {f : α → SimServerRec}
    (hf : ComputableInPolyTime f ea encSimServerRec) :
    ComputableInPolyTime (fun x => (f x).pakeBundle) ea encOptBundle :=
  (cpt_sv_to hf).snd'.snd'.snd'.fst'

@[scoped fun_prop] theorem computable_simServerRec_confirmed {f : α → SimServerRec}
    (hf : ComputableInPolyTime f ea encSimServerRec) :
    ComputableInPolyTime (fun x => (f x).confirmed) ea encBool :=
  (cpt_sv_to hf).snd'.snd'.snd'.snd'

private theorem cpt_cl_to {f : α → SimClientRec} (hf : ComputableInPolyTime f ea encSimClientRec) :
    ComputableInPolyTime (fun x => simClientRecEquiv (f x)) ea encSimSessTuple :=
  (ComputableInPolyTime.of_eq (f := simClientRecEquiv) fun _ => rfl).comp hf

@[scoped fun_prop] theorem computable_simClientRec_mk {u : α → APAKEUserId} {sa : α → List Bool}
    {st : α → PAKEStatus} {b : α → Option PAKEKeyBundle} {c : α → Bool}
    (hu : ComputableInPolyTime u ea encAPAKEUserId) (hsa : ComputableInPolyTime sa ea encBits)
    (hst : ComputableInPolyTime st ea encPAKEStatus) (hb : ComputableInPolyTime b ea encOptBundle)
    (hc : ComputableInPolyTime c ea encBool) :
    ComputableInPolyTime (fun x => SimClientRec.mk (u x) (sa x) (st x) (b x) (c x))
      ea encSimClientRec :=
  (hu.prod (hsa.prod (hst.prod (hb.prod hc)))).of_enc_eq fun _ => rfl

@[scoped fun_prop] theorem computable_simClientRec_uid {f : α → SimClientRec}
    (hf : ComputableInPolyTime f ea encSimClientRec) :
    ComputableInPolyTime (fun x => (f x).uid) ea encAPAKEUserId := (cpt_cl_to hf).fst'

@[scoped fun_prop] theorem computable_simClientRec_salt {f : α → SimClientRec}
    (hf : ComputableInPolyTime f ea encSimClientRec) :
    ComputableInPolyTime (fun x => (f x).salt) ea encBits := (cpt_cl_to hf).snd'.fst'

@[scoped fun_prop] theorem computable_simClientRec_pakeStatus {f : α → SimClientRec}
    (hf : ComputableInPolyTime f ea encSimClientRec) :
    ComputableInPolyTime (fun x => (f x).pakeStatus) ea encPAKEStatus :=
  (cpt_cl_to hf).snd'.snd'.fst'

@[scoped fun_prop] theorem computable_simClientRec_pakeBundle {f : α → SimClientRec}
    (hf : ComputableInPolyTime f ea encSimClientRec) :
    ComputableInPolyTime (fun x => (f x).pakeBundle) ea encOptBundle :=
  (cpt_cl_to hf).snd'.snd'.snd'.fst'

@[scoped fun_prop] theorem computable_simClientRec_confirmed {f : α → SimClientRec}
    (hf : ComputableInPolyTime f ea encSimClientRec) :
    ComputableInPolyTime (fun x => (f x).confirmed) ea encBool :=
  (cpt_cl_to hf).snd'.snd'.snd'.snd'

private theorem cpt_ss_to {f : α → PAKEtoAPAKESimState}
    (hf : ComputableInPolyTime f ea encSimState) :
    ComputableInPolyTime (fun x => simStateEquiv (f x)) ea encSimStateTuple :=
  (ComputableInPolyTime.of_eq (f := simStateEquiv) fun _ => rfl).comp hf

@[scoped fun_prop] theorem computable_simState_mk {sp : α → ℕ} {sc cc : α → Bool}
    {fs : α → List (APAKEUserId × SimFileRec)} {ro : α → List (PAKEtoAPAKEHashQuery × List Bool)}
    {sv : α → List (PAKESessionId × SimServerRec)} {cl : α → List (PAKESessionId × SimClientRec)}
    {po : α → List PAKESessionKey}
    (hsp : ComputableInPolyTime sp ea encUnary) (hsc : ComputableInPolyTime sc ea encBool)
    (hcc : ComputableInPolyTime cc ea encBool) (hfs : ComputableInPolyTime fs ea encSimFiles)
    (hro : ComputableInPolyTime ro ea encPAKEtoAPAKEROCache)
    (hsv : ComputableInPolyTime sv ea encSimServers)
    (hcl : ComputableInPolyTime cl ea encSimClients)
    (hpo : ComputableInPolyTime po ea encSimPakeOrder) :
    ComputableInPolyTime (fun x => PAKEtoAPAKESimState.mk (sp x) (sc x) (cc x) (fs x) (ro x)
      (sv x) (cl x) (po x)) ea encSimState :=
  (hsp.prod (hsc.prod (hcc.prod (hfs.prod (hro.prod (hsv.prod (hcl.prod hpo))))))).of_enc_eq
    fun _ => rfl

@[scoped fun_prop] theorem computable_simState_secParam {f : α → PAKEtoAPAKESimState}
    (hf : ComputableInPolyTime f ea encSimState) :
    ComputableInPolyTime (fun x => (f x).secParam) ea encUnary := (cpt_ss_to hf).fst'

@[scoped fun_prop] theorem computable_simState_serverCorrupt {f : α → PAKEtoAPAKESimState}
    (hf : ComputableInPolyTime f ea encSimState) :
    ComputableInPolyTime (fun x => (f x).serverCorrupt) ea encBool := (cpt_ss_to hf).snd'.fst'

@[scoped fun_prop] theorem computable_simState_clientCorrupt {f : α → PAKEtoAPAKESimState}
    (hf : ComputableInPolyTime f ea encSimState) :
    ComputableInPolyTime (fun x => (f x).clientCorrupt) ea encBool :=
  (cpt_ss_to hf).snd'.snd'.fst'

@[scoped fun_prop] theorem computable_simState_files {f : α → PAKEtoAPAKESimState}
    (hf : ComputableInPolyTime f ea encSimState) :
    ComputableInPolyTime (fun x => (f x).files) ea encSimFiles :=
  (cpt_ss_to hf).snd'.snd'.snd'.fst'

@[scoped fun_prop] theorem computable_simState_roCache {f : α → PAKEtoAPAKESimState}
    (hf : ComputableInPolyTime f ea encSimState) :
    ComputableInPolyTime (fun x => (f x).roCache) ea encPAKEtoAPAKEROCache :=
  (cpt_ss_to hf).snd'.snd'.snd'.snd'.fst'

@[scoped fun_prop] theorem computable_simState_serverSessions {f : α → PAKEtoAPAKESimState}
    (hf : ComputableInPolyTime f ea encSimState) :
    ComputableInPolyTime (fun x => (f x).serverSessions) ea encSimServers :=
  (cpt_ss_to hf).snd'.snd'.snd'.snd'.snd'.fst'

@[scoped fun_prop] theorem computable_simState_clientSessions {f : α → PAKEtoAPAKESimState}
    (hf : ComputableInPolyTime f ea encSimState) :
    ComputableInPolyTime (fun x => (f x).clientSessions) ea encSimClients :=
  (cpt_ss_to hf).snd'.snd'.snd'.snd'.snd'.snd'.fst'

@[scoped fun_prop] theorem computable_simState_pakeOrder {f : α → PAKEtoAPAKESimState}
    (hf : ComputableInPolyTime f ea encSimState) :
    ComputableInPolyTime (fun x => (f x).pakeOrder) ea encSimPakeOrder :=
  (cpt_ss_to hf).snd'.snd'.snd'.snd'.snd'.snd'.snd'

@[local fun_prop] private theorem cpt_ss_getFile {s : α → PAKEtoAPAKESimState}
    {u : α → APAKEUserId} (hs : ComputableInPolyTime s ea encSimState)
    (hu : ComputableInPolyTime u ea encAPAKEUserId) :
    ComputableInPolyTime (fun x => (s x).getFile (u x)) ea (encSilentOption encSimFileRec) :=
  ComputableInPolyTime.listLookup_with (computable_simState_files hs) hu

@[local fun_prop] private theorem cpt_ss_setFile {s : α → PAKEtoAPAKESimState}
    {u : α → APAKEUserId} {v : α → SimFileRec} (hs : ComputableInPolyTime s ea encSimState)
    (hu : ComputableInPolyTime u ea encAPAKEUserId)
    (hv : ComputableInPolyTime v ea encSimFileRec) :
    ComputableInPolyTime (fun x => (s x).setFile (u x) (v x)) ea encSimState :=
  computable_simState_mk (computable_simState_secParam hs) (computable_simState_serverCorrupt hs)
    (computable_simState_clientCorrupt hs)
    (ComputableInPolyTime.upsertAssoc_with hu hv (computable_simState_files hs))
    (computable_simState_roCache hs) (computable_simState_serverSessions hs)
    (computable_simState_clientSessions hs) (computable_simState_pakeOrder hs)

@[scoped fun_prop] theorem computable_simState_getServer {s : α → PAKEtoAPAKESimState}
    {sid : α → PAKESessionId} (hs : ComputableInPolyTime s ea encSimState)
    (hsid : ComputableInPolyTime sid ea encPAKESessionId) :
    ComputableInPolyTime (fun x => (s x).getServer (sid x)) ea (encSilentOption encSimServerRec) :=
  ComputableInPolyTime.listLookup_with (computable_simState_serverSessions hs) hsid

@[scoped fun_prop] theorem computable_simState_setServer {s : α → PAKEtoAPAKESimState}
    {sid : α → PAKESessionId} {v : α → SimServerRec} (hs : ComputableInPolyTime s ea encSimState)
    (hsid : ComputableInPolyTime sid ea encPAKESessionId)
    (hv : ComputableInPolyTime v ea encSimServerRec) :
    ComputableInPolyTime (fun x => (s x).setServer (sid x) (v x)) ea encSimState :=
  computable_simState_mk (computable_simState_secParam hs) (computable_simState_serverCorrupt hs)
    (computable_simState_clientCorrupt hs) (computable_simState_files hs)
    (computable_simState_roCache hs)
    (ComputableInPolyTime.upsertAssoc_with hsid hv (computable_simState_serverSessions hs))
    (computable_simState_clientSessions hs) (computable_simState_pakeOrder hs)

@[scoped fun_prop] theorem computable_simState_getClient {s : α → PAKEtoAPAKESimState}
    {sid : α → PAKESessionId} (hs : ComputableInPolyTime s ea encSimState)
    (hsid : ComputableInPolyTime sid ea encPAKESessionId) :
    ComputableInPolyTime (fun x => (s x).getClient (sid x)) ea (encSilentOption encSimClientRec) :=
  ComputableInPolyTime.listLookup_with (computable_simState_clientSessions hs) hsid

@[scoped fun_prop] theorem computable_simState_setClient {s : α → PAKEtoAPAKESimState}
    {sid : α → PAKESessionId} {v : α → SimClientRec} (hs : ComputableInPolyTime s ea encSimState)
    (hsid : ComputableInPolyTime sid ea encPAKESessionId)
    (hv : ComputableInPolyTime v ea encSimClientRec) :
    ComputableInPolyTime (fun x => (s x).setClient (sid x) (v x)) ea encSimState :=
  computable_simState_mk (computable_simState_secParam hs) (computable_simState_serverCorrupt hs)
    (computable_simState_clientCorrupt hs) (computable_simState_files hs)
    (computable_simState_roCache hs) (computable_simState_serverSessions hs)
    (ComputableInPolyTime.upsertAssoc_with hsid hv (computable_simState_clientSessions hs))
    (computable_simState_pakeOrder hs)

@[scoped fun_prop] theorem computable_simState_addPakeKey {s : α → PAKEtoAPAKESimState}
    {k : α → PAKESessionKey} (hs : ComputableInPolyTime s ea encSimState)
    (hk : ComputableInPolyTime k ea encPAKESessionKey) :
    ComputableInPolyTime (fun x => (s x).addPakeKey (k x)) ea encSimState := by
  realize_ppt [PAKEtoAPAKESimState.addPakeKey]

@[scoped fun_prop] theorem computable_simState_pakeViewOf {s : α → PAKEtoAPAKESimState}
    {k : α → PAKESessionKey} (hs : ComputableInPolyTime s ea encSimState)
    (hk : ComputableInPolyTime k ea encPAKESessionKey) :
    ComputableInPolyTime (fun x => (s x).pakeViewOf (k x)) ea encPAKEPartyView := by
  realize_ppt [PAKEtoAPAKESimState.pakeViewOf]

@[scoped fun_prop] theorem computable_simState_flushServerKeys {s : α → PAKEtoAPAKESimState}
    {vs : α → List (PAKESessionKey × APAKESessionView)}
    (hs : ComputableInPolyTime s ea encSimState)
    (hvs : ComputableInPolyTime vs ea encAPAKESessionViews) :
    ComputableInPolyTime (fun x => (s x).flushServerKeys (vs x)) ea encSimState := by
  let eE := encProd encPAKESessionKey encAPAKESessionView
  let eIn := encProd encSimState encAPAKESessionViews
  have hbase : ComputableInPolyTime
      (fun p : PAKEtoAPAKESimState × List (PAKESessionKey × APAKESessionView) =>
        p.1.flushServerKeys p.2) eIn encSimState :=
    ComputableInPolyTime.foldlWith_of_bounded_growth (encA := eE) (encL := encAPAKESessionViews)
      (encB := encSimState) (par := Prod.snd) (list := Prod.snd)
      (step := fun _ acc e => if e.1.party = 0 then acc.addPakeKey e.1 else acc)
      (.snd _ _) (.snd _ _) (.fst _ _) (by realize_ppt [eE])
      (growth := fun p => 2 * (eIn p).length + 1)
      (((PolyBounded.const 2).mul .self).add (.const 1))
      (fun p acc e he => by
        split_ifs
        · have h1 := length_addPakeKey_le acc e.1
          have h2 := length_le_encList_of_mem eE he
          have h3 : (encPAKESessionKey e.1).length ≤ (eE e).length := by enc_len [eE]
          have h4 : (encAPAKESessionViews p.2).length ≤ (eIn p).length := by enc_len [eIn]
          dsimp only [encAPAKESessionViews, eE] at h2 h3 h4
          omega
        · exact Nat.le_add_right _ _)
  exact hbase.comp (hs.prod hvs)

@[scoped fun_prop] theorem computable_findHashPreimage {u : α → APAKEUserId}
    {sa rw : α → List Bool} {ro : α → List (PAKEtoAPAKEHashQuery × List Bool)}
    (hu : ComputableInPolyTime u ea encAPAKEUserId) (hsa : ComputableInPolyTime sa ea encBits)
    (hrw : ComputableInPolyTime rw ea encBits)
    (hro : ComputableInPolyTime ro ea encPAKEtoAPAKEROCache) :
    ComputableInPolyTime (fun x => findHashPreimage (u x) (sa x) (rw x) (ro x)) ea encOptBits := by
  realize_ppt [findHashPreimage]

private theorem cpt_backQ_of_sum {f : α → APAKEBackQBitsSum}
    (hf : ComputableInPolyTime f ea encAPAKEBackQSum) :
    ComputableInPolyTime (fun x => apakeBackQBitsEquiv.symm (f x)) ea apakeBackPort.query :=
  hf.of_enc_eq fun x => by
    change encAPAKEBackQSum (apakeBackQBitsEquiv (apakeBackQBitsEquiv.symm (f x))) = _
    rw [Equiv.apply_symm_apply]

@[local fun_prop] private theorem cpt_bq_readFile {u : α → APAKEUserId}
    (hu : ComputableInPolyTime u ea encAPAKEUserId) :
    ComputableInPolyTime (fun x => APAKEBackQ.readFile (Key := List Bool) (u x))
      ea apakeBackPort.query :=
  cpt_backQ_of_sum (f := fun x => .inr (.inr (.inr (.inl (u x))))) (by realize_ppt)

@[scoped fun_prop] theorem computable_apakeBackQ_deliverRegister {u : α → APAKEUserId}
    (hu : ComputableInPolyTime u ea encAPAKEUserId) :
    ComputableInPolyTime (fun x => APAKEBackQ.deliverRegister (Key := List Bool) (u x))
      ea apakeBackPort.query :=
  cpt_backQ_of_sum (f := fun x => .inr (.inr (.inr (.inr (.inr (.inl (u x))))))) (by realize_ppt)

@[scoped fun_prop] theorem computable_apakeBackQ_offlineTestPwd {u : α → APAKEUserId}
    {pw : α → List Bool} (hu : ComputableInPolyTime u ea encAPAKEUserId)
    (hpw : ComputableInPolyTime pw ea encBits) :
    ComputableInPolyTime (fun x => APAKEBackQ.offlineTestPwd (Key := List Bool) (u x) (pw x))
      ea apakeBackPort.query :=
  cpt_backQ_of_sum
    (f := fun x => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (u x, pw x))))))))))
    (by realize_ppt)

@[scoped fun_prop] theorem computable_apakeBackQ_testPwd {s : α → PAKESessionId} {p : α → Fin 2}
    {pw : α → List Bool} (hs : ComputableInPolyTime s ea encPAKESessionId)
    (hp : ComputableInPolyTime p ea encParty2) (hpw : ComputableInPolyTime pw ea encBits) :
    ComputableInPolyTime (fun x => APAKEBackQ.testPwd (Key := List Bool) (s x) (p x) (pw x))
      ea apakeBackPort.query :=
  cpt_backQ_of_sum
    (f := fun x => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr
      (.inl (s x, p x, pw x))))))))))) (by realize_ppt)

@[scoped fun_prop] theorem computable_apakeBackQ_impersonate {s : α → PAKESessionId}
    {u : α → APAKEUserId} (hs : ComputableInPolyTime s ea encPAKESessionId)
    (hu : ComputableInPolyTime u ea encAPAKEUserId) :
    ComputableInPolyTime (fun x => APAKEBackQ.impersonate (Key := List Bool) (s x) (u x))
      ea apakeBackPort.query :=
  cpt_backQ_of_sum
    (f := fun x => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr
      (.inl (s x, u x)))))))))))) (by realize_ppt)

@[scoped fun_prop] theorem computable_apakeBackQ_abort {s : α → PAKESessionId} {p : α → Fin 2}
    (hs : ComputableInPolyTime s ea encPAKESessionId) (hp : ComputableInPolyTime p ea encParty2) :
    ComputableInPolyTime (fun x => APAKEBackQ.abort (Key := List Bool) (s x) (p x))
      ea apakeBackPort.query :=
  cpt_backQ_of_sum
    (f := fun x => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr
      (.inl (s x, p x))))))))))))) (by realize_ppt)

@[scoped fun_prop] theorem computable_apakeBackQ_newKey {s : α → PAKESessionId} {p : α → Fin 2}
    {k : α → Option (List Bool)} (hs : ComputableInPolyTime s ea encPAKESessionId)
    (hp : ComputableInPolyTime p ea encParty2) (hk : ComputableInPolyTime k ea encOptBits) :
    ComputableInPolyTime (fun x => APAKEBackQ.newKey (s x) (p x) (k x)) ea apakeBackPort.query :=
  cpt_backQ_of_sum
    (f := fun x => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr
      (s x, p x, k x))))))))))))) (by realize_ppt)

private theorem cpt_backR_to_sum :
    ComputableInPolyTime apakeBackREquiv apakeBackPort.reply encAPAKEBackRSum :=
  .of_eq fun _ => rfl

private theorem cpt_opt_right {β γ : Type} {eb : β ↪ List Bool} {ec : γ ↪ List Bool}
    {f : α → Option (β ⊕ γ)} (hf : ComputableInPolyTime f ea (encSilentOption (encSum eb ec))) :
    ComputableInPolyTime (fun x => (f x).bind Sum.getRight?) ea (encSilentOption ec) := by
  realize_ppt

private theorem cpt_opt_left {β γ : Type} {eb : β ↪ List Bool} {ec : γ ↪ List Bool}
    {f : α → Option (β ⊕ γ)} (hf : ComputableInPolyTime f ea (encSilentOption (encSum eb ec))) :
    ComputableInPolyTime (fun x => (f x).bind Sum.getLeft?) ea (encSilentOption eb) := by
  realize_ppt

private theorem cpt_opt_backR_sum {f : α → Option APAKEBackR}
    (hf : ComputableInPolyTime f ea encOptAPAKEBackR) :
    ComputableInPolyTime (fun x => (f x).map apakeBackREquiv) ea
      (encSilentOption encAPAKEBackRSum) := by
  have _ := cpt_backR_to_sum
  realize_ppt

@[scoped fun_prop] theorem computable_simGetSessionList {f : α → Option APAKEBackR}
    (hf : ComputableInPolyTime f ea encOptAPAKEBackR) :
    ComputableInPolyTime (fun x => simGetSessionList (f x)) ea
      (encSilentOption encAPAKESessionViews) :=
  (cpt_opt_left (cpt_opt_right (cpt_opt_right (cpt_opt_backR_sum hf)))).of_enc_eq fun x => by
    cases f x with | none => rfl | some r => cases r <;> rfl

@[local fun_prop] private theorem cpt_isFileSome {f : α → Option APAKEBackR}
    (hf : ComputableInPolyTime f ea encOptAPAKEBackR) :
    ComputableInPolyTime (fun x => isFileSome (f x)) ea encBool := by
  have h := cpt_opt_left (cpt_opt_right (cpt_opt_right (cpt_opt_right (cpt_opt_backR_sum hf))))
  exact (h.optionElimWithInput (body := fun _ c => c.isSome) (.const false)
    (by realize_ppt)).of_enc_eq fun x => by
      cases f x with
      | none => rfl
      | some r =>
        cases r <;> try rfl
        rename_i c
        cases c <;> rfl

@[scoped fun_prop] theorem computable_simGetRegDelivered {f : α → Option APAKEBackR}
    (hf : ComputableInPolyTime f ea encOptAPAKEBackR) :
    ComputableInPolyTime (fun x => simGetRegDelivered (f x)) ea encBool := by
  have h := cpt_opt_left (cpt_opt_right (cpt_opt_right (cpt_opt_right (cpt_opt_right
    (cpt_opt_right (cpt_opt_backR_sum hf))))))
  exact (h.optionElimWithInput (body := fun _ b => b) (.const false) (.snd _ _)).of_enc_eq
    fun x => by cases f x with | none => rfl | some r => cases r <;> rfl

@[scoped fun_prop] theorem computable_simGetTestResult {f : α → Option APAKEBackR}
    (hf : ComputableInPolyTime f ea encOptAPAKEBackR) :
    ComputableInPolyTime (fun x => simGetTestResult (f x)) ea encBool := by
  have h := cpt_opt_left (cpt_opt_right (cpt_opt_right (cpt_opt_right (cpt_opt_right
    (cpt_opt_right (cpt_opt_right (cpt_opt_right (cpt_opt_backR_sum hf))))))))
  exact (h.optionElimWithInput (body := fun _ b => b) (.const false) (.snd _ _)).of_enc_eq
    fun x => by cases f x with | none => rfl | some r => cases r <;> rfl

/-! ### 2. Reserve, sanitization, and lowered simulator subroutines -/

/-- `simReserve` is computable in polynomial time in unary on `encSimState`. -/
theorem computable_simReserve : ComputableInPolyTime simReserve encSimState encUnary := by
  have hm : ComputableInPolyTime (fun xs : List (PAKESessionId × SimClientRec) =>
      xs.map fun e => if e.2.pakeStatus == .fresh then e.2.uid.raw.length else 0)
      encSimClients (encList encUnary) :=
    ComputableInPolyTime.map (by realize_ppt)
  exact (ComputableInPolyTime.const 8).unary_mul'
    (ComputableInPolyTime.unary_sum.comp (hm.comp (computable_simState_clientSessions .id')))

/-- `cleanSimState` is computable in polynomial time whenever `saltLen` and `outLen` are unary
polynomial-time. -/
theorem computable_cleanSimState {saltLen outLen : ℕ → ℕ}
    (hSalt : ComputableInPolyTime saltLen encUnary encUnary)
    (hOut : ComputableInPolyTime outLen encUnary encUnary) :
    ComputableInPolyTime (fun p : ℕ × PAKEtoAPAKESimState => cleanSimState saltLen outLen p.1 p.2)
      encLimSimState encSimState := by
  have hκ := ComputableInPolyTime.fst encUnary encSimState
  have hs := ComputableInPolyTime.snd encUnary encSimState
  let eF := encProd encAPAKEUserId encSimFileRec
  have hfs : ComputableInPolyTime (fun p : ℕ × PAKEtoAPAKESimState => p.2.files.map fun e =>
      (e.1, { salt := clampWord (saltLen p.1) e.2.salt, rw := clampWord (outLen p.1) e.2.rw }))
      encLimSimState encSimFiles :=
    ComputableInPolyTime.mapWith (encP := encProd encUnary encUnary) (encA := eF) (encB := eF)
      (f := fun q => (q.2.1,
        { salt := clampWord q.1.1 q.2.2.salt, rw := clampWord q.1.2 q.2.2.rw }))
      (par := fun p : ℕ × PAKEtoAPAKESimState => (saltLen p.1, outLen p.1))
      (list := fun p : ℕ × PAKEtoAPAKESimState => p.2.files)
      (by realize_ppt [eF]) ((hSalt.comp hκ).prod (hOut.comp hκ)) (computable_simState_files hs)
  exact computable_simState_mk hκ (computable_simState_serverCorrupt hs)
    (computable_simState_clientCorrupt hs) hfs (computable_simState_roCache hs)
    (computable_simState_serverSessions hs) (computable_simState_clientSessions hs)
    (computable_simState_pakeOrder hs)

/-- Lowered `queryIdealBackdoor` is uniform strict oracle PPT over `apakeIdealNetPort`. -/
theorem isOraclePPTOn_queryIdealBackdoor {lim : α → ℕ} {bq : α → APAKEBackQ (List Bool)}
    (hlim : ComputableInPolyTime lim ea encUnary)
    (hbq : ComputableInPolyTime bq ea apakeBackPort.query) :
    IsOraclePPTOn ea encOptAPAKEBackR fun x =>
      ProbOracleComp.lowerWith (WordInterface.net apakeIdealNetPort) (lim x)
        (queryIdealBackdoor (fun q => ProbOracleComp.query q) (bq x)) := by
  have hq : ComputableInPolyTime
      (fun x => (.inr (bq x) : RoutedNetQ 2 APAKEInput (APAKEBackQ (List Bool))))
      ea apakeIdealNetPort.query := by
    unfold apakeIdealNetPort WordPort.sum
    realize_ppt
  have hret : ComputableInPolyTime
      (fun z : α × RoutedNetR (APAKEOutput (List Bool)) APAKEBackR => z.2.getRight?)
      (encProd ea apakeIdealNetPort.reply) encOptAPAKEBackR := by
    unfold apakeIdealNetPort WordPort.sum
    realize_ppt
  exact apakeIdealNetPort.lowerWith_bind (apakeIdealNetPort.isOraclePPTOn_netCall hq hlim)
    ((apakeIdealNetPort.lowerWith_pure (lim := fun z => lim z.1) hret).of_eq
      fun ⟨_, r⟩ => by cases r <;> rfl)

/-- Lowered `simEnsureFile` is uniform strict oracle PPT over `apakeIdealNetPort`. -/
theorem isOraclePPTOn_simEnsureFile {saltLen outLen : ℕ → ℕ}
    (hSalt : ComputableInPolyTime saltLen encUnary encUnary)
    (hOut : ComputableInPolyTime outLen encUnary encUnary)
    {lim : α → ℕ} {uid : α → APAKEUserId} {s : α → PAKEtoAPAKESimState}
    (hlim : ComputableInPolyTime lim ea encUnary)
    (huid : ComputableInPolyTime uid ea encAPAKEUserId)
    (hs : ComputableInPolyTime s ea encSimState) :
    IsOraclePPTOn ea (encProd (encSilentOption encSimFileRec) encSimState) fun x =>
      ProbOracleComp.lowerWith (WordInterface.net apakeIdealNetPort) (lim x)
        (simEnsureFile saltLen outLen (fun q => ProbOracleComp.query q) (uid x) (s x)) := by
  refine (simIface.isOraclePPTOn_lowerWith_optionCases (ea := ea) encSimFileRec (lim := lim)
    (o := fun x => (s x).getFile (uid x)) (by realize_ppt)
    (hs := fun x f => pure (some f, s x))
    (hn := fun x => do
      let br ← queryIdealBackdoor simLift (.readFile (uid x))
      if isFileSome br then
        let salt ← ProbOracleComp.sample (BitString.uniformBits (saltLen (s x).secParam))
        let rw ← ProbOracleComp.sample (BitString.uniformBits (outLen (s x).secParam))
        return (some { salt := salt, rw := rw }, (s x).setFile (uid x) { salt := salt, rw := rw })
      else return (none, s x))
    (apakeIdealNetPort.lowerWith_pure (by realize_ppt)) ?_).of_eq fun x => by
      dsimp only [simEnsureFile, simLift]
      cases (s x).getFile (uid x) with
      | some _ => rfl
      | none =>
        dsimp only [Option.elim]
        refine congrArg (ProbOracleComp.lowerWith _ _) (congrArg _ (funext fun br => ?_))
        cases br with
        | none => rfl
        | some r =>
          cases r <;> try rfl
          rename_i c
          cases c <;> rfl
  refine apakeIdealNetPort.lowerWith_bind
    (isOraclePPTOn_queryIdealBackdoor hlim (by realize_ppt)) ?_
  refine apakeIdealNetPort.lowerWith_cond (by realize_ppt) ?_
    (apakeIdealNetPort.lowerWith_pure (by realize_ppt))
  refine apakeIdealNetPort.lowerWith_sampleBind
    (hSalt.comp (by realize_ppt)).uniformBits ?_
  refine apakeIdealNetPort.lowerWith_sampleBind
    (hOut.comp (by realize_ppt)).uniformBits ?_
  exact apakeIdealNetPort.lowerWith_pure (by realize_ppt)

/-- Lowered `simEnsureServer` is uniform strict oracle PPT over `apakeIdealNetPort`. -/
theorem isOraclePPTOn_simEnsureServer {saltLen outLen : ℕ → ℕ}
    (hSalt : ComputableInPolyTime saltLen encUnary encUnary)
    (hOut : ComputableInPolyTime outLen encUnary encUnary)
    {lim : α → ℕ} {sid : α → PAKESessionId} {s : α → PAKEtoAPAKESimState}
    (hlim : ComputableInPolyTime lim ea encUnary)
    (hsid : ComputableInPolyTime sid ea encPAKESessionId)
    (hs : ComputableInPolyTime s ea encSimState) :
    IsOraclePPTOn ea (encProd (encSilentOption encSimServerRec) encSimState) fun x =>
      ProbOracleComp.lowerWith (WordInterface.net apakeIdealNetPort) (lim x)
        (simEnsureServer saltLen outLen (fun q => ProbOracleComp.query q) (sid x) (s x)) := by
  refine apakeIdealNetPort.lowerWith_cond (by realize_ppt)
    (apakeIdealNetPort.lowerWith_pure (by realize_ppt)) ?_
  refine (simIface.isOraclePPTOn_lowerWith_optionCases (ea := ea) encSimServerRec (lim := lim)
    (o := fun x => (s x).getServer (sid x)) (by realize_ppt)
    (hs := fun x r => pure (some r, s x))
    (hn := fun x => do
      let br ← queryIdealBackdoor simLift APAKEBackQ.listSessions
      (simGetSessionList br).elim (pure (none, s x)) fun views =>
        let s₀ := (s x).flushServerKeys views
        (views.lookup { party := 0, sid := sid x }).elim (pure (none, s₀)) fun view => do
          let res ← simEnsureFile saltLen outLen simLift view.uid s₀
          let salt := res.1.elim [] SimFileRec.salt
          let r : SimServerRec := { uid := view.uid, salt := salt }
          return (some r, res.2.setServer (sid x) r))
    (apakeIdealNetPort.lowerWith_pure (by realize_ppt)) ?_).of_eq fun x => by
      cases (s x).getServer (sid x) with
      | some _ => rfl
      | none =>
        dsimp only [Option.elim]
        refine congrArg (ProbOracleComp.lowerWith _ _) (congrArg _ (funext fun br => ?_))
        cases br with
        | none => rfl
        | some r =>
          cases r <;> try rfl
          rename_i vs
          dsimp only [simGetSessionList, Option.elim]
          cases vs.lookup { party := 0, sid := sid x } with
          | none => rfl
          | some _ =>
            dsimp only
            refine congrArg _ (funext fun ⟨mf, _⟩ => ?_)
            cases mf <;> rfl
  refine apakeIdealNetPort.lowerWith_bind
    (isOraclePPTOn_queryIdealBackdoor hlim (.const APAKEBackQ.listSessions)) ?_
  refine simIface.isOraclePPTOn_lowerWith_optionCases encAPAKESessionViews (by realize_ppt) ?_
    (apakeIdealNetPort.lowerWith_pure (by realize_ppt))
  refine simIface.isOraclePPTOn_lowerWith_optionCases encAPAKESessionView
    (ComputableInPolyTime.listLookup_with (by realize_ppt) (by realize_ppt)) ?_
    (apakeIdealNetPort.lowerWith_pure (by realize_ppt))
  refine apakeIdealNetPort.lowerWith_bind
    (isOraclePPTOn_simEnsureFile hSalt hOut (by realize_ppt) (by realize_ppt) (by realize_ppt)) ?_
  exact apakeIdealNetPort.lowerWith_pure (by realize_ppt)

end PolyTime

end Cslib.Crypto.Protocols.UC.PAKEtoAPAKE

end
