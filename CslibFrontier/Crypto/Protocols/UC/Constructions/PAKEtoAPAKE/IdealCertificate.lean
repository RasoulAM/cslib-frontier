/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.PAKEtoAPAKE.IdealClean
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Lookup
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.LookupUpdate
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.ListSum
import CslibFrontier.Computability.Probabilistic.Sampling.BitString
import CslibFrontier.Tactic.RealizePPT

/-!
# Strict-PPT Certificate for Sanitized Ideal `fapake` (`fapakeCleanProto`)

This module proves polynomial-time and strict-PPT certificates for `apakeReserve`,
`cleanAPAKEState`, `fapakeOnInput` / `fapakeStaticOnInput`, and `fapakeOnBackdoor` over the state
codec from `IdealClean.lean`, and combines them with the reserve-growth bounds to establish
`fapakeCleanProto_isPPT` under the sole hypothesis `ComputableInPolyTime keyLen encUnary encUnary`.

Library infrastructure (no cited result) for this library's word-port UC model.

## Main results

* `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.fapakeCleanProto_isPPT`: strict-PPT certificate for
  `fapakeCleanProto` assuming only unary polynomial-time `keyLen`.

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

section PolyTime

variable {α : Type} {ea : α ↪ List Bool}

private theorem cpt_file_to {f : α → APAKEFileRecord}
    (hf : ComputableInPolyTime f ea encAPAKEFileRecord) :
    ComputableInPolyTime (fun x => apakeFileRecordEquiv (f x)) ea (encProd encBits encBool) :=
  (ComputableInPolyTime.of_eq (f := apakeFileRecordEquiv) fun _ => rfl).comp hf

@[local fun_prop] private theorem cpt_file_mk {pw : α → List Bool} {c : α → Bool}
    (hpw : ComputableInPolyTime pw ea encBits) (hc : ComputableInPolyTime c ea encBool) :
    ComputableInPolyTime (fun x => APAKEFileRecord.mk (pw x) (c x)) ea encAPAKEFileRecord :=
  (hpw.prod hc).of_enc_eq fun _ => rfl

@[local fun_prop] private theorem cpt_file_pw {f : α → APAKEFileRecord}
    (hf : ComputableInPolyTime f ea encAPAKEFileRecord) :
    ComputableInPolyTime (fun x => (f x).password) ea encBits := (cpt_file_to hf).fst'

@[local fun_prop] private theorem cpt_file_comp {f : α → APAKEFileRecord}
    (hf : ComputableInPolyTime f ea encAPAKEFileRecord) :
    ComputableInPolyTime (fun x => (f x).compromised) ea encBool := (cpt_file_to hf).snd'

private theorem cpt_srec_to {f : α → APAKESessionRecord (List Bool)}
    (hf : ComputableInPolyTime f ea encAPAKESessionRecord) :
    ComputableInPolyTime (fun x => apakeSessionRecordEquiv (f x)) ea
      (encProd encAPAKEUserId (encProd encOptBits
        (encProd encPAKEStatus (encSilentOption encAPAKEOutputBits)))) :=
  (ComputableInPolyTime.of_eq (f := apakeSessionRecordEquiv) fun _ => rfl).comp hf

@[local fun_prop] private theorem cpt_srec_mk {u : α → APAKEUserId} {pw : α → Option (List Bool)}
    {st : α → PAKEStatus} {o : α → Option (APAKEOutput (List Bool))}
    (hu : ComputableInPolyTime u ea encAPAKEUserId) (hpw : ComputableInPolyTime pw ea encOptBits)
    (hst : ComputableInPolyTime st ea encPAKEStatus)
    (ho : ComputableInPolyTime o ea (encSilentOption encAPAKEOutputBits)) :
    ComputableInPolyTime (fun x => APAKESessionRecord.mk (u x) (pw x) (st x) (o x))
      ea encAPAKESessionRecord :=
  (hu.prod (hpw.prod (hst.prod ho))).of_enc_eq fun _ => rfl

@[local fun_prop] private theorem cpt_srec_uid {f : α → APAKESessionRecord (List Bool)}
    (hf : ComputableInPolyTime f ea encAPAKESessionRecord) :
    ComputableInPolyTime (fun x => (f x).uid) ea encAPAKEUserId := (cpt_srec_to hf).fst'

@[local fun_prop] private theorem cpt_srec_pw {f : α → APAKESessionRecord (List Bool)}
    (hf : ComputableInPolyTime f ea encAPAKESessionRecord) :
    ComputableInPolyTime (fun x => (f x).password) ea encOptBits := (cpt_srec_to hf).snd'.fst'

@[local fun_prop] private theorem cpt_srec_status {f : α → APAKESessionRecord (List Bool)}
    (hf : ComputableInPolyTime f ea encAPAKESessionRecord) :
    ComputableInPolyTime (fun x => (f x).status) ea encPAKEStatus :=
  (cpt_srec_to hf).snd'.snd'.fst'

@[local fun_prop] private theorem cpt_srec_outcome {f : α → APAKESessionRecord (List Bool)}
    (hf : ComputableInPolyTime f ea encAPAKESessionRecord) :
    ComputableInPolyTime (fun x => (f x).outcome) ea (encSilentOption encAPAKEOutputBits) :=
  (cpt_srec_to hf).snd'.snd'.snd'

@[local fun_prop] private theorem cpt_srec_toView {f : α → APAKESessionRecord (List Bool)}
    (hf : ComputableInPolyTime f ea encAPAKESessionRecord) :
    ComputableInPolyTime (fun x => (f x).toView) ea encAPAKESessionView := by
  realize_ppt [APAKESessionRecord.toView]

private theorem cpt_st_to {f : α → APAKEState (List Bool)}
    (hf : ComputableInPolyTime f ea encAPAKEState) :
    ComputableInPolyTime (fun x => apakeStateEquiv (f x)) ea encAPAKEStateTuple :=
  (ComputableInPolyTime.of_eq (f := apakeStateEquiv) fun _ => rfl).comp hf

@[local fun_prop] private theorem cpt_st_mk {sp : α → ℕ} {sc cc : α → Bool}
    {fs : α → List (APAKEUserId × APAKEFileRecord)}
    {pr : α → List (APAKEUserId × APAKEPendingReg)}
    {ss : α → List (PAKESessionKey × APAKESessionRecord (List Bool))}
    (hsp : ComputableInPolyTime sp ea encUnary) (hsc : ComputableInPolyTime sc ea encBool)
    (hcc : ComputableInPolyTime cc ea encBool) (hfs : ComputableInPolyTime fs ea encAPAKEFiles)
    (hpr : ComputableInPolyTime pr ea encAPAKEPendingRegs)
    (hss : ComputableInPolyTime ss ea encAPAKESessions) :
    ComputableInPolyTime (fun x => APAKEState.mk (sp x) (sc x) (cc x) (fs x) (pr x) (ss x))
      ea encAPAKEState :=
  (hsp.prod (hsc.prod (hcc.prod (hfs.prod (hpr.prod hss))))).of_enc_eq fun _ => rfl

@[local fun_prop] private theorem cpt_st_sp {f : α → APAKEState (List Bool)}
    (hf : ComputableInPolyTime f ea encAPAKEState) :
    ComputableInPolyTime (fun x => (f x).secParam) ea encUnary := (cpt_st_to hf).fst'

@[local fun_prop] private theorem cpt_st_sc {f : α → APAKEState (List Bool)}
    (hf : ComputableInPolyTime f ea encAPAKEState) :
    ComputableInPolyTime (fun x => (f x).serverCorrupt) ea encBool := (cpt_st_to hf).snd'.fst'

@[local fun_prop] private theorem cpt_st_cc {f : α → APAKEState (List Bool)}
    (hf : ComputableInPolyTime f ea encAPAKEState) :
    ComputableInPolyTime (fun x => (f x).clientCorrupt) ea encBool :=
  (cpt_st_to hf).snd'.snd'.fst'

@[local fun_prop] private theorem cpt_st_files {f : α → APAKEState (List Bool)}
    (hf : ComputableInPolyTime f ea encAPAKEState) :
    ComputableInPolyTime (fun x => (f x).files) ea encAPAKEFiles :=
  (cpt_st_to hf).snd'.snd'.snd'.fst'

@[local fun_prop] private theorem cpt_st_pending {f : α → APAKEState (List Bool)}
    (hf : ComputableInPolyTime f ea encAPAKEState) :
    ComputableInPolyTime (fun x => (f x).pendingRegs) ea encAPAKEPendingRegs :=
  (cpt_st_to hf).snd'.snd'.snd'.snd'.fst'

@[local fun_prop] private theorem cpt_st_sessions {f : α → APAKEState (List Bool)}
    (hf : ComputableInPolyTime f ea encAPAKEState) :
    ComputableInPolyTime (fun x => (f x).sessions) ea encAPAKESessions :=
  (cpt_st_to hf).snd'.snd'.snd'.snd'.snd'

@[local fun_prop] private theorem cpt_st_isCorrupt {s : α → APAKEState (List Bool)}
    {p : α → Fin 2} (hs : ComputableInPolyTime s ea encAPAKEState)
    (hp : ComputableInPolyTime p ea encParty2) :
    ComputableInPolyTime (fun x => (s x).isCorrupt (p x)) ea encBool := by
  realize_ppt [APAKEState.isCorrupt]

@[local fun_prop] private theorem cpt_st_getFile {s : α → APAKEState (List Bool)}
    {u : α → APAKEUserId} (hs : ComputableInPolyTime s ea encAPAKEState)
    (hu : ComputableInPolyTime u ea encAPAKEUserId) :
    ComputableInPolyTime (fun x => (s x).getFile (u x)) ea (encSilentOption encAPAKEFileRecord) :=
  ComputableInPolyTime.listLookup_with (cpt_st_files hs) hu

@[local fun_prop] private theorem cpt_st_setFile {s : α → APAKEState (List Bool)}
    {u : α → APAKEUserId} {v : α → APAKEFileRecord}
    (hs : ComputableInPolyTime s ea encAPAKEState) (hu : ComputableInPolyTime u ea encAPAKEUserId)
    (hv : ComputableInPolyTime v ea encAPAKEFileRecord) :
    ComputableInPolyTime (fun x => (s x).setFile (u x) (v x)) ea encAPAKEState :=
  cpt_st_mk (cpt_st_sp hs) (cpt_st_sc hs) (cpt_st_cc hs)
    (ComputableInPolyTime.upsertAssoc_with hu hv (cpt_st_files hs))
    (cpt_st_pending hs) (cpt_st_sessions hs)

@[local fun_prop] private theorem cpt_st_getPending {s : α → APAKEState (List Bool)}
    {u : α → APAKEUserId} (hs : ComputableInPolyTime s ea encAPAKEState)
    (hu : ComputableInPolyTime u ea encAPAKEUserId) :
    ComputableInPolyTime (fun x => (s x).getPendingReg (u x)) ea
      (encSilentOption encAPAKEPendingReg) :=
  ComputableInPolyTime.listLookup_with (cpt_st_pending hs) hu

@[local fun_prop] private theorem cpt_st_setPending {s : α → APAKEState (List Bool)}
    {u : α → APAKEUserId} {v : α → APAKEPendingReg}
    (hs : ComputableInPolyTime s ea encAPAKEState) (hu : ComputableInPolyTime u ea encAPAKEUserId)
    (hv : ComputableInPolyTime v ea encAPAKEPendingReg) :
    ComputableInPolyTime (fun x => (s x).setPendingReg (u x) (v x)) ea encAPAKEState :=
  cpt_st_mk (cpt_st_sp hs) (cpt_st_sc hs) (cpt_st_cc hs) (cpt_st_files hs)
    (ComputableInPolyTime.upsertAssoc_with hu hv (cpt_st_pending hs)) (cpt_st_sessions hs)

@[local fun_prop] private theorem cpt_st_getRecord {s : α → APAKEState (List Bool)}
    {p : α → Fin 2} {sid : α → PAKESessionId}
    (hs : ComputableInPolyTime s ea encAPAKEState) (hp : ComputableInPolyTime p ea encParty2)
    (hsid : ComputableInPolyTime sid ea encPAKESessionId) :
    ComputableInPolyTime (fun x => (s x).getRecord (p x) (sid x)) ea
      (encSilentOption encAPAKESessionRecord) :=
  ComputableInPolyTime.listLookup_with (cpt_st_sessions hs) (computable_pakeSessionKey_mk hp hsid)

@[local fun_prop] private theorem cpt_st_setRecord {s : α → APAKEState (List Bool)}
    {p : α → Fin 2} {sid : α → PAKESessionId} {r : α → APAKESessionRecord (List Bool)}
    (hs : ComputableInPolyTime s ea encAPAKEState) (hp : ComputableInPolyTime p ea encParty2)
    (hsid : ComputableInPolyTime sid ea encPAKESessionId)
    (hr : ComputableInPolyTime r ea encAPAKESessionRecord) :
    ComputableInPolyTime (fun x => (s x).setRecord (p x) (sid x) (r x)) ea encAPAKEState :=
  cpt_st_mk (cpt_st_sp hs) (cpt_st_sc hs) (cpt_st_cc hs) (cpt_st_files hs) (cpt_st_pending hs)
    (ComputableInPolyTime.upsertAssoc_with (computable_pakeSessionKey_mk hp hsid) hr
      (cpt_st_sessions hs))

@[local fun_prop] private theorem cpt_st_sessionPw {s : α → APAKEState (List Bool)}
    {p : α → Fin 2} {r : α → APAKESessionRecord (List Bool)}
    (hs : ComputableInPolyTime s ea encAPAKEState) (hp : ComputableInPolyTime p ea encParty2)
    (hr : ComputableInPolyTime r ea encAPAKESessionRecord) :
    ComputableInPolyTime (fun x => (s x).sessionPassword (p x) (r x)) ea encOptBits := by
  realize_ppt [APAKEState.sessionPassword]

@[local fun_prop] private theorem cpt_st_hasPartnerKey {s : α → APAKEState (List Bool)}
    {p : α → Fin 2} {sid : α → PAKESessionId}
    (hs : ComputableInPolyTime s ea encAPAKEState) (hp : ComputableInPolyTime p ea encParty2)
    (hsid : ComputableInPolyTime sid ea encPAKESessionId) :
    ComputableInPolyTime (fun x => (s x).hasPartnerKey (p x) (sid x)) ea encBool := by
  have h : ComputableInPolyTime (fun x =>
      !(s x).isCorrupt (partner (p x)) &&
        match (s x).getRecord (partner (p x)) (sid x) with
        | some prec => prec.status == .fresh && (prec.outcome.bind apakeOutputBitsEquiv).isSome
        | none => false) ea encBool := by realize_ppt
  refine h.of_enc_eq fun x => congrArg encBool ?_
  dsimp only [APAKEState.hasPartnerKey]
  cases (s x).getRecord (partner (p x)) (sid x) with
  | none => rfl
  | some prec =>
    dsimp only
    cases prec.outcome with
    | none => rfl
    | some o => cases o <;> rfl

@[local fun_prop] private theorem cpt_st_freshPartner {s : α → APAKEState (List Bool)}
    {p : α → Fin 2} {sid : α → PAKESessionId} {r : α → APAKESessionRecord (List Bool)}
    (hs : ComputableInPolyTime s ea encAPAKEState) (hp : ComputableInPolyTime p ea encParty2)
    (hsid : ComputableInPolyTime sid ea encPAKESessionId)
    (hr : ComputableInPolyTime r ea encAPAKESessionRecord) :
    ComputableInPolyTime (fun x => (s x).freshPartnerOutcome (p x) (sid x) (r x)) ea
      (encSilentOption encAPAKEOutputBits) := by
  have h : ComputableInPolyTime (fun x =>
      if (s x).isCorrupt (partner (p x)) then some (.abort : APAKEOutput (List Bool))
      else match (s x).getRecord (partner (p x)) (sid x) with
        | some prec => match (s x).sessionPassword (p x) (r x) with
          | some pw =>
            if prec.uid == (r x).uid && prec.status == .fresh &&
                (s x).sessionPassword (partner (p x)) prec == some pw then
              (prec.outcome.bind apakeOutputBitsEquiv).map APAKEOutput.key
            else some .abort
          | none => some .abort
        | none => some .abort) ea (encSilentOption encAPAKEOutputBits) := by realize_ppt
  refine h.of_enc_eq fun x => congrArg _ ?_
  dsimp only [APAKEState.freshPartnerOutcome]
  split_ifs <;> try rfl
  cases (s x).getRecord (partner (p x)) (sid x) <;>
    cases (s x).sessionPassword (p x) (r x) <;> try rfl
  rename_i prec pw
  dsimp only
  split_ifs <;> try rfl
  cases prec.outcome with | none => rfl | some o => cases o <;> rfl

private abbrev encAPAKEBackRSum : APAKEBackRSum ↪ List Bool :=
  encSum encAPAKEUserFlags (encSum encAPAKEUserFlags (encSum encAPAKESessionViews
    (encSum (encSilentOption encBool) (encSum (encSilentOption encBool) (encSum encBool
      (encSum (encSilentOption encAPAKESessionView)
        (encSum encBool (encSilentOption encAPAKESessionView))))))))

private theorem cpt_backR_of_sum {f : α → APAKEBackRSum}
    (hf : ComputableInPolyTime f ea encAPAKEBackRSum) :
    ComputableInPolyTime (fun x => apakeBackREquiv.symm (f x)) ea apakeBackPort.reply :=
  hf.of_enc_eq fun x => by
    change encAPAKEBackRSum (apakeBackREquiv (apakeBackREquiv.symm (f x))) = _
    rw [Equiv.apply_symm_apply]

@[local fun_prop] private theorem cpt_backR_fileList {f : α → List (APAKEUserId × Bool)}
    (hf : ComputableInPolyTime f ea encAPAKEUserFlags) :
    ComputableInPolyTime (fun x => APAKEBackR.fileList (f x)) ea apakeBackPort.reply :=
  cpt_backR_of_sum (f := fun x => .inl (f x)) (by realize_ppt)

@[local fun_prop] private theorem cpt_backR_pendingList {f : α → List (APAKEUserId × Bool)}
    (hf : ComputableInPolyTime f ea encAPAKEUserFlags) :
    ComputableInPolyTime (fun x => APAKEBackR.pendingRegList (f x)) ea apakeBackPort.reply :=
  cpt_backR_of_sum (f := fun x => .inr (.inl (f x))) (by realize_ppt)

@[local fun_prop] private theorem cpt_backR_sessionList
    {f : α → List (PAKESessionKey × APAKESessionView)}
    (hf : ComputableInPolyTime f ea encAPAKESessionViews) :
    ComputableInPolyTime (fun x => APAKEBackR.sessionList (f x)) ea apakeBackPort.reply :=
  cpt_backR_of_sum (f := fun x => .inr (.inr (.inl (f x)))) (by realize_ppt)

@[local fun_prop] private theorem cpt_backR_fileStatus {f : α → Option Bool}
    (hf : ComputableInPolyTime f ea (encSilentOption encBool)) :
    ComputableInPolyTime (fun x => APAKEBackR.fileStatus (f x)) ea apakeBackPort.reply :=
  cpt_backR_of_sum (f := fun x => .inr (.inr (.inr (.inl (f x))))) (by realize_ppt)

@[local fun_prop] private theorem cpt_backR_pendingStatus {f : α → Option Bool}
    (hf : ComputableInPolyTime f ea (encSilentOption encBool)) :
    ComputableInPolyTime (fun x => APAKEBackR.pendingRegStatus (f x)) ea apakeBackPort.reply :=
  cpt_backR_of_sum (f := fun x => .inr (.inr (.inr (.inr (.inl (f x)))))) (by realize_ppt)

@[local fun_prop] private theorem cpt_backR_regDelivered {f : α → Bool}
    (hf : ComputableInPolyTime f ea encBool) :
    ComputableInPolyTime (fun x => APAKEBackR.regDelivered (f x)) ea apakeBackPort.reply :=
  cpt_backR_of_sum (f := fun x => .inr (.inr (.inr (.inr (.inr (.inl (f x))))))) (by realize_ppt)

@[local fun_prop] private theorem cpt_backR_sessionView {f : α → Option APAKESessionView}
    (hf : ComputableInPolyTime f ea (encSilentOption encAPAKESessionView)) :
    ComputableInPolyTime (fun x => APAKEBackR.sessionView (f x)) ea apakeBackPort.reply :=
  cpt_backR_of_sum (f := fun x => .inr (.inr (.inr (.inr (.inr (.inr (.inl (f x))))))))
    (by realize_ppt)

@[local fun_prop] private theorem cpt_backR_testResult {f : α → Bool}
    (hf : ComputableInPolyTime f ea encBool) :
    ComputableInPolyTime (fun x => APAKEBackR.testResult (f x)) ea apakeBackPort.reply :=
  cpt_backR_of_sum (f := fun x => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (f x)))))))))
    (by realize_ppt)

@[local fun_prop] private theorem cpt_backR_keyDelivered {f : α → Option APAKESessionView}
    (hf : ComputableInPolyTime f ea (encSilentOption encAPAKESessionView)) :
    ComputableInPolyTime (fun x => APAKEBackR.keyDelivered (f x)) ea apakeBackPort.reply :=
  cpt_backR_of_sum (f := fun x => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (f x)))))))))
    (by realize_ppt)

private theorem computable_apakeReserve :
    ComputableInPolyTime apakeReserve encAPAKEState encUnary := by
  have hmap : ComputableInPolyTime
      (fun xs : List (APAKEUserId × APAKEPendingReg) =>
        xs.map fun e => if e.2.delivered then 0 else e.2.password.length)
      encAPAKEPendingRegs (encList encUnary) :=
    ComputableInPolyTime.map (by realize_ppt)
  have hsum := ComputableInPolyTime.unary_sum.comp (hmap.comp (cpt_st_pending .id'))
  exact (ComputableInPolyTime.const 8).unary_mul' hsum

private theorem computable_cleanAPAKEState {keyLen : ℕ → ℕ}
    (hKey : ComputableInPolyTime keyLen encUnary encUnary) :
    ComputableInPolyTime (fun p : ℕ × APAKEState (List Bool) => cleanAPAKEState keyLen p.1 p.2)
      (encProd encUnary encAPAKEState) encAPAKEState := by
  have hco : ComputableInPolyTime
      (fun q : ℕ × APAKEOutput (List Bool) => cleanAPAKEOutput q.1 q.2)
      (encProd encUnary encAPAKEOutputBits) encAPAKEOutputBits := by
    refine (by realize_ppt : ComputableInPolyTime
      (fun q : ℕ × APAKEOutput (List Bool) =>
        match apakeOutputBitsEquiv q.2 with
        | some k => APAKEOutput.key (clampWord q.1 k)
        | none => .abort) _ _).of_enc_eq fun ⟨_, o⟩ => by cases o <;> rfl
  let eE := encProd encPAKESessionKey encAPAKESessionRecord
  have hss : ComputableInPolyTime
      (fun p : ℕ × APAKEState (List Bool) => p.2.sessions.map fun e =>
        (e.1, { e.2 with outcome := e.2.outcome.map (cleanAPAKEOutput (keyLen p.1)) }))
      (encProd encUnary encAPAKEState) encAPAKESessions :=
    ComputableInPolyTime.mapWith (encP := encUnary) (encA := eE) (encB := eE)
      (f := fun q : ℕ × (PAKESessionKey × APAKESessionRecord (List Bool)) =>
        (q.2.1, { q.2.2 with outcome := q.2.2.outcome.map (cleanAPAKEOutput q.1) }))
      (par := fun p : ℕ × APAKEState (List Bool) => keyLen p.1)
      (list := fun p : ℕ × APAKEState (List Bool) => p.2.sessions)
      (by
        have h1 : ComputableInPolyTime
            (fun q : ℕ × (PAKESessionKey × APAKESessionRecord (List Bool)) =>
              q.2.2.outcome.map (cleanAPAKEOutput q.1))
            (encProd encUnary eE) (encSilentOption encAPAKEOutputBits) := by
          refine (ComputableInPolyTime.optionElimWithInput
            (encB := encAPAKEOutputBits) (value := fun q => q.2.2.outcome)
            (body := fun q o => some (cleanAPAKEOutput q.1 o))
            (by realize_ppt [eE]) (.const none)
            (by
              have hc := hco.comp (((ComputableInPolyTime.fst encUnary eE).comp
                (.fst _ encAPAKEOutputBits)).prod (.snd _ _))
              realize_ppt [eE])).of_enc_eq fun q => by cases q.2.2.outcome <;> rfl
        realize_ppt [eE])
      (hKey.comp (.fst _ _)) (cpt_st_sessions (.snd _ _))
  exact cpt_st_mk (.fst _ _) (cpt_st_sc (.snd _ _)) (cpt_st_cc (.snd _ _))
    (cpt_st_files (.snd _ _)) (cpt_st_pending (.snd _ _)) hss

private theorem isPPTOn_fapakeOnInput (allowEnvCompromise : Bool) :
    IsPPTOn (encProd encAPAKEState apakePartyPort.query)
      (encProd apakePartyPort.reply encAPAKEState)
      (fun x => pure (if allowEnvCompromise then fapakeOnInput x.2.1 x.2.2 x.1
        else fapakeStaticOnInput x.2.1 x.2.2 x.1)) := by
  have hre : ComputableInPolyTime
      (fun x : APAKEState (List Bool) × (Fin 2 × APAKEInput) => ((x.1, x.2.1), x.2.2))
      (encProd encAPAKEState apakePartyPort.query)
      (encProd (encProd encAPAKEState encParty2) apakeIOPort.query) := by
    change ComputableInPolyTime _
      (encProd encAPAKEState (encProd encParty2 apakeIOPort.query)) _
    realize_ppt
  have hmain : IsPPTOn (encProd (encProd encAPAKEState encParty2) apakeIOPort.query)
      (encProd apakePartyPort.reply encAPAKEState)
      (fun z => pure (if allowEnvCompromise then fapakeOnInput z.1.2 z.2 z.1.1
        else fapakeStaticOnInput z.1.2 z.2 z.1.1)) := by
    apply IsOraclePPTOn.isPPTOn
    refine (fun {eb'} => IsOraclePPTOn.transport_snd (eb := apakeInputEquiv.toEmbedding.trans eb')
      (eb' := eb') apakeInputEquiv (.of_eq fun _ => rfl)) ?_
    repeat' apply IsOraclePPTOn.of_sum_snd
    all_goals
      refine IsPPTOn.isOraclePPTOn (ComputableInPolyTime.isPPTOn ?_)
      cases allowEnvCompromise <;>
        dsimp only [apakeInputEquiv, Equiv.coe_fn_symm_mk, ↓reduceIte, Bool.false_eq_true,
          fapakeStaticOnInput, fapakeOnInput] <;>
        realize_ppt
  exact hmain.preprocess hre

private theorem isPPTOn_fapake_newKey {keyLen : ℕ → ℕ}
    (hKey : ComputableInPolyTime keyLen encUnary encUnary) :
    IsPPTOn
      (encProd encAPAKEState (encProd encPAKESessionId (encProd encParty2 encOptBits)))
      (encProd apakeBackPort.reply encAPAKEState)
      (fun x =>
        let (s, sid, p, chosen?) := x
        fapakeOnBackdoor (fun k => BitString.uniformBits (keyLen k))
          (.newKey sid p chosen?) s (fun k key => decide (key.length = keyLen k))) := by
  let E := encProd encAPAKEState (encProd encPAKESessionId (encProd encParty2 encOptBits))
  refine (IsPPTOn.optionElim (encIn := E) (encA := encAPAKESessionRecord)
    (opt := fun x =>
      let (s, sid, p, _) := x
      s.getRecord p sid) (by realize_ppt)
    (onNone := fun x => pure (.keyDelivered none, x.1))
    (onSome := fun x rec =>
      let (s, sid, p, c?) := x
      if rec.outcome.isSome then pure (.keyDelivered (some rec.toView), s)
      else
        let fixedOut : Option (APAKEOutput (List Bool)) :=
          if rec.status == .compromised then
            some (match c? with
              | some k => if decide (k.length = keyLen s.secParam) then .key k else .abort
              | none => .abort)
          else if rec.status == .interrupted then some .abort
          else s.freshPartnerOutcome p sid rec
        fixedOut.elim
          (do
            let k ← BitString.uniformBits (keyLen s.secParam)
            let rec' := { rec with outcome := some (.key k) }
            return (.keyDelivered (some rec'.toView), s.setRecord p sid rec'))
          (fun out =>
            let rec' := { rec with outcome := some out }
            pure (.keyDelivered (some rec'.toView), s.setRecord p sid rec')))
    (ComputableInPolyTime.isPPTOn (by realize_ppt)) ?_).congr fun ⟨s, sid, p, c?⟩ => by
      dsimp only [fapakeOnBackdoor]
      cases s.getRecord p sid with
      | none => rfl
      | some rec =>
        dsimp only [Option.elim]
        cases rec.outcome.isSome
        · simp only [Bool.false_eq_true, ↓reduceIte]
          cases rec.status
          · simp only [show (PAKEStatus.fresh == .compromised) = false from rfl,
              show (PAKEStatus.fresh == .interrupted) = false from rfl,
              Bool.false_eq_true, ↓reduceIte]
            cases s.freshPartnerOutcome p sid rec <;> rfl
          · simp only [beq_self_eq_true, ↓reduceIte]
            cases c? <;> rfl
          · simp only [show (PAKEStatus.interrupted == .compromised) = false from rfl,
              beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
        · simp only [↓reduceIte]
  refine IsPPTOn.cond (by realize_ppt) (ComputableInPolyTime.isPPTOn (by realize_ppt)) ?_
  have hkl : ComputableInPolyTime
      (fun z : (APAKEState (List Bool) × (PAKESessionId × Fin 2 × Option (List Bool))) ×
          APAKESessionRecord (List Bool) => keyLen z.1.1.secParam)
      (encProd E encAPAKESessionRecord) encUnary :=
    hKey.comp (by realize_ppt)
  refine IsPPTOn.optionElim (encA := encAPAKEOutputBits) (by realize_ppt) ?_
    (ComputableInPolyTime.isPPTOn (by realize_ppt))
  exact hkl.uniformBits.bind_with (ComputableInPolyTime.isPPTOn (by realize_ppt))

private theorem isPPTOn_fapakeOnBackdoor {keyLen : ℕ → ℕ}
    (hKey : ComputableInPolyTime keyLen encUnary encUnary) :
    IsPPTOn (encProd encAPAKEState apakeBackPort.query)
      (encProd apakeBackPort.reply encAPAKEState)
      (fun x => fapakeOnBackdoor (fun k => BitString.uniformBits (keyLen k)) x.2 x.1
        (fun k key => decide (key.length = keyLen k))) := by
  have hfv : ComputableInPolyTime (APAKEState.fileViews (Key := List Bool))
      encAPAKEState encAPAKEUserFlags :=
    (ComputableInPolyTime.map (by realize_ppt)).comp (cpt_st_files .id')
  have hpv : ComputableInPolyTime (APAKEState.pendingRegViews (Key := List Bool))
      encAPAKEState encAPAKEUserFlags :=
    (ComputableInPolyTime.map (by realize_ppt)).comp (cpt_st_pending .id')
  have hsv : ComputableInPolyTime (APAKEState.sessionViews (Key := List Bool))
      encAPAKEState encAPAKESessionViews :=
    (ComputableInPolyTime.map (by realize_ppt)).comp (cpt_st_sessions .id')
  apply IsOraclePPTOn.isPPTOn
  refine (fun {eb'} => IsOraclePPTOn.transport_snd
    (eb := apakeBackQBitsEquiv.toEmbedding.trans eb') (eb' := eb')
    apakeBackQBitsEquiv (.of_eq fun _ => rfl)) ?_
  repeat' apply IsOraclePPTOn.of_sum_snd
  all_goals refine IsPPTOn.isOraclePPTOn ?_
  on_goal 13 => exact (isPPTOn_fapake_newKey hKey).congr fun ⟨_, _, _, _⟩ => rfl
  all_goals
    dsimp only [apakeBackQBitsEquiv, Equiv.coe_fn_symm_mk, fapakeOnBackdoor, APAKEState.getView]
    exact ComputableInPolyTime.isPPTOn (by realize_ppt)

/-- `fapakeCleanProto allowEnvCompromise keyLen` is uniform strict PPT assuming only that `keyLen`
is computable in polynomial time in unary. -/
theorem fapakeCleanProto_isPPT (allowEnvCompromise : Bool) {keyLen : ℕ → ℕ}
    (hKey : ComputableInPolyTime keyLen encUnary encUnary) :
    (fapakeCleanProto allowEnvCompromise keyLen).IsPPT apakePartyPort apakeBackPort := by
  have hcl := computable_cleanAPAKEState hKey
  have hclPre : ∀ {Q : Type} (eQ : Q ↪ List Bool),
      ComputableInPolyTime
        (fun x : (PPTParam 2 × APAKEState (List Bool)) × Q =>
          (cleanAPAKEState keyLen x.1.1.secParam x.1.2, x.2))
        (encProd (encParamState 2 encAPAKEState) eQ) (encProd encAPAKEState eQ) := fun {Q} eQ =>
    (hcl.comp (by realize_ppt : ComputableInPolyTime
      (fun x : (PPTParam 2 × APAKEState (List Bool)) × Q => (x.1.1.secParam, x.1.2))
      (encProd (encParamState 2 encAPAKEState) eQ) (encProd encUnary encAPAKEState))).prod
      (.snd _ _)
  have hb : PolyBounded (fun p : PPTParam 2 => (encPPTParam 2 p).length)
      (fun p => 2 * p.secParam + (2 * keyLen p.secParam + 40)) :=
    ((PolyBounded.const 2).mul (polyBounded_param_of_unary .id')).add
      (((PolyBounded.const 2).mul (polyBounded_param_of_unary hKey)).add (.const 40))
  have hcert := protocol_isPPT_of_reserve decAPAKEState apakeReserve computable_apakeReserve
    apakePartyPort apakeBackPort
    (fun κ C => ⟨κ, decide ((0 : Fin 2) ∈ C), decide ((1 : Fin 2) ∈ C), [], [], []⟩)
    (fun κ _ pq s => pure (if allowEnvCompromise then
      fapakeOnInput pq.1 pq.2 (cleanAPAKEState keyLen κ s)
      else fapakeStaticOnInput pq.1 pq.2 (cleanAPAKEState keyLen κ s)))
    (fun κ _ bq s => fapakeOnBackdoor (fun k => BitString.uniformBits (keyLen k)) bq
      (cleanAPAKEState keyLen κ s) (fun k key => decide (key.length = keyLen k)))
    (cpt_st_mk (by realize_ppt)
      (computable_finset_mem (by realize_ppt) (.const (encOut := encParty2) 0))
      (computable_finset_mem (by realize_ppt) (.const (encOut := encParty2) 1))
      (.const []) (.const []) (.const []))
    ((isPPTOn_fapakeOnInput allowEnvCompromise).preprocess (hclPre _))
    ((isPPTOn_fapakeOnBackdoor hKey).preprocess (hclPre _))
    24 _ hb
    (fun p ⟨i, x⟩ s y hy => by
      simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hy
      subst hy
      have h1 := fapakeOnInput_reserve_growth allowEnvCompromise i x
        (cleanAPAKEState keyLen p.secParam s)
      have h2 := length_cleanAPAKEState_le keyLen p.secParam s
      dsimp only [apakeResLen] at h1 h2
      omega)
    (fun p q s y hy => by
      have h1 := fapakeOnBackdoor_reserve_growth q
        (cleanAPAKEState_inv keyLen p.secParam s) hy
      have h2 := length_cleanAPAKEState_le keyLen p.secParam s
      dsimp only [apakeResLen] at h1 h2
      omega)
  refine Eq.mp (congrArg (fun π => Protocol.IsPPT π apakePartyPort apakeBackPort) ?_) hcert
  funext κ C
  exact congrArg (Machine.mk (APAKEState (List Bool)) _)
    (funext fun q => funext fun s => by cases q <;> rfl)

end PolyTime

end Cslib.Crypto.Protocols.UC.PAKEtoAPAKE

end
