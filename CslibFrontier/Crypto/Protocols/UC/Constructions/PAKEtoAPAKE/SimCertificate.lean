/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.PAKEtoAPAKE.SimClean
public import CslibFrontier.Crypto.Protocols.UC.PPT.Composition
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Lookup
import CslibFrontier.Computability.Probabilistic.Sampling.BitString
import CslibFrontier.Crypto.Protocols.UC.Constructions.PAKEtoAPAKE.PortBounds
import CslibFrontier.Crypto.Protocols.UC.Constructions.PAKEtoAPAKE.SimGrowth
import CslibFrontier.Crypto.Protocols.UC.Constructions.PAKEtoAPAKE.SimPolyTime
import CslibFrontier.Crypto.Protocols.UC.PPT.HetMultiNetCases
import CslibFrontier.Crypto.Protocols.UC.PPT.SteadyComposition
import CslibFrontier.Crypto.Protocols.UC.PPT.StepBounds
import CslibFrontier.Tactic.RealizePPT

/-!
# Strict-PPT Certificate for Sanitized `PAKE-to-aPAKE` Simulator (`pakeToApakeSimClean`)

This module proves lowered `IsOraclePPTOn` certificates for `simHandleOuterNet`,
`simHandlePakeBackdoor`, `simEvalLocalRO`, and the full `pakeToApakeSim` activation over
`WordInterface.net apakeIdealNetPort` using the rules and subroutine certificates from
`SimPolyTime.lean`, and combines them with `pakeToApakeSim_handle_growth` from `SimGrowth.lean` to
establish `pakeToApakeSimClean_isPPT` and `isPPT_compSim_pakeToApakeSimClean`.

Library infrastructure (no cited result) for this library's word-port UC model.

## Main results

* `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.pakeToApakeSimClean_isPPT`: strict-PPT certificate for
  `pakeToApakeSimClean` under `PAKEtoAPAKEParamsEfficient`.
* `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.isPPT_compSim_pakeToApakeSimClean`: strict-PPT closure of
  `compSim (pakeToApakeSimClean ...) A` for every `SteadyAdversaryAdmissible` adversary `A`.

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

private abbrev encSimSidBitsArg :
    (ℕ × PAKEtoAPAKESimState) × (PAKESessionId × List Bool) ↪ List Bool :=
  encProd encLimSimState (encProd encPAKESessionId encBits)

private abbrev encSimOuterOut : PAKEtoAPAKENetR × PAKEtoAPAKESimState ↪ List Bool :=
  encProd pakeToApakeOuterNetPort.reply encSimState

private abbrev encSimPakeOut : PAKEBackR × PAKEtoAPAKESimState ↪ List Bool :=
  encProd pakeBundleBackPort.reply encSimState

private abbrev encSimTestPwdArg :
    (ℕ × PAKEtoAPAKESimState) × (PAKESessionId × Fin 2 × List Bool) ↪ List Bool :=
  encProd encLimSimState (encProd encPAKESessionId (encProd encParty2 encBits))

private abbrev simIface := WordInterface.net apakeIdealNetPort

private abbrev simLift (q : RoutedNetQ 2 APAKEInput (APAKEBackQ (List Bool))) :
    ProbOracleComp APAKEIdealNetSpec (APAKEIdealNetSpec q) :=
  ProbOracleComp.query q

private theorem isOraclePPTOn_transport_snd_eq {Op α β β' γ : Type} [DecidableEq Op]
    {ea : α ↪ List Bool} {eb' : β' ↪ List Bool} {eg : γ ↪ List Bool}
    (e : β ≃ β') {f : α × β → FunctionOracleComp Op γ}
    (hf : IsOraclePPTOn (encProd ea eb') eg fun p => f (p.1, e.symm p.2)) :
    IsOraclePPTOn (encProd ea (e.toEmbedding.trans eb')) eg f :=
  IsOraclePPTOn.transport_snd e (.of_eq fun _ => rfl) hf

/-! ### 1. Lowered outer-network handler -/

private theorem isOraclePPTOn_simDeliverServerConfirm {saltLen outLen : ℕ → ℕ}
    (hSalt : ComputableInPolyTime saltLen encUnary encUnary)
    (hOut : ComputableInPolyTime outLen encUnary encUnary) :
    IsOraclePPTOn encSimSidBitsArg encSimOuterOut fun x =>
      ProbOracleComp.lowerWith (WordInterface.net apakeIdealNetPort) x.1.1
        (simHandleOuterNet saltLen outLen (fun q => ProbOracleComp.query q)
          (.deliverServerConfirm x.2.1 x.2.2) x.1.2) := by
  refine apakeIdealNetPort.lowerWith_cond (by realize_ppt)
    (apakeIdealNetPort.lowerWith_pure (by realize_ppt)) ?_
  refine (simIface.isOraclePPTOn_lowerWith_optionCases (ea := encSimSidBitsArg) encSimClientRec
    (lim := fun x => x.1.1) (o := fun x => x.1.2.getClient x.2.1) (by realize_ppt)
    (hn := fun x => pure (.ack false, x.1.2))
    (hs := fun x cl =>
      if cl.confirmed then pure (.ack false, x.1.2)
      else cl.pakeBundle.elim (pure (.ack false, x.1.2)) fun b₁ =>
        let sM := x.1.2.setClient x.2.1 { cl with confirmed := true }
        if cl.pakeStatus == .fresh then do
          let res ← simEnsureServer saltLen outLen simLift x.2.1 sM
          let acc : Bool := res.1.elim false fun sv => sv.pakeBundle.elim false fun b₀ =>
            decide (sv.pakeStatus = .fresh ∧ sv.uid = cl.uid ∧ sv.salt = cl.salt ∧ x.2.2 = b₀.kcS)
          let _ ← queryIdealBackdoor simLift (if acc then .newKey x.2.1 1 none else .abort x.2.1 1)
          return (.ack true, res.2)
        else do
          let q : APAKEBackQ (List Bool) :=
            if cl.pakeStatus == .compromised && decide (x.2.2 = b₁.kcS) then
              .newKey x.2.1 1 (some b₁.key)
            else .abort x.2.1 1
          let _ ← queryIdealBackdoor simLift q
          return (.ack true, sM))
    ?_ (apakeIdealNetPort.lowerWith_pure (by realize_ppt))).of_eq fun ⟨⟨_, s⟩, sid, _⟩ => by
      cases s.getClient sid with
      | none => rfl
      | some cl =>
        dsimp only [Option.elim]
        cases cl.confirmed <;> simp only [Bool.false_eq_true, ↓reduceIte]
        cases cl.pakeBundle with
        | none => rfl
        | some _ =>
          cases cl.pakeStatus
          · simp only [beq_self_eq_true, ↓reduceIte]
            refine congrArg (ProbOracleComp.lowerWith _ _) (congrArg _ (funext fun ⟨msv, _⟩ => ?_))
            cases msv with
            | none => rfl
            | some sv =>
              rcases sv with ⟨_, _, _, _ | _, _⟩ <;> rfl
          · simp only [show (PAKEStatus.compromised == .fresh) = false from rfl,
              beq_self_eq_true, Bool.true_and, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq]
          · simp only [show (PAKEStatus.interrupted == .fresh) = false from rfl,
              show (PAKEStatus.interrupted == .compromised) = false from rfl,
              Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  refine apakeIdealNetPort.lowerWith_cond (by realize_ppt)
    (apakeIdealNetPort.lowerWith_pure (by realize_ppt)) ?_
  refine simIface.isOraclePPTOn_lowerWith_optionCases encPAKEKeyBundle (by realize_ppt) ?_
    (apakeIdealNetPort.lowerWith_pure (by realize_ppt))
  refine apakeIdealNetPort.lowerWith_cond (by realize_ppt) ?_ ?_
  · refine apakeIdealNetPort.lowerWith_bind
      (isOraclePPTOn_simEnsureServer hSalt hOut (by realize_ppt) (by realize_ppt) (by realize_ppt))
      ?_
    exact apakeIdealNetPort.lowerWith_bind
      (isOraclePPTOn_queryIdealBackdoor (by realize_ppt) (by realize_ppt))
      (apakeIdealNetPort.lowerWith_pure (by realize_ppt))
  · exact apakeIdealNetPort.lowerWith_bind
      (isOraclePPTOn_queryIdealBackdoor (by realize_ppt) (by realize_ppt))
      (apakeIdealNetPort.lowerWith_pure (by realize_ppt))

private theorem isOraclePPTOn_simDeliverClientConfirm {saltLen outLen : ℕ → ℕ}
    (hSalt : ComputableInPolyTime saltLen encUnary encUnary)
    (hOut : ComputableInPolyTime outLen encUnary encUnary) :
    IsOraclePPTOn encSimSidBitsArg encSimOuterOut fun x =>
      ProbOracleComp.lowerWith (WordInterface.net apakeIdealNetPort) x.1.1
        (simHandleOuterNet saltLen outLen (fun q => ProbOracleComp.query q)
          (.deliverClientConfirm x.2.1 x.2.2) x.1.2) := by
  let EZ := encProd encSimSidBitsArg (encProd (encSilentOption encSimServerRec) encSimState)
  refine apakeIdealNetPort.lowerWith_cond (by realize_ppt)
    (apakeIdealNetPort.lowerWith_pure (by realize_ppt)) ?_
  refine apakeIdealNetPort.lowerWith_bind
    (isOraclePPTOn_simEnsureServer hSalt hOut (by realize_ppt) (by realize_ppt) (by realize_ppt)) ?_
  refine (simIface.isOraclePPTOn_lowerWith_optionCases (ea := EZ) encSimServerRec
    (lim := fun z =>
      let ls := z.1.1
      ls.1)
    (o := fun z => z.2.1) (by realize_ppt)
    (hn := fun z => pure (.ack false, z.2.2))
    (hs := fun z sv =>
      if sv.confirmed then pure (.ack false, z.2.2)
      else sv.pakeBundle.elim (pure (.ack false, z.2.2)) fun b₀ =>
        let arg := z.1.2
        let sM := z.2.2.setServer arg.1 { sv with confirmed := true }
        let acc : Bool := if sM.clientCorrupt then false
          else (sM.getClient arg.1).elim false fun cl => cl.pakeBundle.elim false fun b₁ =>
            decide (cl.pakeStatus = .fresh ∧ cl.uid = sv.uid ∧ cl.salt = sv.salt ∧ arg.2 = b₁.kcC)
        let q : APAKEBackQ (List Bool) :=
          if sv.pakeStatus == .compromised then
            if arg.2 = b₀.kcC then .newKey arg.1 0 (some b₀.key) else .abort arg.1 0
          else if sv.pakeStatus == .fresh && acc then .newKey arg.1 0 none
          else .abort arg.1 0
        do
          let _ ← queryIdealBackdoor simLift q
          return (.ack true, sM))
    ?_ (apakeIdealNetPort.lowerWith_pure (by realize_ppt))).of_eq
      fun ⟨⟨⟨_, _⟩, sid, _⟩, msv, s₁⟩ => by
        cases msv with
        | none => rfl
        | some sv =>
          dsimp only [Option.elim]
          cases sv.confirmed <;> simp only [Bool.false_eq_true, ↓reduceIte]
          cases sv.pakeBundle with
          | none => rfl
          | some _ =>
            cases sv.pakeStatus
            · simp only [show (PAKEStatus.fresh == .compromised) = false from rfl,
                beq_self_eq_true, Bool.true_and, Bool.false_eq_true, ↓reduceIte]
              cases hcc : s₁.clientCorrupt <;>
                simp only [PAKEtoAPAKESimState.setServer, hcc, Bool.false_eq_true, ↓reduceIte]
              cases hgc : s₁.clientSessions.lookup sid with
              | none => simp only [PAKEtoAPAKESimState.getClient, hgc]
              | some cl =>
                simp only [PAKEtoAPAKESimState.getClient, hgc]
                rcases cl with ⟨_, _, _, _ | _, _⟩ <;> rfl
            · simp only [beq_self_eq_true, ↓reduceIte]
            · simp only [show (PAKEStatus.interrupted == .compromised) = false from rfl,
                show (PAKEStatus.interrupted == .fresh) = false from rfl,
                Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  refine apakeIdealNetPort.lowerWith_cond (by realize_ppt)
    (apakeIdealNetPort.lowerWith_pure (by realize_ppt)) ?_
  refine simIface.isOraclePPTOn_lowerWith_optionCases encPAKEKeyBundle (by realize_ppt) ?_
    (apakeIdealNetPort.lowerWith_pure (by realize_ppt))
  exact apakeIdealNetPort.lowerWith_bind
    (isOraclePPTOn_queryIdealBackdoor (by realize_ppt) (by realize_ppt))
    (apakeIdealNetPort.lowerWith_pure (by realize_ppt))

private theorem isOraclePPTOn_simHandleOuterNet {saltLen outLen : ℕ → ℕ}
    (hSalt : ComputableInPolyTime saltLen encUnary encUnary)
    (hOut : ComputableInPolyTime outLen encUnary encUnary) :
    IsOraclePPTOn (encProd encLimSimState pakeToApakeOuterNetPort.query) encSimOuterOut fun x =>
      ProbOracleComp.lowerWith (WordInterface.net apakeIdealNetPort) x.1.1
        (simHandleOuterNet saltLen outLen (fun q => ProbOracleComp.query q) x.2 x.1.2) := by
  refine isOraclePPTOn_transport_snd_eq pakeToApakeNetQEquiv ?_
  repeat' apply IsOraclePPTOn.of_sum_snd
  · exact apakeIdealNetPort.lowerWith_cond (by realize_ppt)
      (apakeIdealNetPort.lowerWith_pure (by realize_ppt))
      (apakeIdealNetPort.lowerWith_bind
        (isOraclePPTOn_queryIdealBackdoor (by realize_ppt) (by realize_ppt))
        ((apakeIdealNetPort.lowerWith_pure (lim := fun z => (Prod.fst z.1).1)
          (f := fun z => (.ack (simGetRegDelivered z.2), (Prod.fst z.1).2))
          (by realize_ppt)).of_eq fun ⟨_, br⟩ => by
            cases br with | none => rfl | some r => cases r <;> rfl))
  · exact apakeIdealNetPort.lowerWith_cond (by realize_ppt)
      (apakeIdealNetPort.lowerWith_bind
        (isOraclePPTOn_simEnsureFile hSalt hOut (by realize_ppt) (by realize_ppt) (by realize_ppt))
        (apakeIdealNetPort.lowerWith_pure (by realize_ppt)))
      (apakeIdealNetPort.lowerWith_pure (by realize_ppt))
  · exact apakeIdealNetPort.lowerWith_cond (by realize_ppt)
      (apakeIdealNetPort.lowerWith_pure (by realize_ppt))
      (apakeIdealNetPort.lowerWith_bind (isOraclePPTOn_simEnsureServer hSalt hOut
        (by realize_ppt) (by realize_ppt) (by realize_ppt))
        (apakeIdealNetPort.lowerWith_pure (by realize_ppt)))
  · refine apakeIdealNetPort.lowerWith_cond (by realize_ppt)
      (apakeIdealNetPort.lowerWith_pure (by realize_ppt)) ?_
    refine (simIface.isOraclePPTOn_lowerWith_optionCases (ea := encSimSidBitsArg) encSimClientRec
      (lim := fun x => x.1.1) (o := fun x => x.1.2.getClient x.2.1) (by realize_ppt)
      (hs := fun x _ => pure (.ack false, x.1.2))
      (hn := fun x => queryIdealBackdoor simLift APAKEBackQ.listSessions >>= fun br =>
        pure ((simGetSessionList br).elim (.ack false, x.1.2) fun views =>
          let s₁ := x.1.2.flushServerKeys views
          (views.lookup { party := 1, sid := x.2.1 }).elim (.ack false, s₁) fun view =>
            (.ack true, (s₁.setClient x.2.1 ⟨view.uid, x.2.2, .fresh, none, false⟩).addPakeKey
              ⟨1, x.2.1⟩)))
      (apakeIdealNetPort.lowerWith_pure (by realize_ppt))
      (apakeIdealNetPort.lowerWith_bind
        (isOraclePPTOn_queryIdealBackdoor (by realize_ppt) (.const APAKEBackQ.listSessions))
        (apakeIdealNetPort.lowerWith_pure (by realize_ppt)))).of_eq fun ⟨⟨_, s⟩, sid, _⟩ => by
      cases s.getClient sid with
      | some _ => rfl
      | none =>
        dsimp only [Option.elim]
        refine congrArg (ProbOracleComp.lowerWith _ _) (congrArg _ (funext fun br => ?_))
        cases br with
        | none => rfl
        | some r =>
          cases r with
          | sessionList vs =>
            dsimp only [simGetSessionList, Option.elim]
            cases vs.lookup { party := 1, sid := sid } <;> rfl
          | _ => rfl
  · exact apakeIdealNetPort.lowerWith_cond (by realize_ppt)
      (apakeIdealNetPort.lowerWith_pure (by realize_ppt))
      (apakeIdealNetPort.lowerWith_bind (isOraclePPTOn_simEnsureServer hSalt hOut
        (by realize_ppt) (by realize_ppt) (by realize_ppt))
        (apakeIdealNetPort.lowerWith_pure (by realize_ppt)))
  · exact apakeIdealNetPort.lowerWith_cond (by realize_ppt)
      (apakeIdealNetPort.lowerWith_pure (by realize_ppt))
      (apakeIdealNetPort.lowerWith_pure (by realize_ppt))
  · exact isOraclePPTOn_simDeliverServerConfirm hSalt hOut
  · exact isOraclePPTOn_simDeliverClientConfirm hSalt hOut

/-! ### 2. Lowered `fpakeBundle`-backdoor and local-RO handlers -/

private abbrev simRunTestPwd (p : Fin 2) (sid : PAKESessionId) (uid : APAKEUserId)
    (salt rwG : List Bool) (ro : List (PAKEtoAPAKEHashQuery × List Bool))
    (upd : PAKEStatus → PAKEtoAPAKESimState) :
    ProbOracleComp APAKEIdealNetSpec (PAKEBackR × PAKEtoAPAKESimState) := do
  let mpw ← pure (findHashPreimage uid salt rwG ro)
  match mpw with
  | some pwGuess =>
    let br ← queryIdealBackdoor simLift (.testPwd sid p pwGuess)
    let ok := match br with | some (.testResult b) => b | _ => false
    return (.testResult ok, upd (if ok then .compromised else .interrupted))
  | none => return (.testResult false, upd .interrupted)

private theorem isOraclePPTOn_runTestPwd {α : Type} (ea : α ↪ List Bool) (p : Fin 2)
    {lim : α → ℕ} {sid : α → PAKESessionId} {uid : α → APAKEUserId}
    {salt rwG : α → List Bool} {ro : α → List (PAKEtoAPAKEHashQuery × List Bool)}
    (upd : α → PAKEStatus → PAKEtoAPAKESimState)
    (hlim : ComputableInPolyTime lim ea encUnary)
    (hsid : ComputableInPolyTime sid ea encPAKESessionId)
    (huid : ComputableInPolyTime uid ea encAPAKEUserId)
    (hsalt : ComputableInPolyTime salt ea encBits)
    (hrw : ComputableInPolyTime rwG ea encBits)
    (hro : ComputableInPolyTime ro ea encPAKEtoAPAKEROCache)
    (hupd : ComputableInPolyTime (fun z : α × PAKEStatus => upd z.1 z.2)
      (encProd ea encPAKEStatus) encSimState) :
    IsOraclePPTOn ea encSimPakeOut fun x =>
      ProbOracleComp.lowerWith simIface (lim x)
        (simRunTestPwd p (sid x) (uid x) (salt x) (rwG x) (ro x) (upd x)) := by
  refine apakeIdealNetPort.lowerWith_bind (apakeIdealNetPort.lowerWith_pure (by realize_ppt)) ?_
  have hstB : ComputableInPolyTime
      (fun b : Bool => if b then PAKEStatus.compromised else .interrupted)
      encBool encPAKEStatus := by realize_ppt
  have hretS : ComputableInPolyTime
      (fun w : ((α × Option (List Bool)) × List Bool) × Option APAKEBackR =>
        let ok := simGetTestResult w.2
        (PAKEBackR.testResult ok,
          upd (Prod.fst w.1.1) (if ok then .compromised else .interrupted)))
      (encProd (encProd (encProd ea encOptBits) encBits) encOptAPAKEBackR) encSimPakeOut :=
    (computable_pakeBackR_testResult (by realize_ppt)).prod
      (hupd.comp (((ComputableInPolyTime.fst _ _).comp
        ((ComputableInPolyTime.fst _ _).comp (.fst _ _))).prod
        (hstB.comp (computable_simGetTestResult (.snd _ _)))))
  have hretN : ComputableInPolyTime
      (fun z : α × Option (List Bool) => (PAKEBackR.testResult false, upd z.1 .interrupted))
      (encProd ea encOptBits) encSimPakeOut :=
    (ComputableInPolyTime.const _).prod (hupd.comp ((ComputableInPolyTime.fst _ _).prod
      (.const .interrupted)))
  refine (simIface.isOraclePPTOn_lowerWith_optionCases (ea := encProd ea encOptBits) encBits
    (lim := fun z => lim z.1) (o := Prod.snd) (.snd _ _)
    (hn := fun z => pure (.testResult false, upd z.1 .interrupted))
    (hs := fun z pwG => do
      let br ← queryIdealBackdoor simLift (.testPwd (sid z.1) p pwG)
      let ok := simGetTestResult br
      return (.testResult ok, upd z.1 (if ok then .compromised else .interrupted)))
    (apakeIdealNetPort.lowerWith_bind
      (isOraclePPTOn_queryIdealBackdoor (by realize_ppt) (by realize_ppt))
      (apakeIdealNetPort.lowerWith_pure hretS))
    (apakeIdealNetPort.lowerWith_pure hretN)).of_eq fun ⟨_, mpw⟩ => by
      cases mpw with
      | none => rfl
      | some _ =>
        dsimp only [Option.elim]
        refine congrArg (ProbOracleComp.lowerWith _ _) (congrArg _ (funext fun br => ?_))
        cases br with | none => rfl | some r => cases r <;> rfl

private theorem isOraclePPTOn_simTestPwd_server {saltLen outLen keyLen kcLen : ℕ → ℕ}
    (hSalt : ComputableInPolyTime saltLen encUnary encUnary)
    (hOut : ComputableInPolyTime outLen encUnary encUnary) :
    IsOraclePPTOn encSimSidBitsArg encSimPakeOut fun x =>
      ProbOracleComp.lowerWith (WordInterface.net apakeIdealNetPort) x.1.1
        (simHandlePakeBackdoor saltLen outLen keyLen kcLen (fun q => ProbOracleComp.query q)
          (fun uid salt rwGuess st => pure (findHashPreimage uid salt rwGuess st.roCache))
          (.testPwd x.2.1 0 x.2.2) x.1.2) := by
  let EZ := encProd encSimSidBitsArg (encProd (encSilentOption encSimServerRec) encSimState)
  dsimp only [simHandlePakeBackdoor]
  simp only [↓reduceIte]
  refine apakeIdealNetPort.lowerWith_bind
    (isOraclePPTOn_simEnsureServer hSalt hOut (by realize_ppt) (by realize_ppt) (by realize_ppt)) ?_
  refine (simIface.isOraclePPTOn_lowerWith_optionCases (ea := EZ) encSimServerRec
    (lim := fun z => (Prod.fst z.1).1) (o := fun z => z.2.1) (by realize_ppt)
    (hn := fun z => pure (.testResult false, z.2.2))
    (hs := fun z sv =>
      let arg := z.1.2
      if sv.pakeStatus == .fresh && sv.pakeBundle.isNone then
        simRunTestPwd 0 arg.1 sv.uid sv.salt arg.2 z.2.2.roCache
          fun st => z.2.2.setServer arg.1 { sv with pakeStatus := st }
      else pure (.testResult false, z.2.2))
    ?_ (apakeIdealNetPort.lowerWith_pure (by realize_ppt))).of_eq fun ⟨_, msv, _⟩ => by
      cases msv <;> rfl
  refine apakeIdealNetPort.lowerWith_cond (by realize_ppt) ?_
    (apakeIdealNetPort.lowerWith_pure (by realize_ppt))
  exact isOraclePPTOn_runTestPwd (encProd EZ encSimServerRec) 0
    (fun w st => (Prod.snd w.1).2.setServer (Prod.snd w.1.1).1 { w.2 with pakeStatus := st })
    (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt)
    (by realize_ppt) (by realize_ppt) (by realize_ppt)

private theorem isOraclePPTOn_simTestPwd_client {saltLen outLen keyLen kcLen : ℕ → ℕ}
    (hSalt : ComputableInPolyTime saltLen encUnary encUnary)
    (hOut : ComputableInPolyTime outLen encUnary encUnary) :
    IsOraclePPTOn encSimSidBitsArg encSimPakeOut fun x =>
      ProbOracleComp.lowerWith (WordInterface.net apakeIdealNetPort) x.1.1
        (simHandlePakeBackdoor saltLen outLen keyLen kcLen (fun q => ProbOracleComp.query q)
          (fun uid salt rwGuess st => pure (findHashPreimage uid salt rwGuess st.roCache))
          (.testPwd x.2.1 1 x.2.2) x.1.2) := by
  simp only [simHandlePakeBackdoor, show ¬ ((1 : Fin 2) = 0) by decide, ↓reduceIte]
  let E1 := encProd encSimSidBitsArg encSimClientRec
  let E2 := encProd E1 (encProd (encSilentOption encSimFileRec) encSimState)
  let run sid (cl : SimClientRec) rwG (s' : PAKEtoAPAKESimState) := simRunTestPwd 1 sid cl.uid
    cl.salt rwG s'.roCache fun st => s'.setClient sid { cl with pakeStatus := st }
  refine (simIface.isOraclePPTOn_lowerWith_optionCases (ea := encSimSidBitsArg) encSimClientRec
    (lim := fun x => x.1.1) (o := fun x => x.1.2.getClient x.2.1) (by realize_ppt)
    (hn := fun x => pure (.testResult false, x.1.2))
    (hs := fun x cl =>
      if cl.pakeStatus == .fresh && cl.pakeBundle.isNone then
        if x.1.2.serverCorrupt then
          simEnsureFile saltLen outLen simLift cl.uid x.1.2 >>= fun res =>
            res.1.elim (run x.2.1 cl x.2.2 res.2) fun f =>
              if f.salt == cl.salt && f.rw == x.2.2 then
                queryIdealBackdoor simLift (.impersonate x.2.1 cl.uid) >>= fun br =>
                  let ok := simGetTestResult br
                  pure (.testResult ok, res.2.setClient x.2.1
                    { cl with pakeStatus := if ok then .compromised else .interrupted })
              else run x.2.1 cl x.2.2 res.2
        else run x.2.1 cl x.2.2 x.1.2
      else pure (.testResult false, x.1.2))
    ?_ (apakeIdealNetPort.lowerWith_pure (by realize_ppt))).of_eq fun ⟨⟨_, s⟩, sid, rwG⟩ => by
      cases s.getClient sid with
      | none => rfl
      | some cl =>
        dsimp only [Option.elim, run, simRunTestPwd]
        cases cl.pakeStatus == .fresh && cl.pakeBundle.isNone <;>
          simp only [Bool.false_eq_true, ↓reduceIte]
        cases s.serverCorrupt <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> try rfl
        refine congrArg (ProbOracleComp.lowerWith _ _) (congrArg _ (funext fun ⟨mf, _⟩ => ?_))
        cases mf with
        | none => rfl
        | some f =>
          dsimp only
          cases f.salt == cl.salt && f.rw == rwG <;>
            simp only [Bool.false_eq_true, ↓reduceIte] <;> rfl
  refine apakeIdealNetPort.lowerWith_cond (by realize_ppt) ?_
    (apakeIdealNetPort.lowerWith_pure (by realize_ppt))
  refine apakeIdealNetPort.lowerWith_cond (by realize_ppt) ?_
    (isOraclePPTOn_runTestPwd E1 1
      (fun w st => (Prod.fst w.1).2.setClient (Prod.snd w.1).1 { w.2 with pakeStatus := st })
      (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt)
      (by realize_ppt) (by realize_ppt) (by realize_ppt))
  refine apakeIdealNetPort.lowerWith_bind
    (isOraclePPTOn_simEnsureFile hSalt hOut (by realize_ppt) (by realize_ppt) (by realize_ppt)) ?_
  refine simIface.isOraclePPTOn_lowerWith_optionCases encSimFileRec (by realize_ppt) ?_
    (isOraclePPTOn_runTestPwd E2 1
      (fun w st => w.2.2.setClient (Prod.snd w.1.1).1 { w.1.2 with pakeStatus := st })
      (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt)
      (by realize_ppt) (by realize_ppt) (by realize_ppt))
  exact apakeIdealNetPort.lowerWith_cond (by realize_ppt)
    (apakeIdealNetPort.lowerWith_bind
      (isOraclePPTOn_queryIdealBackdoor (by realize_ppt) (by realize_ppt))
      (apakeIdealNetPort.lowerWith_pure (by realize_ppt)))
    (isOraclePPTOn_runTestPwd (encProd E2 encSimFileRec) 1
      (fun w st => (Prod.snd w.1).2.setClient (Prod.snd (Prod.fst w.1.1)).1
        { (Prod.fst w.1).2 with pakeStatus := st })
      (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt)
      (by realize_ppt) (by realize_ppt) (by realize_ppt))

private theorem isOraclePPTOn_simTestPwd {saltLen outLen keyLen kcLen : ℕ → ℕ}
    (hSalt : ComputableInPolyTime saltLen encUnary encUnary)
    (hOut : ComputableInPolyTime outLen encUnary encUnary) :
    IsOraclePPTOn encSimTestPwdArg encSimPakeOut fun x =>
      let q := x.2
      ProbOracleComp.lowerWith (WordInterface.net apakeIdealNetPort) x.1.1
        (simHandlePakeBackdoor saltLen outLen keyLen kcLen (fun q => ProbOracleComp.query q)
          (fun uid salt rwGuess st => pure (findHashPreimage uid salt rwGuess st.roCache))
          (.testPwd q.1 q.2.1 q.2.2) x.1.2) := by
  have hpre : ComputableInPolyTime
      (fun x : (ℕ × PAKEtoAPAKESimState) × (PAKESessionId × Fin 2 × List Bool) =>
        (x.1, (x.2.1, (Prod.snd x.2).2)))
      encSimTestPwdArg encSimSidBitsArg := by realize_ppt
  have hcond : ComputableInPolyTime
      (fun x : (ℕ × PAKEtoAPAKESimState) × (PAKESessionId × Fin 2 × List Bool) =>
        decide ((Prod.snd x.2).1 = 0)) encSimTestPwdArg encBool := by realize_ppt
  refine (IsOraclePPTOn.ite hcond
    ((isOraclePPTOn_simTestPwd_server (keyLen := keyLen) (kcLen := kcLen) hSalt hOut).preprocess
      hpre)
    ((isOraclePPTOn_simTestPwd_client (keyLen := keyLen) (kcLen := kcLen) hSalt hOut).preprocess
      hpre)).of_eq fun ⟨_, _, p, _⟩ => by
    fin_cases p <;> rfl

private theorem isOraclePPTOn_simNewKey {saltLen outLen keyLen kcLen : ℕ → ℕ}
    (hP : PAKEtoAPAKEParamsEfficient saltLen outLen keyLen kcLen) :
    IsOraclePPTOn
      (encProd encLimSimState (encProd encPAKESessionId (encProd encParty2 encOptBundle)))
      encSimPakeOut fun x =>
        let q := x.2
        ProbOracleComp.lowerWith (WordInterface.net apakeIdealNetPort) x.1.1
          (simHandlePakeBackdoor saltLen outLen keyLen kcLen (fun q => ProbOracleComp.query q)
            (fun uid salt rwGuess st => pure (findHashPreimage uid salt rwGuess st.roCache))
            (.newKey q.1 q.2.1 q.2.2) x.1.2) := by
  let EX := encProd encLimSimState (encProd encPAKESessionId (encProd encParty2 encOptBundle))
  let pick (st : PAKEStatus) (c? : Option PAKEKeyBundle) (sp : ℕ) :
      ProbOracleComp APAKEIdealNetSpec PAKEKeyBundle :=
    (if st == .compromised then c? else none).elim
      (ProbOracleComp.sample (sampleKeyBundle keyLen kcLen sp)) pure
  have hpick : ∀ {γ : Type} {eg : γ ↪ List Bool} {lim : γ → ℕ} {st : γ → PAKEStatus}
      {c? : γ → Option PAKEKeyBundle} {sp : γ → ℕ},
      ComputableInPolyTime st eg encPAKEStatus → ComputableInPolyTime c? eg encOptBundle →
      ComputableInPolyTime sp eg encUnary →
      IsOraclePPTOn eg encPAKEKeyBundle fun z =>
        ProbOracleComp.lowerWith simIface (lim z) (pick (st z) (c? z) (sp z)) :=
    fun hst hc hsp => simIface.isOraclePPTOn_lowerWith_optionCases encPAKEKeyBundle
      (by realize_ppt) (apakeIdealNetPort.lowerWith_pure (.snd _ _))
      (apakeIdealNetPort.lowerWith_sample
        (isPPTOn_sampleKeyBundle hP.keyLen_poly hP.kcLen_poly hsp))
  let kd (st : PAKEStatus) : PAKEBackR := .keyDelivered (some ⟨st, true⟩)
  refine apakeIdealNetPort.lowerWith_ite (by realize_ppt) ?_ ?_
  · refine apakeIdealNetPort.lowerWith_bind (isOraclePPTOn_simEnsureServer
      hP.saltLen_poly hP.outLen_poly (by realize_ppt) (by realize_ppt) (by realize_ppt)) ?_
    refine (simIface.isOraclePPTOn_lowerWith_optionCases
      (ea := encProd EX (encProd (encSilentOption encSimServerRec) encSimState)) encSimServerRec
      (lim := fun z => (Prod.fst z.1).1) (o := fun z => z.2.1) (by realize_ppt)
      (hn := fun z => pure (.keyDelivered none, z.2.2))
      (hs := fun z sv =>
        let q := z.1.2
        if sv.pakeBundle.isSome then pure (kd sv.pakeStatus, z.2.2)
        else pick sv.pakeStatus q.2.2 z.2.2.secParam >>= fun b =>
          pure (kd sv.pakeStatus, z.2.2.setServer q.1 { sv with pakeBundle := some b }))
      ?_ (apakeIdealNetPort.lowerWith_pure (by realize_ppt))).of_eq
        fun ⟨⟨_, _, _, c?⟩, msv, _⟩ => by
          cases msv with
          | none => rfl
          | some sv =>
            dsimp only [Option.elim, pick, kd]
            cases sv.pakeBundle.isSome <;> simp only [Bool.false_eq_true, ↓reduceIte]
            cases sv.pakeStatus <;> cases c? <;> rfl
    exact apakeIdealNetPort.lowerWith_cond (by realize_ppt)
      (apakeIdealNetPort.lowerWith_pure (by realize_ppt [kd]))
      (apakeIdealNetPort.lowerWith_bind (hpick (by realize_ppt) (by realize_ppt) (by realize_ppt))
        (apakeIdealNetPort.lowerWith_pure (by realize_ppt [kd])))
  · refine (simIface.isOraclePPTOn_lowerWith_optionCases (ea := EX) encSimClientRec
      (lim := fun x => x.1.1) (o := fun x => x.1.2.getClient x.2.1) (by realize_ppt)
      (hn := fun x => pure (.keyDelivered none, x.1.2))
      (hs := fun x cl =>
        let q := x.2
        if cl.pakeBundle.isSome then pure (kd cl.pakeStatus, x.1.2)
        else pick cl.pakeStatus q.2.2 x.1.2.secParam >>= fun b =>
          pure (kd cl.pakeStatus, x.1.2.setClient q.1 { cl with pakeBundle := some b }))
      ?_ (apakeIdealNetPort.lowerWith_pure (by realize_ppt))).of_eq fun ⟨⟨_, s⟩, sid, _, c?⟩ => by
        cases s.getClient sid with
        | none => rfl
        | some cl =>
          dsimp only [Option.elim, pick, kd]
          cases cl.pakeBundle.isSome <;> simp only [Bool.false_eq_true, ↓reduceIte]
          cases cl.pakeStatus <;> cases c? <;> rfl
    exact apakeIdealNetPort.lowerWith_cond (by realize_ppt)
      (apakeIdealNetPort.lowerWith_pure (by realize_ppt [kd]))
      (apakeIdealNetPort.lowerWith_bind (hpick (by realize_ppt) (by realize_ppt) (by realize_ppt))
        (apakeIdealNetPort.lowerWith_pure (by realize_ppt [kd])))

private theorem isOraclePPTOn_simHandlePakeBackdoor {saltLen outLen keyLen kcLen : ℕ → ℕ}
    (hP : PAKEtoAPAKEParamsEfficient saltLen outLen keyLen kcLen) :
    IsOraclePPTOn (encProd encLimSimState pakeBundleBackPort.query) encSimPakeOut fun x =>
      ProbOracleComp.lowerWith (WordInterface.net apakeIdealNetPort) x.1.1
        (simHandlePakeBackdoor saltLen outLen keyLen kcLen (fun q => ProbOracleComp.query q)
          (fun uid salt rwGuess st => pure (findHashPreimage uid salt rwGuess st.roCache))
          x.2 x.1.2) := by
  refine isOraclePPTOn_transport_snd_eq pakeBackQBundleEquiv ?_
  repeat' apply IsOraclePPTOn.of_sum_snd
  · have hviews : ComputableInPolyTime
        (fun s : PAKEtoAPAKESimState => s.pakeOrder.map fun k => (k, s.pakeViewOf k))
        encSimState encPAKESessionViews :=
      ComputableInPolyTime.mapWith (encP := encSimState) (encA := encPAKESessionKey)
        (encB := encProd encPAKESessionKey encPAKEPartyView)
        (f := fun q => (q.2, q.1.pakeViewOf q.2)) (par := id)
        (list := PAKEtoAPAKESimState.pakeOrder) (by realize_ppt) .id'
        (computable_simState_pakeOrder .id')
    refine apakeIdealNetPort.lowerWith_bind ?_
      (apakeIdealNetPort.lowerWith_pure
        ((computable_pakeBackR_sessionList (hviews.comp (.snd _ _))).prod (.snd _ _)))
    exact apakeIdealNetPort.lowerWith_bind
      (isOraclePPTOn_queryIdealBackdoor (by realize_ppt) (.const APAKEBackQ.listSessions))
      ((apakeIdealNetPort.lowerWith_pure
        (lim := fun z => (Prod.fst z.1).1)
        (f := fun z =>
          let s := (Prod.fst z.1).2
          (simGetSessionList z.2).elim s s.flushServerKeys)
        (by realize_ppt)).of_eq fun ⟨_, br⟩ => by
          cases br with | none => rfl | some r => cases r <;> rfl)
  · exact apakeIdealNetPort.lowerWith_ite (by realize_ppt)
      (apakeIdealNetPort.lowerWith_bind
        (isOraclePPTOn_simEnsureServer hP.saltLen_poly hP.outLen_poly
          (by realize_ppt) (by realize_ppt) (by realize_ppt))
        (apakeIdealNetPort.lowerWith_pure (by realize_ppt)))
      (apakeIdealNetPort.lowerWith_pure (by realize_ppt))
  · exact isOraclePPTOn_simTestPwd hP.saltLen_poly hP.outLen_poly
  · exact isOraclePPTOn_simNewKey hP

private theorem isOraclePPTOn_simEvalLocalRO {saltLen outLen : ℕ → ℕ}
    (hSalt : ComputableInPolyTime saltLen encUnary encUnary)
    (hOut : ComputableInPolyTime outLen encUnary encUnary) :
    IsOraclePPTOn (encProd encLimSimState encPAKEtoAPAKEHashQuery)
      (encProd encBits encSimState) fun x =>
        ProbOracleComp.lowerWith (WordInterface.net apakeIdealNetPort) x.1.1
          (simEvalLocalRO saltLen outLen x.2 x.1.2) := by
  let fr (hq : PAKEtoAPAKEHashQuery) (s : PAKEtoAPAKESimState) :
      ProbOracleComp APAKEIdealNetSpec (List Bool × PAKEtoAPAKESimState) := do
    let v ← ProbOracleComp.sample (BitString.uniformBits (outLen s.secParam))
    return (v, { s with roCache := (hq, v) :: s.roCache })
  have hfresh : ∀ {γ : Type} {eg : γ ↪ List Bool} {lim : γ → ℕ}
      {hq : γ → PAKEtoAPAKEHashQuery} {s : γ → PAKEtoAPAKESimState},
      ComputableInPolyTime hq eg encPAKEtoAPAKEHashQuery →
      ComputableInPolyTime s eg encSimState →
      IsOraclePPTOn eg (encProd encBits encSimState) fun z =>
        ProbOracleComp.lowerWith simIface (lim z) (fr (hq z) (s z)) := fun hhq hs =>
    apakeIdealNetPort.lowerWith_sampleBind (hOut.comp (computable_simState_secParam hs)).uniformBits
      (apakeIdealNetPort.lowerWith_pure (by realize_ppt))
  refine (simIface.isOraclePPTOn_lowerWith_optionCases
    (ea := encProd encLimSimState encPAKEtoAPAKEHashQuery) encBits (lim := fun x => x.1.1)
    (o := fun x => x.1.2.roCache.lookup x.2)
    (ComputableInPolyTime.listLookup_with (by realize_ppt) (.snd _ _))
    (hs := fun x v => pure (v, x.1.2))
    (hn := fun x =>
      if x.1.2.serverCorrupt then do
        let res ← simEnsureFile saltLen outLen simLift x.2.uid x.1.2
        res.1.elim (fr x.2 res.2) fun f =>
          if f.salt = x.2.salt then do
            let br ← queryIdealBackdoor simLift (.offlineTestPwd x.2.uid x.2.pw)
            if simGetTestResult br then
              return (f.rw, { res.2 with roCache := (x.2, f.rw) :: res.2.roCache })
            else fr x.2 res.2
          else fr x.2 res.2
      else fr x.2 x.1.2)
    (apakeIdealNetPort.lowerWith_pure (by realize_ppt)) ?_).of_eq fun ⟨⟨_, s⟩, hq⟩ => by
      dsimp only [simEvalLocalRO]
      cases s.roCache.lookup hq with
      | some _ => rfl
      | none =>
        dsimp only [Option.elim, fr]
        cases s.serverCorrupt <;> simp only [Bool.false_eq_true, ↓reduceIte]
        refine congrArg (ProbOracleComp.lowerWith _ _) (congrArg _ (funext fun ⟨mf, _⟩ => ?_))
        cases mf with
        | none => rfl
        | some f =>
          dsimp only
          by_cases hsa : f.salt = hq.salt <;> simp only [hsa, ↓reduceIte]
          refine congrArg _ (funext fun br => ?_)
          cases br with
          | none => rfl
          | some r =>
            cases r <;> try rfl
            rename_i b
            cases b <;> rfl
  refine apakeIdealNetPort.lowerWith_cond (by realize_ppt) ?_ (hfresh (.snd _ _) (by realize_ppt))
  refine apakeIdealNetPort.lowerWith_bind
    (isOraclePPTOn_simEnsureFile hSalt hOut (by realize_ppt) (by realize_ppt) (by realize_ppt)) ?_
  refine simIface.isOraclePPTOn_lowerWith_optionCases encSimFileRec (by realize_ppt) ?_
    (hfresh (by realize_ppt) (by realize_ppt))
  refine apakeIdealNetPort.lowerWith_ite (by realize_ppt) ?_
    (hfresh (by realize_ppt) (by realize_ppt))
  refine apakeIdealNetPort.lowerWith_bind
    (isOraclePPTOn_queryIdealBackdoor (by realize_ppt) (by realize_ppt)) ?_
  exact apakeIdealNetPort.lowerWith_cond (by realize_ppt)
    (apakeIdealNetPort.lowerWith_pure (by realize_ppt)) (hfresh (by realize_ppt) (by realize_ppt))

/-! ### 3. Full simulator certificate and steady composition -/

private theorem isOraclePPTOn_pakeToApakeSim_handle {saltLen outLen keyLen kcLen : ℕ → ℕ}
    (hP : PAKEtoAPAKEParamsEfficient saltLen outLen keyLen kcLen) :
    IsOraclePPTOn (encProd (encParamState 2 encSimState) pakeToApakeRealNetPort.query)
      (encProd pakeToApakeRealNetPort.reply encSimState) fun x =>
        ProbOracleComp.lowerWith (WordInterface.net apakeIdealNetPort) x.1.1.replyBound
          (((pakeToApakeSim saltLen outLen keyLen kcLen x.1.1.secParam x.1.1.corrupted).handle
            x.2).run x.1.2) := by
  have hOutR := computable_hetMultiNet_reply_outer pakeToApakeOuterNetPort pakeToApakeSubNetPort
  have hSub0 := computable_hetMultiNet_reply_sub pakeToApakeOuterNetPort pakeToApakeSubNetPort 0
  have hSub1 := computable_hetMultiNet_reply_sub pakeToApakeOuterNetPort pakeToApakeSubNetPort 1
  have hInrOf : ∀ {A B : Type} (eA : A ↪ List Bool) (eB : B ↪ List Bool),
      ComputableInPolyTime (Sum.inr : B → A ⊕ B) eB (encSum eA eB) := fun _ _ => by realize_ppt
  have hInr : ComputableInPolyTime Sum.inr pakeToApakeLocalNetPort.reply
      pakeToApakeRealNetPort.reply := hInrOf apakePartyPort.reply pakeToApakeLocalNetPort.reply
  have hls : ∀ {Q : Type} (eQ : Q ↪ List Bool), ComputableInPolyTime
      (fun x : (PPTParam 2 × PAKEtoAPAKESimState) × Q => ((x.1.1.replyBound, x.1.2), x.2))
      (encProd (encParamState 2 encSimState) eQ) (encProd encLimSimState eQ) :=
    fun _ => by realize_ppt
  have hro := isOraclePPTOn_simEvalLocalRO hP.saltLen_poly hP.outLen_poly
  change IsOraclePPTOn (encProd (encParamState 2 encSimState)
    (encSum apakePartyPort.query pakeToApakeLocalNetPort.query)) _ _
  refine IsOraclePPTOn.of_sum_snd
    (apakeIdealNetPort.lowerWith_pure ((ComputableInPolyTime.const _).prod (by realize_ppt))) ?_
  refine isOraclePPTOn_of_hetMultiNet_snd ?_ fun j => ?_
  · exact apakeIdealNetPort.lowerWith_bind
      ((isOraclePPTOn_simHandleOuterNet hP.saltLen_poly hP.outLen_poly).preprocess (hls _))
      (apakeIdealNetPort.lowerWith_pure
        (((hInr.comp hOutR).comp (by realize_ppt)).prod (by realize_ppt)))
  · fin_cases j
    · change IsOraclePPTOn (encProd (encParamState 2 encSimState)
        (encSum pakeBundlePartyPort.query pakeBundleBackPort.query)) _ _
      refine IsOraclePPTOn.of_sum_snd
        (apakeIdealNetPort.lowerWith_pure ((ComputableInPolyTime.const _).prod (by realize_ppt))) ?_
      have htag := hInrOf pakeBundlePartyPort.reply pakeBundleBackPort.reply
      exact apakeIdealNetPort.lowerWith_bind
        ((isOraclePPTOn_simHandlePakeBackdoor hP).preprocess (hls _))
        (apakeIdealNetPort.lowerWith_pure
          (((hInr.comp (hSub0.comp htag)).comp (by realize_ppt)).prod (by realize_ppt)))
    · change IsOraclePPTOn (encProd (encParamState 2 encSimState)
        (encSum froBitsPartyPort.query froBitsPort.query)) _ _
      refine IsOraclePPTOn.of_sum_snd ?_ ?_
      · change IsOraclePPTOn
          (encProd (encParamState 2 encSimState) (encProd encParty2 encPAKEtoAPAKEHashQuery)) _ _
        refine apakeIdealNetPort.lowerWith_ite
          (computable_finset_mem (by realize_ppt) (by realize_ppt)) ?_
          (apakeIdealNetPort.lowerWith_pure ((ComputableInPolyTime.const _).prod (by realize_ppt)))
        have hroPre : ComputableInPolyTime
            (fun x : (PPTParam 2 × PAKEtoAPAKESimState) × (Fin 2 × PAKEtoAPAKEHashQuery) =>
              ((x.1.1.replyBound, x.1.2), x.2.2))
            (encProd (encParamState 2 encSimState) (encProd encParty2 encPAKEtoAPAKEHashQuery))
            (encProd encLimSimState encPAKEtoAPAKEHashQuery) := by realize_ppt
        have htag : ComputableInPolyTime
            (fun v : List Bool => (.inl (some v) : RoutedNetR (List Bool) (List Bool)))
            encBits (encSum froBitsPartyPort.reply froBitsPort.reply) := by realize_ppt
        exact apakeIdealNetPort.lowerWith_bind (hro.preprocess hroPre)
          (apakeIdealNetPort.lowerWith_pure
            (((hInr.comp (hSub1.comp htag)).comp (by realize_ppt)).prod (by realize_ppt)))
      · have htag := hInrOf froBitsPartyPort.reply froBitsPort.reply
        exact apakeIdealNetPort.lowerWith_bind (hro.preprocess (hls _))
          (apakeIdealNetPort.lowerWith_pure
            (((hInr.comp (hSub1.comp htag)).comp (by realize_ppt)).prod (by realize_ppt)))

/-- `pakeToApakeSimClean` is a uniform strict-PPT simulator under `PAKEtoAPAKEParamsEfficient`. -/
theorem pakeToApakeSimClean_isPPT {saltLen outLen keyLen kcLen : ℕ → ℕ}
    (hP : PAKEtoAPAKEParamsEfficient saltLen outLen keyLen kcLen) :
    (pakeToApakeSimClean saltLen outLen keyLen kcLen).IsPPT
      apakeIdealNetPort pakeToApakeRealNetPort := by
  let dR := decWithReserve decSimState simReserve computable_simReserve
  obtain ⟨cR, dExp, hR⟩ := apakeIdealNetPort.exists_decodeReply_length_bound
  let b (p : PPTParam 2) : ℕ :=
    2 * p.secParam + 32 * (cR * (p.replyBound + 1) ^ dExp) + 16 * saltLen p.secParam +
      8 * outLen p.secParam + 16 * keyLen p.secParam + 24 * kcLen p.secParam + 100
  have hbC : ComputableInPolyTime b (encPPTParam 2) encUnary := by
    have ⟨h1, h2, h3, h4⟩ := hP
    realize_ppt [b]
  have hb : PolyBounded (fun p : PPTParam 2 => (encPPTParam 2 p).length) b := by
    simpa only [encUnary_apply, List.length_replicate, Function.comp_def] using
      hbC.polyBounded_length
  let EIn := encProd (encParamState 2 encSimState) pakeToApakeRealNetPort.query
  have hks : ComputableInPolyTime
      (fun x : (PPTParam 2 × PAKEtoAPAKESimState) ×
          RoutedNetQ 2 APAKEInput PAKEtoAPAKELocalNetQ => (x.1.1.secParam, x.1.2))
      EIn encLimSimState := by realize_ppt
  have hpre : ComputableInPolyTime
      (fun x : (PPTParam 2 × PAKEtoAPAKESimState) ×
          RoutedNetQ 2 APAKEInput PAKEtoAPAKELocalNetQ =>
        ((x.1.1, cleanSimState saltLen outLen x.1.1.secParam x.1.2), x.2)) EIn EIn :=
    (((ComputableInPolyTime.fst _ _).comp (.fst _ _)).prod
      ((computable_cleanSimState hP.saltLen_poly hP.outLen_poly).comp hks)).prod (.snd _ _)
  have hc (i : Fin 2) : ComputableInPolyTime (fun p : PPTParam 2 => decide (i ∈ p.corrupted))
      (encPPTParam 2) encBool :=
    computable_finset_mem (by realize_ppt) (.const (encOut := encParty2) i)
  have hinit : ComputableInPolyTime (fun p : PPTParam 2 =>
      (⟨p.secParam, decide ((0 : Fin 2) ∈ p.corrupted), decide ((1 : Fin 2) ∈ p.corrupted),
        [], [], [], [], []⟩ : PAKEtoAPAKESimState)) (encPPTParam 2) encSimState :=
    computable_simState_mk (by realize_ppt) (hc 0) (hc 1)
      (.const []) (.const []) (.const []) (.const []) (.const [])
  refine ⟨{
    codec := fun _ _ => WordCodec.ofDecoder dR
    init := (((computable_to_encWithReserve computable_simReserve).comp
      hinit).encoding_comp.isPPTOn).congr fun _ => by
        simp only [pakeToApakeSimClean, pakeToApakeSim, ProbComp.eval_pure, ProbComp.eval_map,
          PMF.pure_map]
        rfl
    normalize := WordCodec.computable_normalize_ofDecoder dR
    growth := fun p w =>
      24 * (pakeToApakeRealNetPort.query (pakeToApakeRealNetPort.queryDecoder.decode w)).length +
        b p
    growth_poly := ((PolyBounded.const 24).mul
      (pakeToApakeRealNetPort.polyBounded_decodeQuery (encPPTParam 2))).add
      (hb.comp (g := Prod.fst)
        (ComputableInPolyTime.fst (encPPTParam 2) encBits).polyBounded_length)
    handle := (ofReserve_branch (iI := simIface) decSimState simReserve computable_simReserve
      pakeToApakeRealNetPort ((isOraclePPTOn_pakeToApakeSim_handle hP).preprocess hpre)).of_eq
      fun ⟨_, ⟨⟨⟩, _⟩, _⟩ => rfl
    preserve := fun p req (s : PAKEtoAPAKESimState) res hres => by
      obtain ⟨y, hy, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hres
      let s' : PAKEtoAPAKESimState := dR.decode (encWithReserve encSimState simReserve s)
      have h1 := pakeToApakeSim_handle_growth (hR p.replyBound)
        (pakeToApakeRealNetPort.queryDecoder.decode req.2)
        (cleanSimState_inv saltLen outLen p.secParam s') hy
      have h2 := length_cleanSimState_le saltLen outLen p.secParam s'
      rw [show s' = s from dR.decode_enc s] at h1 h2
      change simResLen y.2 ≤ simResLen s + _
      dsimp only [b]
      omega }⟩

/-- Composing `pakeToApakeSimClean` with any `SteadyAdversaryAdmissible` adversary `A` yields a
uniform strict-PPT ideal-world adversary. -/
theorem isPPT_compSim_pakeToApakeSimClean {saltLen outLen keyLen kcLen : ℕ → ℕ}
    {AdvQ AdvR : Type} {control : WordPort AdvQ AdvR}
    {A : ExecAdversary 2 APAKEInput (APAKEOutput (List Bool))
      PAKEtoAPAKELocalNetQ PAKEtoAPAKELocalNetR AdvQ AdvR}
    (hP : PAKEtoAPAKEParamsEfficient saltLen outLen keyLen kcLen)
    (hA : SteadyAdversaryAdmissible pakeToApakeRealNetPort control A) :
    (compSim (pakeToApakeSimClean saltLen outLen keyLen kcLen) A).IsPPT
      apakeIdealNetPort control :=
  hA.isPPT_compSim (pakeToApakeSimClean_isPPT hP)

end Cslib.Crypto.Protocols.UC.PAKEtoAPAKE

end
