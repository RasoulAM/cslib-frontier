/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Protocols.UC.Constructions.AnonymousCreditToken.Completeness
import CslibFrontier.Crypto.Protocols.UC.Constructions.AnonymousCreditToken.ExecCut
import CslibFrontier.Foundations.Analysis.SpecificLimits.PolyLtPow
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PPT
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases
import Mathlib.Data.Set.Finite.List

/-!
# UC VOLE-ACT protocol and relation tests
-/

set_option linter.privateModule false

/-!
## Executable Protocol and Scheduler Tests for VOLE-ACT (`voleACTProtocol`)

Strict private `module` test suite exercising `voleACTProtocol` across
`CslibFrontier/Crypto/Protocols/UC/Constructions/AnonymousCreditToken/Protocol.lean`,
`Invariant.lean`, and `Completeness.lean`:

1. **End-to-end 22-step honest execution on `voleACTProtocol` and handler-invariant checks**:
   discharges `toyCfg.AdmitsHonestRun`, runs `eval_exec_voleACT_honestIssueSpend` on
   `voleACTProtocol toyCfg 2`, and instantiates `voleACTProtocol_polyBounded`,
   `VOLEACTState.Inv.init`, and state-mutating `voleACTOnInput_preserves_inv` /
   `voleACTOnNet_preserves_inv` (`issueReq` and `setCorruptPK`).
2. **Corrupt-issuer bad-signature rejection and `spend_witness_valid`**: exercises the
   corrupt-issuer branches of `deliverIssueReply ... (some [])` and `anon (.inl (0, .sendReply …))`
   → `clientFinishSpend` through `voleACTOnNet`, verifies `VOLEACTState.Inv.spend_witness_valid` on
   a live wallet note, and instantiates `voleACTOnNet_preserves_inv` on `clientFinishSpend`.
3. **Corrupt-client (`C = {1}`) issuance, accepted spend, and double-spend conflict rejection**:
   concrete handler assertions stepping corrupted client `1 ∈ {1}` through `fnizk`,
   `voleACTOnNet (.corruptIssueReq …)`, `issuerFinishVerifyIssue`,
   `voleACTOnInput 0 (.issueDecide 0 true)`, `readIssueReply 0`, anonymous spend submission over
   `fanon`, `issuerPollSpend`, `issuerFinishVerifySpend`, `spendRefund`,
   `anon (.inl (1, .pollReply 0))`, and conflicting double-spend rejection via
   `voleACTOnNet_issuerPollSpend_spent` (handler steps, not an `exec`-level theorem).
4. **Request deduplication and post-decision cached replay**: confirms repeated `deliverIssueReq`
   and repeated `issuerPollSpend` are no-ops, and confirms a post-decision exact replay receives
   the cached certified reply via `voleACTOnNet_issuerPollSpend_spent` and settles the
   honest client's change note.
5. **Concurrent-replay single-pending queuing, same-activation resolution, rejection duplicate
   suppression/promotion, post-rejection replay blocking, and nullifier-retry linkability**:
   replays the full 14-step concurrent-replay interleaving (`C = {2}` copying honest client `1`'s
   handle-`0` spend onto handle `1`, delivering handle `1` before handle `0`, and verifying both),
   confirming `voleACTOnNet_issuerFinishVerifySpend_queues_concurrent`, same-activation resolution
   of both handles in `spendRefund` (`resolveSpentEntries_no_open_nullifier`), honest change-note
   settlement, exact-duplicate rejection suppression (`resolveRejectedEntries_no_open_rejected`) vs.
   distinct-`(debit, changeCom)` promotion (`voleACTOnInput_spendRefund_reject_promotes_queued`),
   already-spent `.pending` resolution (`voleACTOnInput_spendRefund_resolves_spent`), post-rejection
   corrupt replay rejection (`voleACTOnNet_issuerPollSpend_rejected` and `issuerFinishVerifySpend`)
   paired with honest fresh retry, and the same-note nullifier-reuse linkability boundary witness
   across `fnizk`/`fanon` backdoor polls.
-/
namespace CslibFrontierTests.Crypto.UCVOLEACTProtocol

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.VOLEACT
open Cslib.Crypto.AnonymousToken Cslib.Crypto.AnonymousToken.Unlinkability
open Turing.MultiTapeTM

/-! ### Concrete PPT commitment and signature test fixtures -/

private def echoCom : WordOpeningCommitment where
  keyGen _ := pure []
  openSample _ := pure []
  eval _ _ msg _ := msg
  keyGen_ppt := by ppt
  openSample_ppt := by ppt
  eval_polyTime := by fun_prop

private def echoSig : WordSignatureScheme where
  keyGen _ := pure ([true], [false])
  sign _ msg := pure msg
  verify _ msg sig := decide (msg = sig)
  keyGen_ppt := by ppt
  sign_ppt := by ppt
  verify_polyTime := by polytime
  verify_sign _ _ _ _ _ _ hsig := by
    obtain rfl := (PMF.mem_support_pure_iff _ _).mp
      (by simpa only [ProbComp.eval_pure] using hsig)
    simp

private def toyCfg : VOLEACTConfig where
  com := echoCom
  sig := echoSig
  nullifierSample _ := pure [true, false]
  maxCredit _ := 16
  ctxBound _ := 8
  stmtBound _ := 512
  witBound _ := 512
  proofBound _ := 64
  anonReqBound _ := 512
  anonRepBound _ := 512

private abbrev toyCtx : List Bool := [true]
private abbrev toyNf0 : List Bool := [true, false]
private abbrev toyNf1 : List Bool := [false, true]
private abbrev toyPK : List Bool := [true]

private def initHonestState : VOLEACTState 2 :=
  { secParam := 0, corrupt := ∅, ck := [], issuerPK := some toyPK, issuerSK := some [false],
    anon := { secParam := 0 } }

private noncomputable def toyNIZKOracle (q : Fin 3 × NIZKInput) (st : NIZKState 2) :
    PMF (Option NIZKOutput × NIZKState 2) :=
  PMF.pure (fnizkOnInput (actNIZKRel toyCfg.toVOLEACTRelConfig) toyCfg.stmtBound toyCfg.witBound
    toyCfg.proofBound q.1 q.2 st)

private def toyNIZKIn (i : Fin 3) (x : NIZKInput) (st : NIZKState 2) :
    Option NIZKOutput × NIZKState 2 :=
  fnizkOnInput (actNIZKRel toyCfg.toVOLEACTRelConfig) toyCfg.stmtBound toyCfg.witBound
    toyCfg.proofBound i x st

private def toyNIZKBack (q : NIZKBackQ) (st : NIZKState 2) : NIZKState 2 :=
  (fnizkOnBackdoor (actNIZKRel toyCfg.toVOLEACTRelConfig) toyCfg.witBound toyCfg.proofBound q st).2

/-! ### 1. End-to-end 22-step honest run on `voleACTProtocol`, budgets, and handler `Inv` -/

private theorem toyCfg_admitsHonestRun : toyCfg.AdmitsHonestRun 0 toyCtx 5 3 2 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, ?_, ?_⟩
  · intro ck hck nf hnf r hr
    simp only [toyCfg, echoCom, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hck hnf hr
    subst hck hnf hr; decide
  · intro ck hck pk sk hkeys nf hnf r hr σ hσ nf' hnf' r' hr'
    simp only [toyCfg, echoCom, echoSig, ProbComp.eval_pure, PMF.mem_support_pure_iff,
      Prod.mk.injEq] at hck hkeys hnf hr hσ hnf' hr'
    rcases hkeys with ⟨rfl, rfl⟩; subst hck hnf hr hσ hnf' hr'
    refine ⟨by decide, by decide, by decide, fun σ' hσ' => ?_⟩
    simp only [toyCfg, echoSig, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hσ'
    subst hσ'; decide

private theorem voleACT_honest_protocol_complete_and_bounded (z : List Bool) :
    (exec (voleACTProtocol toyCfg 2) (dummyAdversary 3 _ _) ∅
        (honestIssueSpendEnv 2 (1 : Fin 3) toyCtx 5 3 2) 0 z).eval = PMF.pure true ∧
      (voleACTProtocol toyCfg 2).PolyBounded (0 + 0 + 0 + Polynomial.C 0 + 0 + 2) ∧
      (∀ s ∈ (ProbComp.eval (voleACTInit toyCfg 2 0 ∅)).support,
        ∀ y ∈ OracleComp.support ((voleACTOnInput toyCfg 1 (.issueReq toyCtx 5)).run s),
          y.2.Inv toyCfg) ∧
      (∀ s ∈ (ProbComp.eval (voleACTInit toyCfg 2 0 {0})).support,
        ∀ y ∈ OracleComp.support ((voleACTOnNet toyCfg (.setCorruptPK toyPK)).run s),
          y.2.Inv toyCfg) :=
  ⟨eval_exec_voleACT_honestIssueSpend toyCfg 2 0 (1 : Fin 3) (by decide) toyCtx 5 3 2
      toyCfg_admitsHonestRun z,
    voleACTProtocol_polyBounded toyCfg 2
      (fun _ => by rw [Polynomial.eval_zero]; exact OracleComp.IsCostBounded.pure _ 0)
      (fun _ => by rw [Polynomial.eval_zero]; exact OracleComp.IsCostBounded.pure _ 0)
      (fun _ => by rw [Polynomial.eval_zero]; exact OracleComp.IsCostBounded.pure _ 0)
      (fun _ _ => OracleComp.IsCostBounded.pure _ 0)
      (fun _ => by rw [Polynomial.eval_zero]; exact OracleComp.IsCostBounded.pure _ 0),
    fun _ hs _ hy =>
      voleACTOnInput_preserves_inv toyCfg 1 (.issueReq toyCtx 5)
        (VOLEACTState.Inv.init toyCfg 2 0 ∅ hs) hy,
    fun _ hs _ hy =>
      voleACTOnNet_preserves_inv toyCfg (.setCorruptPK toyPK)
        (VOLEACTState.Inv.init toyCfg 2 0 {0} hs) hy⟩

/-! ### 2. Corrupt-issuer bad-signature rejection, `spend_witness_valid`, and settle `Inv` -/

private theorem voleACT_corruptIssuer_badSig_through_voleACTOnNet :
    let c := actCom toyCfg.toVOLEACTRelConfig 0 [] toyNf0 toyCtx 5 []
    let σ := Conservation.wordTag c 0
    let c' := actCom toyCfg.toVOLEACTRelConfig 0 [] toyNf1 toyCtx 2 []
    let sBadIss0 : VOLEACTState 2 :=
      { secParam := 0, corrupt := {0}, ck := [], issuerPK := some toyPK, issuerSK := none,
        anon := { secParam := 0 },
        clientIssues := [{ client := 1, phase := .sentWire toyCtx 5 toyNf0 [] c [] }] }
    let sBadIss1 := settleClientIssue toyCfg sBadIss0 0 1 toyCtx 5 toyNf0 [] c (some [])
    let note₀ : VOLEACTNote :=
      { id := 0, nf := toyNf0, ctx := toyCtx, credit := 5, refund := 0, opening := [],
        com := c, sig := σ }
    let sBadSp0 : VOLEACTState 2 :=
      { secParam := 0, corrupt := {0}, ck := [], issuerPK := some toyPK, issuerSK := none,
        anon := { secParam := 0, entries := [{ client := 1, req := [], reqDelivered := true }] }
        clientSpends := [{ client := 1, phase := .awaitReply 0 0 toyCtx 3 toyNf1 2 [] c' }]
        wallets := Function.update (fun _ => []) 1 [note₀] }
    let badRep := encSpendRepWire (some (2, []))
    let sBadSp1 := { sBadSp0 with anon := (fanonOnInput (actAnonReqDom toyCfg)
      (actAnonRepDom toyCfg) 0 (.sendReply 0 badRep) sBadSp0.anon).2 }
    let sBadSp2 := { sBadSp1 with anon := (fanonOnBackdoor (.deliverReply 0) sBadSp1.anon).2 }
    let sBadSp3 := settleClientSpend toyCfg sBadSp2 0 1 0 toyCtx toyNf1 2 [] c' (some (2, []))
    (voleACTOnNet toyCfg (.deliverIssueReply 0 0 (some []))).run sBadIss0 =
        pure (.ack, sBadIss1) ∧
      sBadIss1.clientIssues[0]? = some { client := 1, phase := .finalized none } ∧
      sBadIss1.wallets 1 = [] ∧
      actNIZKRel toyCfg.toVOLEACTRelConfig 0
        (encActNIZKStmt ([], .spend ⟨toyPK, toyCtx, toyNf0, 3, c'⟩))
        (encProofWitness (.spend ⟨5, [], 0, σ, toyNf1, 2, []⟩)) = true ∧
      (voleACTOnNet toyCfg (.anon (.inl (0, .sendReply 0 badRep)))).run sBadSp0 =
        pure (.anonReply (.inl none), sBadSp1) ∧
      (voleACTOnNet toyCfg (.anon (.inr (.deliverReply 0)))).run sBadSp1 =
        pure (.anonReply (.inr .ack), sBadSp2) ∧
      (voleACTOnNet toyCfg (.clientFinishSpend 0)).run sBadSp2 =
        pure (.ack, sBadSp3) ∧
      sBadSp3.Inv toyCfg ∧
      sBadSp3.clientSpends[0]? = some { client := 1, phase := .finalized none } ∧
      (sBadSp3.wallets 1).map (fun n => (n.id, n.credit, n.refund)) = [(0, 5, 0)] := by
  intro c σ c' sBadIss0 sBadIss1 note₀ sBadSp0 badRep sBadSp1 sBadSp2 sBadSp3
  have h10 : (1 : Fin 3) ≠ 0 := by decide
  have hrep : actAnonRepDom toyCfg 0 badRep = true := by decide
  have hinvSp0 : sBadSp0.Inv toyCfg := by
    refine ⟨fun i note hm => ?_, fun _ hm => (List.not_mem_nil hm).elim, fun e hm => ?_,
      fun h => (by cases h), List.nodup_nil⟩
    · by_cases hi : i = 1
      · subst hi
        simp only [sBadSp0, Function.update_self, List.mem_singleton] at hm
        subst hm
        refine ⟨by decide, by decide, rfl, fun pk hpk => ?_⟩
        simp only [sBadSp0, Option.some.injEq] at hpk; subst hpk; decide
      · simp only [sBadSp0, Function.update_of_ne hi] at hm; exact (List.not_mem_nil hm).elim
    · simp only [sBadSp0, List.mem_singleton] at hm; subst hm; exact ⟨by decide, rfl⟩
  have hwit : actNIZKRel toyCfg.toVOLEACTRelConfig 0
      (encActNIZKStmt ([], .spend ⟨toyPK, toyCtx, toyNf0, 3, c'⟩))
      (encProofWitness (.spend ⟨5, [], 0, σ, toyNf1, 2, []⟩)) = true :=
    hinvSp0.spend_witness_valid (i := 1) (old := note₀)
      (by simp only [sBadSp0, Function.update_self, List.mem_singleton]) rfl (debit := 3)
      (by decide) toyNf1 []
  have hfin : (voleACTOnNet toyCfg (.clientFinishSpend 0)).run sBadSp2 = pure (.ack, sBadSp3) := by
    simp only [voleACTOnNet, StateT.run, sBadSp2, sBadSp1, sBadSp0, badRep, fanonOnBackdoor,
      fanonOnInput, hrep, h10, List.getElem?_cons_zero, List.set_cons_zero, Option.isSome_none,
      Option.isSome_some, Bool.not_false, Bool.and_self, beq_self_eq_true, Option.map_some,
      spendRepWireDecoder.decode_enc, ↓reduceIte, sBadSp3]
  have hinvSp2 : sBadSp2.Inv toyCfg :=
    ⟨hinvSp0.wallet_ok, hinvSp0.clientIssues_ok, hinvSp0.clientSpends_ok, hinvSp0.pk_none_empty,
      hinvSp0.spent_nodup⟩
  have hinvSp3 : sBadSp3.Inv toyCfg :=
    voleACTOnNet_preserves_inv toyCfg (.clientFinishSpend 0) hinvSp2
      (by rw [hfin]; exact Set.mem_singleton_self (ACTNetR.ack, sBadSp3))
  refine ⟨?_, rfl, rfl, hwit, ?_, rfl, hfin, hinvSp3, rfl, by decide⟩
  · simp only [voleACTOnNet, StateT.run, sBadIss0, sBadIss1, List.getElem?_cons_zero,
      Finset.mem_singleton, ↓reduceIte]
  · simp only [voleACTOnNet, StateT.run, sBadSp0, sBadSp1, routedPure_inl, Finset.mem_singleton,
      ↓reduceIte]
    rfl

/-! ### 3. Corrupt-client (`C = {1}`) issuance, accepted spend, and double-spend rejection -/

private abbrev corrCom0 : List Bool := actCom toyCfg.toVOLEACTRelConfig 0 [] toyNf0 toyCtx 5 []
private abbrev corrSig0 : List Bool := Conservation.wordTag corrCom0 0
private abbrev corrCom1 : List Bool := actCom toyCfg.toVOLEACTRelConfig 0 [] toyNf1 toyCtx 2 []
private abbrev corrSig1 : List Bool := Conservation.wordTag corrCom1 2
private abbrev corrCom2 : List Bool := actCom toyCfg.toVOLEACTRelConfig 0 [] toyNf1 toyCtx 1 []
private abbrev corrIssStmt : List Bool := encActNIZKStmt ([], .issue ⟨toyCtx, corrCom0, 5⟩)
private abbrev corrIssWit : List Bool := encProofWitness (.issue ⟨toyNf0, []⟩)
private abbrev corrSpStmt : List Bool :=
  encActNIZKStmt ([], .spend ⟨toyPK, toyCtx, toyNf0, 3, corrCom1⟩)
private abbrev corrSpWit : List Bool :=
  encProofWitness (.spend ⟨5, [], 0, corrSig0, toyNf1, 2, []⟩)
private abbrev corrSpendValid : SpendReqWire := ⟨toyCtx, toyNf0, 3, corrCom1, []⟩
private abbrev corrSpendConflict : SpendReqWire := ⟨toyCtx, toyNf0, 4, corrCom2, []⟩
private abbrev corrRecord : SpentRecord :=
  { ctx := toyCtx, nf := toyNf0, debit := 3, changeCom := corrCom1, refund := 2, sig := corrSig1 }

private def corrS0 : VOLEACTState 2 := { initHonestState with corrupt := {1} }
private def corrS1 : VOLEACTState 2 :=
  { corrS0 with
    issuerIssues :=
      [{ clientReqId := none, client := 1, ctx := toyCtx, amt := 5, com := corrCom0,
         phase := .verifying 0 }] }
private def corrS2 : VOLEACTState 2 :=
  { corrS1 with
    issuerIssues :=
      [{ clientReqId := none, client := 1, ctx := toyCtx, amt := 5, com := corrCom0,
         phase := .pending }] }
private def corrS3 : VOLEACTState 2 :=
  { corrS2 with
    issuerIssues :=
      [{ clientReqId := none, client := 1, ctx := toyCtx, amt := 5, com := corrCom0,
         phase := .decided (some corrSig0) }] }

private def corrN2 : NIZKState 2 :=
  toyNIZKBack (.deliverProof 0 []) (toyNIZKIn 1 (.prove corrIssStmt corrIssWit) { secParam := 0 }).2
private def corrN3 : NIZKState 2 := (toyNIZKIn 0 (.verify corrIssStmt []) corrN2).2
private def corrN4 : NIZKState 2 := toyNIZKBack (.deliverVerify 0 none) corrN3

private theorem voleACT_corruptClient_issue_via_corruptIssueReq_and_readIssueReply :
    (toyNIZKIn 1 (.pollProof 0) corrN2).1 = some (.proof []) ∧
      ProbOracleComp.runWith toyNIZKOracle
        ((voleACTOnNet toyCfg (.corruptIssueReq 1 toyCtx 5 corrCom0 [])).run corrS0) corrN2 =
        PMF.pure ((.ack, corrS1), corrN3) ∧
      ProbOracleComp.runWith toyNIZKOracle
        ((voleACTOnNet toyCfg (.issuerFinishVerifyIssue 0)).run corrS1) corrN4 =
        PMF.pure ((.ack, corrS2), corrN4) ∧
      (voleACTOnInput toyCfg 0 .pollPendingIssue).run corrS2 =
        pure (some (.pendingIssue 0 1 toyCtx 5), corrS2) ∧
      ProbOracleComp.runWith toyNIZKOracle
        ((voleACTOnInput toyCfg 0 (.issueDecide 0 true)).run corrS2) corrN4 =
        PMF.pure ((none, corrS3), corrN4) ∧
      (voleACTOnNet toyCfg (.readIssueReply 0)).run corrS3 =
        pure (.issueReply (some (some corrSig0)), corrS3) := by
  have hcg : (0 : Fin 3) ∉ corrS0.corrupt ∧ (1 : Fin 3) ∈ corrS0.corrupt ∧ (1 : Fin 3) ≠ 0 ∧
      toyCtx.length ≤ toyCfg.ctxBound corrS0.secParam ∧ 1 ≤ 5 ∧
      5 < toyCfg.maxCredit corrS0.secParam := by decide
  have hck0 : corrS0.ck = [] := rfl
  have hv0 : fnizkOnInput (actNIZKRel toyCfg.toVOLEACTRelConfig) toyCfg.stmtBound toyCfg.witBound
      toyCfg.proofBound 0 (.verify corrIssStmt []) corrN2 = (some (.verifyHandle 0), corrN3) := rfl
  have hget1 : corrS1.issuerIssues[0]? =
      some
        { clientReqId := none, client := 1, ctx := toyCtx, amt := 5, com := corrCom0,
          phase := .verifying 0 } := rfl
  have hpv0 : fnizkOnInput (actNIZKRel toyCfg.toVOLEACTRelConfig) toyCfg.stmtBound toyCfg.witBound
      toyCfg.proofBound 0 (.pollVerify 0) corrN4 = (some (.verified true), corrN4) := rfl
  have hpend2 : corrS2.nextPendingIssue = some (.pendingIssue 0 1 toyCtx 5) := rfl
  have hget2 : corrS2.issuerIssues[0]? =
      some
        { clientReqId := none, client := 1, ctx := toyCtx, amt := 5, com := corrCom0,
          phase := .pending } := rfl
  have hsk2 : corrS2.issuerSK = some [false] := rfl
  have hsigS : ∀ m, toyCfg.sig.sign [false] m = pure m := fun _ => rfl
  have hget3 : corrS3.issuerIssues[0]? =
      some
        { clientReqId := none, client := 1, ctx := toyCtx, amt := 5, com := corrCom0,
          phase := .decided (some corrSig0) } := rfl
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [voleACTOnNet, StateT.run]
    rw [ite_eq_left_of_eq_true _ _ (eq_true hcg)]
    simp only [hck0, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
      ProbOracleComp.runWith_pure, toyNIZKOracle, hv0, PMF.pure_bind]
    rfl
  · simp only [voleACTOnNet, StateT.run, hget1, ProbOracleComp.runWith_bind,
      ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure, toyNIZKOracle, hpv0, PMF.pure_bind]
    rfl
  · simp only [voleACTOnInput, StateT.run, ↓reduceIte, hpend2]
  · simp only [voleACTOnInput, StateT.run, ↓reduceIte, hget2, hsk2, hsigS,
      ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample, ProbOracleComp.runWith_pure,
      ProbComp.eval_pure, PMF.pure_map, PMF.pure_bind]
    rfl
  · simp only [voleACTOnNet, StateT.run, hget3]

private def corrN6 : NIZKState 2 :=
  toyNIZKBack (.deliverProof 1 []) (toyNIZKIn 1 (.prove corrSpStmt corrSpWit) corrN4).2
private def corrN7 : NIZKState 2 := (toyNIZKIn 0 (.verify corrSpStmt []) corrN6).2
private def corrN8 : NIZKState 2 := toyNIZKBack (.deliverVerify 1 none) corrN7

private def corrAnon0 : AnonState 2 :=
  { secParam := 0, entries := [{ client := 1, req := encSpendReqWire corrSpendValid }] }
private def corrAnon1 : AnonState 2 :=
  { secParam := 0,
    entries := [{ client := 1, req := encSpendReqWire corrSpendValid, reqDelivered := true }] }
private def corrAnon2 : AnonState 2 :=
  { secParam := 0,
    entries :=
      [{ client := 1, req := encSpendReqWire corrSpendValid, reqDelivered := true,
         reply := some (encSpendRepWire (some (2, corrSig1))) }] }
private def corrAnon3 : AnonState 2 :=
  { secParam := 0,
    entries :=
      [{ client := 1, req := encSpendReqWire corrSpendValid, reqDelivered := true,
         replyDelivered := true, reply := some (encSpendRepWire (some (2, corrSig1))) }] }
private def corrS4 : VOLEACTState 2 := { corrS3 with anon := corrAnon0 }
private def corrS5 : VOLEACTState 2 := { corrS3 with anon := corrAnon1 }
private def corrS6 : VOLEACTState 2 :=
  { corrS5 with
    seenAnonHandles := [0]
    issuerSpends := [.verifying 1 ⟨0, toyCtx, toyNf0, 3, corrCom1⟩] }
private def corrS7 : VOLEACTState 2 :=
  { corrS6 with issuerSpends := [.pending ⟨0, toyCtx, toyNf0, 3, corrCom1⟩] }
private def corrS8 : VOLEACTState 2 :=
  { corrS7 with
    anon := corrAnon2
    issuerSpends := [.decided (some 2)]
    spentLedger := [corrRecord] }
private def corrS9 : VOLEACTState 2 := { corrS8 with anon := corrAnon3 }
private def corrSConf : VOLEACTState 2 :=
  { corrS9 with
    anon :=
      { secParam := 0
        entries := corrAnon3.entries ++
          [{ client := 1, req := encSpendReqWire corrSpendConflict, reqDelivered := true }] } }
private def corrSConfAfter : VOLEACTState 2 :=
  { corrSConf with
    anon := (fanonOnInput (actAnonReqDom toyCfg) (actAnonRepDom toyCfg) 0
      (.sendReply 1 (encSpendRepWire none)) corrSConf.anon).2
    seenAnonHandles := [1, 0] }

private theorem voleACT_corruptClient_spend_and_conflict_rejected :
    (toyNIZKIn 1 (.pollProof 1) corrN6).1 = some (.proof []) ∧
      (voleACTOnNet toyCfg (.anon (.inl (1, .sendReq (encSpendReqWire corrSpendValid))))).run
          corrS3 = pure (.anonReply (.inl (some (.handle 0))), corrS4) ∧
      (voleACTOnNet toyCfg (.anon (.inr (.deliverReq 0)))).run corrS4 =
        pure (.anonReply (.inr .ack), corrS5) ∧
      ProbOracleComp.runWith toyNIZKOracle ((voleACTOnNet toyCfg .issuerPollSpend).run corrS5)
          corrN6 = PMF.pure ((.ack, corrS6), corrN7) ∧
      ProbOracleComp.runWith toyNIZKOracle
          ((voleACTOnNet toyCfg (.issuerFinishVerifySpend 0)).run corrS6) corrN8 =
        PMF.pure ((.ack, corrS7), corrN8) ∧
      ProbOracleComp.runWith toyNIZKOracle
          ((voleACTOnInput toyCfg 0 (.spendRefund 0 (some 2))).run corrS7) corrN8 =
        PMF.pure ((none, corrS8), corrN8) ∧
      (voleACTOnNet toyCfg (.anon (.inr (.deliverReply 0)))).run corrS8 =
        pure (.anonReply (.inr .ack), corrS9) ∧
      (voleACTOnNet toyCfg (.anon (.inl (1, .pollReply 0)))).run corrS9 =
        pure (.anonReply (.inl (some (.reply (encSpendRepWire (some (2, corrSig1)))))), corrS9) ∧
      (voleACTOnNet toyCfg .issuerPollSpend).run corrSConf = pure (.ack, corrSConfAfter) ∧
      corrSConfAfter.anon.entries[1]? =
        some
          { client := 1, req := encSpendReqWire corrSpendConflict, reqDelivered := true,
            reply := some (encSpendRepWire none) } := by
  have h1m3 : (1 : Fin 3) ∈ corrS3.corrupt := by decide
  have hsr3 : fanonOnInput (actAnonReqDom toyCfg) (actAnonRepDom toyCfg) 1
      (.sendReq (encSpendReqWire corrSpendValid)) corrS3.anon =
      (some (.handle 0), corrAnon0) := rfl
  have hdelR : fanonOnBackdoor (.deliverReq 0) corrS4.anon = (.ack, corrAnon1) := rfl
  have h0nm5 : (0 : Fin 3) ∉ corrS5.corrupt := by decide
  have hpk5 : corrS5.issuerPK = some toyPK := rfl
  have hck5 : corrS5.ck = [] := rfl
  have hpoll5 : fanonOnInput (actAnonReqDom toyCfg) (actAnonRepDom toyCfg) 0 .pollReq corrS5.anon =
      (some (.req 0 (encSpendReqWire corrSpendValid)), corrS5.anon) := rfl
  have hnc5 : corrS5.seenAnonHandles.contains 0 = false := by decide
  have hctx5 : toyCtx.length ≤ toyCfg.ctxBound corrS5.secParam := by decide
  have hdeb5 : 3 < toyCfg.maxCredit corrS5.secParam := by decide
  have hf5 : corrS5.findSpentRecord toyCtx toyNf0 = none := rfl
  have hnr5 : corrS5.isRejectedSpend toyCtx toyNf0 3 corrCom1 = false := rfl
  have hv1 : fnizkOnInput (actNIZKRel toyCfg.toVOLEACTRelConfig) toyCfg.stmtBound toyCfg.witBound
      toyCfg.proofBound 0 (.verify corrSpStmt []) corrN6 = (some (.verifyHandle 1), corrN7) := rfl
  have hget6 : corrS6.issuerSpends[0]? =
      some (.verifying 1 ⟨0, toyCtx, toyNf0, 3, corrCom1⟩) := rfl
  have hpv1 : fnizkOnInput (actNIZKRel toyCfg.toVOLEACTRelConfig) toyCfg.stmtBound toyCfg.witBound
      toyCfg.proofBound 0 (.pollVerify 1) corrN8 = (some (.verified true), corrN8) := rfl
  have hf6 : corrS6.findSpentRecord toyCtx toyNf0 = none := rfl
  have hnr6 : corrS6.isRejectedSpend toyCtx toyNf0 3 corrCom1 = false := rfl
  have hhp6 : corrS6.hasPendingNullifier toyCtx toyNf0 = false := by decide
  have hget7 : corrS7.issuerSpends[0]? = some (.pending ⟨0, toyCtx, toyNf0, 3, corrCom1⟩) := rfl
  have hf7 : corrS7.findSpentRecord toyCtx toyNf0 = none := rfl
  have hnr7 : corrS7.isRejectedSpend toyCtx toyNf0 3 corrCom1 = false := rfl
  have h2lt7 : 2 < toyCfg.maxCredit corrS7.secParam := by decide
  have hsk7 : corrS7.issuerSK = some [false] := rfl
  have hsigS : ∀ m, toyCfg.sig.sign [false] m = pure m := fun _ => rfl
  have hcan7 : fanonCanSendReply toyCfg 0 (encSpendRepWire (some (2, corrSig1))) corrS7.anon =
      true := by decide
  have hres7 : resolveSpentEntries toyCfg corrRecord
      (fanonOnInput (actAnonReqDom toyCfg) (actAnonRepDom toyCfg) 0
        (.sendReply 0 (encSpendRepWire (some (2, corrSig1)))) corrS7.anon).2
      (corrS7.issuerSpends.set 0 (.decided (some 2))) = (corrAnon2, [.decided (some 2)]) := rfl
  have hdelP : fanonOnBackdoor (.deliverReply 0) corrS8.anon = (.ack, corrAnon3) := rfl
  have h1m9 : (1 : Fin 3) ∈ corrS9.corrupt := by decide
  have hpr9 : fanonOnInput (actAnonReqDom toyCfg) (actAnonRepDom toyCfg) 1 (.pollReply 0)
      corrS9.anon = (some (.reply (encSpendRepWire (some (2, corrSig1)))), corrS9.anon) := rfl
  have hrej :
      (voleACTOnNet toyCfg .issuerPollSpend).run corrSConf = pure (.ack, corrSConfAfter) := by
    have hsp := voleACTOnNet_issuerPollSpend_spent toyCfg corrSConf (by decide) rfl
      (hAnon := 1) (w := corrSpendConflict) rfl (by decide) (by decide) (by decide)
      (record := corrRecord) rfl
    have hrep : spentReplyFor corrRecord 4 corrCom2 = none := by decide
    rw [hrep] at hsp
    exact hsp
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hrej, rfl⟩
  · simp only [voleACTOnNet, StateT.run, routedPure_inl, h1m3, ↓reduceIte, hsr3]; rfl
  · simp only [voleACTOnNet, StateT.run, routedPure_inr, hdelR]; rfl
  · simp only [voleACTOnNet, StateT.run, h0nm5, not_false_eq_true, ↓reduceIte, hpk5, hpoll5, hnc5,
      Bool.false_eq_true, spendReqWireDecoder.decode_enc, hctx5, hdeb5, and_self, decide_true,
      hf5, hnr5, hck5, ProbOracleComp.runWith_bind,
      ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure, toyNIZKOracle, hv1, PMF.pure_bind]
    rfl
  · simp only [voleACTOnNet, StateT.run, hget6, ProbOracleComp.runWith_bind,
      ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure, toyNIZKOracle, hpv1,
      PMF.pure_bind, hf6, hnr6, hhp6, Bool.false_eq_true,
      ↓reduceIte]
    rfl
  · simp only [voleACTOnInput, StateT.run, ↓reduceIte, hget7, hf7, hnr7,
      Bool.false_eq_true, h2lt7, decide_true, hsk7, hsigS,
      ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample, ProbOracleComp.runWith_pure,
      ProbComp.eval_pure, PMF.pure_map, PMF.pure_bind, hcan7, hres7]
    rfl
  · simp only [voleACTOnNet, StateT.run, routedPure_inr, hdelP]; rfl
  · simp only [voleACTOnNet, StateT.run, routedPure_inl, h1m9, ↓reduceIte, hpr9]

/-! ### 4. Request deduplication and post-decision cached reply -/

private theorem voleACT_dedup_and_antiReplay_cached_reply :
    let c := actCom toyCfg.toVOLEACTRelConfig 0 [] toyNf0 toyCtx 5 []
    let σ := Conservation.wordTag c 0
    let c' := actCom toyCfg.toVOLEACTRelConfig 0 [] toyNf1 toyCtx 2 []
    let σ' := Conservation.wordTag c' 2
    let note₀ : VOLEACTNote :=
      { id := 0, nf := toyNf0, ctx := toyCtx, credit := 5, refund := 0, opening := [],
        com := c, sig := σ }
    -- Already-delivered issuance ignores a second `deliverIssueReq 0`.
    let sDel : VOLEACTState 2 :=
      { initHonestState with
        clientIssues := [{ client := 1, phase := .deliveredWire toyCtx 5 toyNf0 [] c }] }
    -- Already-seen `hAnon = 0` ignores a second `issuerPollSpend`.
    let sSeen : VOLEACTState 2 :=
      { initHonestState with
        anon := { secParam := 0, entries := [{ client := 1, req := [], reqDelivered := true }] }
        seenAnonHandles := [0] }
    -- Corrupt client `2` raced honest client `1`'s spend payload on handle `0`; honest client
    -- `1`'s handle `1` receives the cached reply `(2, σ')` and settles change note `(1, 2, 2)`.
    let wReplay : SpendReqWire := ⟨toyCtx, toyNf0, 3, c', []⟩
    let record : SpentRecord :=
      { ctx := toyCtx, nf := toyNf0, debit := 3, changeCom := c', refund := 2, sig := σ' }
    let sRace : VOLEACTState 2 :=
      { initHonestState with
        corrupt := {2}
        anon := { secParam := 0, entries :=
          [{ client := 2, req := encSpendReqWire wReplay, reqDelivered := true,
             reply := some (encSpendRepWire (some (2, σ'))) },
           { client := 1, req := encSpendReqWire wReplay, reqDelivered := true }] }
        clientSpends := [{ client := 1, phase := .awaitReply 1 0 toyCtx 3 toyNf1 2 [] c' }]
        seenAnonHandles := [0]
        wallets := Function.update (fun _ => []) 1 [note₀]
        spentLedger := [record] }
    let sRaceReplied : VOLEACTState 2 :=
      { sRace with
        anon := (fanonOnInput (actAnonReqDom toyCfg) (actAnonRepDom toyCfg) 0
          (.sendReply 1 (encSpendRepWire (some (2, σ')))) sRace.anon).2
        seenAnonHandles := [1, 0] }
    let sRaceDel := { sRaceReplied with
      anon := (fanonOnBackdoor (.deliverReply 1) sRaceReplied.anon).2 }
    let sRaceSettled := settleClientSpend toyCfg sRaceDel 0 1 0 toyCtx toyNf1 2 [] c' (some (2, σ'))
    (voleACTOnNet toyCfg (.deliverIssueReq 0)).run sDel = pure (.ack, sDel) ∧
      (voleACTOnNet toyCfg .issuerPollSpend).run sSeen = pure (.ack, sSeen) ∧
      (voleACTOnNet toyCfg .issuerPollSpend).run sRace = pure (.ack, sRaceReplied) ∧
      (voleACTOnNet toyCfg (.clientFinishSpend 0)).run sRaceDel = pure (.ack, sRaceSettled) ∧
      sRaceSettled.clientSpends[0]? = some { client := 1, phase := .finalized (some ⟨1, 2⟩) } ∧
      (sRaceSettled.wallets 1).map (fun n => (n.id, n.credit, n.refund)) = [(1, 2, 2)] := by
  intro c σ c' σ' note₀ sDel sSeen wReplay record sRace sRaceReplied sRaceDel sRaceSettled
  have h10 : (1 : Fin 3) ≠ 0 := by decide
  have hrepDom : actAnonRepDom toyCfg 0 (encSpendRepWire (some (2, σ'))) = true := by decide
  have hrep : (voleACTOnNet toyCfg .issuerPollSpend).run sRace = pure (.ack, sRaceReplied) := by
    have hsp := voleACTOnNet_issuerPollSpend_spent toyCfg sRace (by decide) rfl
      (hAnon := 1) (w := wReplay) rfl (by decide) (by decide) (by decide)
      (record := record) rfl
    have hmatch : spentReplyFor record 3 c' = some (2, σ') := by
      simp only [spentReplyFor, record, beq_self_eq_true, Bool.and_self, ↓reduceIte]
    rw [hmatch] at hsp
    exact hsp
  have hfindRace : findVOLEACTNoteIdx (sRaceDel.wallets 1) 0 toyCtx = some (note₀, 0) := by
    simp only [sRaceDel, sRaceReplied, sRace, note₀, Function.update_self, findVOLEACTNoteIdx,
      List.zipIdx_cons, List.zipIdx_nil, List.find?_cons, beq_self_eq_true, Bool.and_self]
  have hsigRace : toyCfg.sig.verify toyPK (Conservation.wordTag c' 2) σ' = true := by
    simp only [toyCfg, echoSig, σ', decide_eq_true_eq]
  have hsettle : sRaceSettled =
      { sRaceDel with
        clientSpends := sRaceDel.clientSpends.set 0
          { client := 1, phase := .finalized (some ⟨1, 2⟩) }
        wallets := Function.update sRaceDel.wallets 1
          ((sRaceDel.wallets 1).set 0
            { id := 1, nf := toyNf1, ctx := toyCtx, credit := 2, refund := 2, opening := [],
              com := c', sig := σ' }) } := by
    simp only [sRaceSettled, settleClientSpend, sRaceDel, sRaceReplied, sRace, initHonestState,
      hfindRace, hsigRace, Bool.and_true]
    rfl
  refine ⟨?_, ?_, hrep, ?_, ?_, ?_⟩
  · simp only [voleACTOnNet, StateT.run, sDel, initHonestState, Finset.notMem_empty,
      not_false_eq_true, ↓reduceIte, List.getElem?_cons_zero]
  · simp only [voleACTOnNet, StateT.run, sSeen, initHonestState, fanonOnInput,
      AnonState.nextDeliveredReq, List.zipIdx_cons, List.zipIdx_nil, List.find?_cons,
      Option.isSome_none, Bool.not_false, Bool.and_self, Option.map_some, List.contains_cons,
      beq_self_eq_true, Bool.true_or, Finset.notMem_empty, not_false_eq_true, ↓reduceIte]
  · simp only [voleACTOnNet, StateT.run, sRaceDel, sRaceReplied, sRace, fanonOnBackdoor,
      fanonOnInput, hrepDom, h10, List.getElem?_cons_zero, List.getElem?_cons_succ,
      List.set_cons_zero, List.set_cons_succ, Option.isSome_none, Option.isSome_some,
      Bool.not_false, Bool.and_self, beq_self_eq_true, Option.map_some,
      spendRepWireDecoder.decode_enc, ↓reduceIte, sRaceSettled]
  · simp only [hsettle, sRaceDel, sRaceReplied, sRace, List.set_cons_zero,
      List.getElem?_cons_zero]
  · simp only [hsettle, Function.update_self, sRaceDel, sRaceReplied, sRace, List.set_cons_zero,
      List.map_cons, List.map_nil]

/-! ### 5. Concurrent-replay 14-step regression trace, queuing, resolution, and promotion -/

private abbrev raceCom0 : List Bool := actCom toyCfg.toVOLEACTRelConfig 0 [] toyNf0 toyCtx 5 []
private abbrev raceSig0 : List Bool := Conservation.wordTag raceCom0 0
private abbrev raceCom1 : List Bool := actCom toyCfg.toVOLEACTRelConfig 0 [] toyNf0 toyCtx 2 []
private abbrev raceSig1 : List Bool := Conservation.wordTag raceCom1 2
private abbrev raceNote0 : VOLEACTNote :=
  { id := 0, nf := toyNf0, ctx := toyCtx, credit := 5, refund := 0, opening := [],
    com := raceCom0, sig := raceSig0 }
private abbrev raceWire : SpendReqWire := ⟨toyCtx, toyNf0, 3, raceCom1, []⟩
private abbrev racePayload : List Bool := encSpendReqWire raceWire
private abbrev raceStmt : List Bool :=
  encActNIZKStmt ([], .spend ⟨toyPK, toyCtx, toyNf0, 3, raceCom1⟩)
private abbrev raceWit : List Bool :=
  encProofWitness (.spend ⟨5, [], 0, raceSig0, toyNf0, 2, []⟩)
private abbrev raceRecord : SpentRecord :=
  { ctx := toyCtx, nf := toyNf0, debit := 3, changeCom := raceCom1, refund := 2, sig := raceSig1 }

private def raceN1 : NIZKState 2 :=
  (toyNIZKIn 1 (.prove raceStmt raceWit) { secParam := 0 }).2
private def raceN2 : NIZKState 2 := toyNIZKBack (.deliverProof 0 []) raceN1
private def raceN3 : NIZKState 2 := (toyNIZKIn 0 (.verify raceStmt []) raceN2).2
private def raceN4 : NIZKState 2 := (toyNIZKIn 0 (.verify raceStmt []) raceN3).2
private def raceN5 : NIZKState 2 :=
  toyNIZKBack (.deliverVerify 1 none) (toyNIZKBack (.deliverVerify 0 none) raceN4)

private def raceAnon0 : AnonState 2 :=
  { secParam := 0, entries := [{ client := 1, req := racePayload }] }
private def raceAnon1 : AnonState 2 :=
  { secParam := 0,
    entries := [{ client := 1, req := racePayload }, { client := 2, req := racePayload }] }
private def raceAnon2 : AnonState 2 :=
  { secParam := 0,
    entries := [{ client := 1, req := racePayload },
      { client := 2, req := racePayload, reqDelivered := true }] }
private def raceAnon3 : AnonState 2 :=
  { secParam := 0,
    entries := [{ client := 1, req := racePayload, reqDelivered := true },
      { client := 2, req := racePayload, reqDelivered := true }] }
private def raceAnon4 : AnonState 2 :=
  { secParam := 0,
    entries :=
      [{ client := 1, req := racePayload, reqDelivered := true,
         reply := some (encSpendRepWire (some (2, raceSig1))) },
       { client := 2, req := racePayload, reqDelivered := true,
         reply := some (encSpendRepWire (some (2, raceSig1))) }] }
private def raceAnon5 : AnonState 2 :=
  { secParam := 0,
    entries :=
      [{ client := 1, req := racePayload, reqDelivered := true, replyDelivered := true,
         reply := some (encSpendRepWire (some (2, raceSig1))) },
       { client := 2, req := racePayload, reqDelivered := true,
         reply := some (encSpendRepWire (some (2, raceSig1))) }] }

private def raceS0 : VOLEACTState 2 :=
  { initHonestState with corrupt := {2}, wallets := Function.update (fun _ => []) 1 [raceNote0] }
private def raceS1 : VOLEACTState 2 :=
  { raceS0 with
    clientSpends :=
      [{ client := 1, phase := .awaitProof 0 0 toyCtx 3 toyNf0 toyNf0 2 [] raceCom1 }] }
private def raceS2 : VOLEACTState 2 :=
  { raceS0 with
    anon := raceAnon0
    clientSpends := [{ client := 1, phase := .awaitReply 0 0 toyCtx 3 toyNf0 2 [] raceCom1 }] }
private def raceS3 : VOLEACTState 2 := { raceS2 with anon := raceAnon1 }
private def raceS4 : VOLEACTState 2 := { raceS2 with anon := raceAnon2 }
private def raceS5 : VOLEACTState 2 :=
  { raceS4 with
    seenAnonHandles := [1]
    issuerSpends := [.verifying 0 ⟨1, toyCtx, toyNf0, 3, raceCom1⟩] }
private def raceS6 : VOLEACTState 2 := { raceS5 with anon := raceAnon3 }
private def raceS7 : VOLEACTState 2 :=
  { raceS6 with
    seenAnonHandles := [0, 1]
    issuerSpends :=
      [.verifying 0 ⟨1, toyCtx, toyNf0, 3, raceCom1⟩,
       .verifying 1 ⟨0, toyCtx, toyNf0, 3, raceCom1⟩] }
private def raceS8 : VOLEACTState 2 :=
  { raceS7 with
    issuerSpends :=
      [.pending ⟨1, toyCtx, toyNf0, 3, raceCom1⟩,
       .verifying 1 ⟨0, toyCtx, toyNf0, 3, raceCom1⟩] }
private def raceS9 : VOLEACTState 2 :=
  { raceS7 with
    issuerSpends :=
      [.pending ⟨1, toyCtx, toyNf0, 3, raceCom1⟩,
       .queued ⟨0, toyCtx, toyNf0, 3, raceCom1⟩] }
private def raceS10 : VOLEACTState 2 :=
  { raceS9 with
    anon := raceAnon4
    issuerSpends := [.decided (some 2), .decided (some 2)]
    spentLedger := [raceRecord] }
private def raceS11 : VOLEACTState 2 := { raceS10 with anon := raceAnon5 }
private def raceS12 : VOLEACTState 2 :=
  settleClientSpend toyCfg raceS11 0 1 0 toyCtx toyNf0 2 [] raceCom1 (some (2, raceSig1))

private theorem voleACT_concurrent_replay_steps_1_to_4 :
    ProbOracleComp.runWith toyNIZKOracle
        ((voleACTOnInput toyCfg 1 (.spendReq 0 toyCtx 3)).run raceS0) { secParam := 0 } =
      PMF.pure ((some (.spendId 0), raceS1), raceN1) ∧
      ProbOracleComp.runWith toyNIZKOracle
          ((voleACTOnNet toyCfg (.clientSendSpend 0)).run raceS1) raceN2 =
        PMF.pure ((.ack, raceS2), raceN2) ∧
      (voleACTOnNet toyCfg (.anon (.inl (2, .sendReq racePayload)))).run raceS2 =
        pure (.anonReply (.inl (some (.handle 1))), raceS3) := by
  have h10 : (1 : Fin 3) ≠ 0 := by decide
  have hsec0 : raceS0.secParam = 0 := rfl
  have hctx0 : toyCtx.length ≤ toyCfg.ctxBound 0 := by decide
  have hpk0 : raceS0.issuerPK = some toyPK := rfl
  have hck0 : raceS0.ck = [] := rfl
  have hfind0 : findVOLEACTNoteIdx (raceS0.wallets 1) 0 toyCtx = some (raceNote0, 0) := rfl
  have hcan0 : raceNote0.canSpend (toyCfg.maxCredit 0) 3 = true := by decide
  have hbal0 : raceNote0.balance - 3 = 2 := by decide
  have hnfS : toyCfg.nullifierSample 0 = pure toyNf0 := rfl
  have hopS : toyCfg.com.openSample 0 = pure [] := rfl
  have hpr0 : fnizkOnInput (actNIZKRel toyCfg.toVOLEACTRelConfig) toyCfg.stmtBound toyCfg.witBound
      toyCfg.proofBound 1 (.prove raceStmt raceWit) { secParam := 0 } =
      (some (.proveHandle 0), raceN1) := rfl
  have hget1 : raceS1.clientSpends[0]? =
      some { client := 1, phase := .awaitProof 0 0 toyCtx 3 toyNf0 toyNf0 2 [] raceCom1 } := rfl
  have hpp0 : fnizkOnInput (actNIZKRel toyCfg.toVOLEACTRelConfig) toyCfg.stmtBound toyCfg.witBound
      toyCfg.proofBound 1 (.pollProof 0) raceN2 = (some (.proof []), raceN2) := rfl
  have hsr0 : fanonOnInput (actAnonReqDom toyCfg) (actAnonRepDom toyCfg) 1 (.sendReq racePayload)
      raceS1.anon = (some (.handle 0), raceAnon0) := rfl
  have h2m2 : (2 : Fin 3) ∈ raceS2.corrupt := by decide
  have hsr1 : fanonOnInput (actAnonReqDom toyCfg) (actAnonRepDom toyCfg) 2 (.sendReq racePayload)
      raceS2.anon = (some (.handle 1), raceAnon1) := rfl
  refine ⟨?_, ?_, ?_⟩
  · simp only [voleACTOnInput, StateT.run, h10, hctx0, decide_true, ↓reduceIte, hpk0, hfind0,
      hcan0, hbal0, hsec0, hnfS, hopS, hck0, ProbOracleComp.runWith_bind,
      ProbOracleComp.runWith_sample, ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure,
      ProbComp.eval_pure, PMF.pure_map, PMF.pure_bind, toyNIZKOracle, hpr0]
    rfl
  · simp only [voleACTOnNet, StateT.run, hget1, ProbOracleComp.runWith_bind,
      ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure, toyNIZKOracle, hpp0,
      PMF.pure_bind, hsr0]
    rfl
  · simp only [voleACTOnNet, StateT.run, routedPure_inl, h2m2, ↓reduceIte, hsr1]; rfl

private theorem voleACT_concurrent_replay_steps_5_to_8 :
    (voleACTOnNet toyCfg (.anon (.inr (.deliverReq 1)))).run raceS3 =
        pure (.anonReply (.inr .ack), raceS4) ∧
      ProbOracleComp.runWith toyNIZKOracle ((voleACTOnNet toyCfg .issuerPollSpend).run raceS4)
          raceN2 = PMF.pure ((.ack, raceS5), raceN3) ∧
      (voleACTOnNet toyCfg (.anon (.inr (.deliverReq 0)))).run raceS5 =
        pure (.anonReply (.inr .ack), raceS6) ∧
      ProbOracleComp.runWith toyNIZKOracle ((voleACTOnNet toyCfg .issuerPollSpend).run raceS6)
          raceN3 = PMF.pure ((.ack, raceS7), raceN4) := by
  have hdr1 : fanonOnBackdoor (.deliverReq 1) raceS3.anon = (.ack, raceAnon2) := rfl
  have h0nm4 : (0 : Fin 3) ∉ raceS4.corrupt := by decide
  have hpk4 : raceS4.issuerPK = some toyPK := rfl
  have hck4 : raceS4.ck = [] := rfl
  have hpoll1 : fanonOnInput (actAnonReqDom toyCfg) (actAnonRepDom toyCfg) 0 .pollReq raceS4.anon =
      (some (.req 1 racePayload), raceS4.anon) := rfl
  have hnc4 : raceS4.seenAnonHandles.contains 1 = false := by decide
  have hctx4 : toyCtx.length ≤ toyCfg.ctxBound raceS4.secParam := by decide
  have hdeb4 : 3 < toyCfg.maxCredit raceS4.secParam := by decide
  have hf4 : raceS4.findSpentRecord toyCtx toyNf0 = none := rfl
  have hnr4 : raceS4.isRejectedSpend toyCtx toyNf0 3 raceCom1 = false := rfl
  have hv0 : fnizkOnInput (actNIZKRel toyCfg.toVOLEACTRelConfig) toyCfg.stmtBound toyCfg.witBound
      toyCfg.proofBound 0 (.verify raceStmt []) raceN2 = (some (.verifyHandle 0), raceN3) := rfl
  have hdr0 : fanonOnBackdoor (.deliverReq 0) raceS5.anon = (.ack, raceAnon3) := rfl
  have h0nm6 : (0 : Fin 3) ∉ raceS6.corrupt := by decide
  have hpk6 : raceS6.issuerPK = some toyPK := rfl
  have hck6 : raceS6.ck = [] := rfl
  have hpoll0 : fanonOnInput (actAnonReqDom toyCfg) (actAnonRepDom toyCfg) 0 .pollReq raceS6.anon =
      (some (.req 0 racePayload), raceS6.anon) := rfl
  have hnc6 : raceS6.seenAnonHandles.contains 0 = false := by decide
  have hctx6 : toyCtx.length ≤ toyCfg.ctxBound raceS6.secParam := by decide
  have hdeb6 : 3 < toyCfg.maxCredit raceS6.secParam := by decide
  have hf6 : raceS6.findSpentRecord toyCtx toyNf0 = none := rfl
  have hnr6 : raceS6.isRejectedSpend toyCtx toyNf0 3 raceCom1 = false := rfl
  have hv1 : fnizkOnInput (actNIZKRel toyCfg.toVOLEACTRelConfig) toyCfg.stmtBound toyCfg.witBound
      toyCfg.proofBound 0 (.verify raceStmt []) raceN3 = (some (.verifyHandle 1), raceN4) := rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [voleACTOnNet, StateT.run, routedPure_inr, hdr1]; rfl
  · simp only [voleACTOnNet, StateT.run, h0nm4, not_false_eq_true, ↓reduceIte, hpk4, hpoll1, hnc4,
      Bool.false_eq_true, spendReqWireDecoder.decode_enc, hctx4, hdeb4, and_self, decide_true,
      hf4, hnr4, hck4, ProbOracleComp.runWith_bind,
      ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure, toyNIZKOracle, hv0, PMF.pure_bind]
    rfl
  · simp only [voleACTOnNet, StateT.run, routedPure_inr, hdr0]; rfl
  · simp only [voleACTOnNet, StateT.run, h0nm6, not_false_eq_true, ↓reduceIte, hpk6, hpoll0, hnc6,
      Bool.false_eq_true, spendReqWireDecoder.decode_enc, hctx6, hdeb6, and_self, decide_true,
      hf6, hnr6, hck6, ProbOracleComp.runWith_bind,
      ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure, toyNIZKOracle, hv1, PMF.pure_bind]
    rfl

private theorem voleACT_concurrent_replay_steps_9_to_14 :
    ProbOracleComp.runWith toyNIZKOracle
        ((voleACTOnNet toyCfg (.issuerFinishVerifySpend 0)).run raceS7) raceN5 =
      PMF.pure ((.ack, raceS8), raceN5) ∧
      ProbOracleComp.runWith toyNIZKOracle
          ((voleACTOnNet toyCfg (.issuerFinishVerifySpend 1)).run raceS8) raceN5 =
        PMF.pure ((.ack, raceS9), raceN5) ∧
      raceS9.nextPendingSpend = some (.pendingSpend 0 toyCtx 3) ∧
      ProbOracleComp.runWith toyNIZKOracle
          ((voleACTOnInput toyCfg 0 (.spendRefund 0 (some 2))).run raceS9) raceN5 =
        PMF.pure ((none, raceS10), raceN5) ∧
      raceS10.nextPendingSpend = none ∧
      (∀ ph ∈ raceS10.issuerSpends, ∀ d, ph.openData? = some d → d.ctx ≠ toyCtx ∨ d.nf ≠ toyNf0) ∧
      (voleACTOnNet toyCfg (.anon (.inr (.deliverReply 0)))).run raceS10 =
        pure (.anonReply (.inr .ack), raceS11) ∧
      (voleACTOnNet toyCfg (.clientFinishSpend 0)).run raceS11 = pure (.ack, raceS12) ∧
      (voleACTOnInput toyCfg 1 (.pollSpend 0)).run raceS12 =
        pure (some (.spendResult (some ⟨1, 2⟩)), raceS12) ∧
      (raceS12.wallets 1).map (fun n => (n.id, n.credit, n.refund)) = [(1, 2, 2)] := by
  have hget7 : raceS7.issuerSpends[0]? =
      some (.verifying 0 ⟨1, toyCtx, toyNf0, 3, raceCom1⟩) := rfl
  have hpv0 : fnizkOnInput (actNIZKRel toyCfg.toVOLEACTRelConfig) toyCfg.stmtBound toyCfg.witBound
      toyCfg.proofBound 0 (.pollVerify 0) raceN5 = (some (.verified true), raceN5) := rfl
  have hf7 : raceS7.findSpentRecord toyCtx toyNf0 = none := rfl
  have hnr7 : raceS7.isRejectedSpend toyCtx toyNf0 3 raceCom1 = false := rfl
  have hhp7 : raceS7.hasPendingNullifier toyCtx toyNf0 = false := by decide
  have hq := voleACTOnNet_issuerFinishVerifySpend_queues_concurrent toyCfg raceS8 1 1
    ⟨0, toyCtx, toyNf0, 3, raceCom1⟩ rfl rfl rfl (by decide)
  have hpv1 : fnizkOnInput (actNIZKRel toyCfg.toVOLEACTRelConfig) toyCfg.stmtBound toyCfg.witBound
      toyCfg.proofBound 0 (.pollVerify 1) raceN5 = (some (.verified true), raceN5) := rfl
  have hget9 : raceS9.issuerSpends[0]? = some (.pending ⟨1, toyCtx, toyNf0, 3, raceCom1⟩) := rfl
  have hf9 : raceS9.findSpentRecord toyCtx toyNf0 = none := rfl
  have hnr9 : raceS9.isRejectedSpend toyCtx toyNf0 3 raceCom1 = false := rfl
  have h2lt9 : 2 < toyCfg.maxCredit raceS9.secParam := by decide
  have hsk9 : raceS9.issuerSK = some [false] := rfl
  have hsigS : ∀ m, toyCfg.sig.sign [false] m = pure m := fun _ => rfl
  have hcan9 : fanonCanSendReply toyCfg 1 (encSpendRepWire (some (2, raceSig1))) raceS9.anon =
      true := by decide
  have hres9 : resolveSpentEntries toyCfg raceRecord
      (fanonOnInput (actAnonReqDom toyCfg) (actAnonRepDom toyCfg) 0
        (.sendReply 1 (encSpendRepWire (some (2, raceSig1)))) raceS9.anon).2
      (raceS9.issuerSpends.set 0 (.decided (some 2))) =
      (raceAnon4, [.decided (some 2), .decided (some 2)]) := rfl
  have hnoOpen : ∀ ph ∈ raceS10.issuerSpends,
      ∀ d, ph.openData? = some d → d.ctx ≠ toyCtx ∨ d.nf ≠ toyNf0 := by
    have h := resolveSpentEntries_no_open_nullifier toyCfg raceRecord
      (fanonOnInput (actAnonReqDom toyCfg) (actAnonRepDom toyCfg) 0
        (.sendReply 1 (encSpendRepWire (some (2, raceSig1)))) raceS9.anon).2
      (raceS9.issuerSpends.set 0 (.decided (some 2)))
    rw [hres9] at h; exact h
  have hdelP : fanonOnBackdoor (.deliverReply 0) raceS10.anon = (.ack, raceAnon5) := rfl
  have hget11 : raceS11.clientSpends[0]? =
      some { client := 1, phase := .awaitReply 0 0 toyCtx 3 toyNf0 2 [] raceCom1 } := rfl
  have hpr0 : fanonOnInput (actAnonReqDom toyCfg) (actAnonRepDom toyCfg) 1 (.pollReply 0)
      raceS11.anon = (some (.reply (encSpendRepWire (some (2, raceSig1)))), raceS11.anon) := rfl
  have h10 : (1 : Fin 3) ≠ 0 := by decide
  have hcs12 : raceS12.clientSpends[0]? =
      some { client := 1, phase := .finalized (some ⟨1, 2⟩) } := rfl
  refine ⟨?_, ?_, rfl, ?_, rfl, hnoOpen, ?_, ?_, ?_, by decide⟩
  · simp only [voleACTOnNet, StateT.run, hget7, ProbOracleComp.runWith_bind,
      ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure, toyNIZKOracle, hpv0,
      PMF.pure_bind, hf7, hnr7, hhp7, Bool.false_eq_true,
      ↓reduceIte]
    rfl
  · rw [hq]
    simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
      ProbOracleComp.runWith_pure, toyNIZKOracle, hpv1, PMF.pure_bind]
    rfl
  · simp only [voleACTOnInput, StateT.run, ↓reduceIte, hget9, hf9, hnr9,
      Bool.false_eq_true, h2lt9, decide_true, hsk9, hsigS,
      ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample, ProbOracleComp.runWith_pure,
      ProbComp.eval_pure, PMF.pure_map, PMF.pure_bind, hcan9, hres9]
    rfl
  · simp only [voleACTOnNet, StateT.run, routedPure_inr, hdelP]; rfl
  · simp only [voleACTOnNet, StateT.run, hget11, hpr0, spendRepWireDecoder.decode_enc, ↓reduceIte]
    rfl
  · simp only [voleACTOnInput, StateT.run, h10, ↓reduceIte, hcs12, beq_self_eq_true]

private abbrev raceRej : RejectedSpend :=
  { ctx := toyCtx, nf := toyNf0, debit := 3, changeCom := raceCom1 }

private abbrev freshChangeCom : List Bool :=
  actCom toyCfg.toVOLEACTRelConfig 0 [] toyNf1 toyCtx 2 []
private abbrev freshWire : SpendReqWire := ⟨toyCtx, toyNf0, 3, freshChangeCom, []⟩
private abbrev freshStmt : List Bool :=
  encActNIZKStmt ([], .spend ⟨toyPK, toyCtx, toyNf0, 3, freshChangeCom⟩)
private def freshN : NIZKState 2 := (toyNIZKIn 0 (.verify freshStmt []) raceN5).2

private theorem toy_step_spendReq (s : VOLEACTState 2) (stN stN' : NIZKState 2)
    (noteId debit hProve : ℕ) (old : VOLEACTNote) (idx : ℕ)
    (hsec : s.secParam = 0) (hck : s.ck = []) (hpk : s.issuerPK = some toyPK)
    (hfind : findVOLEACTNoteIdx (s.wallets 1) noteId toyCtx = some (old, idx))
    (hcan : old.canSpend (toyCfg.maxCredit 0) debit = true)
    (hpr : fnizkOnInput (actNIZKRel toyCfg.toVOLEACTRelConfig) toyCfg.stmtBound toyCfg.witBound
      toyCfg.proofBound 1
      (.prove (encActNIZKStmt ([], .spend ⟨toyPK, toyCtx, old.nf, debit,
          actCom toyCfg.toVOLEACTRelConfig 0 [] toyNf0 toyCtx (old.balance - debit) []⟩))
        (encProofWitness
          (.spend ⟨old.credit, old.opening, old.refund, old.sig, toyNf0, old.balance - debit, []⟩)))
      stN = (some (.proveHandle hProve), stN')) :
    let c' := actCom toyCfg.toVOLEACTRelConfig 0 [] toyNf0 toyCtx (old.balance - debit) []
    let entry : ClientSpendEntry 2 :=
      { client := 1,
        phase := .awaitProof hProve noteId toyCtx debit old.nf toyNf0 (old.balance - debit) [] c' }
    ProbOracleComp.runWith toyNIZKOracle
        ((voleACTOnInput toyCfg 1 (.spendReq noteId toyCtx debit)).run s) stN =
      PMF.pure ((some (.spendId s.clientSpends.length),
        { s with clientSpends := s.clientSpends ++ [entry] }), stN') := by
  have h10 : (1 : Fin 3) ≠ 0 := by decide
  have hctx : toyCtx.length ≤ toyCfg.ctxBound 0 := by decide
  have hnfS : toyCfg.nullifierSample 0 = pure toyNf0 := rfl
  have hopS : toyCfg.com.openSample 0 = pure [] := rfl
  simp only [voleACTOnInput, StateT.run, h10, hsec, hctx, decide_true, ↓reduceIte, hpk, hfind,
    hcan, hnfS, hopS, hck, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample,
    ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure, ProbComp.eval_pure, PMF.pure_map,
    PMF.pure_bind, toyNIZKOracle, hpr]

private theorem toy_step_clientSendSpend (s : VOLEACTState 2) (stN stN' : NIZKState 2)
    (sid hProve noteId debit newC hAnon : ℕ) (oldNf newNf newO newCom : List Bool)
    (anon' : AnonState 2)
    (hget : s.clientSpends[sid]? =
      some { client := 1,
             phase := .awaitProof hProve noteId toyCtx debit oldNf newNf newC newO newCom })
    (hpp : fnizkOnInput (actNIZKRel toyCfg.toVOLEACTRelConfig) toyCfg.stmtBound toyCfg.witBound
      toyCfg.proofBound 1 (.pollProof hProve) stN = (some (.proof []), stN'))
    (hsr : fanonOnInput (actAnonReqDom toyCfg) (actAnonRepDom toyCfg) 1
      (.sendReq (encSpendReqWire ⟨toyCtx, oldNf, debit, newCom, []⟩)) s.anon =
      (some (.handle hAnon), anon')) :
    ProbOracleComp.runWith toyNIZKOracle
        ((voleACTOnNet toyCfg (.clientSendSpend sid)).run s) stN =
      PMF.pure ((.ack,
        { s with
          anon := anon'
          clientSpends := s.clientSpends.set sid
            { client := 1,
              phase := .awaitReply hAnon noteId toyCtx debit newNf newC newO newCom } }),
        stN') := by
  simp only [voleACTOnNet, StateT.run, hget, ProbOracleComp.runWith_bind,
    ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure, toyNIZKOracle, hpp, PMF.pure_bind,
    hsr]

private theorem toy_step_issuerPollSpend_fresh (s : VOLEACTState 2) (stN stN' : NIZKState 2)
    (hAnon hVer : ℕ) (w : SpendReqWire)
    (h0 : (0 : Fin 3) ∉ s.corrupt) (hsec : s.secParam = 0) (hck : s.ck = [])
    (hpk : s.issuerPK = some toyPK)
    (hpoll : fanonOnInput (actAnonReqDom toyCfg) (actAnonRepDom toyCfg) 0 .pollReq s.anon =
      (some (.req hAnon (encSpendReqWire w)), s.anon))
    (hnc : s.seenAnonHandles.contains hAnon = false)
    (hctx : w.ctx.length ≤ toyCfg.ctxBound 0) (hdeb : w.debit < toyCfg.maxCredit 0)
    (hf : s.findSpentRecord w.ctx w.nf = none)
    (hnr : s.isRejectedSpend w.ctx w.nf w.debit w.changeCom = false)
    (hv : fnizkOnInput (actNIZKRel toyCfg.toVOLEACTRelConfig) toyCfg.stmtBound toyCfg.witBound
      toyCfg.proofBound 0
      (.verify (encActNIZKStmt ([], .spend ⟨toyPK, w.ctx, w.nf, w.debit, w.changeCom⟩)) w.proof)
      stN = (some (.verifyHandle hVer), stN')) :
    ProbOracleComp.runWith toyNIZKOracle ((voleACTOnNet toyCfg .issuerPollSpend).run s) stN =
      PMF.pure ((.ack,
        { s with
          seenAnonHandles := hAnon :: s.seenAnonHandles
          issuerSpends :=
            s.issuerSpends ++ [.verifying hVer ⟨hAnon, w.ctx, w.nf, w.debit, w.changeCom⟩] }),
        stN') := by
  simp only [voleACTOnNet, StateT.run, h0, not_false_eq_true, ↓reduceIte, hpk, hpoll, hnc,
    Bool.false_eq_true, spendReqWireDecoder.decode_enc, hsec, hctx, hdeb, and_self, decide_true,
    hf, hnr, hck, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
    ProbOracleComp.runWith_pure, toyNIZKOracle, hv, PMF.pure_bind]

private theorem voleACT_reject_promotion_and_spent_pending_resolution :
    let anonBothNone :=
      (fanonOnInput (actAnonReqDom toyCfg) (actAnonRepDom toyCfg) 0
        (.sendReply 0 (encSpendRepWire none))
        (fanonOnInput (actAnonReqDom toyCfg) (actAnonRepDom toyCfg) 0
          (.sendReply 1 (encSpendRepWire none)) raceS9.anon).2).2
    let sRejDup : VOLEACTState 2 :=
      { raceS9 with
        anon := anonBothNone
        issuerSpends := [.decided none, .decided none]
        rejectedSpends := [raceRej] }
    let sDistinct : VOLEACTState 2 :=
      { raceS9 with
        issuerSpends :=
          [.pending ⟨1, toyCtx, toyNf0, 3, raceCom1⟩,
           .queued ⟨0, toyCtx, toyNf0, 3, freshChangeCom⟩] }
    let sDistinctAfter : VOLEACTState 2 :=
      { sDistinct with
        anon := (fanonOnInput (actAnonReqDom toyCfg) (actAnonRepDom toyCfg) 0
          (.sendReply 1 (encSpendRepWire none)) sDistinct.anon).2
        issuerSpends := [.decided none, .pending ⟨0, toyCtx, toyNf0, 3, freshChangeCom⟩]
        rejectedSpends := [raceRej] }
    (voleACTOnInput toyCfg 0 (.spendRefund 0 none)).run raceS9 = pure (none, sRejDup) ∧
      sRejDup.nextPendingSpend = none ∧
      (∀ ph ∈ sRejDup.issuerSpends, ∀ d, ph.openData? = some d →
        d.ctx ≠ raceRej.ctx ∨ d.nf ≠ raceRej.nf ∨ d.debit ≠ raceRej.debit ∨
          d.changeCom ≠ raceRej.changeCom) ∧
      (voleACTOnInput toyCfg 0 (.spendRefund 0 none)).run sDistinct = pure (none, sDistinctAfter) ∧
      sDistinctAfter.nextPendingSpend = some (.pendingSpend 1 toyCtx 3) ∧
      (let sAlready : VOLEACTState 2 :=
          { raceS9 with
            issuerSpends := [.pending ⟨0, toyCtx, toyNf0, 3, raceCom1⟩]
            spentLedger := [raceRecord] };
        (voleACTOnInput toyCfg 0 (.spendRefund 0 none)).run sAlready =
          pure (none, { sAlready with
            anon := (fanonOnInput (actAnonReqDom toyCfg) (actAnonRepDom toyCfg) 0
              (.sendReply 0 (encSpendRepWire (some (2, raceSig1)))) sAlready.anon).2
            issuerSpends := [.decided (some 2)] })) ∧
      (let sAlreadyRej : VOLEACTState 2 :=
          { raceS9 with
            issuerSpends := [.pending ⟨0, toyCtx, toyNf0, 3, raceCom1⟩]
            rejectedSpends := [raceRej] };
        (voleACTOnInput toyCfg 0 (.spendRefund 0 (some 2))).run sAlreadyRej =
          pure (none, { sAlreadyRej with
            anon := (fanonOnInput (actAnonReqDom toyCfg) (actAnonRepDom toyCfg) 0
              (.sendReply 0 (encSpendRepWire none)) sAlreadyRej.anon).2
            issuerSpends := [.decided none] })) := by
  intro anonBothNone sRejDup sDistinct sDistinctAfter
  have hdup := voleACTOnInput_spendRefund_reject_promotes_queued toyCfg raceS9 0
    ⟨1, toyCtx, toyNf0, 3, raceCom1⟩ rfl (by decide) rfl
  have hresDup : resolveRejectedEntries toyCfg raceRej
      (fanonOnInput (actAnonReqDom toyCfg) (actAnonRepDom toyCfg) 0
        (.sendReply 1 (encSpendRepWire none)) raceS9.anon).2
      (raceS9.issuerSpends.set 0 (.decided none)) =
      (anonBothNone, [.decided none, .decided none]) := rfl
  have hnoOpen : ∀ ph ∈ sRejDup.issuerSpends, ∀ d, ph.openData? = some d →
      d.ctx ≠ raceRej.ctx ∨ d.nf ≠ raceRej.nf ∨ d.debit ≠ raceRej.debit ∨
        d.changeCom ≠ raceRej.changeCom := by
    have h := resolveRejectedEntries_no_open_rejected toyCfg raceRej
      (fanonOnInput (actAnonReqDom toyCfg) (actAnonRepDom toyCfg) 0
        (.sendReply 1 (encSpendRepWire none)) raceS9.anon).2
      (raceS9.issuerSpends.set 0 (.decided none))
    rw [hresDup] at h; exact h
  have hdist := voleACTOnInput_spendRefund_reject_promotes_queued toyCfg sDistinct 0
    ⟨1, toyCtx, toyNf0, 3, raceCom1⟩ rfl (by decide) rfl
  have hresDist : resolveRejectedEntries toyCfg raceRej
      (fanonOnInput (actAnonReqDom toyCfg) (actAnonRepDom toyCfg) 0
        (.sendReply 1 (encSpendRepWire none)) sDistinct.anon).2
      (sDistinct.issuerSpends.set 0 (.decided none)) =
      ((fanonOnInput (actAnonReqDom toyCfg) (actAnonRepDom toyCfg) 0
          (.sendReply 1 (encSpendRepWire none)) sDistinct.anon).2,
        [.decided none, .queued ⟨0, toyCtx, toyNf0, 3, freshChangeCom⟩]) := rfl
  have hrepA : spentReplyFor raceRecord 3 raceCom1 = some (2, raceSig1) := rfl
  refine ⟨?_, rfl, hnoOpen, ?_, rfl, ?_, ?_⟩
  · dsimp only at hdup
    rw [hresDup] at hdup
    exact hdup
  · dsimp only at hdist
    rw [hresDist] at hdist
    exact hdist
  · intro sAlready
    have hsp := voleACTOnInput_spendRefund_resolves_spent toyCfg sAlready 0
      ⟨0, toyCtx, toyNf0, 3, raceCom1⟩ none rfl (record := raceRecord) rfl
    simpa only [hrepA, Option.map_some, sAlready, List.set_cons_zero] using hsp
  · intro sAlreadyRej
    simp only [voleACTOnInput, StateT.run, ↓reduceIte,
      show sAlreadyRej.issuerSpends[0]? = some (.pending ⟨0, toyCtx, toyNf0, 3, raceCom1⟩) from rfl,
      show sAlreadyRej.findSpentRecord toyCtx toyNf0 = none from rfl,
      show sAlreadyRej.isRejectedSpend toyCtx toyNf0 3 raceCom1 = true by decide]
    rfl

private abbrev retryCom : List Bool :=
  actCom toyCfg.toVOLEACTRelConfig 0 [] toyNf0 toyCtx 3 []
private abbrev retrySig : List Bool := Conservation.wordTag retryCom 2
private abbrev retryWire : SpendReqWire := ⟨toyCtx, toyNf0, 2, retryCom, []⟩
private abbrev retryPayload : List Bool := encSpendReqWire retryWire
private abbrev retryStmt : List Bool :=
  encActNIZKStmt ([], .spend ⟨toyPK, toyCtx, toyNf0, 2, retryCom⟩)
private abbrev retryWit : List Bool :=
  encProofWitness (.spend ⟨5, [], 0, raceSig0, toyNf0, 3, []⟩)
private abbrev retryRecord : SpentRecord :=
  { ctx := toyCtx, nf := toyNf0, debit := 2, changeCom := retryCom, refund := 2, sig := retrySig }

private def rejAnon0 : AnonState 2 :=
  { secParam := 0, entries := [{ client := 1, req := racePayload, reqDelivered := true }] }
private def rejAnon1 : AnonState 2 :=
  (fanonOnInput (actAnonReqDom toyCfg) (actAnonRepDom toyCfg) 0
    (.sendReply 0 (encSpendRepWire none)) rejAnon0).2
private def rejAnon2 : AnonState 2 :=
  (fanonOnBackdoor (.deliverReply 0) rejAnon1).2
private def rejAnon3 : AnonState 2 :=
  (fanonOnInput (actAnonReqDom toyCfg) (actAnonRepDom toyCfg) 2
    (.sendReq racePayload) rejAnon2).2
private def rejAnon4 : AnonState 2 :=
  (fanonOnBackdoor (.deliverReq 1) rejAnon3).2
private def rejAnon5 : AnonState 2 :=
  (fanonOnInput (actAnonReqDom toyCfg) (actAnonRepDom toyCfg) 0
    (.sendReply 1 (encSpendRepWire none)) rejAnon4).2

private def rejS0 : VOLEACTState 2 :=
  { raceS0 with
    anon := rejAnon0
    clientSpends := [{ client := 1, phase := .awaitReply 0 0 toyCtx 3 toyNf0 2 [] raceCom1 }]
    issuerSpends := [.pending ⟨0, toyCtx, toyNf0, 3, raceCom1⟩]
    seenAnonHandles := [0] }
private def rejS1 : VOLEACTState 2 :=
  { rejS0 with anon := rejAnon1, issuerSpends := [.decided none], rejectedSpends := [raceRej] }
private def rejS2 : VOLEACTState 2 := { rejS1 with anon := rejAnon2 }
private def rejS3 : VOLEACTState 2 :=
  settleClientSpend toyCfg rejS2 0 1 0 toyCtx toyNf0 2 [] raceCom1 none
private def rejS4 : VOLEACTState 2 := { rejS3 with anon := rejAnon3 }
private def rejS5 : VOLEACTState 2 := { rejS3 with anon := rejAnon4 }
private def rejS6 : VOLEACTState 2 :=
  { rejS5 with anon := rejAnon5, seenAnonHandles := [1, 0] }

/-- Negative/boundary regression: post-rejection replay by a zero-balance corrupt client is
rejected immediately in `issuerPollSpend` and `issuerFinishVerifySpend`, while a same-debit request
with a fresh change commitment remains admissible. -/
theorem voleACT_postRejection_replay_rejected :
    let sVerRej : VOLEACTState 2 :=
      { rejS5 with issuerSpends := [.decided none, .verifying 0 ⟨1, toyCtx, toyNf0, 3, raceCom1⟩] }
    let sVerRejAfter : VOLEACTState 2 :=
      { rejS5 with anon := rejAnon5, issuerSpends := [.decided none, .decided none] }
    let sFreshPoll : VOLEACTState 2 :=
      { rejS6 with
        anon :=
          { secParam := 0
            entries := rejAnon5.entries ++
              [{ client := 1, req := encSpendReqWire freshWire, reqDelivered := true }] } }
    let sFreshPollAfter : VOLEACTState 2 :=
      { sFreshPoll with
        seenAnonHandles := [2, 1, 0]
        issuerSpends := [.decided none, .verifying 2 ⟨2, toyCtx, toyNf0, 3, freshChangeCom⟩] }
    (voleACTOnInput toyCfg 0 (.spendRefund 0 none)).run rejS0 = pure (none, rejS1) ∧
      (voleACTOnNet toyCfg (.anon (.inr (.deliverReply 0)))).run rejS1 =
        pure (.anonReply (.inr .ack), rejS2) ∧
      (voleACTOnNet toyCfg (.clientFinishSpend 0)).run rejS2 = pure (.ack, rejS3) ∧
      (voleACTOnInput toyCfg 1 (.pollSpend 0)).run rejS3 = pure (some (.spendResult none), rejS3) ∧
      rejS3.wallets 1 = [raceNote0] ∧
      (voleACTOnNet toyCfg (.anon (.inl (2, .sendReq racePayload)))).run rejS3 =
        pure (.anonReply (.inl (some (.handle 1))), rejS4) ∧
      (voleACTOnNet toyCfg (.anon (.inr (.deliverReq 1)))).run rejS4 =
        pure (.anonReply (.inr .ack), rejS5) ∧
      (voleACTOnNet toyCfg .issuerPollSpend).run rejS5 = pure (.ack, rejS6) ∧
      rejS6.nextPendingSpend = none ∧
      rejS6.anon.entries[1]?.bind (·.reply) = some (encSpendRepWire none) ∧
      ProbOracleComp.runWith toyNIZKOracle
          ((voleACTOnNet toyCfg (.issuerFinishVerifySpend 1)).run sVerRej) raceN5 =
        PMF.pure ((.ack, sVerRejAfter), raceN5) ∧
      ProbOracleComp.runWith toyNIZKOracle
          ((voleACTOnNet toyCfg .issuerPollSpend).run sFreshPoll) raceN5 =
        PMF.pure ((.ack, sFreshPollAfter), freshN) := by
  intro sVerRej sVerRejAfter sFreshPoll sFreshPollAfter
  have hrej0 := voleACTOnInput_spendRefund_reject_promotes_queued toyCfg rejS0 0
    ⟨0, toyCtx, toyNf0, 3, raceCom1⟩ rfl (by decide) rfl
  have hres0 : resolveRejectedEntries toyCfg raceRej
      (fanonOnInput (actAnonReqDom toyCfg) (actAnonRepDom toyCfg) 0
        (.sendReply 0 (encSpendRepWire none)) rejS0.anon).2
      (rejS0.issuerSpends.set 0 (.decided none)) = (rejAnon1, [.decided none]) := rfl
  have hfin2 : (voleACTOnNet toyCfg (.clientFinishSpend 0)).run rejS2 = pure (.ack, rejS3) := by
    have hget2 : rejS2.clientSpends[0]? =
        some { client := 1, phase := .awaitReply 0 0 toyCtx 3 toyNf0 2 [] raceCom1 } := rfl
    have hpr0 : fanonOnInput (actAnonReqDom toyCfg) (actAnonRepDom toyCfg) 1 (.pollReply 0)
        rejS2.anon = (some (.reply (encSpendRepWire none)), rejS2.anon) := rfl
    simp only [voleACTOnNet, StateT.run, hget2, hpr0, spendRepWireDecoder.decode_enc, ↓reduceIte]
    rfl
  have hpollSp3 : (voleACTOnInput toyCfg 1 (.pollSpend 0)).run rejS3 =
      pure (some (.spendResult none), rejS3) := by
    have h10 : (1 : Fin 3) ≠ 0 := by decide
    have hcs3 : rejS3.clientSpends[0]? = some { client := 1, phase := .finalized none } := rfl
    simp only [voleACTOnInput, StateT.run, h10, ↓reduceIte, hcs3, beq_self_eq_true]
  have hpollRej : (voleACTOnNet toyCfg .issuerPollSpend).run rejS5 = pure (.ack, rejS6) :=
    voleACTOnNet_issuerPollSpend_rejected toyCfg rejS5 (by decide) rfl (hAnon := 1) (w := raceWire)
      rfl (by decide) (by decide) (by decide) rfl (by decide)
  have hpv0 : fnizkOnInput (actNIZKRel toyCfg.toVOLEACTRelConfig) toyCfg.stmtBound toyCfg.witBound
      toyCfg.proofBound 0 (.pollVerify 0) raceN5 = (some (.verified true), raceN5) := rfl
  refine ⟨by dsimp only at hrej0; rw [hres0] at hrej0; exact hrej0,
    rfl, hfin2, hpollSp3, rfl,
    by simp only [voleACTOnNet, StateT.run, routedPure_inl,
      show (2 : Fin 3) ∈ rejS3.corrupt by decide, ↓reduceIte]; rfl,
    rfl, hpollRej, rfl, rfl, ?_, ?_⟩
  · simp only [voleACTOnNet, StateT.run, sVerRej, List.getElem?_cons_succ, List.getElem?_cons_zero,
      ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure,
      toyNIZKOracle, hpv0, PMF.pure_bind]
    rfl
  · exact toy_step_issuerPollSpend_fresh sFreshPoll raceN5 freshN 2 2 freshWire
      (by decide) rfl rfl rfl rfl (by decide) (by decide) (by decide) rfl (by decide) rfl

private def retryN1 : NIZKState 2 :=
  (toyNIZKIn 1 (.prove retryStmt retryWit) raceN5).2
private def retryN2 : NIZKState 2 := toyNIZKBack (.deliverProof 1 []) retryN1
private def retryN3 : NIZKState 2 := (toyNIZKIn 0 (.verify retryStmt []) retryN2).2
private def retryN4 : NIZKState 2 := toyNIZKBack (.deliverVerify 2 none) retryN3

private def retryAnon0 : AnonState 2 :=
  (fanonOnInput (actAnonReqDom toyCfg) (actAnonRepDom toyCfg) 1
    (.sendReq retryPayload) rejAnon5).2
private def retryAnon1 : AnonState 2 := (fanonOnBackdoor (.deliverReq 2) retryAnon0).2
private def retryAnon2 : AnonState 2 :=
  (fanonOnInput (actAnonReqDom toyCfg) (actAnonRepDom toyCfg) 0
    (.sendReply 2 (encSpendRepWire (some (2, retrySig)))) retryAnon1).2
private def retryAnon3 : AnonState 2 := (fanonOnBackdoor (.deliverReply 2) retryAnon2).2

private def retryS1 : VOLEACTState 2 :=
  { rejS6 with
    clientSpends := rejS6.clientSpends ++
      [{ client := 1, phase := .awaitProof 1 0 toyCtx 2 toyNf0 toyNf0 3 [] retryCom }] }
private def retryS2 : VOLEACTState 2 :=
  { retryS1 with
    anon := retryAnon0
    clientSpends := retryS1.clientSpends.set 1
      { client := 1, phase := .awaitReply 2 0 toyCtx 2 toyNf0 3 [] retryCom } }
private def retryS3 : VOLEACTState 2 := { retryS2 with anon := retryAnon1 }
private def retryS4 : VOLEACTState 2 :=
  { retryS3 with
    seenAnonHandles := [2, 1, 0]
    issuerSpends := [.decided none, .verifying 2 ⟨2, toyCtx, toyNf0, 2, retryCom⟩] }
private def retryS5 : VOLEACTState 2 :=
  { retryS4 with issuerSpends := [.decided none, .pending ⟨2, toyCtx, toyNf0, 2, retryCom⟩] }
private def retryS6 : VOLEACTState 2 :=
  { retryS5 with
    anon := retryAnon2
    issuerSpends := [.decided none, .decided (some 2)]
    spentLedger := [retryRecord] }
private def retryS7 : VOLEACTState 2 := { retryS6 with anon := retryAnon3 }
private def retryS8 : VOLEACTState 2 :=
  settleClientSpend toyCfg retryS7 1 1 0 toyCtx toyNf0 3 [] retryCom (some (2, retrySig))

/-- Positive regression: after issuer rejection and corrupt replay suppression, the honest client
retains its old note and completes a fresh retry through settlement. -/
theorem voleACT_postRejection_honest_fresh_retry_succeeds :
    ProbOracleComp.runWith toyNIZKOracle
        ((voleACTOnInput toyCfg 1 (.spendReq 0 toyCtx 2)).run rejS6) raceN5 =
      PMF.pure ((some (.spendId 1), retryS1), retryN1) ∧
      ProbOracleComp.runWith toyNIZKOracle
          ((voleACTOnNet toyCfg (.clientSendSpend 1)).run retryS1) retryN2 =
        PMF.pure ((.ack, retryS2), retryN2) ∧
      ProbOracleComp.runWith toyNIZKOracle
          ((voleACTOnNet toyCfg .issuerPollSpend).run retryS3) retryN2 =
        PMF.pure ((.ack, retryS4), retryN3) ∧
      ProbOracleComp.runWith toyNIZKOracle
          ((voleACTOnNet toyCfg (.issuerFinishVerifySpend 1)).run retryS4) retryN4 =
        PMF.pure ((.ack, retryS5), retryN4) ∧
      retryS5.nextPendingSpend = some (.pendingSpend 1 toyCtx 2) ∧
      ProbOracleComp.runWith toyNIZKOracle
          ((voleACTOnInput toyCfg 0 (.spendRefund 1 (some 2))).run retryS5) retryN4 =
        PMF.pure ((none, retryS6), retryN4) ∧
      (voleACTOnNet toyCfg (.clientFinishSpend 1)).run retryS7 = pure (.ack, retryS8) ∧
      (voleACTOnInput toyCfg 1 (.pollSpend 1)).run retryS8 =
        pure (some (.spendResult (some ⟨3, 2⟩)), retryS8) ∧
      (retryS8.wallets 1).map (fun n => (n.id, n.credit, n.refund)) = [(3, 3, 2)] := by
  have hpv : fnizkOnInput (actNIZKRel toyCfg.toVOLEACTRelConfig) toyCfg.stmtBound toyCfg.witBound
      toyCfg.proofBound 0 (.pollVerify 2) retryN4 = (some (.verified true), retryN4) := rfl
  have hsigS : ∀ m, toyCfg.sig.sign [false] m = pure m := fun _ => rfl
  refine ⟨toy_step_spendReq rejS6 raceN5 retryN1 0 2 1 raceNote0 0 rfl rfl rfl rfl (by decide) rfl,
    toy_step_clientSendSpend retryS1 retryN2 retryN2 1 1 0 2 3 2 toyNf0 toyNf0 [] retryCom
      retryAnon0 rfl rfl rfl,
    toy_step_issuerPollSpend_fresh retryS3 retryN2 retryN3 2 2 retryWire
      (by decide) rfl rfl rfl rfl (by decide) (by decide) (by decide) rfl (by decide) rfl,
    ?_, rfl, ?_, ?_, ?_, by decide⟩
  · simp only [voleACTOnNet, StateT.run, show retryS4.issuerSpends[1]? =
        some (.verifying 2 ⟨2, toyCtx, toyNf0, 2, retryCom⟩) from rfl,
      ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure,
      toyNIZKOracle, hpv, PMF.pure_bind, show retryS4.findSpentRecord toyCtx toyNf0 = none from rfl,
      show retryS4.isRejectedSpend toyCtx toyNf0 2 retryCom = false by decide,
      show retryS4.hasPendingNullifier toyCtx toyNf0 = false by decide, Bool.false_eq_true,
      ↓reduceIte]
    rfl
  · simp only [voleACTOnInput, StateT.run, ↓reduceIte, show retryS5.issuerSpends[1]? =
        some (.pending ⟨2, toyCtx, toyNf0, 2, retryCom⟩) from rfl,
      show retryS5.findSpentRecord toyCtx toyNf0 = none from rfl,
      show retryS5.isRejectedSpend toyCtx toyNf0 2 retryCom = false by decide, Bool.false_eq_true,
      show retryS5.secParam = 0 from rfl, show 2 < toyCfg.maxCredit 0 by decide, decide_true,
      show retryS5.issuerSK = some [false] from rfl, hsigS, ProbOracleComp.runWith_bind,
      ProbOracleComp.runWith_sample, ProbOracleComp.runWith_pure, ProbComp.eval_pure, PMF.pure_map,
      PMF.pure_bind,
      show fanonCanSendReply toyCfg 2 (encSpendRepWire (some (2, retrySig))) retryS5.anon = true
        by decide,
      show resolveSpentEntries toyCfg retryRecord
        (fanonOnInput (actAnonReqDom toyCfg) (actAnonRepDom toyCfg) 0
          (.sendReply 2 (encSpendRepWire (some (2, retrySig)))) retryS5.anon).2
        (retryS5.issuerSpends.set 1 (.decided (some 2))) =
        (retryAnon2, [.decided none, .decided (some 2)]) from rfl]
    rfl
  · simp only [voleACTOnNet, StateT.run, show retryS7.clientSpends[1]? =
        some { client := 1, phase := .awaitReply 2 0 toyCtx 2 toyNf0 3 [] retryCom } from rfl,
      show fanonOnInput (actAnonReqDom toyCfg) (actAnonRepDom toyCfg) 1 (.pollReply 2)
        retryS7.anon = (some (.reply (encSpendRepWire (some (2, retrySig)))), retryS7.anon)
        from rfl,
      spendRepWireDecoder.decode_enc, ↓reduceIte]
    rfl
  · simp only [voleACTOnInput, StateT.run, show (1 : Fin 3) ≠ 0 by decide, ↓reduceIte,
      show retryS8.clientSpends[1]? =
        some { client := 1, phase := .finalized (some ⟨3, 2⟩) } from rfl,
      beq_self_eq_true]

private abbrev linkCom2 : List Bool :=
  actCom toyCfg.toVOLEACTRelConfig 0 [] toyNf1 toyCtx 5 []
private abbrev linkNote2 : VOLEACTNote :=
  { id := 2, nf := toyNf1, ctx := toyCtx, credit := 5, refund := 0, opening := [],
    com := linkCom2, sig := Conservation.wordTag linkCom2 0 }
private abbrev linkOtherStmt : List Bool :=
  encActNIZKStmt ([], .spend ⟨toyPK, toyCtx, toyNf1, 2, retryCom⟩)
private abbrev linkOtherWit : List Bool :=
  encProofWitness (.spend ⟨5, [], 0, Conservation.wordTag linkCom2 0, toyNf0, 3, []⟩)
private abbrev linkOtherPayload : List Bool :=
  encSpendReqWire ⟨toyCtx, toyNf1, 2, retryCom, []⟩

private def decodeSpendStmtNf (stmtW : List Bool) : Option (List Bool) :=
  match (actNIZKStmtDecoder.decode stmtW).2 with
  | .spend st => some st.nf
  | .issue _ => none

/-- Linkability boundary witness: a post-rejection retry on note `0` re-emits the identical
nullifier `toyNf0` on `fnizk` and `fanon` polls, whereas spending distinct note `2` emits
`toyNf1 ≠ toyNf0`. -/
theorem voleACT_nullifier_retry_linkability_boundary_witness :
    let sPostRej : VOLEACTState 2 :=
      { rejS3 with wallets := Function.update (fun _ => []) 1 [raceNote0, linkNote2] }
    let sRetry1 : VOLEACTState 2 :=
      { sPostRej with
        clientSpends := sPostRej.clientSpends ++
          [{ client := 1, phase := .awaitProof 1 0 toyCtx 2 toyNf0 toyNf0 3 [] retryCom }] }
    let nRetry1 : NIZKState 2 := (toyNIZKIn 1 (.prove retryStmt retryWit) raceN2).2
    let nRetry2 : NIZKState 2 := toyNIZKBack (.deliverProof 1 []) nRetry1
    let sRetry2 : VOLEACTState 2 :=
      { sRetry1 with
        anon := (fanonOnInput (actAnonReqDom toyCfg) (actAnonRepDom toyCfg) 1
          (.sendReq retryPayload) sRetry1.anon).2
        clientSpends := sRetry1.clientSpends.set 1
          { client := 1, phase := .awaitReply 1 0 toyCtx 2 toyNf0 3 [] retryCom } }
    let sOther1 : VOLEACTState 2 :=
      { sPostRej with
        clientSpends := sPostRej.clientSpends ++
          [{ client := 1, phase := .awaitProof 1 2 toyCtx 2 toyNf1 toyNf0 3 [] retryCom }] }
    let nOther1 : NIZKState 2 := (toyNIZKIn 1 (.prove linkOtherStmt linkOtherWit) raceN2).2
    let nOther2 : NIZKState 2 := toyNIZKBack (.deliverProof 1 []) nOther1
    let sOther2 : VOLEACTState 2 :=
      { sOther1 with
        anon := (fanonOnInput (actAnonReqDom toyCfg) (actAnonRepDom toyCfg) 1
          (.sendReq linkOtherPayload) sOther1.anon).2
        clientSpends := sOther1.clientSpends.set 1
          { client := 1, phase := .awaitReply 1 2 toyCtx 2 toyNf0 3 [] retryCom } }
    -- Negative witness: post-rejection retry on note `0` re-emits the identical `toyNf0`
    -- on both `fnizk` `.poll` and `fanon` `.poll`.
    (fnizkOnBackdoor (actNIZKRel toyCfg.toVOLEACTRelConfig) toyCfg.witBound toyCfg.proofBound
        .poll raceN1).1 = .pending [(0, raceStmt)] [] ∧
      ProbOracleComp.runWith toyNIZKOracle
          ((voleACTOnInput toyCfg 1 (.spendReq 0 toyCtx 2)).run sPostRej) raceN2 =
        PMF.pure ((some (.spendId 1), sRetry1), nRetry1) ∧
      (fnizkOnBackdoor (actNIZKRel toyCfg.toVOLEACTRelConfig) toyCfg.witBound toyCfg.proofBound
          .poll nRetry1).1 = .pending [(1, retryStmt)] [] ∧
      decodeSpendStmtNf raceStmt = some toyNf0 ∧
      decodeSpendStmtNf retryStmt = some toyNf0 ∧
      ProbOracleComp.runWith toyNIZKOracle
          ((voleACTOnNet toyCfg (.clientSendSpend 1)).run sRetry1) nRetry2 =
        PMF.pure ((.ack, sRetry2), nRetry2) ∧
      (fanonOnBackdoor .poll sRetry2.anon).1 = .snapshot [(1, retryPayload)] [] ∧
      (spendReqWireDecoder.decode racePayload).nf =
        (spendReqWireDecoder.decode retryPayload).nf ∧
    -- Positive contrast witness: spending distinct-nullifier note `2` emits `toyNf1 ≠ toyNf0`.
      ProbOracleComp.runWith toyNIZKOracle
          ((voleACTOnInput toyCfg 1 (.spendReq 2 toyCtx 2)).run sPostRej) raceN2 =
        PMF.pure ((some (.spendId 1), sOther1), nOther1) ∧
      (fnizkOnBackdoor (actNIZKRel toyCfg.toVOLEACTRelConfig) toyCfg.witBound toyCfg.proofBound
          .poll nOther1).1 = .pending [(1, linkOtherStmt)] [] ∧
      decodeSpendStmtNf linkOtherStmt = some toyNf1 ∧
      ProbOracleComp.runWith toyNIZKOracle
          ((voleACTOnNet toyCfg (.clientSendSpend 1)).run sOther1) nOther2 =
        PMF.pure ((.ack, sOther2), nOther2) ∧
      (fanonOnBackdoor .poll sOther2.anon).1 = .snapshot [(1, linkOtherPayload)] [] ∧
      (spendReqWireDecoder.decode linkOtherPayload).nf ≠
        (spendReqWireDecoder.decode racePayload).nf := by
  intro sPostRej sRetry1 nRetry1 nRetry2 sRetry2 sOther1 nOther1 nOther2 sOther2
  exact ⟨rfl,
    toy_step_spendReq sPostRej raceN2 nRetry1 0 2 1 raceNote0 0 rfl rfl rfl rfl (by decide) rfl,
    rfl, by decide, by decide,
    toy_step_clientSendSpend sRetry1 nRetry2 nRetry2 1 1 0 2 3 1 toyNf0 toyNf0 [] retryCom
      sRetry2.anon rfl rfl rfl,
    rfl, by decide,
    toy_step_spendReq sPostRej raceN2 nOther1 2 2 1 linkNote2 1 rfl rfl rfl rfl (by decide) rfl,
    rfl, by decide,
    toy_step_clientSendSpend sOther1 nOther2 nOther2 1 1 2 2 3 1 toyNf1 toyNf0 [] retryCom
      sOther2.anon rfl rfl rfl,
    rfl, by decide⟩

section

open scoped NNReal

/-! ### 6. Concrete `(V4)` soundness non-vacuity, spend-order anonymity, and UC separations -/

example :
    let s : VOLEACTState 2 :=
      { secParam := 0, corrupt := ∅, ck := [], issuerPK := some toyPK, issuerSK := some [false],
        anon := { secParam := 0 },
        issuerSpends :=
          [.pending { hAnon := 0, ctx := toyCtx, nf := [], debit := 2, changeCom := [] }] }
    s.nextPendingSpend = some (.pendingSpend 0 toyCtx 2) ∧
      ¬ VOLEACTSpendAuthorized toyCfg 0 s s.nextPendingSpend := by
  intro s
  have h : s.nextPendingSpend = some (.pendingSpend 0 toyCtx 2) := rfl
  refine ⟨h, ?_⟩
  rw [h]
  rintro ⟨pk, d, hpk, hget, hctx, hdeb, _, _, w, _, hrel⟩
  simp only [s, Option.some.injEq, List.getElem?_cons_zero] at hpk hget
  subst hpk
  rcases IssuerSpendPhase.pending.inj hget with rfl
  dsimp only [s] at hrel
  obtain ⟨ck', stmt, wit, hstmt, -, hval⟩ := (actNIZKRel_eq_true_iff _ _ _ _).mp hrel
  have hdec := congrArg actNIZKStmtDecoder.decode hstmt
  simp only [actNIZKStmtDecoder.decode_enc, Prod.mk.injEq] at hdec
  rcases hdec with ⟨rfl, rfl⟩
  cases wit with
  | issue _ => cases hval
  | spend w' =>
    have hcom := ((actNIZKRel_spend_iff _ _ _ _ _ _ _ _ _).mp
      ((actNIZKRel_eq_true_iff _ _ _ _).mpr ⟨[], _, .spend w', rfl, rfl, hval⟩)).2.1
    have henc : commitMsgDecoder.decode (actCom toyCfg.toVOLEACTRelConfig 0 []
        w'.nfPrime toyCtx w'.tPrime w'.rPrime) =
        commitMsgDecoder.decode ([] : List Bool) := by rw [hcom]
    simp only [actCom, echoCom, toyCfg, commitMsgDecoder.decode_enc] at henc
    have hne : toyCtx = (commitMsgDecoder.decode []).ctx := congrArg CommitMsg.ctx henc
    exact absurd (hne.trans (by decide : (commitMsgDecoder.decode []).ctx = [])) (by decide)

example (z : List Bool) :
    let twoClientState : ACTState 2 :=
      { secParam := 0, corrupt := ∅, totalGranted := 10, totalSpent := 0,
        notes :=
          [{ id := 0, owner := some 1, credit := 5, refund := 0, ctx := toyCtx },
           { id := 1, owner := some 2, credit := 5, refund := 0, ctx := toyCtx }] }
    let twoClientPollProg : ℕ → List Bool → ProbOracleComp (execSpec 3 ACTInput (ACTOutput 2)
        (RoutedNetQ 3 ACTInput ACTBackQ) (RoutedNetR (ACTOutput 2) (ACTBackR 2))) Bool :=
      fun _ _ => do
        let out ← queryParty (0 : Fin 3) .pollPendingSpend
        match out with
        | some (.pendingSpend sid ctx debit) => return decide (sid = 0 ∧ ctx = toyCtx ∧ debit = 2)
        | _ => return false
    factSpendOrderGame (fun _ => 16) (fun _ => 8) ∅ twoClientState 1 2 0 1 toyCtx 2 false z
        twoClientPollProg 0 = PMF.pure true ∧
      Game.advantage
        (factSpendOrderGame (fun _ => 16) (fun _ => 8) ∅ twoClientState 1 2 0 1 toyCtx 2 false z
          twoClientPollProg 0)
        (factSpendOrderGame (fun _ => 16) (fun _ => 8) ∅ twoClientState 1 2 0 1 toyCtx 2 true z
          twoClientPollProg 0) = 0 := by
  intro twoClientState twoClientPollProg
  refine ⟨?_, ?_⟩
  · dsimp only [factSpendOrderGame, twoClientPollProg]
    simp only [Bool.false_eq_true, ↓reduceIte]
    erw [runFrom_fact_queryParty_bind _ _ _ (Finset.notMem_empty 1)]
    erw [runFrom_fact_queryParty_bind _ _ _ (Finset.notMem_empty 2)]
    erw [runFrom_fact_queryParty_bind _ _ _ (Finset.notMem_empty 0)]
    rfl
  · let Within : ℕ → Unit → (ℕ → List Bool → ProbOracleComp (execSpec 3 ACTInput (ACTOutput 2)
        (RoutedNetQ 3 ACTInput ACTBackQ) (RoutedNetR (ACTOutput 2) (ACTBackR 2))) Bool) → Prop :=
      fun κ' _ P =>
        OracleComp.QueriesSatisfy (Sum.elim (fun _ => True) FactPollSpendOnly) (P κ' z)
    have hind := fact_spendOrderSwap_indistinguishableWithin (fun _ => 16) (fun _ => 8)
      ∅ twoClientState 1 2 0 1 toyCtx 2 z Within (fun _ _ _ hw => hw) (fun _ h => nomatch h)
    have hwithin : Within 0 () twoClientPollProg := by
      refine OracleComp.QueriesSatisfy.bind (OracleComp.QueriesSatisfy.query (by trivial))
        fun out => ?_
      cases out with
      | none => exact OracleComp.QueriesSatisfy.pure _
      | some o => cases o <;> exact OracleComp.QueriesSatisfy.pure _
    exact le_antisymm (hind 0 () twoClientPollProg hwithin) bot_le

example
    (S : Adversary 3
      (RoutedNetQ 3 ACTInput (ACTFullNetQ 2)) (RoutedNetR (ACTOutput 2) (ACTFullNetR 2))
      (RoutedNetQ 3 ACTInput ACTBackQ) (RoutedNetR (ACTOutput 2) (ACTBackR 2))) :
    ¬ Game.IndistinguishableWithin
      (ucDummyGame (voleACTProtocol toyCfg 2))
      (ucGame (fact 2 toyCfg.maxCredit toyCfg.ctxBound).toProtocol S)
      ucWithinCalls (fun _ _ => (2⁻¹ : ℝ≥0)) :=
  not_voleACT_fact_immediateIssue_indistinguishableWithin_lt toyCfg (n := 2) (κ := 0)
    ucWithinCalls 2 S ∅ (Finset.notMem_empty 0) (client := 1) (by decide)
    (Finset.notMem_empty 1) (ctx := toyCtx) (amt := 3) (by decide) (by decide) (by decide) []
    (actImmediateIssueEnv_withinCalls 2 1 toyCtx 3 ∅ [] 0) (inv_lt_one_of_one_lt₀ one_lt_two)

example
    (S : Adversary 3
      (RoutedNetQ 3 ACTInput (ACTFullNetQ 2)) (RoutedNetR (ACTOutput 2) (ACTFullNetR 2))
      (RoutedNetQ 3 ACTInput ACTBackQ) (RoutedNetR (ACTOutput 2) (ACTBackR 2))) :
    let smallStmtCfg : VOLEACTConfig := { toyCfg with stmtBound := fun _ => 0 }
    ¬ Game.IndistinguishableWithin
      (ucDummyGame (voleACTProtocol smallStmtCfg 2))
      (ucGame (fact 2 smallStmtCfg.maxCredit smallStmtCfg.ctxBound).toProtocol S)
      ucWithinCalls (fun _ _ => (2⁻¹ : ℝ≥0)) :=
  not_voleACT_fact_stmtBound_indistinguishableWithin_lt { toyCfg with stmtBound := fun _ => 0 }
    (n := 2) (κ := 0) ucWithinCalls 1 S ∅ (client := 1) (by decide) (Finset.notMem_empty 1)
    (ctx := toyCtx) (amt := 1) (by decide) (by decide) (by decide)
    (fun ck hck nf hnf r hr => by
      dsimp only [toyCfg, echoCom] at hck hnf hr
      supp_cases hck
      supp_cases hnf
      supp_cases hr
      decide)
    [] (actIssueAckEnv_withinCalls 2 1 toyCtx 1 ∅ [] 0) (inv_lt_one_of_one_lt₀ one_lt_two)

end

end CslibFrontierTests.Crypto.UCVOLEACTProtocol

/-!
## Executable Relation Boundary Tests for VOLE-ACT (`actNIZKRel`)

Strict private `module` test suite exercising
`CslibFrontier/Crypto/Protocols/UC/Constructions/AnonymousCreditToken/Relation.lean`:

1. **Issuance relation boundaries (`actNIZKRel_issue_valid_and_boundaries`)**: accepts valid
   `amt = 5 < 16`, and rejects `amt = 0`, `amt = 16`, mismatched commitments (empty commitment and
   canonical `amt = 13` encoding `validStmt ++ [true]`), and a genuinely non-canonical encoding
   (`validStmt ++ [false]`, whose trailing `false` decodes to the same valid `amt = 5` statement
   while re-encoding differently).
2. **Spend `(V1)`–`(V4)` boundaries (`actNIZKRel_spend_valid_and_v1_v2_v3_v4_boundaries`)**:
   accepts valid spends (including `t + x = 18 ≥ 16` when `t, x, t', d < 16` separately), and
   separately rejects bad signature `(V1)`, bad change commitment `(V2)`, isolated `(V3)` balance
   mismatch (with matching change commitment), truncated-subtraction underflow `d > t + x`,
   isolated `t = 16`, `x = 16`, and `d = 16` bounds, and `(V4)` carry overflow `t' = 16`.
-/
namespace CslibFrontierTests.Crypto.UCVOLEACTRelation

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.UC.VOLEACT
open Cslib.Crypto.AnonymousToken Cslib.Crypto.AnonymousToken.Unlinkability
open Turing.MultiTapeTM

/-! ### Concrete PPT commitment and signature test fixtures -/

private def echoCom : WordOpeningCommitment where
  keyGen _ := pure []
  openSample _ := pure []
  eval _ _ msg _ := msg
  keyGen_ppt := by ppt
  openSample_ppt := by ppt
  eval_polyTime := by fun_prop

private def echoSig : WordSignatureScheme where
  keyGen _ := pure ([true], [false])
  sign _ msg := pure msg
  verify _ msg sig := decide (msg = sig)
  keyGen_ppt := by ppt
  sign_ppt := by ppt
  verify_polyTime := by polytime
  verify_sign _ _ _ _ _ _ hsig := by
    obtain rfl := (PMF.mem_support_pure_iff _ _).mp
      (by simpa only [ProbComp.eval_pure] using hsig)
    simp

private def toyCfg : VOLEACTRelConfig where
  com := echoCom
  sig := echoSig
  maxCredit _ := 16

private abbrev toyCtx : List Bool := [true]
private abbrev toyNf0 : List Bool := [true, false]
private abbrev toyNf1 : List Bool := [false, true]
private abbrev toyPK : List Bool := [true]

/-! ### 1. Issuance relation boundaries -/

private theorem actNIZKRel_issue_valid_and_boundaries :
    let c5 := actCom toyCfg 0 [] toyNf0 toyCtx 5 []
    let c0 := actCom toyCfg 0 [] toyNf0 toyCtx 0 []
    let c16 := actCom toyCfg 0 [] toyNf0 toyCtx 16 []
    let validStmt := encActNIZKStmt ([], .issue ⟨toyCtx, c5, 5⟩)
    let validWit := encProofWitness (.issue ⟨toyNf0, []⟩)
    -- Little-endian `encNat 5 = [true, false, true]`, so appending `false` decodes to the same
    -- valid `amt = 5` statement while failing the canonical round-trip check; appending `true`
    -- canonically encodes `amt = 13` (a commitment mismatch against `c5`).
    let nonCanonStmt := validStmt ++ [false]
    actNIZKRel toyCfg 0 validStmt validWit = true ∧
      actNIZKRel toyCfg 0 (encActNIZKStmt ([], .issue ⟨toyCtx, c0, 0⟩)) validWit = false ∧
      actNIZKRel toyCfg 0 (encActNIZKStmt ([], .issue ⟨toyCtx, c16, 16⟩)) validWit = false ∧
      actNIZKRel toyCfg 0 (encActNIZKStmt ([], .issue ⟨toyCtx, [], 5⟩)) validWit = false ∧
      actNIZKRel toyCfg 0 (validStmt ++ [true]) validWit = false ∧
      actNIZKStmtDecoder.decode nonCanonStmt = ([], .issue ⟨toyCtx, c5, 5⟩) ∧
      encActNIZKStmt (actNIZKStmtDecoder.decode nonCanonStmt) ≠ nonCanonStmt ∧
      actNIZKRel toyCfg 0 nonCanonStmt validWit = false := by
  intro c5 c0 c16 validStmt validWit nonCanonStmt
  have hok : actNIZKRel toyCfg 0 validStmt validWit = true := by decide
  have hnonDec : actNIZKStmtDecoder.decode nonCanonStmt = ([], .issue ⟨toyCtx, c5, 5⟩) := by
    have hnat5 : Decoder.nat.decode (encNat 5 ++ [false]) = 5 := by decide
    simp only [nonCanonStmt, validStmt, encActNIZKStmt, actNIZKStmtDecoder, Decoder.pair,
      Decoder.bits, Decoder.map, proofStatementDecoder, proofStatementEquivSum,
      encOfEquiv_apply, encSum_inl, issueStmtDecoder, encIssueStmt_apply, encProd_apply,
      encBits_apply, id_eq, Equiv.coe_fn_mk, List.append_assoc, undelimit_delimit_append,
      dropDelimited_delimit_append, List.cons_append, Decoder.sum, List.headD_cons,
      Bool.false_eq_true, ↓reduceIte, List.tail_cons, hnat5]
    rfl
  exact ⟨hok, by decide, by decide, by decide, by decide, hnonDec, by decide, by decide⟩

/-! ### 2. Spend relation `(V1)`–`(V4)`, isolated `(V3)`, underflow, and bound checks -/

private theorem actNIZKRel_spend_valid_and_v1_v2_v3_v4_boundaries :
    let oldCom := actCom toyCfg 0 [] toyNf0 toyCtx 5 []
    let oldSig := Conservation.wordTag oldCom 0
    let newCom := actCom toyCfg 0 [] toyNf1 toyCtx 2 []
    let badBalCom := actCom toyCfg 0 [] toyNf1 toyCtx 3 []
    let zeroCom := actCom toyCfg 0 [] toyNf1 toyCtx 0 []
    let goodStmt := encActNIZKStmt ([], .spend ⟨toyPK, toyCtx, toyNf0, 3, newCom⟩)
    let goodWit := encProofWitness (.spend ⟨5, [], 0, oldSig, toyNf1, 2, []⟩)
    let badSigWit := encProofWitness (.spend ⟨5, [], 0, [], toyNf1, 2, []⟩)
    -- Isolated `(V3)`: `badBalCom` matches `t' = 3` so `(V2)` holds, only `t' = t + x - d` fails.
    let badBalStmt := encActNIZKStmt ([], .spend ⟨toyPK, toyCtx, toyNf0, 3, badBalCom⟩)
    let badBalWit := encProofWitness (.spend ⟨5, [], 0, oldSig, toyNf1, 3, []⟩)
    -- Truncated subtraction underflow: `t = 5, x = 0, d = 6` (`5 + 0 - 6 = 0` in `ℕ`).
    let underflowStmt := encActNIZKStmt ([], .spend ⟨toyPK, toyCtx, toyNf0, 6, zeroCom⟩)
    let underflowWit := encProofWitness (.spend ⟨5, [], 0, oldSig, toyNf1, 0, []⟩)
    -- Isolated `(V4)` bounds: `t = 16`, `x = 16`, `d = 16` (`10 + 8 - 16 = 2`), and carry `16/15`.
    let hiCom := actCom toyCfg 0 [] toyNf0 toyCtx 10 []
    let hiSig := Conservation.wordTag hiCom 8
    let ovfCom := actCom toyCfg 0 [] toyNf1 toyCtx 16 []
    let okHiCom := actCom toyCfg 0 [] toyNf1 toyCtx 15 []
    let com16 := actCom toyCfg 0 [] toyNf0 toyCtx 16 []
    actNIZKRel toyCfg 0 goodStmt goodWit = true ∧
      actNIZKRel toyCfg 0 goodStmt badSigWit = false ∧
      actNIZKRel toyCfg 0 (encActNIZKStmt ([], .spend ⟨toyPK, toyCtx, toyNf0, 3, []⟩)) goodWit =
        false ∧
      actNIZKRel toyCfg 0 badBalStmt badBalWit = false ∧
      actNIZKRel toyCfg 0 underflowStmt underflowWit = false ∧
      actNIZKRel toyCfg 0 (encActNIZKStmt ([], .spend ⟨toyPK, toyCtx, toyNf0, 1, okHiCom⟩))
        (encProofWitness (.spend ⟨16, [], 0, Conservation.wordTag com16 0, toyNf1, 15, []⟩)) =
        false ∧
      actNIZKRel toyCfg 0 (encActNIZKStmt ([], .spend ⟨toyPK, toyCtx, toyNf0, 1, okHiCom⟩))
        (encProofWitness (.spend ⟨0, [], 16,
          Conservation.wordTag (actCom toyCfg 0 [] toyNf0 toyCtx 0 []) 16, toyNf1, 15, []⟩)) =
        false ∧
      actNIZKRel toyCfg 0 (encActNIZKStmt ([], .spend ⟨toyPK, toyCtx, toyNf0, 16, newCom⟩))
        (encProofWitness (.spend ⟨10, [], 8, hiSig, toyNf1, 2, []⟩)) = false ∧
      actNIZKRel toyCfg 0 (encActNIZKStmt ([], .spend ⟨toyPK, toyCtx, toyNf0, 2, ovfCom⟩))
        (encProofWitness (.spend ⟨10, [], 8, hiSig, toyNf1, 16, []⟩)) = false ∧
      actNIZKRel toyCfg 0 (encActNIZKStmt ([], .spend ⟨toyPK, toyCtx, toyNf0, 3, okHiCom⟩))
        (encProofWitness (.spend ⟨10, [], 8, hiSig, toyNf1, 15, []⟩)) = true := by
  decide

end CslibFrontierTests.Crypto.UCVOLEACTRelation

/-!
## Binary `WordPort`, PPT Certificate, and `Profile.execCut` Tests (`#8377`, `#10521`)

Strictly additive private test section exercising all new authored public declarations of
`Ports.lean`, `Certificates.lean`, and `ExecCut.lean` (excluding the 32 `dec_structure`-generated
helper declarations of `encIssueReqWire`), together with the eight newly promoted `port_equiv`
declarations (`anonInputEquiv`, `anonOutputEquiv`, `anonBackQEquiv`, `anonBackREquiv`,
`nizkInputEquiv`, `nizkOutputEquiv`, `nizkBackQEquiv`, `nizkBackREquiv`) and the four newly exposed
ports (`anonInputPort`, `anonBackPort`, `nizkInputPort`, `nizkBackPort`). Covers concrete and
`κ`-scaling configs (`maxCredit κ = 2 ^ (κ + 1)` and exponential `encNat` `fanon` bounds),
arbitrary (possibly uncomputable) admission bounds for `execCap_voleACTProtocol_of_cost`,
`voleACTExecCutTarget_tests_of_source`, and `protocolCap_fact_of_cost`, boundary cases
(`n = 0, 1, 2`, `C = ∅, {0}, {1}, Finset.univ`, `κ = 0`, `z = []`, `maxCredit = 0, 1, 2`,
`stmtBound = 0`, non-canonical decoding), `(κ, z)`-scaling environments, a non-steady adversary
witness (proved `¬ SteadyAdversaryAdmissible` across all state codecs), `(V4)` soundness,
computability-free Difference #1 and #5 separations (including `0 ∈ C`, `EmulatesOn.mono`
specializations to `voleACTExecCutSource`, `voleACTExecCutTarget`, and `BoundedEmulation`, and
concrete `RuntimeBudget`), `Witness.isPPT_ideal_exec` compatibility, the private protocol-agnostic
`#10521` `AdversaryCap` echo-doubling separation, and `fact_pollDoubling_protocolCap_separation`.
-/
namespace CslibFrontierTests.Crypto.UCVOLEACTExecCut

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Computational
open Cslib.Crypto.Protocols.UC.VOLEACT Cslib.Probability
open Turing.MultiTapeTM
open scoped NNReal

/-! ### 1. Fixtures (`toyCfg`, `κ`-scaling `scaleCfg`, and `stmtBound = 0` `tightStmtCfg`) -/

private abbrev bitsPort : WordPort (List Bool) (List Bool) :=
  WordPort.ofDecoder Decoder.bits Decoder.bits

private abbrev unitPort : WordPort Unit Unit :=
  WordPort.ofDecoder Decoder.unit Decoder.unit

private abbrev baseCfg : VOLEACTConfig := UCVOLEACTProtocol.toyCfg

private def scaleCfg : VOLEACTConfig where
  com := UCVOLEACTProtocol.echoCom
  sig := UCVOLEACTProtocol.echoSig
  nullifierSample κ := pure (List.replicate κ true)
  maxCredit κ := 2 ^ (κ + 1)
  ctxBound κ := κ
  stmtBound κ := 8 * κ + 64
  witBound κ := 8 * κ + 64
  proofBound κ := 1 * κ + 16
  anonReqBound κ := 8 * κ + 64
  anonRepBound κ := 8 * κ + 64

private def tightStmtCfg : VOLEACTConfig :=
  { baseCfg with stmtBound := fun _ => 0 }

private theorem baseCfg_null_ppt : IsPPTOn encUnary encBits baseCfg.nullifierSample :=
  (ComputableInPolyTime.const [true, false]).isPPTOn

private theorem scaleCfg_null_ppt : IsPPTOn encUnary encBits scaleCfg.nullifierSample :=
  (ComputableInPolyTime.of_eq (f := fun κ : ℕ => List.replicate κ true)
    (encIn := encUnary) (encOut := encBits) fun _ => rfl).isPPTOn

private theorem scaleCfg_max_pt : ComputableInPolyTime scaleCfg.maxCredit encUnary encNat :=
  ComputableInPolyTime.binary_two_pow.comp
    (by realize_ppt : ComputableInPolyTime (fun κ : ℕ => κ + 1) encUnary encUnary)

private theorem scaleCfg_ctx_pt :
    ComputableInPolyTime (fun κ : ℕ => κ) encUnary encUnary :=
  .of_eq fun _ => rfl

private theorem scaleCfg_lin_pt (a b : ℕ) :
    ComputableInPolyTime (fun κ : ℕ => a * κ + b) encUnary encUnary := by
  realize_ppt

private theorem scaleCfg_lin_nat_pt (a b : ℕ) :
    ComputableInPolyTime (fun κ : ℕ => a * κ + b) encUnary encNat :=
  ComputableInPolyTime.unary_to_binary.comp (scaleCfg_lin_pt a b)

/-! ### 2. Promoted `port_equiv`s and `Ports.lean` round-trips / non-canonical decoding -/

private example :
    (∀ x : AnonInput, anonInputEquiv.symm (anonInputEquiv x) = x) ∧
    (∀ y : AnonOutput, anonOutputEquiv.symm (anonOutputEquiv y) = y) ∧
    (∀ x : AnonBackQ, anonBackQEquiv.symm (anonBackQEquiv x) = x) ∧
    (∀ y : AnonBackR, anonBackREquiv.symm (anonBackREquiv y) = y) ∧
    (∀ x : NIZKInput, nizkInputEquiv.symm (nizkInputEquiv x) = x) ∧
    (∀ y : NIZKOutput, nizkOutputEquiv.symm (nizkOutputEquiv y) = y) ∧
    (∀ x : NIZKBackQ, nizkBackQEquiv.symm (nizkBackQEquiv x) = x) ∧
    (∀ y : NIZKBackR, nizkBackREquiv.symm (nizkBackREquiv y) = y) ∧
    anonInputEquiv (.sendReq [true, false]) = .inl [true, false] ∧
    anonOutputEquiv (.req 3 [false]) = .inr (.inl (3, [false])) ∧
    anonBackQEquiv (.deliverReq 2) = .inr (.inl 2) ∧
    anonBackREquiv .ack = .inr () ∧
    nizkInputEquiv (.prove [true] []) = .inl ([true], []) ∧
    nizkOutputEquiv (.verified true) = .inr (.inr (.inr true)) ∧
    nizkBackQEquiv (.deliverProof 1 [true]) = .inr (.inl (1, [true])) ∧
    nizkBackREquiv .ack = .inr () ∧
    anonInputPort.queryDecoder.decode (anonInputPort.query .pollReq) = .pollReq ∧
    anonBackPort.queryDecoder.decode (anonBackPort.query .poll) = .poll ∧
    nizkInputPort.queryDecoder.decode (nizkInputPort.query (.pollProof 7)) = .pollProof 7 ∧
    nizkBackPort.queryDecoder.decode (nizkBackPort.query .poll) = .poll :=
  ⟨anonInputEquiv.left_inv, anonOutputEquiv.left_inv, anonBackQEquiv.left_inv,
    anonBackREquiv.left_inv, nizkInputEquiv.left_inv, nizkOutputEquiv.left_inv,
    nizkBackQEquiv.left_inv, nizkBackREquiv.left_inv, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    anonInputPort.queryDecoder.decode_enc _, anonBackPort.queryDecoder.decode_enc _,
    nizkInputPort.queryDecoder.decode_enc _, nizkBackPort.queryDecoder.decode_enc _⟩

private example :
    let w0 : IssueReqWire 0 := ⟨0, [], 0, [], []⟩
    let w2 : IssueReqWire 2 := ⟨2, [true, false], 2 ^ 20, [true], [false, true]⟩
    (issueReqWireDecoder 0).decode (encIssueReqWire 0 w0) = w0 ∧
    (issueReqWireDecoder 2).decode (encIssueReqWire 2 w2) = w2 ∧
    (issueReqWireDecoder 1).decode [] = ⟨0, [], 0, [], []⟩ ∧
    (actNetPort 0).queryDecoder.decode [] = .getParams ∧
    (actNetPort 1).replyDecoder.decode [] = .params [] none ∧
    (actNetPort 2).queryDecoder.decode [false, true, true] = .setCorruptPK [true] := by
  refine ⟨(issueReqWireDecoder 0).decode_enc _, (issueReqWireDecoder 2).decode_enc _,
    rfl, rfl, rfl, rfl⟩

private example (n : ℕ) (cl : Fin (n + 1)) :
    let qs : List (ACTNetQ n) := [
      .getParams,
      .setCorruptPK [true, false],
      .clientSendIssue 0,
      .deliverIssueReq 3,
      .corruptIssueReq cl [true] (2 ^ 16) [false] [true, true],
      .issuerFinishVerifyIssue 1,
      .readIssueReply 2,
      .deliverIssueReply 0 1 (some [false]),
      .clientSendSpend 4,
      .anon (.inl (cl, .sendReq [true])),
      .issuerPollSpend,
      .issuerFinishVerifySpend 5,
      .clientFinishSpend 6]
    let rs : List (ACTNetR n) := [
      .params [true] (some [false]),
      .issueWire (some ⟨cl, [false], 9, [true], []⟩),
      .issueReply (some (some [true])),
      .anonReply (.inr .ack),
      .ack]
    (∀ q ∈ qs, (actNetPort n).queryDecoder.decode ((actNetPort n).query q) = q) ∧
    (∀ r ∈ rs, (actNetPort n).replyDecoder.decode ((actNetPort n).reply r) = r) ∧
    (∀ q : ACTNetQ n, (actNetQEquiv n).symm (actNetQEquiv n q) = q) ∧
    (∀ r : ACTNetR n, (actNetREquiv n).symm (actNetREquiv n r) = r) ∧
    (∀ s : ACTNetQSetupSum, (encACTNetQSum n (.inl s)).length ≥ 1) ∧
    (∀ s : ACTNetQIssueSum n, (encACTNetQSum n (.inr (.inl s))).length ≥ 1) ∧
    (∀ s : ACTNetQSpendSum n, (encACTNetQSum n (.inr (.inr s))).length ≥ 1) ∧
    (∀ s : ACTNetQSum n, (encACTNetQSum n s).length ≥ 1) ∧
    (∀ s : ACTNetRSum n, (encACTNetRSum n s).length ≥ 1) := by
  refine ⟨fun q _ => (actNetPort n).queryDecoder.decode_enc q,
    fun r _ => (actNetPort n).replyDecoder.decode_enc r,
    (actNetQEquiv n).left_inv, (actNetREquiv n).left_inv,
    (fun _ => by enc_len [encACTNetQSum]), (fun _ => by enc_len [encACTNetQSum]),
    (fun _ => by enc_len [encACTNetQSum]),
    (fun s => by cases s <;> enc_len [encACTNetQSum]),
    (fun s => by cases s <;> enc_len [encACTNetRSum])⟩

private example (n : ℕ) :
    actRealNetPort n =
      Computational.outerNetPort (actPartyPort n) (actNetPort n) (nizkPartyPort n) nizkBackPort ∧
    (anonRoutedNetPort n).queryDecoder.decode
      ((anonRoutedNetPort n).query (.inr .poll)) = .inr .poll ∧
    (nizkRoutedNetPort n).queryDecoder.decode
      ((nizkRoutedNetPort n).query (.inr .poll)) = .inr .poll ∧
    (actFullNetPort n).queryDecoder.decode
      ((actFullNetPort n).query (.inl .getParams)) = .inl .getParams ∧
    (actIdealNetPort n).queryDecoder.decode
      ((actIdealNetPort n).query (.inr .poll)) = .inr .poll :=
  ⟨rfl, (anonRoutedNetPort n).queryDecoder.decode_enc _,
    (nizkRoutedNetPort n).queryDecoder.decode_enc _,
    (actFullNetPort n).queryDecoder.decode_enc _,
    (actIdealNetPort n).queryDecoder.decode_enc _⟩

/-! ### 3. `Certificates.lean` and `ExecCut.lean` on `toyCfg`, `scaleCfg`, and boundaries -/

private example :
    ComputableInPolyTime (fun κ : ℕ =>
        actCom scaleCfg.toVOLEACTRelConfig κ [] [] [] (2 ^ (κ + 1)) []) encUnary encBits ∧
    ComputableInPolyTime (fun ⟨κ, s, w⟩ => actNIZKRel baseCfg.toVOLEACTRelConfig κ s w)
      (encProd encUnary (encProd encBits encBits)) encBool ∧
    ComputableInPolyTime (fun ⟨κ, s, w⟩ => actNIZKRel scaleCfg.toVOLEACTRelConfig κ s w)
      (encProd encUnary (encProd encBits encBits)) encBool ∧
    (fnizk 0 (actNIZKRel baseCfg.toVOLEACTRelConfig) baseCfg.stmtBound baseCfg.witBound
      baseCfg.proofBound).IsPPT (nizkPartyPort 0) nizkBackPort ∧
    (fnizk 2 (actNIZKRel scaleCfg.toVOLEACTRelConfig) scaleCfg.stmtBound scaleCfg.witBound
      scaleCfg.proofBound).IsPPT (nizkPartyPort 2) nizkBackPort ∧
    (fanon 0 (actAnonReqDom baseCfg) (actAnonRepDom baseCfg)).IsPPT
      (anonPartyPort 0) anonBackPort ∧
    (fanon 2 (actAnonReqDom scaleCfg) (actAnonRepDom scaleCfg)).IsPPT
      (anonPartyPort 2) anonBackPort ∧
    (fanon 1
      (actAnonReqDom { scaleCfg with
        anonReqBound := scaleCfg.maxCredit, anonRepBound := scaleCfg.maxCredit })
      (actAnonRepDom { scaleCfg with
        anonReqBound := scaleCfg.maxCredit, anonRepBound := scaleCfg.maxCredit })).IsPPT
      (anonPartyPort 1) anonBackPort :=
  ⟨computable_actCom scaleCfg.toVOLEACTRelConfig (scaleCfg_ctx_pt)
      (.const []) (.const []) (.const []) scaleCfg_max_pt (.const []),
    computable_actNIZKRel baseCfg.toVOLEACTRelConfig (.const 16),
    computable_actNIZKRel scaleCfg.toVOLEACTRelConfig scaleCfg_max_pt,
    fnizk_actNIZKRel_isPPT baseCfg 0 (.const 16) (.const 512) (.const 512) (.const 64),
    fnizk_actNIZKRel_isPPT scaleCfg 2 scaleCfg_max_pt (scaleCfg_lin_pt 8 64)
      (scaleCfg_lin_pt 8 64) (scaleCfg_lin_pt 1 16),
    fanon_actAnon_isPPT baseCfg 0 (.const 512) (.const 512),
    fanon_actAnon_isPPT scaleCfg 2 (scaleCfg_lin_nat_pt 8 64) (scaleCfg_lin_nat_pt 8 64),
    fanon_actAnon_isPPT _ 1 scaleCfg_max_pt scaleCfg_max_pt⟩

private example (n : ℕ) (C : Finset (Fin (n + 1)))
    (anyMax anyCtx anyStmt anyWit anyProof anyReq anyRep : ℕ → ℕ) :
    let arbCfg : VOLEACTConfig :=
      { baseCfg with
        maxCredit := anyMax, ctxBound := anyCtx, stmtBound := anyStmt, witBound := anyWit,
        proofBound := anyProof, anonReqBound := anyReq, anonRepBound := anyRep }
    let ZU := actIssueAckEnv n (AdvQ := RoutedNetQ (n + 1) ACTInput
      (ACTNetQ n ⊕ RoutedNetQ (n + 1) NIZKInput Unit))
      (AdvR := RoutedNetR (ACTOutput n) (ACTNetR n ⊕ RoutedNetR NIZKOutput Unit)) 0 [] 1
    let dU := dummyAdversary (n + 1) _ _
    let ZR := actImmediateIssueEnv n (AdvQ := RoutedNetQ (n + 1) ACTInput (ACTFullNetQ n))
      (AdvR := RoutedNetR (ACTOutput n) (ACTFullNetR n)) 0 [] 1
    let dR := dummyAdversary (n + 1) (RoutedNetQ (n + 1) ACTInput (ACTFullNetQ n))
      (RoutedNetR (ACTOutput n) (ACTFullNetR n))
    (absorbHybrid C (voleACTHybrid scaleCfg n) ZU).IsPPT
      (nizkPartyPort n) (WordPort.sum (nizkPartyPort n) unitPort) ∧
    (innerTester (voleACTHybrid scaleCfg n) C dU ZU).IsPPT
      (nizkPartyPort n) (WordPort.sum (nizkPartyPort n) unitPort) ∧
    ExecCap (actPartyPort n) (actFullNetPort n) (actRealNetPort n)
      (voleACTProtocol arbCfg n) dR C ZR ∧
    (voleACTExecCutTarget arbCfg n (actRealNetPort n)).Tests
      (actPartyPort n) (actRealNetPort n) dR C ZR ∧
    IsPPT encBool (fun κ z => exec (voleACTProtocol scaleCfg n) dR C ZR κ z) := by
  intro arbCfg ZU dU ZR dR
  let outerU := Computational.outerNetPort (actPartyPort n) (actNetPort n)
    (nizkPartyPort n) unitPort
  have hctx := scaleCfg_ctx_pt
  have h8 := scaleCfg_lin_pt 8 64
  have h8n := scaleCfg_lin_nat_pt 8 64
  have h1 := scaleCfg_lin_pt 1 16
  have hZUp := actIssueAckEnv_isPPT n outerU 0 [] 1
  have hZUc := actIssueAckEnv_hasPolyRequestCost n outerU 0 [] 1
  have hZRp := actImmediateIssueEnv_isPPT n (actRealNetPort n) 0 [] 1
  have hZRc := actImmediateIssueEnv_hasPolyRequestCost n (actRealNetPort n) 0 [] 1
  have hdR := voleACTExecCutSource_eligible_dummy n
  exact ⟨isPPT_absorbHybrid_voleACTHybrid_of_cost scaleCfg n scaleCfg_null_ppt scaleCfg_max_pt hctx
      h8n h8n unitPort C hZUp hZUc,
    isPPT_innerTester_voleACTHybrid_of_cost scaleCfg n scaleCfg_null_ppt scaleCfg_max_pt hctx
      h8n h8n unitPort outerU (Adversary.isPPT_dummyAdversary (n + 1) outerU)
      (adversaryRequestCostBounded_dummyAdversary (n + 1) outerU) C hZUp hZUc,
    execCap_voleACTProtocol_of_cost arbCfg n baseCfg_null_ppt (actRealNetPort n) hdR.1 hdR.2 C ZR
      hZRc,
    voleACTExecCutTarget_tests_of_source arbCfg n baseCfg_null_ppt (actRealNetPort n) hdR C
      ⟨hZRp, hZRc⟩,
    isPPT_real_exec_voleACT_of_cost scaleCfg n scaleCfg_null_ppt scaleCfg_max_pt hctx
      h8 h8 h1 h8n h8n (actRealNetPort n) hdR.1 hdR.2 C hZRp hZRc⟩

private example (anyMax anyCtx : ℕ → ℕ) :
    let d0 := dummyAdversary 1 (RoutedNetQ 1 ACTInput (ACTFullNetQ 0))
      (RoutedNetR (ACTOutput 0) (ACTFullNetR 0))
    let dI := dummyAdversary 2 (RoutedNetQ 2 ACTInput ACTBackQ)
      (RoutedNetR (ACTOutput 1) (ACTBackR 1))
    let ZI := actImmediateIssueEnv 1 (AdvQ := RoutedNetQ 2 ACTInput ACTBackQ)
      (AdvR := RoutedNetR (ACTOutput 1) (ACTBackR 1)) 1 [true] 1
    let tF := factExecCutTarget 1 scaleCfg.maxCredit scaleCfg.ctxBound (actIdealNetPort 1)
    (∀ C : Finset (Fin 1), (voleACTExecCutTarget baseCfg 0 (actRealNetPort 0)).Tests
      (actPartyPort 0) (actRealNetPort 0) d0 C (actIssueAckEnv 0 0 [] 0)) ∧
    (∀ C ∈ ([∅, {0}, {1}, Finset.univ] : List (Finset (Fin 2))),
      ProtocolCap (actPartyPort 1) (actBackPort 1) (fact 1 anyMax anyCtx).toProtocol dI C ZI ∧
      ExecCap (actPartyPort 1) (actBackPort 1) (actIdealNetPort 1)
        (fact 1 (fun _ => 0) (fun _ => 0)).toProtocol dI C ZI ∧
      IsPPT encBool (fun κ z =>
        exec (fact 1 scaleCfg.maxCredit scaleCfg.ctxBound).toProtocol dI C ZI κ z)) ∧
    ¬ Machine.IsReplyBounded (voleACTProtocol baseCfg 0) WordInterface.empty
      (WordInterface.protocol (actPartyPort 0) (actFullNetPort 0)) ∧
    ¬ Machine.IsReplyBounded (voleACTProtocol scaleCfg 2) WordInterface.empty
      (WordInterface.protocol (actPartyPort 2) (actFullNetPort 2)) ∧
    ¬ Machine.IsReplyBounded (fact 0 (fun _ => 0) (fun _ => 0)).toProtocol WordInterface.empty
      (WordInterface.protocol (actPartyPort 0) (actBackPort 0)) ∧
    ¬ Machine.IsReplyBounded (fact 2 (fun _ => 2) (fun _ => 0)).toProtocol WordInterface.empty
      (WordInterface.protocol (actPartyPort 2) (actBackPort 2)) ∧
    (Witness (actPartyPort 1) (actIdealNetPort 1) tF tF
        (fact 1 scaleCfg.maxCredit scaleCfg.ctxBound).toProtocol
        (fact 1 scaleCfg.maxCredit scaleCfg.ctxBound).toProtocol dI dI →
      IsPPT encBool (fun κ z =>
        exec (fact 1 scaleCfg.maxCredit scaleCfg.ctxBound).toProtocol dI {1} ZI κ z)) ∧
    tF.Eligible (actIdealNetPort 1) dI := by
  intro d0 dI ZI tF
  have hdIp := Adversary.isPPT_dummyAdversary 2 (actIdealNetPort 1)
  have hdIc := adversaryRequestCostBounded_dummyAdversary 2 (actIdealNetPort 1)
  have hZIp := actImmediateIssueEnv_isPPT 1 (actIdealNetPort 1) 1 [true] 1
  have hZIc := actImmediateIssueEnv_hasPolyRequestCost 1 (actIdealNetPort 1) 1 [true] 1
  have hT1 : tF.Tests (actPartyPort 1) (actIdealNetPort 1) dI {1} ZI :=
    ⟨hZIp, execCap_fact_of_cost 1 _ _ (actIdealNetPort 1) hdIp hdIc {1} ZI hZIc⟩
  refine ⟨fun C => voleACTExecCutTarget_tests_of_source baseCfg 0 baseCfg_null_ppt
      (actRealNetPort 0) (voleACTExecCutSource_eligible_dummy 0) C
      ⟨actIssueAckEnv_isPPT 0 (actRealNetPort 0) 0 [] 0,
        actIssueAckEnv_hasPolyRequestCost 0 (actRealNetPort 0) 0 [] 0⟩,
    fun C _ => ⟨protocolCap_fact_of_cost 1 anyMax anyCtx (actIdealNetPort 1) hdIc C ZI hZIc,
      execCap_fact_of_cost 1 _ _ (actIdealNetPort 1) hdIp hdIc C ZI hZIc,
      isPPT_exec_fact_of_execCut 1 scaleCfg_max_pt (scaleCfg_ctx_pt)
        (actIdealNetPort 1) ⟨hdIp, trivial⟩ C
        ⟨hZIp, execCap_fact_of_cost 1 _ _ (actIdealNetPort 1) hdIp hdIc C ZI hZIc⟩⟩,
    not_isReplyBounded_voleACTProtocol baseCfg 0,
    not_isReplyBounded_voleACTProtocol scaleCfg 2,
    not_isReplyBounded_fact 0 _ _,
    not_isReplyBounded_fact 2 _ _,
    fun w => w.isPPT_ideal_exec rfl (fun h => h.2)
      (WordPort.computable_partyIndex (actInputPort 1))
      (fact_isPPT 1 scaleCfg_max_pt (scaleCfg_ctx_pt)).toProtocol hT1,
    ⟨hdIp, trivial⟩⟩

/-! ### 4. `(κ, z)`-scaling environment and non-steady adversary witness -/

private def scaleEnv (n : ℕ) :
    Environment (n + 1) ACTInput (ACTOutput n) (List Bool) (List Bool) :=
  fun κ z => do
    let _ ← queryAdv (List.replicate κ true ++ z)
    return true

private theorem scaleEnv_isPPT (n : ℕ) : (scaleEnv n).IsPPT (actPartyPort n) bitsPort := by
  let iE := WordInterface.exec (actPartyPort n) bitsPort
  have hrep : ComputableInPolyTime (fun e : EnvParam => List.replicate e.secParam true)
      encEnvParam encBits :=
    (ComputableInPolyTime.of_eq (f := fun κ : ℕ => List.replicate κ true)
      (encIn := encUnary) (encOut := encBits) fun _ => rfl).comp (by realize_ppt)
  have hq : ComputableInPolyTime (fun e : EnvParam => List.replicate e.secParam true ++ e.aux)
      encEnvParam encBits := by realize_ppt
  have hcall := IsOraclePPTOn.query_take (op := (Sum.inr () : iE.Channel)) hq
    (by realize_ppt : ComputableInPolyTime EnvParam.replyBound encEnvParam encUnary)
  refine (hcall.map (ComputableInPolyTime.const (encIn := encBits) (encOut := encBool)
    true)).of_eq fun _ => ?_
  simp only [scaleEnv, queryAdv, ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind,
    ProbOracleComp.simulate_query, ProbOracleComp.simulate_pure, WordInterface.lowerQuery,
    WordInterface.exec, WordInterface.sum, WordInterface.net, bitsPort, WordPort.ofDecoder,
    Sum.map_inr, Sum.elim_inr, encBits_apply, map_eq_bind_pure_comp, bind_assoc,
    pure_bind, Function.comp_def]
  rfl

private theorem scaleEnv_hasPolyRequestCost (n : ℕ) :
    HasPolyRequestCost (actPartyPort n) bitsPort (scaleEnv n) := by
  refine ⟨fun x => x.1 + x.2.length + 1, by realize_ppt, fun κ z => ?_⟩
  refine ((OracleComp.IsCostBounded.query (spec := probOracleSpec _)
    (Sum.inr (Sum.inr (List.replicate κ true ++ z)))).bind fun _ =>
    OracleComp.IsCostBounded.pure _ 0).mono ?_
  simp [WordInterface.requestCost, WordInterface.exec, WordInterface.sum, WordInterface.net,
    bitsPort, WordPort.ofDecoder]

private example (n : ℕ) :
    (¬ ∃ K : ℕ, ∀ κ, OracleComp.IsCostBounded
      (WordInterface.exec (actPartyPort n) bitsPort).requestCost (scaleEnv n κ []) K) ∧
    (¬ ∃ K : ℕ, ∀ z, OracleComp.IsCostBounded
      (WordInterface.exec (actPartyPort n) bitsPort).requestCost (scaleEnv n 0 z) K) := by
  constructor
  · rintro ⟨K, hK⟩
    have h := (OracleComp.IsCostBounded.liftBind_iff.mp (hK (K + 1))).1
    simp only [WordInterface.requestCost, WordInterface.exec, WordInterface.sum, WordInterface.net,
      bitsPort, WordPort.ofDecoder, Sum.elim_inr, encBits_apply, List.append_nil,
      List.length_replicate] at h
    omega
  · rintro ⟨K, hK⟩
    have h := (OracleComp.IsCostBounded.liftBind_iff.mp (hK (List.replicate (K + 1) false))).1
    simp only [WordInterface.requestCost, WordInterface.exec, WordInterface.sum, WordInterface.net,
      bitsPort, WordPort.ofDecoder, Sum.elim_inr, encBits_apply, List.replicate_zero,
      List.nil_append, List.length_replicate] at h
    omega

private noncomputable def storeReplyAdv {m : ℕ} {NQ NR : Type}
    (net : WordPort NQ NR) (probe : NQ) : Adversary m (List Bool) (List Bool) NQ NR := fun _ _ =>
  { State := List Bool
    init := pure []
    handle := fun _ s => do
      let r ← ProbOracleComp.query (spec := netSpec NQ NR) probe
      return (s, net.reply r) }

private theorem storeReplyAdv_isPPT {m : ℕ} {NQ NR : Type}
    (net : WordPort NQ NR) (probe : NQ) :
    (storeReplyAdv (m := m) net probe).IsPPT net bitsPort := by
  let iN := WordInterface.net net
  let EArg := encHandlerCall (encPPTParam m) (encFinite (WordInterface.net bitsPort).Channel)
    encBits
  obtain ⟨bound, hbound_poly, hbound_le⟩ := iN.exists_polyBounded_reply_take (n := m)
  obtain ⟨c, d, hcd⟩ := hbound_poly.exists_le
  have hq : IsOraclePPTOn (Operation := iN.Channel) EArg encBits fun x =>
      iN.reply probe <$> ProbOracleComp.lowerWith iN x.1.replyBound
        (ProbOracleComp.query (spec := netSpec _ _) probe) :=
    iN.isOraclePPTOn_lowerWith_query (.const (iN.channel probe))
      (.const (iN.request probe)) (by realize_ppt [EArg, encHandlerCall])
  have hmap := hq.map_with (output := encProd encBits encBits)
    (f := fun ⟨_, _, st⟩ w => (st, w)) (by realize_ppt [EArg, encHandlerCall])
  have hfst := (ComputableInPolyTime.fst (encPPTParam m) encBits).polyBounded_length
  refine ⟨{
    codec := fun _ _ => WordCodec.ofDecoder Decoder.bits
    init := (ComputableInPolyTime.const ([] : List Bool)).isPPTOn.congr fun _ => by
      dsimp only [storeReplyAdv]
      rw [map_pure]
      rfl
    handle := hmap.of_eq fun ⟨_, _, _⟩ => by
      dsimp only [wordHandle, storeReplyAdv, StateT.run, iN]
      rw [ProbOracleComp.lowerWith_bind]
      simp only [Functor.map_map, ProbOracleComp.lowerWith_pure]
      rfl
    normalize := WordCodec.computable_normalize_ofDecoder Decoder.bits
    growth := fun p _ => bound p
    growth_poly := ((PolyBounded.const c).mul ((hfst.add (.const 1)).pow d)).mono
      fun x => hcd x.1
    preserve := fun p req s y hy => ?_ }⟩
  rw [wordHandle] at hy
  dsimp only [storeReplyAdv, StateT.run] at hy
  rw [ProbOracleComp.lowerWith_bind] at hy
  simp only [ProbOracleComp.lowerWith_pure] at hy
  obtain ⟨z, hz, hyz⟩ := OracleComp.mem_supportWith_map_iff.mp hy
  obtain ⟨r, hr, hzr⟩ := OracleComp.mem_supportWith_bind_iff.mp hz
  rw [OracleComp.eq_of_mem_supportWith_pure hzr] at hyz
  obtain ⟨rfl, rfl⟩ := hyz.symm
  obtain ⟨u, hu, rfl⟩ := iN.exists_word_of_mem_support_lowerWith_query p.replyBound probe hr
  have hb := hbound_le p probe u
  rw [List.take_of_length_le hu] at hb
  exact hb.trans (Nat.le_add_left _ _)

private theorem storeReplyAdv_cost {m : ℕ} {NQ NR : Type}
    (net : WordPort NQ NR) (probe : NQ) :
    AdversaryRequestCostBounded net bitsPort (storeReplyAdv (m := m) net probe) :=
  ⟨fun _ _ => (net.query probe).length + 1 + 0, .const _,
    fun _ _ _ => (OracleComp.IsCostBounded.query _).bind fun _ => .pure _ 0⟩

private theorem not_steady_storeReplyAdv {m : ℕ} {NQ NR : Type}
    (net : WordPort NQ NR) (probe : NQ) {r : ℕ → NR} (hrInj : Function.Injective r) :
    ¬ SteadyAdversaryAdmissible net bitsPort (storeReplyAdv (m := m) net probe) := by
  rintro ⟨⟨cert, hsteady⟩, _⟩
  let st : ℕ → List Bool := fun k => (cert.codec 0 ∅).enc (net.reply (r k))
  let s₀ : (storeReplyAdv (m := m) net probe 0 ∅).State := ([] : List Bool)
  let req : (WordInterface.net bitsPort).Channel × List Bool := ((), [])
  let L := ((cert.codec 0 ∅).enc s₀).length + cert.growth ⟨0, 0, ∅⟩ []
  have hle (k : ℕ) : (st k).length ≤ L := by
    have hmem : (encBits [], st k) ∈ OracleComp.support
        (wordHandle (storeReplyAdv (m := m) net probe) (WordInterface.net net)
          (WordInterface.net bitsPort) cert.codec ⟨0, (net.reply (r k)).length, ∅⟩ req
          ((cert.codec 0 ∅).enc s₀)) := by
      rw [wordHandle, WordCodec.decode_enc]
      dsimp only [storeReplyAdv, StateT.run, s₀]
      rw [ProbOracleComp.lowerWith_bind]
      refine OracleComp.mem_supportWith_map_iff.mpr ⟨([], net.reply (r k)),
        OracleComp.mem_supportWith_bind_iff.mpr ⟨r k,
          (WordInterface.net net).mem_support_lowerWith_query probe (r k) _ le_rfl, ?_⟩, rfl⟩
      rw [ProbOracleComp.lowerWith_pure]
      exact Set.mem_singleton_self _
    exact (cert.preserve _ req s₀ _ hmem).trans
      (Nat.add_le_add_left (hsteady ⟨0, 0, ∅⟩ _ []) _)
  exact Set.infinite_range_of_injective (f := st)
    (fun _ _ h => hrInj (net.reply.injective ((cert.codec 0 ∅).enc.injective h)))
    ((List.finite_length_le Bool L).subset (Set.range_subset_iff.mpr hle))

private example (C : Finset (Fin 2)) :
    let Ar := storeReplyAdv (m := 2) (actRealNetPort 1) (.inr (.inl .getParams))
    let Z := scaleEnv 1
    ¬ SteadyAdversaryAdmissible (actRealNetPort 1) bitsPort Ar ∧
    (voleACTExecCutSource 1 bitsPort).Eligible bitsPort Ar ∧
    ExecCap (actPartyPort 1) (actFullNetPort 1) bitsPort (voleACTProtocol scaleCfg 1) Ar C Z ∧
    IsPPT encBool (fun κ z => exec (voleACTProtocol scaleCfg 1) Ar C Z κ z) ∧
    Game.succProbability
      (voleACTSpendAuthGame scaleCfg 1 Ar C [] (fun κ z' => Z κ z' *> pure ()) 0) = 0 := by
  intro Ar Z
  have hAp := storeReplyAdv_isPPT (m := 2) (actRealNetPort 1) (.inr (.inl .getParams))
  have hAc := storeReplyAdv_cost (m := 2) (actRealNetPort 1) (.inr (.inl .getParams))
  have hZ : (voleACTExecCutSource 1 bitsPort).Tests (actPartyPort 1) bitsPort Ar C Z :=
    ⟨scaleEnv_isPPT 1, scaleEnv_hasPolyRequestCost 1⟩
  have hctx := scaleCfg_ctx_pt
  have h8 := scaleCfg_lin_pt 8 64
  have h8n := scaleCfg_lin_nat_pt 8 64
  have h1 := scaleCfg_lin_pt 1 16
  rcases voleACT_spendAuthSoundness_execCut scaleCfg 1 scaleCfg_null_ppt scaleCfg_max_pt hctx
    h8 h8 h1 h8n h8n bitsPort ⟨hAp, hAc⟩ C hZ with ⟨_, _, _, hV4z⟩
  refine ⟨not_steady_storeReplyAdv _ _ (r := fun k => Sum.inl (some (.issueId k)))
      (fun _ _ h => by simpa using h),
    ⟨hAp, hAc⟩,
    execCap_voleACTProtocol_of_cost scaleCfg 1 scaleCfg_null_ppt bitsPort hAp hAc C Z hZ.2,
    isPPT_real_exec_voleACT_execCut scaleCfg 1 scaleCfg_null_ppt scaleCfg_max_pt hctx
      h8 h8 h1 h8n h8n bitsPort ⟨hAp, hAc⟩ C hZ,
    hV4z 0 []⟩

private example (C : Finset (Fin 2)) :
    let Ai := storeReplyAdv (m := 2) (actIdealNetPort 1) (.inr .poll)
    let Z := scaleEnv 1
    ¬ SteadyAdversaryAdmissible (actIdealNetPort 1) bitsPort Ai ∧
    ExecCap (actPartyPort 1) (actBackPort 1) bitsPort
      (fact 1 scaleCfg.maxCredit scaleCfg.ctxBound).toProtocol Ai C Z ∧
    IsPPT encBool (fun κ z =>
      exec (fact 1 scaleCfg.maxCredit scaleCfg.ctxBound).toProtocol Ai C Z κ z) := by
  intro Ai Z
  have hAp := storeReplyAdv_isPPT (m := 2) (actIdealNetPort 1) (.inr .poll)
  have hAc := storeReplyAdv_cost (m := 2) (actIdealNetPort 1) (.inr .poll)
  exact ⟨not_steady_storeReplyAdv _ _ (r := fun k => Sum.inl (some (.issueId k)))
      (fun _ _ h => by simpa using h),
    execCap_fact_of_cost 1 _ _ bitsPort hAp hAc C Z (scaleEnv_hasPolyRequestCost 1),
    isPPT_exec_fact_of_cost 1 scaleCfg_max_pt (scaleCfg_ctx_pt) bitsPort
      hAp hAc C (scaleEnv_isPPT 1) (scaleEnv_hasPolyRequestCost 1)⟩

/-! ### 5. Difference #1 and #5 separations (including `0 ∈ C` and concrete `RuntimeBudget`) -/

private example (anyNull : ℕ → ProbComp (List Bool)) :
    let cfg := { scaleCfg with nullifierSample := anyNull }
    let t := factExecCutTarget 1 cfg.maxCredit cfg.ctxBound bitsPort
    ¬ EmulatesOn (actPartyPort 1) bitsPort (voleACTExecCutSource 1 bitsPort) t
      (voleACTProtocol cfg 1) (fact 1 cfg.maxCredit cfg.ctxBound).toProtocol ∧
    ¬ EmulatesOn (actPartyPort 1) bitsPort (voleACTExecCutTarget cfg 1 bitsPort) t
      (voleACTProtocol cfg 1) (fact 1 cfg.maxCredit cfg.ctxBound).toProtocol ∧
    ¬ BoundedEmulation (actPartyPort 1) bitsPort (actFullNetPort 1) (actBackPort 1)
      (voleACTProtocol cfg 1) (fact 1 cfg.maxCredit cfg.ctxBound).toProtocol ∧
    ∃ budget : ℕ → RuntimeBudget, RuntimeBudget.IsPolynomial budget ∧
      ¬ ConcreteEmulates
        (ConcreteProfile.ofRuntime (actPartyPort 1) bitsPort
          (voleACTExecCutSource 1 bitsPort) (fun κ => κ + 1))
        (ConcreteProfile.ofRuntime (actPartyPort 1) bitsPort t (fun _ => 0))
        (voleACTProtocol cfg 1) (fact 1 cfg.maxCredit cfg.ctxBound).toProtocol
        (fun _ r => r) (fun _ _ => (1 / 2 : ℝ≥0)) := by
  intro cfg t
  have hadm : ∀ κ, ([] : List Bool).length ≤ cfg.ctxBound κ ∧ 1 < cfg.maxCredit κ :=
    fun κ => ⟨Nat.zero_le _, by
      dsimp only [cfg, scaleCfg]
      have h : 2 ^ 1 ≤ 2 ^ (κ + 1) := Nat.pow_le_pow_right (by omega) (by omega)
      omega⟩
  have hfreq : ∃ᶠ κ in Filter.atTop,
      ([] : List Bool).length ≤ cfg.ctxBound κ ∧ 1 < cfg.maxCredit κ :=
    (Filter.Eventually.of_forall hadm).frequently
  have hsep := not_emulatesOn_voleACT_fact_execCut_immediateIssue cfg bitsPort t ∅ (by decide)
    (client := 1) (by decide) (by decide) le_rfl hfreq
  have hnoT : ¬ EmulatesOn (actPartyPort 1) bitsPort (voleACTExecCutTarget cfg 1 bitsPort) t
      (voleACTProtocol cfg 1) (fact 1 cfg.maxCredit cfg.ctxBound).toProtocol := fun h =>
    hsep (h.mono (fun _ hA => ⟨hA.1, trivial⟩) (fun _ hS => hS)
      (fun _ _ _ _ hZ => ⟨hZ.1, hZ.2.2⟩) (fun _ _ _ _ _ _ _ hT => hT))
  obtain ⟨budget, hpoly, _, hno⟩ :=
    exists_runtimeBudget_not_concreteEmulates_immediateIssue cfg (n := 1)
      (Res := RuntimeBudget) bitsPort ∅ (by decide) (client := 1) (by decide) (by decide)
      [] (amt := 1) le_rfl (fun κ => κ + 1) (PolynomiallyBounded.id.add (.const 1))
  exact ⟨fun h => hsep (h.mono (fun _ hA => hA) (fun _ hS => hS)
      (fun _ _ _ _ hZ => ⟨hZ.1, hZ.2.1⟩) (fun _ _ _ _ _ _ _ hT => hT)),
    hnoT, fun h => hnoT h.emulates, budget, hpoly, hno 0 (hadm 0) _ _ _ (by norm_num)⟩

private example (anyNull : ℕ → ProbComp (List Bool)) :
    let cfg := { tightStmtCfg with nullifierSample := anyNull }
    let t := factExecCutTarget 1 cfg.maxCredit cfg.ctxBound unitPort
    ¬ EmulatesOn (actPartyPort 1) unitPort (voleACTExecCutSource 1 unitPort) t
      (voleACTProtocol cfg 1) (fact 1 cfg.maxCredit cfg.ctxBound).toProtocol ∧
    ¬ EmulatesOn (actPartyPort 1) unitPort (voleACTExecCutTarget cfg 1 unitPort) t
      (voleACTProtocol cfg 1) (fact 1 cfg.maxCredit cfg.ctxBound).toProtocol ∧
    ¬ BoundedEmulation (actPartyPort 1) unitPort (actFullNetPort 1) (actBackPort 1)
      (voleACTProtocol cfg 1) (fact 1 cfg.maxCredit cfg.ctxBound).toProtocol ∧
    ∃ budget : ℕ → RuntimeBudget, RuntimeBudget.IsPolynomial budget ∧
      ¬ ConcreteEmulates
        (ConcreteProfile.ofRuntime (actPartyPort 1) unitPort
          (voleACTExecCutSource 1 unitPort) (fun _ => 0))
        (ConcreteProfile.ofRuntime (actPartyPort 1) unitPort t (fun _ => 0))
        (voleACTProtocol cfg 1) (fact 1 cfg.maxCredit cfg.ctxBound).toProtocol
        (fun _ r => r) (fun _ _ => (1 / 2 : ℝ≥0)) := by
  intro cfg t
  let C : Finset (Fin 2) := {0}
  have hsb : ∀ κ, [true].length ≤ cfg.ctxBound κ ∧ 1 < cfg.maxCredit κ ∧
      ∀ ck ∈ (ProbComp.eval (cfg.com.keyGen κ)).support,
        ∀ nf ∈ (ProbComp.eval (cfg.nullifierSample κ)).support,
          ∀ r ∈ (ProbComp.eval (cfg.com.openSample κ)).support,
            cfg.stmtBound κ < (encActNIZKStmt (ck,
              .issue ⟨[true], actCom cfg.toVOLEACTRelConfig κ ck nf [true] 1 r, 1⟩)).length :=
    fun _ => ⟨show 1 ≤ 8 by decide, show 1 < 16 by decide,
      fun _ _ _ _ _ _ => by enc_len [cfg, tightStmtCfg, encActNIZKStmt]⟩
  have hfreq : ∃ᶠ κ in Filter.atTop, _ := (Filter.Eventually.of_forall hsb).frequently
  have hsep := not_emulatesOn_voleACT_fact_execCut_stmtBound cfg unitPort t C (client := 1)
    (by decide) (by decide) le_rfl hfreq
  have hnoT : ¬ EmulatesOn (actPartyPort 1) unitPort (voleACTExecCutTarget cfg 1 unitPort) t
      (voleACTProtocol cfg 1) (fact 1 cfg.maxCredit cfg.ctxBound).toProtocol := fun h =>
    hsep (h.mono (fun _ hA => ⟨hA.1, trivial⟩) (fun _ hS => hS)
      (fun _ _ _ _ hZ => ⟨hZ.1, hZ.2.2⟩) (fun _ _ _ _ _ _ _ hT => hT))
  obtain ⟨budget, hpoly, _, hno⟩ :=
    exists_runtimeBudget_not_concreteEmulates_stmtBound cfg (n := 1)
      (Res := RuntimeBudget) unitPort C (client := 1) (by decide) (by decide)
      [true] (amt := 1) le_rfl (fun _ => 0) (.const 0)
  exact ⟨fun h => hsep (h.mono (fun _ hA => hA) (fun _ hS => hS)
      (fun _ _ _ _ hZ => ⟨hZ.1, hZ.2.1⟩) (fun _ _ _ _ _ _ _ hT => hT)),
    hnoT, fun h => hnoT h.emulates, budget, hpoly, hno 0 (hsb 0) _ _ _ (by norm_num)⟩

/-! ### 6. `#10521` echo-doubling separations and `maxCredit` threshold tightness -/

private def actDoubleAdv (n : ℕ) (NQ NR : Type) :
    Adversary (n + 1) (List Bool) (List Bool) NQ NR := fun _ _ =>
  { State := PUnit
    init := pure PUnit.unit
    handle := fun w => pure (w ++ w) }

private def actEchoEnv (n : ℕ) :
    Environment (n + 1) ACTInput (ACTOutput n) (List Bool) (List Bool) :=
  fun κ _ => do
    let _ ← OracleComp.iterate (κ + 1) queryAdv [true]
    return true

private def actSinglePingEnv (n : ℕ) :
    Environment (n + 1) ACTInput (ACTOutput n) Unit Unit :=
  fun _ _ => queryAdv () >>= fun _ => pure true

private theorem actDoubleAdv_steady {n : ℕ} {NQ NR : Type} (net : WordPort NQ NR) :
    SteadyAdversaryAdmissible net bitsPort (actDoubleAdv n NQ NR) := by
  let EArg := encHandlerCall (encPPTParam (n + 1)) (encFinite Unit) encBits
  have hout : ComputableInPolyTime
      ((fun ⟨_, ⟨_, w⟩, _⟩ => (w ++ w, ([] : List Bool))) :
        PPTParam (n + 1) × (Unit × List Bool) × List Bool → List Bool × List Bool)
      EArg (encProd encBits encBits) := by
    realize_ppt [EArg, encHandlerCall]
  refine ⟨⟨{
    codec := fun _ _ => punitWordCodec
    init := (ComputableInPolyTime.const (encIn := encPPTParam (n + 1)) (encOut := encBits)
      []).isPPTOn
    handle := hout.isOraclePPTOn.of_eq fun ⟨_, ⟨_, _⟩, _⟩ => by
      simp only [wordHandle, actDoubleAdv, punitWordCodec, WordInterface.net, StateT.run_pure,
        ProbOracleComp.lowerWith_pure]
      rfl
    normalize := ComputableInPolyTime.const []
    growth := fun _ _ => 0
    growth_poly := PolyBounded.const 0
    preserve := fun _ _ _ _ hm => by
      obtain ⟨_, _, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hm
      exact Nat.le_refl 0 }, fun _ _ _ => le_rfl⟩,
    ⟨fun _ _ => 0, ComputableInPolyTime.const 0, fun _ _ _ => OracleComp.IsCostBounded.pure _ 0⟩⟩

private theorem actEchoEnv_isPPT (n : ℕ) :
    (actEchoEnv n).IsPPT (actPartyPort n) bitsPort := by
  let iE := WordInterface.exec (actPartyPort n) bitsPort
  let stepFn (e : EnvParam) (w : List Bool) : FunctionOracleComp iE.Channel (List Bool) :=
    List.take e.replyBound <$>
      ProbOracleComp.query (spec := fun _ : iE.Channel × List Bool => List Bool) (Sum.inr (), w)
  have hstep : IsOraclePPTOn (encProd encEnvParam encBits) encBits fun p => stepFn p.1 p.2 :=
    IsOraclePPTOn.query_take (op := (Sum.inr () : iE.Channel))
      (ComputableInPolyTime.snd encEnvParam encBits)
      (by realize_ppt : ComputableInPolyTime (fun p : EnvParam × List Bool => p.1.replyBound)
        (encProd encEnvParam encBits) encUnary)
  have hlim : ComputableInPolyTime EnvParam.replyBound encEnvParam encUnary := by realize_ppt
  have hloop := IsOraclePPTOn.iterateWith_of_bounded_growth (input := encEnvParam)
    (stateEncoding := encBits) (step := stepFn)
    (by realize_ppt : ComputableInPolyTime (fun e : EnvParam => e.secParam + 1)
      encEnvParam encUnary)
    (ComputableInPolyTime.const [true]) hstep
    (by simpa only [encUnary_apply, List.length_replicate, Function.comp_def] using
      hlim.polyBounded_length)
    (fun e _ next hnext => by
      obtain ⟨w, _, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hnext
      simpa only [encBits_apply] using (List.length_take_le e.replyBound w).trans
        (Nat.le_add_left _ _))
  refine (hloop.map (ComputableInPolyTime.const (encIn := encBits) (encOut := encBool) true)).of_eq
    fun e => ?_
  dsimp only [actEchoEnv]
  rw [ProbOracleComp.lowerWith_bind, map_eq_bind_pure_comp]
  have hiter : ProbOracleComp.lowerWith iE e.replyBound
      (OracleComp.iterate (e.secParam + 1) queryAdv [true]) =
      OracleComp.iterate (e.secParam + 1)
        (fun y => ProbOracleComp.lowerWith iE e.replyBound (queryAdv y)) [true] := by
    simp only [ProbOracleComp.lowerWith, ProbOracleComp.simulate,
      OracleComp.substitute_eq_interpret, OracleComp.interpret_iterate]
  rw [hiter]
  refine congrArg₂ Bind.bind (congrArg (fun st => OracleComp.iterate (e.secParam + 1) st [true])
    (funext fun w => ?_)) (funext fun _ => by
      rw [ProbOracleComp.lowerWith_pure]
      rfl)
  simp only [stepFn, queryAdv, ProbOracleComp.lowerWith, ProbOracleComp.simulate_query,
    WordInterface.lowerQuery, iE, bitsPort, WordInterface.exec, WordInterface.sum,
    WordInterface.net, WordPort.ofDecoder, Decoder.bits, Sum.map_inr, Sum.elim_inr, encBits_apply,
    id_map]
  rfl

private theorem not_adversaryCap_actDoubleAdv {n : ℕ} {NQ NR : Type}
    (net : WordPort NQ NR) (C : Finset (Fin (n + 1))) :
    ¬ AdversaryCap (actPartyPort n) net bitsPort (actDoubleAdv n NQ NR) C (actEchoEnv n) := by
  rintro ⟨cap, hcap, hreach⟩
  have hp : ComputableInPolyTime (fun κ : ℕ => (⟨κ, 0, []⟩ : EnvParam)) encUnary encEnvParam := by
    realize_ppt
  obtain ⟨c, d, hcd⟩ := (hcap.comp hp).polyBounded_length.exists_le
  obtain ⟨κ, hκR⟩ := Filter.eventually_atTop.mp
    (Cslib.ForMathlib.eventually_mul_add_one_pow_lt_pow (c : ℝ) d (by norm_num : (1 : ℝ) < 2))
  have hle : cap ⟨κ, 0, []⟩ ≤ c * (κ + 1) ^ d := by
    simpa only [Function.comp_apply, encUnary_apply, List.length_replicate] using hcd κ
  have hlt : cap ⟨κ, 0, []⟩ < 2 ^ κ := lt_of_le_of_lt hle (by exact_mod_cast hκR κ le_rfl)
  let iI := WordInterface.exec (actPartyPort n) net
  let iE := WordInterface.exec (actPartyPort n) bitsPort
  let oracle : iI.Channel × List Bool → StateT PUnit PMF (List Bool) := fun _ s => PMF.pure ([], s)
  have hfit := hreach ⟨κ, 0, []⟩ PUnit oracle .unit .unit (by
    change PUnit.unit ∈ (ProbComp.eval (pure PUnit.unit)).support
    simp)
  let m := liftAdversary (n := n + 1) (In := ACTInput) (Out := ACTOutput n)
    (actDoubleAdv n NQ NR κ C)
  have hiter : ∀ (k : ℕ) {α : Type} (sA : m.State) (sO : PUnit)
      (cont : List Bool → ProbOracleComp (execSpec (n + 1) ACTInput (ACTOutput n)
        (List Bool) (List Bool)) α),
      RepliesFitOn m iI iE 0 (cap ⟨κ, 0, []⟩) oracle
        (OracleComp.iterate k queryAdv [true] >>= cont) sA sO →
      (0 < k → 2 ^ k ≤ cap ⟨κ, 0, []⟩) ∧
        RepliesFitOn m iI iE 0 (cap ⟨κ, 0, []⟩) oracle
          (cont (List.replicate (2 ^ k) true)) sA sO := by
    intro k
    induction k with
    | zero =>
      intro α sA sO cont hf
      rw [OracleComp.iterate_zero, pure_bind] at hf
      exact ⟨fun h => absurd h (Nat.lt_irrefl 0), hf⟩
    | succ k ih =>
      intro α sA sO cont hf
      rw [OracleComp.iterate_succ, bind_assoc] at hf
      have h1 := (ih sA sO (fun w => queryAdv w >>= cont) hf).2
      generalize hpr : (queryAdv (List.replicate (2 ^ k) true) >>= cont) = prog at h1
      dsimp only [queryAdv] at hpr
      cases h1 with
      | pure _ _ _ => cases hpr
      | coin _ => cases hpr
      | query fits next =>
        cases hpr
        let w2 := List.replicate (2 ^ k) true ++ List.replicate (2 ^ k) true
        have hmem : ((w2, sA), sO) ∈ (ProbOracleComp.runWith oracle
            (ProbOracleComp.lowerWith iI 0
              ((m.handle (.inr (List.replicate (2 ^ k) true))).run sA)) sO).support := by
          change ((w2, sA), sO) ∈ (ProbOracleComp.runWith oracle
            (ProbOracleComp.lowerWith iI 0 (pure (w2, sA))) sO).support
          simp [ProbOracleComp.lowerWith_pure, ProbOracleComp.runWith_pure]
        have hrep : w2 = List.replicate (2 ^ (k + 1)) true := by
          simp only [w2, ← List.replicate_add, pow_succ, mul_two]
        have hlen := fits _ hmem
        have hnext := next _ hmem
        rw [hrep] at hlen hnext
        exact ⟨fun _ => by simpa [iE, bitsPort, WordInterface.exec, WordInterface.sum,
          WordInterface.net, WordPort.ofDecoder] using hlen, hnext⟩
  have hge := (hiter (κ + 1) .unit .unit (fun _ => pure true) hfit).1 (Nat.succ_pos κ)
  have hpow : 2 ^ κ ≤ 2 ^ (κ + 1) := Nat.pow_le_pow_right (by omega) (Nat.le_succ κ)
  omega

private theorem act_echoDoubling_adversaryCap_separation (cfg : VOLEACTConfig) (n : ℕ)
    (maxCredit ctxBound : ℕ → ℕ) (C : Finset (Fin (n + 1))) :
    let Ar := actDoubleAdv n (RoutedNetQ (n + 1) ACTInput (ACTFullNetQ n))
      (RoutedNetR (ACTOutput n) (ACTFullNetR n))
    let Ai := actDoubleAdv n (RoutedNetQ (n + 1) ACTInput ACTBackQ)
      (RoutedNetR (ACTOutput n) (ACTBackR n))
    SteadyAdversaryAdmissible (actRealNetPort n) bitsPort Ar ∧
      SteadyAdversaryAdmissible (actIdealNetPort n) bitsPort Ai ∧
      (voleACTExecCutSource n bitsPort).Eligible bitsPort Ar ∧
      (Profile.all (actRealNetPort n)).Tests (actPartyPort n) bitsPort Ar C (actEchoEnv n) ∧
      (Profile.all (actIdealNetPort n)).Eligible bitsPort Ai ∧
      (Profile.all (actIdealNetPort n)).Tests (actPartyPort n) bitsPort Ai C (actEchoEnv n) ∧
      ¬ AdversaryCap (actPartyPort n) (actRealNetPort n) bitsPort Ar C (actEchoEnv n) ∧
      ¬ AdversaryCap (actPartyPort n) (actIdealNetPort n) bitsPort Ai C (actEchoEnv n) ∧
      ¬ (voleACTExecCutSource n bitsPort).Tests (actPartyPort n) bitsPort Ar C (actEchoEnv n) ∧
      ¬ (voleACTExecCutTarget cfg n bitsPort).Tests (actPartyPort n) bitsPort Ar C (actEchoEnv n) ∧
      ¬ (factExecCutTarget n maxCredit ctxBound bitsPort).Tests (actPartyPort n) bitsPort Ai C
          (actEchoEnv n) := by
  intro Ar Ai
  have hSr := actDoubleAdv_steady (n := n) (actRealNetPort n)
  have hSi := actDoubleAdv_steady (n := n) (actIdealNetPort n)
  obtain ⟨cR, _⟩ := hSr.steady
  obtain ⟨cI, _⟩ := hSi.steady
  have hZ := actEchoEnv_isPPT n
  have hnr := not_adversaryCap_actDoubleAdv (actRealNetPort n) C
  have hni := not_adversaryCap_actDoubleAdv (actIdealNetPort n) C
  have hAr : Ar.IsPPT (actRealNetPort n) bitsPort := ⟨cR⟩
  exact ⟨hSr, hSi, ⟨hAr, hSr.requestCostBounded⟩, ⟨hZ, trivial⟩, ⟨⟨cI⟩, trivial⟩, ⟨hZ, trivial⟩,
    hnr, hni, fun hsrc => hnr ((hAr.liftAdversary
      (party := actPartyPort n)).replyCapOn_of_cost C _ hsrc.2),
    fun ht => hnr ht.2.1, fun ht => hni ht.2.1⟩

private example :
    (actEchoEnv 0).IsPPT (actPartyPort 0) bitsPort ∧
    (factPollDoublingSim 1 1).IsPPT (actIdealNetPort 1) unitPort ∧
    ¬ ProtocolCap (actPartyPort 1) (actBackPort 1)
      (fact 1 (fun _ => 2) (fun _ => 0)).toProtocol (factPollDoublingSim 1 1) {1}
      (actSinglePingEnv 1) ∧
    (factOnInput (fun _ => 0) (fun _ => 0) (1 : Fin 2) (.issueReq [] 1)
      { secParam := 0, corrupt := {1} }).1 = none ∧
    (factOnInput (fun _ => 1) (fun _ => 0) (1 : Fin 2) (.issueReq [] 1)
      { secParam := 0, corrupt := {1} }).1 = none ∧
    (factOnInput (fun _ => 2) (fun _ => 0) (1 : Fin 2) (.issueReq [] 1)
      { secParam := 0, corrupt := {1} }).1 = some (.issueId 0) := by
  rcases fact_pollDoubling_protocolCap_separation (n := 1) (fun _ => 2) (fun _ => 0) {1}
    (client := 1) (by decide) (by decide)
    (Filter.Eventually.of_forall fun _ => le_rfl).frequently with ⟨hE, _, _, _, hnp, _⟩
  exact ⟨actEchoEnv_isPPT 0, hE.1, hnp, rfl, rfl, rfl⟩

private example :
    ¬ (voleACTExecCutSource 0 bitsPort).Tests (actPartyPort 0) bitsPort
      (actDoubleAdv 0 _ _) ∅ (actEchoEnv 0) ∧
    ¬ (factExecCutTarget 1 scaleCfg.maxCredit scaleCfg.ctxBound bitsPort).Tests
      (actPartyPort 1) bitsPort (actDoubleAdv 1 _ _) Finset.univ (actEchoEnv 1) ∧
    ¬ (factExecCutTarget 1 (fun _ => 2) (fun _ => 0) unitPort).Tests
      (actPartyPort 1) unitPort (factPollDoublingSim 1 1) Finset.univ (actSinglePingEnv 1) := by
  have h0 := act_echoDoubling_adversaryCap_separation baseCfg 0 (fun _ => 0) (fun _ => 0) ∅
  have h1 := act_echoDoubling_adversaryCap_separation scaleCfg 1 scaleCfg.maxCredit
    scaleCfg.ctxBound Finset.univ
  have hp := fact_pollDoubling_protocolCap_separation (n := 1) (fun _ => 2) (fun _ => 0)
    Finset.univ (client := 1) (by decide) (by decide)
    (Filter.Eventually.of_forall fun _ => le_rfl).frequently
  rcases h0 with ⟨_, _, _, _, _, _, _, _, hns, _, _⟩
  rcases h1 with ⟨_, _, _, _, _, _, _, _, _, _, hnf⟩
  rcases hp with ⟨_, _, _, _, _, hnp⟩
  exact ⟨hns, hnf, hnp⟩

end CslibFrontierTests.Crypto.UCVOLEACTExecCut
