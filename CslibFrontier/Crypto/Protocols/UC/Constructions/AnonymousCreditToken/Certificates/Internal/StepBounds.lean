/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Computational
public import CslibFrontier.Crypto.Protocols.UC.Constructions.AnonymousCreditToken.Certificates.Internal.StateCodec
public import CslibFrontier.Crypto.Protocols.UC.PPT.RepliesFitPost
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Crypto.Protocols.UC.Constructions.AnonymousCreditToken.Certificates.Internal.StateBounds
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators
import CslibFrontier.Languages.Probabilistic.QueryCount.QueriesSatisfy
import CslibFrontier.Tactic.EncLen

/-!
# Internal Step-Preservation, Direct Query/Reply Caps, and `fnizk` Bounds for VOLE-ACT

Per-operation `StateBounded` preservation, `1`-external-query bounds, and direct outgoing-query and
reply-length bounds across `voleACTOnInput`, `voleACTOnNet`, and
`routeCorrupt C (hybridWrap (voleACTHybrid cfg n κ C))`, together with the packaged polynomial
encoded-state invariant `exists_voleACT_state_inv`, the computability-free polynomial query/reply
invariant `exists_voleACT_cap_inv` (requiring only `IsPPTOn` for `cfg.nullifierSample`, and no
computability assumptions on `maxCredit`, `ctxBound`, `stmtBound`, `witBound`, `proofBound`,
`anonReqBound`, or `anonRepBound`), the computability-free `NIZKStateBounded` invariant and
`nizkReplyBound`, and the joint step `voleACT_joint_step`.

Lives under `Cslib.Crypto.Protocols.UC.VOLEACT.Internal` (privately imported by
`Certificates.lean`, not part of the public `VOLEACT` API). Uses no `Prop`-valued structures.

## Main definitions

* `NIZKStateBounded`: computability-free step-indexed queue-length, pending-statement/proof, and
  delivered-proof-length invariant on `NIZKState n`.
* `nizkReplyBound`: explicit polynomial per-activation reply-length envelope for statically routed
  `fnizk`.

## Main results

* `exists_voleACT_state_inv`: polynomial encoded-state bound `cS * (κ + rb + B + 1) ^ dS` and
  step-indexed reachable-state invariant for `voleACTHybrid cfg n` given a `fanon` certificate.
* `exists_voleACT_cap_inv`: computability-free polynomial outgoing-query and reply-length invariant
  for non-forwarded activations of `voleACTHybrid cfg n` (given only `nullifierSample` PPT).
* `nizkStateBounded_init`: initial `fnizk` state satisfies `NIZKStateBounded B Q 0`.
* `voleACT_joint_step`: single-activation joint `(VOLEACTState, NIZKState)` `RepliesFitPost` step
  for `RepliesFitPost.runFrom_comp_of_inv`.
-/

public section

namespace Cslib.Crypto.Protocols.UC.VOLEACT.Internal

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Probability
open Cslib.Crypto.AnonymousToken Cslib.Crypto.AnonymousToken.Unlinkability
open Turing.MultiTapeTM

/-! ### 1. Combined single-activation `StepOK` and `fnizk` port-length helpers -/

private def StepOK {n : ℕ} {α : Type} (rb Q : ℕ)
    (prog : ProbOracleComp (partySpec (n + 1) NIZKInput NIZKOutput) α)
    (post : α → Prop) : Prop :=
  prog.IsQueryBounded 1 ∧
    prog.QueriesSatisfy (fun pq => ((nizkPartyPort n).query pq).length ≤ Q) ∧
    ∀ y ∈ OracleComp.support
      (ProbOracleComp.lowerWith (WordInterface.net (nizkPartyPort n)) rb prog), post y

private def PartyPost {n : ℕ} (anonSz : AnonState n → ℕ) (bp : BoundParams) (k : ℕ)
    (y : PartyOut n) : Prop :=
  ((actPartyPort n).reply y.1).length + 2 ≤ bp.actBound n ∧ StateBounded anonSz bp k y.2

private def NetPost {n : ℕ} (anonSz : AnonState n → ℕ) (bp : BoundParams) (k : ℕ)
    (y : NetOut n) : Prop :=
  ((actNetPort n).reply y.1).length + 2 ≤ bp.actBound n ∧ StateBounded anonSz bp k y.2

private theorem StepOK.pure {n rb Q : ℕ} {α : Type} {a : α} {post : α → Prop} (h : post a) :
    StepOK (n := n) rb Q (Pure.pure a) post :=
  ⟨.pure a 1, .pure a, fun _ hy => WordInterface.eq_of_mem_lowerWith_pure hy ▸ h⟩

private theorem StepOK.sample_pure {n rb Q : ℕ} {α β : Type} {p : ProbComp α} {f : α → β}
    {post : β → Prop} (h : ∀ a ∈ p.eval.support, post (f a)) :
    StepOK (n := n) rb Q (ProbOracleComp.sample p >>= fun a => Pure.pure (f a)) post := by
  refine ⟨((ProbOracleComp.IsQueryBounded.sample p).bind fun _ => .pure _ 1).mono (by omega),
    OracleComp.QueriesSatisfy.bind_iff.mpr
      ⟨ProbOracleComp.QueriesSatisfy.sample p, fun _ _ => .pure _⟩,
    fun y hy => ?_⟩
  obtain ⟨a, ha, hret⟩ := WordInterface.mem_lowerWith_bind_iff.mp hy
  rw [ProbOracleComp.lowerWith_sample, ProbOracleComp.support_sample] at ha
  exact WordInterface.eq_of_mem_lowerWith_pure hret ▸ h a ha

private theorem StepOK.query {cfg : VOLEACTConfig} {n Q : ℕ} {anonSz : AnonState n → ℕ}
    {bp : BoundParams} {β : Type} (hbp : BoundParamsOK cfg anonSz bp)
    {q : Fin (n + 1) × NIZKInput} {f : Option NIZKOutput → β} {post : β → Prop}
    (hq : ((nizkPartyPort n).query q).length ≤ Q)
    (h : ∀ out, ((nizkPartyPort n).reply out).length ≤ bp.rbDec → post (f out)) :
    StepOK bp.rb Q
      (ProbOracleComp.query (spec := partySpec (n + 1) NIZKInput NIZKOutput) q >>=
        fun out => Pure.pure (f out)) post := by
  refine ⟨(ProbOracleComp.IsQueryBounded.query q).bind_pure,
    OracleComp.QueriesSatisfy.liftBind_iff.mpr ⟨hq, fun _ => .pure _⟩, fun y hy => ?_⟩
  obtain ⟨out, hout, hret⟩ := WordInterface.mem_lowerWith_bind_iff.mp hy
  obtain ⟨u, hu, rfl⟩ :=
    (WordInterface.net (nizkPartyPort n)).exists_word_of_mem_support_lowerWith_query bp.rb q hout
  exact WordInterface.eq_of_mem_lowerWith_pure hret ▸ h _ (hbp.rbDec_le hu)

private theorem StepOK.sample2_query {cfg : VOLEACTConfig} {n Q : ℕ} {anonSz : AnonState n → ℕ}
    {bp : BoundParams} {α₁ α₂ β : Type} (hbp : BoundParamsOK cfg anonSz bp)
    {p₁ : ProbComp α₁} {p₂ : ProbComp α₂}
    {q : α₁ → α₂ → Fin (n + 1) × NIZKInput} {f : α₁ → α₂ → Option NIZKOutput → β}
    {post : β → Prop}
    (h : ∀ a ∈ p₁.eval.support, ∀ b ∈ p₂.eval.support,
      ((nizkPartyPort n).query (q a b)).length ≤ Q ∧
        ∀ out, ((nizkPartyPort n).reply out).length ≤ bp.rbDec → post (f a b out)) :
    StepOK bp.rb Q
      (ProbOracleComp.sample p₁ >>= fun a => ProbOracleComp.sample p₂ >>= fun b =>
        ProbOracleComp.query (spec := partySpec (n + 1) NIZKInput NIZKOutput) (q a b) >>=
          fun out => Pure.pure (f a b out)) post := by
  refine ⟨((ProbOracleComp.IsQueryBounded.sample p₁).bind fun _ =>
      (ProbOracleComp.IsQueryBounded.sample p₂).bind fun _ =>
        (ProbOracleComp.IsQueryBounded.query _).bind_pure).mono (by omega),
    OracleComp.QueriesSatisfy.bind_iff.mpr
      ⟨ProbOracleComp.QueriesSatisfy.sample p₁, fun a ha => ?_⟩,
    fun y hy => ?_⟩
  · rw [ProbOracleComp.support_sample] at ha
    exact OracleComp.QueriesSatisfy.bind_iff.mpr ⟨ProbOracleComp.QueriesSatisfy.sample p₂,
      fun b hb => OracleComp.QueriesSatisfy.liftBind_iff.mpr
        ⟨(h a ha b (by rwa [ProbOracleComp.support_sample] at hb)).1, fun _ => .pure _⟩⟩
  · obtain ⟨a, ha, hy⟩ := WordInterface.mem_lowerWith_bind_iff.mp hy
    obtain ⟨b, hb, hy⟩ := WordInterface.mem_lowerWith_bind_iff.mp hy
    rw [ProbOracleComp.lowerWith_sample, ProbOracleComp.support_sample] at ha hb
    exact (StepOK.query hbp (h a ha b hb).1 (h a ha b hb).2).2.2 y hy

private theorem party_none_le (n : ℕ) (bp : BoundParams) :
    ((actPartyPort n).reply none).length + 2 ≤ bp.actBound n := by
  enc_len [actPartyPort, WordPort.party, BoundParams.actBound]

private theorem net_ack_le (n : ℕ) (bp : BoundParams) :
    ((actNetPort n).reply .ack).length + 2 ≤ bp.actBound n := by
  enc_len [actNetPort, WordPort.ofEquiv, WordPort.ofDecoder, actNetREquiv, encACTNetRSum,
    encUnit_apply, BoundParams.actBound, Function.Embedding.trans_apply, Equiv.coe_toEmbedding,
    Equiv.coe_fn_mk]

private theorem nizk_proveHandle_le {n m L : ℕ}
    (h : ((nizkPartyPort n).reply (some (.proveHandle m))).length ≤ L) :
    (encNat m).length ≤ L := by
  enc_len [nizkPartyPort, WordPort.party, nizkInputPort, WordPort.ofEquiv, WordPort.ofDecoder,
    nizkOutputEquiv, Function.Embedding.trans_apply, Equiv.coe_toEmbedding, Equiv.coe_fn_mk] at h

private theorem nizk_proof_le {n L : ℕ} {π : List Bool}
    (h : ((nizkPartyPort n).reply (some (.proof π))).length ≤ L) : π.length ≤ L := by
  enc_len [nizkPartyPort, WordPort.party, nizkInputPort, WordPort.ofEquiv, WordPort.ofDecoder,
    nizkOutputEquiv, Function.Embedding.trans_apply, Equiv.coe_toEmbedding, Equiv.coe_fn_mk] at h

private theorem nizk_verifyHandle_le {n m L : ℕ}
    (h : ((nizkPartyPort n).reply (some (.verifyHandle m))).length ≤ L) :
    (encNat m).length ≤ L := by
  enc_len [nizkPartyPort, WordPort.party, nizkInputPort, WordPort.ofEquiv, WordPort.ofDecoder,
    nizkOutputEquiv, Function.Embedding.trans_apply, Equiv.coe_toEmbedding, Equiv.coe_fn_mk] at h

private theorem nizk_poll_len_le {n : ℕ} (bp : BoundParams) (i : Fin (n + 1)) {h : ℕ}
    (hh : (encNat h).length ≤ bp.W) :
    ((nizkPartyPort n).query (i, .pollProof h)).length ≤ bp.actBound n ∧
      ((nizkPartyPort n).query (i, .pollVerify h)).length ≤ bp.actBound n := by
  have hi : (encFinEnum (Fin (n + 1)) i).length < n + 1 := by
    simpa only [Nat.card_fin] using length_encFinEnum_lt i
  constructor <;>
    enc_len [nizkPartyPort, WordPort.party, nizkInputPort, WordPort.ofEquiv, WordPort.ofDecoder,
      nizkInputEquiv, BoundParams.actBound, Function.Embedding.trans_apply, Equiv.coe_toEmbedding,
      Equiv.coe_fn_mk]

private theorem nizk_issueStmt_len_le {W : ℕ} {ck ctx c : List Bool} {amt : ℕ}
    (hck : ck.length ≤ W) (hctx : ctx.length ≤ W) (hc : c.length ≤ W)
    (hamt : (encNat amt).length ≤ W) :
    (encActNIZKStmt (ck, .issue ⟨ctx, c, amt⟩)).length ≤ 11 * W + 6 := by
  enc_len [encActNIZKStmt, encProofStatement, encOfEquiv, proofStatementEquivSum,
    encIssueStmt_apply, Function.Embedding.trans_apply, Equiv.coe_toEmbedding, Equiv.coe_fn_mk]

private theorem nizk_spendStmt_len_le {W : ℕ} {ck pk ctx nf c' : List Bool} {d : ℕ}
    (hck : ck.length ≤ W) (hpk : pk.length ≤ W) (hctx : ctx.length ≤ W) (hnf : nf.length ≤ W)
    (hd : (encNat d).length ≤ W) (hc : c'.length ≤ W) :
    (encActNIZKStmt (ck, .spend ⟨pk, ctx, nf, d, c'⟩)).length ≤ 11 * W + 6 := by
  enc_len [encActNIZKStmt, encProofStatement, encOfEquiv, proofStatementEquivSum,
    encSpendStmt_apply, Function.Embedding.trans_apply, Equiv.coe_toEmbedding, Equiv.coe_fn_mk]

private theorem nizk_pair_query_len_le {n : ℕ} (bp : BoundParams) (i : Fin (n + 1))
    {st w : List Bool} (hst : st.length ≤ 11 * bp.W + 6) (hw : w.length ≤ 13 * bp.W + 7) :
    ((nizkPartyPort n).query (i, .prove st w)).length ≤ bp.actBound n ∧
      ((nizkPartyPort n).query (i, .verify st w)).length ≤ bp.actBound n := by
  have hi : (encFinEnum (Fin (n + 1)) i).length < n + 1 := by
    simpa only [Nat.card_fin] using length_encFinEnum_lt i
  constructor <;>
    enc_len [nizkPartyPort, WordPort.party, nizkInputPort, WordPort.ofEquiv, WordPort.ofDecoder,
      nizkInputEquiv, BoundParams.actBound, Function.Embedding.trans_apply, Equiv.coe_toEmbedding,
      Equiv.coe_fn_mk]

private theorem replaySpent_map_bounded {cfg : VOLEACTConfig} {n : ℕ} {anonSz : AnonState n → ℕ}
    {bp : BoundParams} (hbp : BoundParamsOK cfg anonSz bp) {k : ℕ} (hk : k ≤ bp.B)
    {s : VOLEACTState n} (hs : StateBounded anonSz bp k s) (sid : ℕ) (d : IssuerSpendData)
    {rec : SpentRecord} (hrec : srOK bp rec) :
    StateBounded anonSz bp (k + 1)
      { s with
        anon := anonSendReply cfg d.hAnon
          (encSpendRepWire (spentReplyFor rec d.debit d.changeCom)) s.anon
        issuerSpends := s.issuerSpends.set sid
          (.decided ((spentReplyFor rec d.debit d.changeCom).map Prod.fst)) } := by
  have heq : (spentReplyFor rec d.debit d.changeCom).map Prod.fst =
      (spentReplyFor rec d.debit d.changeCom).elim none (fun p => some p.1) := by
    cases spentReplyFor rec d.debit d.changeCom <;> rfl
  rw [heq]
  exact replaySpent_bounded hbp hk hs sid d hrec

/-! ### 2. `StepOK` for `voleACTOnInput` -/

private theorem stepOK_spendRefund {cfg : VOLEACTConfig} {n : ℕ} {anonSz : AnonState n → ℕ}
    {bp : BoundParams} (hbp : BoundParamsOK cfg anonSz bp) {k : ℕ} (hk : k < bp.B)
    {s : VOLEACTState n} (hs : StateBounded anonSz bp k s) (sid : ℕ) (r? : Option ℕ)
    (hq : ((actPartyPort n).query (0, .spendRefund sid r?)).length ≤ bp.B) :
    StepOK bp.rb (bp.actBound n) ((voleACTOnInput cfg 0 (.spendRefund sid r?)).run s)
      (PartyPost anonSz bp (k + 1)) := by
  have hn := party_none_le n bp
  dsimp only [voleACTOnInput, StateT.run]
  simp only [↓reduceIte]
  rcases hget : s.issuerSpends[sid]? with _ | (_ | _ | d | _) <;>
    try exact .pure ⟨hn, hs.succ⟩
  have hd : isdOK bp d := hs.isp.2 _ (List.mem_of_getElem? hget)
  dsimp only
  cases hfs : s.findSpentRecord d.ctx d.nf with
  | some rec =>
    exact .pure ⟨hn, replaySpent_map_bounded hbp hk.le hs sid d
      (hs.sr.2 rec (List.mem_of_find?_eq_some hfs))⟩
  | none =>
    dsimp only
    by_cases hrej : s.isRejectedSpend d.ctx d.nf d.debit d.changeCom = true
    · simp only [hrej, ↓reduceIte]
      exact .pure ⟨hn, rejectSpend_bounded hbp hk.le hs sid hd false⟩
    · simp only [hrej, Bool.false_eq_true, ↓reduceIte]
      cases r? with
      | none => exact .pure ⟨hn, rejectSpend_bounded hbp hk.le hs sid hd true⟩
      | some r =>
        dsimp only
        split_ifs <;> try exact .pure ⟨hn, hs.succ⟩
        cases hsk : s.issuerSK with
        | none => exact .pure ⟨hn, hs.succ⟩
        | some sk =>
          have hrL : (encNat r).length ≤ bp.B := by
            enc_len [actPartyPort, WordPort.party, actInputPort, actInputEquiv, encACTInSum,
              Function.Embedding.trans_apply, Equiv.coe_toEmbedding, Equiv.coe_fn_mk] at hq
          refine .sample_pure fun σ' hσ' => ?_
          split_ifs
          · have hs0 := hs
            have hd0 := hd
            rcases hs with ⟨_, _, _, hskB, _⟩
            rcases hd with ⟨_, _, _, _, hcc⟩
            have hσL := hbp.sign_le (hskB sk hsk) hcc hrL hσ'
            exact ⟨hn, hsk ▸ acceptSpend_bounded hbp hk.le hs0 sid hd0 hrL hσL⟩
          · exact ⟨hn, hs.succ⟩

private theorem stepOK_issueDecide {cfg : VOLEACTConfig} {n : ℕ} {anonSz : AnonState n → ℕ}
    {bp : BoundParams} (hbp : BoundParamsOK cfg anonSz bp) {k : ℕ}
    {s : VOLEACTState n} (hs : StateBounded anonSz bp k s) (idx : ℕ) (acc : Bool) :
    StepOK bp.rb (bp.actBound n) ((voleACTOnInput cfg 0 (.issueDecide idx acc)).run s)
      (PartyPost anonSz bp (k + 1)) := by
  have hn := party_none_le n bp
  dsimp only [voleACTOnInput, StateT.run]
  simp only [↓reduceIte]
  rcases hget : s.issuerIssues[idx]? with _ | ⟨_, _, _, _, _, _ | _ | _⟩ <;>
    try exact .pure ⟨hn, hs.succ⟩
  dsimp only
  have hs0 := hs
  rcases hs with ⟨hsec, hck, hpk, hskB, ha, hci, hii, hcs, his, hsn, hw, hsr, hrs⟩
  rcases hii.2 _ (List.mem_of_getElem? hget) with ⟨hrid, hctx, hamt, hcom, _⟩
  cases acc
  · refine .pure ⟨hn, hsec, hck, hpk, hskB, ha.succ, hci.succ, (hii.set ?_).succ,
      hcs.succ_cs, his.succ, hsn.succ, fun j => (hw j).succ_note, hsr.succ, hrs.succ⟩
    exact ⟨hrid, hctx, hamt, hcom, forall_mem_none⟩
  · cases hsk : s.issuerSK with
    | none => exact .pure ⟨hn, hs0.succ⟩
    | some sk =>
      refine .sample_pure fun σ hσ => ?_
      have hσL := hbp.sign_le (hskB sk hsk) hcom
        ((length_encNat_le_self 0).trans (Nat.zero_le _)) hσ
      refine ⟨hn, hsec, hck, hpk, hsk ▸ hskB, ha.succ, hci.succ, (hii.set ?_).succ,
        hcs.succ_cs, his.succ, hsn.succ, fun j => (hw j).succ_note, hsr.succ, hrs.succ⟩
      exact ⟨hrid, hctx, hamt, hcom, forall_mem_some (hσL.trans bp.sigB_le_W)⟩

private theorem stepOK_issueReq {cfg : VOLEACTConfig} {n : ℕ} {anonSz : AnonState n → ℕ}
    {bp : BoundParams} (hbp : BoundParamsOK cfg anonSz bp) {k : ℕ} (hk : k < bp.B)
    {i : Fin (n + 1)} (hi : i ≠ 0) (ctx : List Bool) (amt : ℕ)
    (hq : ((actPartyPort n).query (i, .issueReq ctx amt)).length ≤ bp.B)
    {s : VOLEACTState n} (hs : StateBounded anonSz bp k s) :
    StepOK bp.rb (bp.actBound n) ((voleACTOnInput cfg i (.issueReq ctx amt)).run s)
      (PartyPost anonSz bp (k + 1)) := by
  have hn := party_none_le n bp
  dsimp only [voleACTOnInput, StateT.run]
  simp only [hi, ↓reduceIte]
  split_ifs <;> try exact .pure ⟨hn, hs.succ⟩
  have hqL : ctx.length ≤ bp.B ∧ (encNat amt).length ≤ bp.B := by
    enc_len [actPartyPort, WordPort.party, actInputPort, actInputEquiv, encACTInSum,
      Function.Embedding.trans_apply, Equiv.coe_toEmbedding, Equiv.coe_fn_mk] at hq
  refine .sample2_query hbp fun nf hnf r hr => ?_
  have hs0 := hs
  rcases hs with ⟨hsec, hck, hpk, hskB, ha, hci, hii, hcs, his, hsn, hw, hsr, hrs⟩
  rcases hbp with ⟨_, _, _, hnfB, hopB, hcomB, _, _, _, _⟩
  have hnfL := hnfB nf (hsec ▸ hnf)
  have hrL := hopB r (hsec ▸ hr)
  have hcL := hcomB s.ck nf ctx amt r hck hnfL hqL.1 (by omega) hrL
  rw [← hsec] at hcL
  have hW : bp.nfB ≤ bp.W ∧ bp.openB ≤ bp.W := by
    dsimp only [BoundParams.W]
    omega
  refine ⟨(nizk_pair_query_len_le bp i
    (nizk_issueStmt_len_le (hck.trans bp.ckB_le_W) (hqL.1.trans bp.B_le_W)
      (hcL.trans bp.comB_le_W) (hqL.2.trans bp.B_le_W)) (by
        enc_len [encProofWitness, encOfEquiv, proofWitnessEquivSum, encIssueWit_apply,
          Function.Embedding.trans_apply, Equiv.coe_toEmbedding, Equiv.coe_fn_mk])).1,
    fun out hout => ?_⟩
  rcases out with _ | (hP | _ | _ | _) <;> try exact ⟨hn, hs0.succ⟩
  have hhP := (nizk_proveHandle_le hout).trans bp.rbDec_le_W
  have hciL := hci.1
  have hrid := bp.encNat_le_W (m := s.clientIssues.length) (by omega)
  refine ⟨?_, hsec, hck, hpk, hskB, ha.succ,
    hci.snoc ⟨hhP, hqL.1, hqL.2, hnfL, hrL.trans hW.2, hcL⟩,
    hii.succ, hcs.succ_cs, his.succ, hsn.succ, fun j => (hw j).succ_note, hsr.succ, hrs.succ⟩
  enc_len [actPartyPort, WordPort.party, actInputPort, actOutputEquiv, encACTOutSum,
    BoundParams.actBound, Function.Embedding.trans_apply, Equiv.coe_toEmbedding, Equiv.coe_fn_mk]

private theorem stepOK_spendReq {cfg : VOLEACTConfig} {n : ℕ} {anonSz : AnonState n → ℕ}
    {bp : BoundParams} (hbp : BoundParamsOK cfg anonSz bp) {k : ℕ} (hk : k < bp.B)
    {i : Fin (n + 1)} (hi : i ≠ 0) (nid : ℕ) (ctx : List Bool) (d : ℕ)
    (hq : ((actPartyPort n).query (i, .spendReq nid ctx d)).length ≤ bp.B)
    {s : VOLEACTState n} (hs : StateBounded anonSz bp k s) :
    StepOK bp.rb (bp.actBound n) ((voleACTOnInput cfg i (.spendReq nid ctx d)).run s)
      (PartyPost anonSz bp (k + 1)) := by
  have hn := party_none_le n bp
  dsimp only [voleACTOnInput, StateT.run]
  simp only [hi, ↓reduceIte]
  split_ifs <;> try exact .pure ⟨hn, hs.succ⟩
  rcases hpk0 : s.issuerPK with _ | pk <;>
    rcases hf : findVOLEACTNoteIdx (s.wallets i) nid ctx with _ | ⟨old, _⟩ <;>
    try exact .pure ⟨hn, hs.succ⟩
  dsimp only
  split_ifs <;> try exact .pure ⟨hn, hs.succ⟩
  have hqL : (encNat nid).length ≤ bp.B ∧ ctx.length ≤ bp.B ∧ (encNat d).length ≤ bp.B := by
    enc_len [actPartyPort, WordPort.party, actInputPort, actInputEquiv, encACTInSum,
      Function.Embedding.trans_apply, Equiv.coe_toEmbedding, Equiv.coe_fn_mk] at hq
  refine .sample2_query hbp fun nf' hnf r' hr => ?_
  have hs0 := hs
  rcases hs with ⟨hsec, hck, hpk, hskB, ha, hci, hii, hcs, his, hsn, hw, hsr, hrs⟩
  rcases (hw i).2 old (List.fst_mem_of_mem_zipIdx (List.mem_of_find?_eq_some hf)) with
    ⟨_, honf, _, hocr, horf, hoop, _, hosig⟩
  have htL : (encNat (old.balance - d)).length ≤ bp.B + (k + 1) := by
    have h1 : old.credit < 2 ^ (bp.B + k) := Nat.size_le.mp (length_encNat_eq_size _ ▸ hocr)
    have h2 : old.refund < 2 ^ (bp.B + k) :=
      Nat.size_le.mp (length_encNat_eq_size _ ▸ horf.trans (Nat.le_add_right _ _))
    rw [length_encNat_eq_size, Nat.size_le, ← Nat.add_assoc, pow_succ]
    dsimp only [VOLEACTNote.balance]
    omega
  rcases hbp with ⟨_, _, _, hnfB, hopB, hcomB, _, _, _, _⟩
  have hnfL := hnfB nf' (hsec ▸ hnf)
  have hrL := hopB r' (hsec ▸ hr)
  have hcL := hcomB s.ck nf' ctx (old.balance - d) r' hck hnfL hqL.2.1 (by omega) hrL
  rw [← hsec] at hcL
  have hW : bp.nfB ≤ bp.W ∧ bp.openB ≤ bp.W ∧ 2 * bp.B ≤ bp.W := by
    dsimp only [BoundParams.W]
    omega
  refine ⟨(nizk_pair_query_len_le bp i
    (nizk_spendStmt_len_le (hck.trans bp.ckB_le_W) (hpk pk hpk0) (hqL.2.1.trans bp.B_le_W)
      (honf.trans hW.1) (hqL.2.2.trans bp.B_le_W) (hcL.trans bp.comB_le_W)) (by
        enc_len [encProofWitness, encOfEquiv, proofWitnessEquivSum, encSpendWit_apply,
          Function.Embedding.trans_apply, Equiv.coe_toEmbedding, Equiv.coe_fn_mk])).1,
    fun out hout => ?_⟩
  rcases out with _ | (hP | _ | _ | _) <;> try exact ⟨hn, hs0.succ⟩
  have hhP := (nizk_proveHandle_le hout).trans bp.rbDec_le_W
  have hcsL := hcs.1
  have hsid := bp.encNat_le_W (m := s.clientSpends.length) (by omega)
  refine ⟨?_, hsec, hck, hpk0 ▸ hpk, hskB, ha.succ, hci.succ, hii.succ,
    (hcs.mono csOK_succ).snoc
      ⟨hhP, hqL.1.trans bp.B_le_W, hqL.2.1, hqL.2.2, honf, hnfL, htL, hrL.trans hW.2.1, hcL⟩,
    his.succ, hsn.succ, fun j => (hw j).succ_note, hsr.succ, hrs.succ⟩
  enc_len [actPartyPort, WordPort.party, actInputPort, actOutputEquiv, encACTOutSum,
    BoundParams.actBound, Function.Embedding.trans_apply, Equiv.coe_toEmbedding, Equiv.coe_fn_mk]

private theorem stepOK_onInput {cfg : VOLEACTConfig} {n : ℕ} {anonSz : AnonState n → ℕ}
    {bp : BoundParams} (hbp : BoundParamsOK cfg anonSz bp) {k : ℕ} (hk : k < bp.B)
    (i : Fin (n + 1)) (x : ACTInput) (hq : ((actPartyPort n).query (i, x)).length ≤ bp.B)
    {s : VOLEACTState n} (hs : StateBounded anonSz bp k s) :
    StepOK bp.rb (bp.actBound n) ((voleACTOnInput cfg i x).run s)
      (PartyPost anonSz bp (k + 1)) := by
  rcases party_read_reply_len_le hk.le hs with ⟨hpi, hps, hri, hrs⟩
  by_cases hi : i = 0
  · subst hi
    cases x with
    | pollPendingIssue => exact .pure ⟨hpi, hs.succ⟩
    | pollPendingSpend => exact .pure ⟨hps, hs.succ⟩
    | spendRefund sid r? => exact stepOK_spendRefund hbp hk hs sid r? hq
    | issueDecide idx acc => exact stepOK_issueDecide hbp hs idx acc
    | _ => exact .pure ⟨party_none_le n bp, hs.succ⟩
  · cases x with
    | issueReq ctx amt => exact stepOK_issueReq hbp hk hi ctx amt hq hs
    | spendReq nid ctx d => exact stepOK_spendReq hbp hk hi nid ctx d hq hs
    | pollIssue rid =>
      simp only [voleACTOnInput, StateT.run, hi, ↓reduceIte]
      exact .pure ⟨hri i rid, hs.succ⟩
    | pollSpend sid =>
      simp only [voleACTOnInput, StateT.run, hi, ↓reduceIte]
      exact .pure ⟨hrs i sid, hs.succ⟩
    | _ =>
      simp only [voleACTOnInput, StateT.run, hi, ↓reduceIte]
      exact .pure ⟨party_none_le n bp, hs.succ⟩

/-! ### 3. `StepOK` for `voleACTOnNet` -/

private theorem stepOK_clientSendIssue {cfg : VOLEACTConfig} {n : ℕ} {anonSz : AnonState n → ℕ}
    {bp : BoundParams} (hbp : BoundParamsOK cfg anonSz bp) {k : ℕ} (rid : ℕ)
    {s : VOLEACTState n} (hs : StateBounded anonSz bp k s) :
    StepOK bp.rb (bp.actBound n) ((voleACTOnNet cfg (.clientSendIssue rid)).run s)
      (NetPost anonSz bp (k + 1)) := by
  have hwn : ((actNetPort n).reply (.issueWire none)).length + 2 ≤ bp.actBound n := by
    enc_len [actNetPort, WordPort.ofEquiv, WordPort.ofDecoder, actNetREquiv, encACTNetRSum,
      BoundParams.actBound, Function.Embedding.trans_apply, Equiv.coe_toEmbedding, Equiv.coe_fn_mk]
  dsimp only [voleACTOnNet, StateT.run]
  rcases hget : s.clientIssues[rid]? with _ | ⟨cl, _ | _ | _ | _⟩ <;>
    try exact .pure ⟨hwn, hs.succ⟩
  rcases hs.ci.2 _ (List.mem_of_getElem? hget) with ⟨hhP, hctx, hamt, hnf, hop, hcom⟩
  refine .query hbp (nizk_poll_len_le bp cl hhP).1 fun out hout => ?_
  rcases out with _ | (_ | pf | _ | _) <;> try exact ⟨hwn, hs.succ⟩
  have hpf := (nizk_proof_le hout).trans bp.rbDec_le_W
  have hcl : (encFinEnum (Fin (n + 1)) cl).length < n + 1 := by
    simpa only [Nat.card_fin] using length_encFinEnum_lt cl
  have hBW := bp.B_le_W
  have hcW := bp.comB_le_W
  rcases hs with ⟨hsec, hck, hpk, hsk, ha, hci, hii, hcs, his, hsn, hw, hsr, hrs⟩
  refine ⟨?_, hsec, hck, hpk, hsk, ha.succ, (hci.set ?_).succ,
    hii.succ, hcs.succ_cs, his.succ, hsn.succ, fun j => (hw j).succ_note, hsr.succ, hrs.succ⟩
  · enc_len [actNetPort, WordPort.ofEquiv, WordPort.ofDecoder, actNetREquiv, encACTNetRSum,
      encIssueReqWire_apply, BoundParams.actBound, Function.Embedding.trans_apply,
      Equiv.coe_toEmbedding, Equiv.coe_fn_mk]
  · exact ⟨hctx, hamt, hnf, hop, hcom, hpf⟩

private theorem stepOK_deliverIssueReq {cfg : VOLEACTConfig} {n : ℕ} {anonSz : AnonState n → ℕ}
    {bp : BoundParams} (hbp : BoundParamsOK cfg anonSz bp) {k : ℕ} (hk : k < bp.B) (rid : ℕ)
    {s : VOLEACTState n} (hs : StateBounded anonSz bp k s) :
    StepOK bp.rb (bp.actBound n) ((voleACTOnNet cfg (.deliverIssueReq rid)).run s)
      (NetPost anonSz bp (k + 1)) := by
  have hack := net_ack_le n bp
  dsimp only [voleACTOnNet, StateT.run]
  split_ifs <;> try exact .pure ⟨hack, hs.succ⟩
  rcases hget : s.clientIssues[rid]? with _ | ⟨cl, _ | _ | _ | _⟩ <;>
    try exact .pure ⟨hack, hs.succ⟩
  rcases hs.ci.2 _ (List.mem_of_getElem? hget) with ⟨hctx, hamt, hnf, hop, hcom, hpf⟩
  have hck0 : s.ck.length ≤ bp.W := hs.2.1.trans bp.ckB_le_W
  refine .query hbp (nizk_pair_query_len_le bp 0
    (nizk_issueStmt_len_le hck0 (hctx.trans bp.B_le_W) (hcom.trans bp.comB_le_W)
      (hamt.trans bp.B_le_W)) (by omega)).2 fun out hout => ?_
  rcases out with _ | (_ | _ | hV | _) <;> try exact ⟨hack, hs.succ⟩
  have hhV := (nizk_verifyHandle_le hout).trans bp.rbDec_le_W
  have hlt := (List.getElem?_eq_some_iff.mp hget).1
  rcases hs with ⟨hsec, hck, hpk, hsk, ha, hci, hii, hcs, his, hsn, hw, hsr, hrs⟩
  have hciL := hci.1
  have hridW : (encNat rid).length ≤ bp.W := bp.encNat_le_W (by omega)
  refine ⟨hack, hsec, hck, hpk, hsk, ha.succ, (hci.set ?_).succ,
    hii.snoc ⟨forall_mem_some hridW, hctx.trans bp.B_le_W, hamt.trans bp.B_le_W,
      hcom.trans bp.comB_le_reqB, hhV⟩,
    hcs.succ_cs, his.succ, hsn.succ, fun j => (hw j).succ_note, hsr.succ, hrs.succ⟩
  exact ⟨hctx, hamt, hnf, hop, hcom⟩

private theorem stepOK_corruptIssueReq {cfg : VOLEACTConfig} {n : ℕ} {anonSz : AnonState n → ℕ}
    {bp : BoundParams} (hbp : BoundParamsOK cfg anonSz bp) {k : ℕ}
    (cl : Fin (n + 1)) (ctx : List Bool) (amt : ℕ) (com pf : List Bool)
    (hq : ((actNetPort n).query (.corruptIssueReq cl ctx amt com pf)).length ≤ bp.B)
    {s : VOLEACTState n} (hs : StateBounded anonSz bp k s) :
    StepOK bp.rb (bp.actBound n) ((voleACTOnNet cfg (.corruptIssueReq cl ctx amt com pf)).run s)
      (NetPost anonSz bp (k + 1)) := by
  have hack := net_ack_le n bp
  dsimp only [voleACTOnNet, StateT.run]
  split_ifs <;> try exact .pure ⟨hack, hs.succ⟩
  obtain ⟨hctx, hamt, hcom, hpf⟩ : ctx.length ≤ bp.B ∧ (encNat amt).length ≤ bp.B ∧
      com.length ≤ bp.B ∧ pf.length ≤ bp.B := by
    enc_len [actNetPort, WordPort.ofEquiv, WordPort.ofDecoder, actNetQEquiv, encACTNetQSum,
      encIssueReqWire_apply, Function.Embedding.trans_apply, Equiv.coe_toEmbedding,
      Equiv.coe_fn_mk] at hq
  have hBW := bp.B_le_W
  refine .query hbp (nizk_pair_query_len_le bp 0
    (nizk_issueStmt_len_le (hs.2.1.trans bp.ckB_le_W) (hctx.trans hBW) (hcom.trans hBW)
      (hamt.trans hBW)) (by omega)).2 fun out hout => ?_
  rcases out with _ | (_ | _ | hV | _) <;> try exact ⟨hack, hs.succ⟩
  have hhV := (nizk_verifyHandle_le hout).trans bp.rbDec_le_W
  rcases hs with ⟨hsec, hck, hpk, hsk, ha, hci, hii, hcs, his, hsn, hw, hsr, hrs⟩
  exact ⟨hack, hsec, hck, hpk, hsk, ha.succ, hci.succ,
    hii.snoc ⟨forall_mem_none, hctx.trans hBW, hamt.trans hBW, hcom.trans bp.B_le_reqB, hhV⟩,
    hcs.succ_cs, his.succ, hsn.succ, fun j => (hw j).succ_note, hsr.succ, hrs.succ⟩

private theorem stepOK_issuerFinishVerifyIssue {cfg : VOLEACTConfig} {n : ℕ}
    {anonSz : AnonState n → ℕ} {bp : BoundParams} (hbp : BoundParamsOK cfg anonSz bp) {k : ℕ}
    (idx : ℕ) {s : VOLEACTState n} (hs : StateBounded anonSz bp k s) :
    StepOK bp.rb (bp.actBound n) ((voleACTOnNet cfg (.issuerFinishVerifyIssue idx)).run s)
      (NetPost anonSz bp (k + 1)) := by
  have hack := net_ack_le n bp
  dsimp only [voleACTOnNet, StateT.run]
  rcases hget : s.issuerIssues[idx]? with _ | ⟨_, _, _, _, _, _ | _ | _⟩ <;>
    try exact .pure ⟨hack, hs.succ⟩
  rcases hs.ii.2 _ (List.mem_of_getElem? hget) with ⟨hrid, hctx, hamt, hcom, hhV⟩
  refine .query hbp (nizk_poll_len_le bp 0 hhV).2 fun out _ => ?_
  rcases out with _ | (_ | _ | _ | (_ | _)) <;> try exact ⟨hack, hs.succ⟩
  all_goals
    rcases hs with ⟨hsec, hck, hpk, hsk, ha, hci, hii, hcs, his, hsn, hw, hsr, hrs⟩
    refine ⟨hack, hsec, hck, hpk, hsk, ha.succ, hci.succ, (hii.set ?_).succ,
      hcs.succ_cs, his.succ, hsn.succ, fun j => (hw j).succ_note, hsr.succ, hrs.succ⟩
    exact ⟨hrid, hctx, hamt, hcom, by first | trivial | exact forall_mem_none⟩

private theorem stepOK_deliverIssueReply {cfg : VOLEACTConfig} {n : ℕ} {anonSz : AnonState n → ℕ}
    {bp : BoundParams} {k : ℕ} (hk : k < bp.B) (rid idx : ℕ) (csig? : Option (List Bool))
    (hq : ((actNetPort n).query (.deliverIssueReply rid idx csig?)).length ≤ bp.B)
    {s : VOLEACTState n} (hs : StateBounded anonSz bp k s) :
    StepOK bp.rb (bp.actBound n) ((voleACTOnNet cfg (.deliverIssueReply rid idx csig?)).run s)
      (NetPost anonSz bp (k + 1)) := by
  refine .pure ⟨net_ack_le n bp, ?_⟩
  have hcsig : ∀ σ ∈ csig?, σ.length ≤ bp.W := fun σ hσ => by
    cases hσ
    have hL : σ.length ≤ bp.B := by
      enc_len [actNetPort, WordPort.ofEquiv, WordPort.ofDecoder, actNetQEquiv, encACTNetQSum,
        Function.Embedding.trans_apply, Equiv.coe_toEmbedding, Equiv.coe_fn_mk] at hq
    exact hL.trans bp.B_le_W
  dsimp only
  rcases hget : s.clientIssues[rid]? with _ | ⟨cl, _ | _ | _ | _⟩ <;> try exact hs.succ
  · split_ifs
    · rcases hs.ci.2 _ (List.mem_of_getElem? hget) with ⟨hctx, hamt, hnf, hop, hcom, _⟩
      exact settleClientIssue_bounded hk hs (List.getElem?_eq_some_iff.mp hget).1 cl
        ⟨hctx, hamt, hnf, hop, hcom⟩ hcsig
    · exact hs.succ
  · have he := hs.ci.2 _ (List.mem_of_getElem? hget)
    split_ifs
    · exact settleClientIssue_bounded hk hs (List.getElem?_eq_some_iff.mp hget).1 cl he hcsig
    · rcases hgi : s.issuerIssues[idx]? with _ | ⟨_ | _, _, _, _, _, _ | _ | sig?⟩ <;>
        try exact hs.succ
      dsimp only
      split_ifs
      · rcases hs.ii.2 _ (List.mem_of_getElem? hgi) with ⟨_, _, _, _, hsig⟩
        exact settleClientIssue_bounded hk hs (List.getElem?_eq_some_iff.mp hget).1 cl he hsig
      · exact hs.succ

private theorem stepOK_clientSendSpend {cfg : VOLEACTConfig} {n : ℕ} {anonSz : AnonState n → ℕ}
    {bp : BoundParams} (hbp : BoundParamsOK cfg anonSz bp) {k : ℕ} (hk : k < bp.B) (sid : ℕ)
    {s : VOLEACTState n} (hs : StateBounded anonSz bp k s) :
    StepOK bp.rb (bp.actBound n) ((voleACTOnNet cfg (.clientSendSpend sid)).run s)
      (NetPost anonSz bp (k + 1)) := by
  have hack := net_ack_le n bp
  dsimp only [voleACTOnNet, StateT.run]
  rcases hget : s.clientSpends[sid]? with
    _ | ⟨cl, ⟨_, _, ctx, d, nf, _, _, _, ncom⟩ | _ | _⟩ <;> try exact .pure ⟨hack, hs.succ⟩
  rcases hs.cs.2 _ (List.mem_of_getElem? hget) with
    ⟨hhP, hnid, hctx, hd, honf, hnnf, hnc, hno, hncom⟩
  refine .query hbp (nizk_poll_len_le bp cl hhP).1 fun out hout => ?_
  rcases out with _ | (_ | pf | _ | _) <;> try exact ⟨hack, hs.succ⟩
  have hpf : pf.length ≤ bp.rbDec := nizk_proof_le hout
  let reqW := encSpendReqWire ⟨ctx, nf, d, ncom, pf⟩
  have hreqL : reqW.length ≤ bp.reqB := by
    enc_len [reqW, encSpendReqWire_apply, BoundParams.reqB]
  rcases hs with ⟨hsec, hck, hpk, hsk, ha, hci, hii, hcs, his, hsn, hw, hsr, hrs⟩
  have ha' := fanonOnInput_anonBounded hbp hk.le ha cl (x := .sendReq reqW) hreqL
  dsimp only
  rcases hr1 : (fanonOnInput (actAnonReqDom cfg) (actAnonRepDom cfg) cl
    (.sendReq reqW) s.anon).1 with _ | (hA | _ | _) <;>
    try exact ⟨hack, hsec, hck, hpk, hsk, ha', hci.succ, hii.succ, hcs.succ_cs, his.succ, hsn.succ,
      fun j => (hw j).succ_note, hsr.succ, hrs.succ⟩
  have hhA : hA = s.anon.entries.length := by
    dsimp only [fanonOnInput] at hr1
    split_ifs at hr1
    simp only [Option.some.injEq, AnonOutput.handle.injEq] at hr1
    exact hr1.symm
  rcases ha with ⟨_, hal, _⟩
  have hhAW : (encNat hA).length ≤ bp.W := bp.encNat_le_W (by omega)
  refine ⟨hack, hsec, hck, hpk, hsk, ha', hci.succ, hii.succ, (hcs.set ?_).succ_cs,
    his.succ, hsn.succ, fun j => (hw j).succ_note, hsr.succ, hrs.succ⟩
  exact ⟨hhAW, hnid, hctx, hd, hnnf, hnc, hno, hncom⟩

private theorem stepOK_issuerPollSpend {cfg : VOLEACTConfig} {n : ℕ} {anonSz : AnonState n → ℕ}
    {bp : BoundParams} (hbp : BoundParamsOK cfg anonSz bp) {k : ℕ} (hk : k < bp.B)
    {s : VOLEACTState n} (hs : StateBounded anonSz bp k s) :
    StepOK bp.rb (bp.actBound n) ((voleACTOnNet cfg .issuerPollSpend).run s)
      (NetPost anonSz bp (k + 1)) := by
  have hack := net_ack_le n bp
  dsimp only [voleACTOnNet, StateT.run]
  split_ifs <;> try exact .pure ⟨hack, hs.succ⟩
  cases hpk : s.issuerPK with
  | none => exact .pure ⟨hack, hs.succ⟩
  | some pk =>
    have hp2 : (fanonOnInput (actAnonReqDom cfg) (actAnonRepDom cfg) 0 .pollReq s.anon).2 =
        s.anon := rfl
    dsimp only
    simp only [hp2, ← hpk]
    rcases hp1 : (fanonOnInput (actAnonReqDom cfg) (actAnonRepDom cfg) 0 .pollReq s.anon).1 with
      _ | (_ | ⟨hA, pl⟩ | _) <;> try exact .pure ⟨hack, hs.succ⟩
    rcases hs.anon with ⟨⟨_, hent⟩, hal, _⟩
    have hpoll : hA < s.anon.entries.length ∧ pl.length ≤ bp.reqB := by
      simp only [fanonOnInput, ↓reduceIte, AnonState.nextDeliveredReq, Option.map_eq_some_iff]
        at hp1
      rcases hp1 with ⟨⟨_, _⟩, ⟨⟨e, _⟩, hf, heq1⟩, heq2⟩
      simp only [Prod.mk.injEq, AnonOutput.req.injEq] at heq1 heq2
      have hmem := List.mem_of_find?_eq_some hf
      have hlt := (List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp hmem)).1
      exact ⟨heq2.1 ▸ heq1.1 ▸ hlt, heq2.2 ▸ heq1.2 ▸ (hent e (List.fst_mem_of_mem_zipIdx hmem)).1⟩
    have hhAW : (encNat hA).length ≤ bp.W := bp.encNat_le_W (by omega)
    have hrepS : ∀ {rw}, AnonRepOK bp rw → StateBounded anonSz bp (k + 1)
        { s with anon := anonSendReply cfg hA rw s.anon,
                 seenAnonHandles := hA :: s.seenAnonHandles } := fun hrw => by
      rcases hs with ⟨hsec, hck, hpkB, hskB, ha, hci, hii, hcs, his, hsn, hw, hsr, hrs⟩
      exact ⟨hsec, hck, hpkB, hskB, fanonOnInput_anonBounded hbp hk.le ha 0 hrw,
        hci.succ, hii.succ, hcs.succ_cs, his.succ, hsn.cons hhAW, fun j => (hw j).succ_note,
        hsr.succ, hrs.succ⟩
    by_cases hseen : s.seenAnonHandles.contains hA = true <;>
      simp only [hseen, Bool.false_eq_true, ↓reduceIte]
    · exact .pure ⟨hack, hs.succ⟩
    · set w := spendReqWireDecoder.decode pl
      by_cases hval : encSpendReqWire w = pl ∧ w.ctx.length ≤ cfg.ctxBound s.secParam ∧
          w.debit < cfg.maxCredit s.secParam <;>
        simp only [hval, and_self, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte]
      · cases hfs : s.findSpentRecord w.ctx w.nf with
        | some rec =>
          exact .pure ⟨hack, hrepS (anonRepOK_spentReply
            (hs.sr.2 rec (List.mem_of_find?_eq_some hfs)) w.debit w.changeCom)⟩
        | none =>
          dsimp only
          split_ifs
          · exact .pure ⟨hack, hrepS (anonRepOK_none bp)⟩
          · have hwL : (encSpendReqWire w).length ≤ bp.reqB := hval.1 ▸ hpoll.2
            obtain ⟨hwc, hwnf, hwd, hwcc, hwpf⟩ : w.ctx.length ≤ bp.reqB ∧ w.nf.length ≤ bp.reqB ∧
                (encNat w.debit).length ≤ bp.reqB ∧ w.changeCom.length ≤ bp.reqB ∧
                w.proof.length ≤ bp.reqB := by enc_len [encSpendReqWire_apply] at hwL
            have hrW := bp.reqB_le_W
            rcases hs with ⟨hsec, hck, hpkB, hskB, ha, hci, hii, hcs, his, hsn, hw, hsr, hrs⟩
            refine .query hbp (nizk_pair_query_len_le bp 0
              (nizk_spendStmt_len_le (hck.trans bp.ckB_le_W) (hpkB pk hpk) (hwc.trans hrW)
                (hwnf.trans hrW) (hwd.trans hrW) (hwcc.trans hrW)) (by omega)).2 fun out hout => ?_
            rcases out with _ | (_ | _ | hV | _) <;> try exact ⟨hack, hrepS (anonRepOK_none bp)⟩
            have hhV := (nizk_verifyHandle_le hout).trans bp.rbDec_le_W
            exact ⟨hack, hsec, hck, hpkB, hskB, ha.succ, hci.succ, hii.succ, hcs.succ_cs,
              his.snoc ⟨hhV, hhAW, hwc.trans hrW, hwnf.trans hrW, hwd.trans hrW, hwcc⟩,
              hsn.cons hhAW, fun j => (hw j).succ_note, hsr.succ, hrs.succ⟩
      · exact .pure ⟨hack, hrepS (anonRepOK_none bp)⟩

private theorem stepOK_issuerFinishVerifySpend {cfg : VOLEACTConfig} {n : ℕ}
    {anonSz : AnonState n → ℕ} {bp : BoundParams} (hbp : BoundParamsOK cfg anonSz bp)
    {k : ℕ} (hk : k < bp.B) (sid : ℕ)
    {s : VOLEACTState n} (hs : StateBounded anonSz bp k s) :
    StepOK bp.rb (bp.actBound n) ((voleACTOnNet cfg (.issuerFinishVerifySpend sid)).run s)
      (NetPost anonSz bp (k + 1)) := by
  have hack := net_ack_le n bp
  dsimp only [voleACTOnNet, StateT.run]
  rcases hget : s.issuerSpends[sid]? with _ | (⟨_, d⟩ | _ | _ | _) <;>
    try exact .pure ⟨hack, hs.succ⟩
  obtain ⟨hhV, hd⟩ := hs.isp.2 _ (List.mem_of_getElem? hget)
  have hrejS : StateBounded anonSz bp (k + 1)
      { s with anon := anonSendReply cfg d.hAnon (encSpendRepWire none) s.anon,
               issuerSpends := s.issuerSpends.set sid (.decided none) } := by
    rcases hs with ⟨hsec, hck, hpk, hsk, ha, hci, hii, hcs, his, hsn, hw, hsr, hrs⟩
    exact ⟨hsec, hck, hpk, hsk, fanonOnInput_anonBounded hbp hk.le ha 0 (anonRepOK_none bp),
      hci.succ, hii.succ, hcs.succ_cs,
      (his.set (show isOK bp (.decided none) from forall_mem_none)).succ, hsn.succ,
      fun j => (hw j).succ_note, hsr.succ, hrs.succ⟩
  refine .query hbp (nizk_poll_len_le bp 0 hhV).2 fun out _ => ?_
  rcases out with _ | (_ | _ | _ | (_ | _)) <;> try exact ⟨hack, hs.succ⟩
  · exact ⟨hack, hrejS⟩
  · dsimp only
    cases hfs : s.findSpentRecord d.ctx d.nf with
    | some rec =>
      exact ⟨hack, replaySpent_map_bounded hbp hk.le hs sid d
        (hs.sr.2 rec (List.mem_of_find?_eq_some hfs))⟩
    | none =>
      split_ifs
      · exact ⟨hack, hrejS⟩
      all_goals
        rcases hs with ⟨hsec, hck, hpk, hsk, ha, hci, hii, hcs, his, hsn, hw, hsr, hrs⟩
        refine ⟨hack, hsec, hck, hpk, hsk, ha.succ, hci.succ, hii.succ, hcs.succ_cs,
          (his.set ?_).succ, hsn.succ, fun j => (hw j).succ_note, hsr.succ, hrs.succ⟩
        exact hd

private theorem stepOK_clientFinishSpend {cfg : VOLEACTConfig} {n : ℕ} {anonSz : AnonState n → ℕ}
    {bp : BoundParams} {k : ℕ} (hk : k < bp.B) (sid : ℕ)
    {s : VOLEACTState n} (hs : StateBounded anonSz bp k s) :
    StepOK bp.rb (bp.actBound n) ((voleACTOnNet cfg (.clientFinishSpend sid)).run s)
      (NetPost anonSz bp (k + 1)) := by
  refine .pure ⟨net_ack_le n bp, ?_⟩
  dsimp only
  rcases hget : s.clientSpends[sid]? with _ | ⟨cl, _ | ⟨hA, _, _, _, _, _, _, _⟩ | _⟩ <;>
    try exact hs.succ
  have hp2 : (fanonOnInput (actAnonReqDom cfg) (actAnonRepDom cfg) cl (.pollReply hA) s.anon).2 =
      s.anon := by
    dsimp only [fanonOnInput]
    split_ifs <;> try rfl
    cases s.anon.entries[hA]? with
    | none => rfl
    | some _ =>
      dsimp only
      split_ifs <;> rfl
  dsimp only
  rw [hp2]
  rcases hp1 : (fanonOnInput (actAnonReqDom cfg) (actAnonRepDom cfg) cl
    (.pollReply hA) s.anon).1 with _ | (_ | _ | repW) <;> try exact hs.succ
  rcases hs.anon with ⟨⟨_, hent⟩, _, _⟩
  have hrepOK : AnonRepOK bp repW := by
    dsimp only [fanonOnInput] at hp1
    split_ifs at hp1
    cases hge : s.anon.entries[hA]? with
    | none => simp [hge] at hp1
    | some e =>
      simp only [hge] at hp1
      split_ifs at hp1
      obtain ⟨r0, hr0, heq⟩ := Option.map_eq_some_iff.mp hp1
      cases heq
      exact (hent e (List.mem_of_getElem? hge)).2 repW hr0
  rcases hs.cs.2 _ (List.mem_of_getElem? hget) with ⟨_, _, hctx, _, hnnf, hnc, hno, hncom⟩
  refine settleClientSpend_bounded hk hs (List.getElem?_eq_some_iff.mp hget).1 cl _
    ⟨hctx, hnnf, hnc, hno, hncom⟩ fun r σ hrv => ?_
  split_ifs at hrv with hcan
  rw [hrv] at hcan
  have hL : (encSpendRepWire (some (r, σ))).length ≤ bp.repB := hcan ▸ hrepOK.1
  have hσL : σ.length ≤ bp.repB := by enc_len [encSpendRepWire] at hL
  exact ⟨hrepOK.2 r σ hcan.symm, hσL.trans bp.repB_le_W⟩

private theorem stepOK_onNet {cfg : VOLEACTConfig} {n : ℕ} {anonSz : AnonState n → ℕ}
    {bp : BoundParams} (hbp : BoundParamsOK cfg anonSz bp) {k : ℕ} (hk : k < bp.B)
    (q : ACTNetQ n) (hq : ((actNetPort n).query q).length ≤ bp.B)
    {s : VOLEACTState n} (hs : StateBounded anonSz bp k s) :
    StepOK bp.rb (bp.actBound n) ((voleACTOnNet cfg q).run s) (NetPost anonSz bp (k + 1)) := by
  cases q with
  | getParams =>
    refine .pure ⟨?_, hs.succ⟩
    rcases hs with ⟨_, hck, hpk, _⟩
    have hckW := hck.trans bp.ckB_le_W
    rcases ho : s.issuerPK with _ | pk <;> (try have hpkW := hpk pk ho) <;>
      enc_len [actNetPort, WordPort.ofEquiv, WordPort.ofDecoder, actNetREquiv, encACTNetRSum,
        BoundParams.actBound, Function.Embedding.trans_apply, Equiv.coe_toEmbedding,
        Equiv.coe_fn_mk]
  | readIssueReply idx =>
    refine .pure ⟨?_, hs.succ⟩
    dsimp only
    rcases hg : s.issuerIssues[idx]? with _ | ⟨_, _, _, _, _, _ | _ | (_ | σ)⟩ <;>
      (try rcases hs.ii.2 _ (List.mem_of_getElem? hg) with ⟨_, _, _, _, hsig⟩) <;>
      (try have hσ := hsig σ rfl) <;>
      enc_len [actNetPort, WordPort.ofEquiv, WordPort.ofDecoder, actNetREquiv, encACTNetRSum,
        BoundParams.actBound, Function.Embedding.trans_apply, Equiv.coe_toEmbedding,
        Equiv.coe_fn_mk]
  | setCorruptPK pk =>
    refine .pure ⟨net_ack_le n bp, ?_⟩
    dsimp only
    split_ifs <;> try exact hs.succ
    have hpkL : pk.length ≤ bp.B := by
      enc_len [actNetPort, WordPort.ofEquiv, WordPort.ofDecoder, actNetQEquiv, encACTNetQSum,
        Function.Embedding.trans_apply, Equiv.coe_toEmbedding, Equiv.coe_fn_mk] at hq
    rcases hs with ⟨hsec, hck, _, hsk, ha, hci, hii, hcs, his, hsn, hw, hsr, hrs⟩
    exact ⟨hsec, hck, forall_mem_some (hpkL.trans bp.B_le_W), hsk, ha.succ, hci.succ, hii.succ,
      hcs.succ_cs, his.succ, hsn.succ, fun j => (hw j).succ_note, hsr.succ, hrs.succ⟩
  | clientSendIssue rid => exact stepOK_clientSendIssue hbp rid hs
  | deliverIssueReq rid => exact stepOK_deliverIssueReq hbp hk rid hs
  | corruptIssueReq cl ctx amt com pf => exact stepOK_corruptIssueReq hbp cl ctx amt com pf hq hs
  | issuerFinishVerifyIssue idx => exact stepOK_issuerFinishVerifyIssue hbp idx hs
  | deliverIssueReply rid idx csig? => exact stepOK_deliverIssueReply hk rid idx csig? hq hs
  | clientSendSpend sid => exact stepOK_clientSendSpend hbp hk sid hs
  | issuerPollSpend => exact stepOK_issuerPollSpend hbp hk hs
  | issuerFinishVerifySpend sid => exact stepOK_issuerFinishVerifySpend hbp hk sid hs
  | clientFinishSpend sid => exact stepOK_clientFinishSpend hk sid hs
  | anon qA =>
    have hrepL := anon_routed_reply_len_le (cfg := cfg) hk.le hs.anon s.corrupt qA
    have hqA : ((anonRoutedNetPort n).query qA).length ≤ bp.B := by
      enc_len [actNetPort, WordPort.ofEquiv, WordPort.ofDecoder, actNetQEquiv, encACTNetQSum,
        Function.Embedding.trans_apply, Equiv.coe_toEmbedding, Equiv.coe_fn_mk] at hq
    rcases hs with ⟨hsec, hck, hpk, hsk, ha, hci, hii, hcs, his, hsn, hw, hsr, hrs⟩
    refine .pure ⟨by enc_len [actNetPort, WordPort.ofEquiv, WordPort.ofDecoder, actNetREquiv,
        encACTNetRSum, BoundParams.actBound, Function.Embedding.trans_apply, Equiv.coe_toEmbedding,
        Equiv.coe_fn_mk] at hrepL ⊢,
      hsec, hck, hpk, hsk, ?_, hci.succ, hii.succ, hcs.succ_cs, his.succ, hsn.succ,
      fun j => (hw j).succ_note, hsr.succ, hrs.succ⟩
    rcases qA with ⟨i, x⟩ | b
    · dsimp only [routedPure, routeNet]
      split_ifs <;> try exact ha.succ
      refine fanonOnInput_anonBounded hbp hk.le ha i ?_
      cases x <;> (try trivial) <;>
        (first | refine le_trans ?_ bp.B_le_reqB | refine anonRepOK_of_le_B ?_) <;>
        enc_len [anonRoutedNetPort, WordPort.sum, anonPartyPort, WordPort.party, anonInputPort,
          anonInputEquiv, Function.Embedding.trans_apply, Equiv.coe_toEmbedding,
          Equiv.coe_fn_mk] at hqA
    · exact fanonOnBackdoor_anonBounded hbp ha b
        (by enc_len [anonRoutedNetPort, WordPort.sum] at hqA)

private theorem liftParty_qb_and_qs {n : ℕ} {NQ NR α : Type}
    {P : Fin (n + 1) × NIZKInput → Prop}
    (prog : ProbOracleComp (partySpec (n + 1) NIZKInput NIZKOutput) α) {m : ℕ}
    (hm : prog.IsQueryBounded m) (hqs : prog.QueriesSatisfy P) :
    (liftParty (NetQ := NQ) (NetR := NR) prog).IsQueryBounded m ∧
      (liftParty (NetQ := NQ) (NetR := NR) prog).QueriesSatisfy
        (fun jq => ∃ pq, jq = .inl pq ∧ P pq) := by
  induction hm with
  | pure a m => exact ⟨.pure a m, .pure a⟩
  | liftBind op cont k _ ih =>
    obtain ⟨hop, hcont⟩ := OracleComp.QueriesSatisfy.liftBind_iff.mp hqs
    cases op with
    | inl j =>
      refine ⟨?_, OracleComp.QueriesSatisfy.liftBind_iff.mpr
        ⟨trivial, fun u => (ih u (hcont u)).2⟩⟩
      change OracleComp.IsCostBounded _ (OracleComp.query (Sum.inl j) >>= fun u =>
        liftParty (cont u)) _
      exact OracleComp.IsCostBounded.liftBind (Sum.inl j) _ k fun u => (ih u (hcont u)).1
    | inr pq =>
      refine ⟨?_, OracleComp.QueriesSatisfy.liftBind_iff.mpr
        ⟨⟨pq, rfl, hop⟩, fun u => (ih u (hcont u)).2⟩⟩
      change OracleComp.IsCostBounded _ (OracleComp.query (Sum.inr (Sum.inl pq)) >>= fun u =>
        liftParty (cont u)) _
      exact OracleComp.IsCostBounded.liftBind (Sum.inr (Sum.inl pq)) _ k fun u => (ih u (hcont u)).1

private theorem stepOK_routedHybrid_nonSub {cfg : VOLEACTConfig} {n : ℕ}
    {anonSz : AnonState n → ℕ} {bp : BoundParams} (hbp : BoundParamsOK cfg anonSz bp)
    {k : ℕ} (hk : k < bp.B) (C : Finset (Fin (n + 1))) {XQ XR : Type} (subNet : WordPort XQ XR)
    (q : (Fin (n + 1) × ACTInput) ⊕
      RoutedNetQ (n + 1) ACTInput (ACTNetQ n ⊕ RoutedNetQ (n + 1) NIZKInput XQ))
    (hns : ∀ sq, q ≠ .inr (.inr (.inr sq)))
    (hq : ((WordInterface.exec (actPartyPort n)
      (Computational.outerNetPort (actPartyPort n) (actNetPort n)
        (nizkPartyPort n) subNet)).request q).length ≤ bp.B)
    {s : VOLEACTState n} (hs : StateBounded anonSz bp k s) :
    let iI := WordInterface.exec (nizkPartyPort n) (WordPort.sum (nizkPartyPort n) subNet)
    let iE := WordInterface.exec (actPartyPort n)
      (Computational.outerNetPort (actPartyPort n) (actNetPort n) (nizkPartyPort n) subNet)
    let prog := ((routeCorrupt C (hybridWrap (voleACTHybrid cfg n bp.κ C))).handle q).run s
    prog.IsQueryBounded 1 ∧
      prog.QueriesSatisfy (fun jq => ∃ pq, jq = .inl pq ∧
        ((nizkPartyPort n).query pq).length ≤ bp.actBound n) ∧
      ∀ y ∈ OracleComp.support (ProbOracleComp.lowerWith iI bp.rb prog),
        (iE.reply q y.1).length ≤ bp.actBound n ∧ StateBounded anonSz bp (k + 1) y.2 := by
  intro iI iE prog
  let subR := WordPort.sum (nizkPartyPort n) subNet
  have hsec : s.secParam = bp.κ := hs.1
  have hlift : ∀ {α : Type} {p : ProbOracleComp (partySpec (n + 1) NIZKInput NIZKOutput) α}
      {post : α → Prop} (f : α → _ × VOLEACTState n),
      StepOK bp.rb (bp.actBound n) p post →
      (∀ a, post a → (iE.reply q (f a).1).length ≤ bp.actBound n ∧
        StateBounded anonSz bp (k + 1) (f a).2) →
      let lp := f <$> liftParty (NetQ := RoutedNetQ (n + 1) NIZKInput XQ)
        (NetR := RoutedNetR NIZKOutput XR) p
      lp.IsQueryBounded 1 ∧
        lp.QueriesSatisfy (fun jq => ∃ pq, jq = .inl pq ∧
          ((nizkPartyPort n).query pq).length ≤ bp.actBound n) ∧
        ∀ y ∈ OracleComp.support (ProbOracleComp.lowerWith iI bp.rb lp),
          (iE.reply q y.1).length ≤ bp.actBound n ∧ StateBounded anonSz bp (k + 1) y.2 := by
    rintro α p post f ⟨hqb, hqs, hp⟩ hf
    obtain ⟨hl1, hl2⟩ := liftParty_qb_and_qs p hqb hqs
    refine ⟨?_, (OracleComp.queriesSatisfy_map_iff _ _).mpr hl2, fun y hy => ?_⟩
    · rw [← bind_pure_comp]
      exact hl1.bind_pure
    · rw [ProbOracleComp.lowerWith_map] at hy
      obtain ⟨z, hz, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hy
      change z ∈ OracleComp.support (ProbOracleComp.lowerWith
        (WordInterface.protocol (nizkPartyPort n) subR) bp.rb (liftParty p)) at hz
      rw [support_lowerWith_liftParty] at hz
      exact hf z (hp z hz)
  rcases q with ⟨i, x⟩ | ⟨i, x⟩ | oq | sq
  · dsimp only [prog, routeCorrupt, hybridWrap, hybridWrapWith, voleACTHybrid]
    split_ifs
    · exact ⟨.pure _ 1, .pure _, fun _ hy => WordInterface.eq_of_mem_lowerWith_pure hy ▸
        ⟨(Nat.le_add_right _ 2).trans (party_none_le n bp), hs.succ⟩⟩
    · simp only [StateT.run, hsec, ↓reduceIte]
      obtain ⟨h1, h2, h3⟩ := hlift _root_.id (stepOK_onInput hbp hk i x hq hs)
        fun _ ⟨hr, hs'⟩ => ⟨(Nat.le_add_right _ 2).trans hr, hs'⟩
      rw [id_map] at h1 h2 h3
      exact ⟨h1, h2, h3⟩
  · dsimp only [prog, routeCorrupt, routeNet, hybridWrap, hybridWrapWith, voleACTHybrid]
    split_ifs
    · have hq' : ((actPartyPort n).query (i, x)).length ≤ bp.B := by
        enc_len [WordInterface.exec, WordInterface.sum, WordInterface.net,
          Computational.outerNetPort, WordPort.sum, Sum.elim_inr] at hq
      simp only [StateT.run_map]
      simp only [StateT.run, hsec, ↓reduceIte]
      exact hlift (fun z => (Sum.inl z.1, z.2)) (stepOK_onInput hbp hk i x hq' hs)
        fun _ ⟨hr, hs'⟩ => ⟨by enc_len [iE, WordInterface.exec, WordInterface.sum,
          WordInterface.net, Computational.outerNetPort, WordPort.sum] at hr ⊢, hs'⟩
    · have hn := party_none_le n bp
      exact ⟨.pure _ 1, .pure _, fun _ hy => WordInterface.eq_of_mem_lowerWith_pure hy ▸
        ⟨by enc_len [iE, WordInterface.exec, WordInterface.sum, WordInterface.net,
          Computational.outerNetPort, WordPort.sum] at hn ⊢, hs.succ⟩⟩
  · have hq' : ((actNetPort n).query oq).length ≤ bp.B := by
      enc_len [WordInterface.exec, WordInterface.sum, WordInterface.net,
        Computational.outerNetPort, WordPort.sum, Sum.elim_inr] at hq
    dsimp only [prog, routeCorrupt, routeNet, hybridWrap, hybridWrapWith, voleACTHybrid]
    simp only [StateT.run_map]
    simp only [StateT.run, hsec, ↓reduceIte, liftParty_map, Functor.map_map]
    exact hlift (fun z => (Sum.inr (Sum.inl z.1), z.2)) (stepOK_onNet hbp hk oq hq' hs)
      fun _ ⟨hr, hs'⟩ => ⟨by enc_len [iE, WordInterface.exec, WordInterface.sum,
        WordInterface.net, Computational.outerNetPort, WordPort.sum] at hr ⊢, hs'⟩
  · exact absurd rfl (hns sq)

/-! ### 4. Packaged polynomial state-bound and computability-free cap invariants -/

private theorem exists_boundParams_schedule (cfg : VOLEACTConfig) (n : ℕ)
    (hnull : IsPPTOn encUnary encBits cfg.nullifierSample)
    (anonSz : AnonState n → ℕ) (cA0 dA0 cAG dAG : ℕ)
    (hA0 : ∀ κ, anonSz ({ secParam := κ } : AnonState n) ≤ cA0 * (κ + 1) ^ dA0)
    (hAIn : ∀ (i : Fin (n + 1)) (x : AnonInput) (a : AnonState n),
      anonSz (fanonOnInput (actAnonReqDom cfg) (actAnonRepDom cfg) i x a).2 ≤
        anonSz a + cAG * (((anonPartyPort n).query (i, x)).length + 1) ^ dAG)
    (hABk : ∀ (q : AnonBackQ) (a : AnonState n),
      anonSz (fanonOnBackdoor q a).2 ≤
        anonSz a + cAG * ((anonBackPort.query q).length + 1) ^ dAG) :
    ∃ (cU dU : ℕ) (mkBP : ℕ → ℕ → ℕ → BoundParams),
      ∀ κ rb B, (mkBP κ rb B).κ = κ ∧ (mkBP κ rb B).rb = rb ∧ (mkBP κ rb B).B = B ∧
        BoundParamsOK cfg anonSz (mkBP κ rb B) ∧
        (mkBP κ rb B).W + (mkBP κ rb B).anon0 + (mkBP κ rb B).anonG ≤
          cU * (κ + rb + B + 1) ^ dU := by
  obtain ⟨cRb, dRb, hRb⟩ := (nizkPartyPort n).exists_decodeReply_length_bound
  obtain ⟨cCk, dCk, hCk⟩ := cfg.com.keyGen_ppt.length_le
  obtain ⟨cKg, dKg, hKg⟩ := cfg.sig.keyGen_ppt.length_le
  obtain ⟨cNf, dNf, hNf⟩ := hnull.length_le
  obtain ⟨cOp, dOp, hOp⟩ := cfg.com.openSample_ppt.length_le
  obtain ⟨cCm, dCm, hCm⟩ := cfg.com.eval_polyTime.polyBounded_length.exists_le
  obtain ⟨cTg, dTg, hTg⟩ := Conservation.computableInPolyTime_wordTag.polyBounded_length.exists_le
  obtain ⟨cSg, dSg, hSg⟩ := cfg.sig.sign_ppt.length_le
  let p (c d m : ℕ) : ℕ := c * (m + 1) ^ d
  let comU (m : ℕ) := p cCm dCm (10 * m + 2 * p cCk dCk m + 4 * p cNf dNf m + p cOp dOp m + 7)
  let reqU (m : ℕ) := 4 * m + 2 * p cNf dNf m + 2 * comU m + p cRb dRb m + 4
  let sigU (m : ℕ) := p cSg dSg (2 * p cKg dKg m + p cTg dTg (2 * reqU m + m + 1) + 1)
  let repU (m : ℕ) := 2 * m + sigU m + 2
  let aGU (m : ℕ) := p cAG dAG (2 * n + 2 * m + reqU m + repU m + 5)
  let raw (m : ℕ) := p cCk dCk m + p cKg dKg m + p cNf dNf m + p cOp dOp m + comU m +
    sigU m + p cRb dRb m + 2 * m + reqU m + repU m + 2 + p cA0 dA0 m + aGU m
  have hraw : PolyBounded (fun m : ℕ => m) raw := by growth_poly
  obtain ⟨cU, dU, hcU⟩ := hraw.exists_le
  have hpm : ∀ {c d a b : ℕ}, a ≤ b → p c d a ≤ p c d b := fun h =>
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right h 1) _)
  refine ⟨cU, dU, fun κ rb B => let m := κ + rb + B
    ⟨κ, B, rb, p cRb dRb m, p cCk dCk m, p cKg dKg m, p cNf dNf m, p cOp dOp m,
      comU m, sigU m, p cA0 dA0 m, aGU m⟩,
    fun κ rb B => ?_⟩
  dsimp only [BoundParamsOK, BoundParams.W, BoundParams.reqB, BoundParams.repB, BoundParams.anonQB]
  set m := κ + rb + B
  have hκ : κ ≤ m := by omega
  have hreqL : 4 * B + 2 * p cNf dNf m + 2 * comU m + p cRb dRb m + 4 ≤ reqU m := by
    dsimp only [reqU]
    omega
  have hrepL : 2 * B + sigU m + 2 ≤ repU m := by
    dsimp only [repU]
    omega
  refine ⟨rfl, rfl, rfl, ⟨
    fun u hu => (hRb rb u hu).trans (hpm (by omega)),
    fun ck h => (by simpa [p] using hCk κ ck h : _ ≤ p cCk dCk κ).trans (hpm hκ),
    fun ks h => ?_,
    fun nf h => (by simpa [p] using hNf κ nf h : _ ≤ p cNf dNf κ).trans (hpm hκ),
    fun r h => (by simpa [p] using hOp κ r h : _ ≤ p cOp dOp κ).trans (hpm hκ),
    fun ck nf ctx bal r h1 h2 h3 h4 h5 => (hCm (κ, ck, encCommitMsg ⟨nf, ctx, bal⟩, r)).trans
      (hpm (by enc_len [encSecWordTriple, encCommitMsg_apply])),
    fun sk c r σ h1 h2 h3 h4 => ?_,
    (hA0 κ).trans (hpm hκ),
    fun i x a hw => (hAIn i x a).trans (Nat.add_le_add_left (hpm (by omega)) _),
    fun q a hw => (hABk q a).trans (Nat.add_le_add_left (hpm (by omega)) _)⟩, ?_⟩
  · have hk := (by simpa [p] using hKg κ ks h : _ ≤ p cKg dKg κ).trans (hpm hκ)
    omega
  · have ht : (Conservation.wordTag c r).length ≤ p cTg dTg (2 * reqU m + m + 1) :=
      (hTg (c, r)).trans (hpm (by enc_len [Conservation.encTagPair]))
    exact (hSg (sk, Conservation.wordTag c r) σ h4).trans (hpm (by enc_len))
  · refine le_trans ?_ (hcU m)
    dsimp only [raw]
    omega

/-- Existence of a polynomial encoded-state bound `cS * (κ + rb + B + 1) ^ dS` and step-indexed
reachable-state invariant for `voleACTHybrid cfg n` given a `fanon` certificate `certA` and
`nullifierSample` PPT (requiring no `maxCredit` or `ctxBound` computability). -/
theorem exists_voleACT_state_inv (cfg : VOLEACTConfig) (n : ℕ) (certA : AnonCert cfg n)
    (hnull : IsPPTOn encUnary encBits cfg.nullifierSample) :
    ∃ (cS dS : ℕ) (inv : ℕ → ℕ → ℕ → ℕ → VOLEACTState n → Prop),
      (∀ κ rb B C s, s ∈ (voleACTInit cfg n κ C).eval.support → inv κ rb B 0 s) ∧
      (∀ κ rb B k s, k ≤ B → inv κ rb B k s →
        (encVOLEACTState cfg n certA s).length ≤ cS * (κ + rb + B + 1) ^ dS) ∧
      (∀ κ rb B k C {XQ XR : Type} (subNet : WordPort XQ XR) q s y,
        k < B →
        ((WordInterface.exec (actPartyPort n)
          (Computational.outerNetPort (actPartyPort n) (actNetPort n)
            (nizkPartyPort n) subNet)).request q).length ≤ B →
        inv κ rb B k s →
        y ∈ OracleComp.support (ProbOracleComp.lowerWith
          (WordInterface.exec (nizkPartyPort n) (WordPort.sum (nizkPartyPort n) subNet)) rb
          (((routeCorrupt C (hybridWrap (voleACTHybrid cfg n κ C))).handle q).run s)) →
        inv κ rb B (k + 1) y.2) := by
  obtain ⟨cA0, dA0, hA0⟩ := (computable_fanonInit certA).polyBounded_length.exists_le
  obtain ⟨cAG, dAG, hAG⟩ := certA.growth_poly.exists_le
  have hmp : ∀ {α : Type} (v : α), v ∈ (ProbComp.eval (pure v)).support := fun v => by
    rw [ProbComp.eval_pure]
    exact (PMF.mem_support_pure_iff v v).mpr rfl
  obtain ⟨cU, dU, mkBP, hmk⟩ := exists_boundParams_schedule cfg n hnull
    (fun a => (anonEnc certA a).length) cA0 dA0 cAG dAG
    (fun κ => by simpa using hA0 κ)
    (fun i x a => by
      have hp := certA.preserve_onInput ((anonPartyPort n).query (i, x)) a
      dsimp only at hp
      rw [(anonPartyPort n).queryDecoder.decode_enc] at hp
      exact (hp _ (hmp _)).trans (Nat.add_le_add_left (hAG _) _))
    (fun q a => by
      have hp := certA.preserve_onBackdoor (anonBackPort.query q) a
      rw [anonBackPort.queryDecoder.decode_enc] at hp
      exact (hp _ (hmp _)).trans (Nat.add_le_add_left (hAG _) _))
  let C0 := 16 * n + 4 * Nat.card (Finset (Fin (n + 1))) + 128
  let tot (m : ℕ) : ℕ :=
    let U := cU * (m + 1) ^ dU
    C0 * (m + 3 * U + (n + 8) * (m * (10 * U)) + (U + m * ((m + 1) * U)) + 1)
  have htot : PolyBounded (fun m : ℕ => m) tot := by growth_poly
  obtain ⟨cS, dS, hcS⟩ := htot.exists_le
  refine ⟨cS, dS, fun κ rb B k s => StateBounded (fun a => (anonEnc certA a).length)
      (mkBP κ rb B) k s,
    fun κ rb B C s hs => ?_, fun κ rb B k s hk hs => ?_,
    fun κ rb B k C _ _ subNet q s y hk hq hs hy => ?_⟩
  · obtain ⟨hκ, _, _, hok, _⟩ := hmk κ rb B
    exact stateBounded_init hok C (hκ.symm ▸ hs)
  · obtain ⟨hκ, _, hB, _, hU⟩ := hmk κ rb B
    set m := κ + rb + B
    set U := cU * (m + 1) ^ dU
    have hbits := voleACTStateBits_le (hB.symm ▸ hk) hs
    rcases hs.anon with ⟨_, _, hae⟩
    have hW : (mkBP κ rb B).W ≤ U := by omega
    have haG : (mkBP κ rb B).anonG ≤ U := by omega
    have hBm : B ≤ m := by omega
    have hkm : k ≤ m := hk.trans hBm
    rw [hκ, hB] at hbits
    dsimp only [BoundParams.anonStep] at hae
    rw [hB] at hae
    refine (length_encVOLEACTState_le certA s).trans (le_trans ?_ (hcS m))
    refine Nat.mul_le_mul_left C0 ?_
    have h1 : (n + 8) * (B * (10 * (mkBP κ rb B).W)) ≤ (n + 8) * (m * (10 * U)) := by gcongr
    have h2 : k * ((B + 1) * (mkBP κ rb B).anonG) ≤ m * ((m + 1) * U) := by gcongr
    dsimp only [U] at h1 h2 hW haG
    omega
  · by_cases hsub : ∃ sq, q = .inr (.inr (.inr sq))
    · rcases hsub with ⟨sq, rfl⟩
      change y ∈ OracleComp.support (ProbOracleComp.lowerWith
        (WordInterface.exec (nizkPartyPort n) (WordPort.sum (nizkPartyPort n) subNet)) rb
        ((fun r => (Sum.inr (Sum.inr r), s)) <$> ProbOracleComp.query (Sum.inr sq))) at hy
      rw [ProbOracleComp.lowerWith_map] at hy
      obtain ⟨_, _, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hy
      exact hs.succ
    · obtain ⟨hκ, hrb, hB, hok, _⟩ := hmk κ rb B
      exact ((stepOK_routedHybrid_nonSub hok (hB.symm ▸ hk) C subNet q (fun sq h => hsub ⟨sq, h⟩)
        (hB.symm ▸ hq) hs).2.2 y (by rwa [hκ, hrb])).2

/-- Computability-free polynomial outgoing-query and reply-length invariant for non-forwarded
activations of `voleACTHybrid cfg n`: requires only `IsPPTOn` for `cfg.nullifierSample` and zero
computability assumptions on any `VOLEACTConfig` admission bound. -/
theorem exists_voleACT_cap_inv (cfg : VOLEACTConfig) (n : ℕ)
    (hnull : IsPPTOn encUnary encBits cfg.nullifierSample) :
    ∃ (cQ dQ : ℕ) (inv : ℕ → ℕ → ℕ → ℕ → VOLEACTState n → Prop),
      (∀ κ rb B C s, s ∈ (voleACTInit cfg n κ C).eval.support → inv κ rb B 0 s) ∧
      (∀ κ rb B k s, inv κ rb B k s → inv κ rb B (k + 1) s) ∧
      (∀ κ rb B k C {XQ XR : Type} (subNet : WordPort XQ XR) q s,
        k < B →
        (∀ sq, q ≠ .inr (.inr (.inr sq))) →
        ((WordInterface.exec (actPartyPort n)
          (Computational.outerNetPort (actPartyPort n) (actNetPort n)
            (nizkPartyPort n) subNet)).request q).length ≤ B →
        inv κ rb B k s →
        let Q := cQ * (κ + rb + B + 1) ^ dQ
        let iI := WordInterface.exec (nizkPartyPort n) (WordPort.sum (nizkPartyPort n) subNet)
        let iE := WordInterface.exec (actPartyPort n)
          (Computational.outerNetPort (actPartyPort n) (actNetPort n) (nizkPartyPort n) subNet)
        let prog := ((routeCorrupt C (hybridWrap (voleACTHybrid cfg n κ C))).handle q).run s
        prog.IsQueryBounded 1 ∧
          prog.QueriesSatisfy (fun jq => ∃ pq, jq = .inl pq ∧
            ((nizkPartyPort n).query pq).length ≤ Q) ∧
          ∀ y ∈ OracleComp.support (ProbOracleComp.lowerWith iI rb prog),
            (iE.reply q y.1).length ≤ Q ∧ inv κ rb B (k + 1) y.2) := by
  obtain ⟨cU, dU, mkBP, hmk⟩ := exists_boundParams_schedule cfg n hnull
    (fun _ => 0) 0 0 0 0 (fun _ => Nat.zero_le _) (fun _ _ _ => Nat.zero_le _)
    (fun _ _ => Nat.zero_le _)
  let tot (m : ℕ) : ℕ :=
    let U := cU * (m + 1) ^ dU
    3 * (m * (2 * (3 * U + 4) + 1)) + 48 * U + 2 * n + 48
  have htot : PolyBounded (fun m : ℕ => m) tot := by growth_poly
  obtain ⟨cQ, dQ, hcQ⟩ := htot.exists_le
  refine ⟨cQ, dQ, fun κ rb B k s => StateBounded (fun _ => 0) (mkBP κ rb B) k s,
    fun κ rb B C s hs => ?_, fun _ _ _ _ _ hs => hs.succ,
    fun κ rb B k C _ _ subNet q s hk hns hq hs => ?_⟩
  · obtain ⟨hκ, _, _, hok, _⟩ := hmk κ rb B
    exact stateBounded_init hok C (hκ.symm ▸ hs)
  · obtain ⟨hκ, hrb, hB, hok, hU⟩ := hmk κ rb B
    set m := κ + rb + B
    set U := cU * (m + 1) ^ dU
    have hW : (mkBP κ rb B).W ≤ U := by omega
    have hBm : (mkBP κ rb B).B ≤ m := by omega
    have hactQ : (mkBP κ rb B).actBound n ≤ cQ * (m + 1) ^ dQ := by
      refine le_trans ?_ (hcQ m)
      dsimp only [BoundParams.actBound, tot]
      gcongr
    obtain ⟨hqb, hqs, hpost⟩ :=
      stepOK_routedHybrid_nonSub hok (hB.symm ▸ hk) C subNet q hns (hB.symm ▸ hq) hs
    rw [hκ] at hqb hqs hpost
    rw [hrb] at hpost
    exact ⟨hqb, hqs.mono fun _ ⟨pq, hpq, hl⟩ => ⟨pq, hpq, hl.trans hactQ⟩,
      fun y hy => ⟨(hpost y hy).1.trans hactQ, (hpost y hy).2⟩⟩

/-! ### 5. Computability-free step-indexed `fnizk` reply-length invariant -/

/-- Explicit polynomial per-activation reply-length envelope for statically routed `fnizk` after at
most `B` activations, with outer backdoor queries of length at most `B` and party-port queries of
length at most `Q`. -/
@[expose] def nizkReplyBound (B Q : ℕ) : ℕ :=
  3 * (B * (2 * (2 * B + 3 * Q + 4) + 1)) + B + 8

/-- Computability-free step-indexed invariant on `NIZKState n` bounding queue lengths by `k`,
pending statements/proofs by `Q`, and delivered proofs by `B` (a `def`, not a structure). -/
@[expose] def NIZKStateBounded {n : ℕ} (B Q k : ℕ) (s : NIZKState n) : Prop :=
  s.proveEntries.length ≤ k ∧ s.verifyEntries.length ≤ k ∧
    (∀ e ∈ s.proveEntries, match e.phase with
      | .pending st => st.length ≤ Q
      | .delivered π => π.length ≤ B) ∧
    (∀ e ∈ s.verifyEntries, match e.phase with
      | .pending st pf => st.length ≤ Q ∧ pf.length ≤ Q
      | .settled _ => True)

private theorem NIZKStateBounded.mono {n B Q k k' : ℕ} {s : NIZKState n}
    (hle : k ≤ k') (h : NIZKStateBounded B Q k s) : NIZKStateBounded B Q k' s := by
  rcases h with ⟨hp, hv, hpe, hve⟩
  exact ⟨hp.trans hle, hv.trans hle, hpe, hve⟩

private theorem NIZKStateBounded.succ {n B Q k : ℕ} {s : NIZKState n}
    (h : NIZKStateBounded B Q k s) : NIZKStateBounded B Q (k + 1) s :=
  h.mono (Nat.le_succ k)

/-- Initial `fnizk` state satisfies `NIZKStateBounded B Q 0`. -/
theorem nizkStateBounded_init {n : ℕ} (B Q κ : ℕ) :
    NIZKStateBounded B Q 0 ({ secParam := κ } : NIZKState n) :=
  ⟨le_rfl, le_rfl, (fun _ h => by cases h), (fun _ h => by cases h)⟩

private theorem nizkStateBounded_onInput {n : ℕ} (R : ℕ → List Bool → List Bool → Bool)
    (stmtBound witBound proofBound : ℕ → ℕ) {B Q k : ℕ} (hk : k ≤ B)
    (i : Fin (n + 1)) (x : NIZKInput) (hq : ((nizkPartyPort n).query (i, x)).length ≤ Q)
    {s : NIZKState n} (hs : NIZKStateBounded B Q k s) :
    let res := fnizkOnInput R stmtBound witBound proofBound i x s
    ((nizkPartyPort n).reply res.1).length ≤ B + 5 ∧ NIZKStateBounded B Q (k + 1) res.2 := by
  have hnone : ((nizkPartyPort n).reply none).length ≤ B + 5 := by
    enc_len [nizkPartyPort, WordPort.party]
  have hs0 := hs
  rcases hs with ⟨hp, hv, hpe, hve⟩
  cases x with
  | prove stmt wit =>
    dsimp only [fnizkOnInput]
    split_ifs <;> try exact ⟨hnone, hs0.succ⟩
    have hst : stmt.length ≤ Q := by
      enc_len [nizkPartyPort, WordPort.party, nizkInputPort, WordPort.ofEquiv, WordPort.ofDecoder,
        nizkInputEquiv, Function.Embedding.trans_apply, Equiv.coe_toEmbedding, Equiv.coe_fn_mk]
        at hq
    have hh : (encNat (s.partyProveEntries i).length).length ≤ B :=
      (length_encNat_le_self _).trans ((List.length_filter_le _ _).trans (hp.trans hk))
    refine ⟨?_, by simpa using Nat.succ_le_succ hp, Nat.le_succ_of_le hv,
      fun e he => (List.mem_append.mp he).elim (hpe e) fun hr => List.mem_singleton.mp hr ▸ hst,
      hve⟩
    enc_len [nizkPartyPort, WordPort.party, nizkInputPort, WordPort.ofEquiv, WordPort.ofDecoder,
      nizkOutputEquiv, Function.Embedding.trans_apply, Equiv.coe_toEmbedding, Equiv.coe_fn_mk]
  | pollProof h =>
    dsimp only [fnizkOnInput]
    rcases hg : (s.partyProveEntries i)[h]? with _ | ⟨_, _ | π⟩ <;> try exact ⟨hnone, hs0.succ⟩
    have hπ : π.length ≤ B := hpe _ (List.mem_of_mem_filter (List.mem_of_getElem? hg))
    refine ⟨?_, hs0.succ⟩
    enc_len [nizkPartyPort, WordPort.party, nizkInputPort, WordPort.ofEquiv, WordPort.ofDecoder,
      nizkOutputEquiv, Function.Embedding.trans_apply, Equiv.coe_toEmbedding, Equiv.coe_fn_mk]
  | verify stmt proof =>
    dsimp only [fnizkOnInput]
    split_ifs <;> try exact ⟨hnone, hs0.succ⟩
    have hsp : stmt.length ≤ Q ∧ proof.length ≤ Q := by
      enc_len [nizkPartyPort, WordPort.party, nizkInputPort, WordPort.ofEquiv, WordPort.ofDecoder,
        nizkInputEquiv, Function.Embedding.trans_apply, Equiv.coe_toEmbedding, Equiv.coe_fn_mk]
        at hq
    have hh : (encNat (s.partyVerifyEntries i).length).length ≤ B :=
      (length_encNat_le_self _).trans ((List.length_filter_le _ _).trans (hv.trans hk))
    refine ⟨?_, Nat.le_succ_of_le hp, by simpa using Nat.succ_le_succ hv, hpe,
      fun e he => (List.mem_append.mp he).elim (hve e) fun hr => List.mem_singleton.mp hr ▸ hsp⟩
    enc_len [nizkPartyPort, WordPort.party, nizkInputPort, WordPort.ofEquiv, WordPort.ofDecoder,
      nizkOutputEquiv, Function.Embedding.trans_apply, Equiv.coe_toEmbedding, Equiv.coe_fn_mk]
  | pollVerify h =>
    dsimp only [fnizkOnInput]
    rcases (s.partyVerifyEntries i)[h]? with _ | ⟨_, _ | ok⟩ <;> try exact ⟨hnone, hs0.succ⟩
    refine ⟨?_, hs0.succ⟩
    enc_len [nizkPartyPort, WordPort.party, nizkInputPort, WordPort.ofEquiv, WordPort.ofDecoder,
      nizkOutputEquiv, encBool_apply, Function.Embedding.trans_apply, Equiv.coe_toEmbedding,
      Equiv.coe_fn_mk]

private theorem nizkStateBounded_onBackdoor {n : ℕ} (R : ℕ → List Bool → List Bool → Bool)
    (witBound proofBound : ℕ → ℕ) {B Q k : ℕ} (hk : k ≤ B) (q : NIZKBackQ)
    (hq : (nizkBackPort.query q).length ≤ B) {s : NIZKState n} (hs : NIZKStateBounded B Q k s) :
    (nizkBackPort.reply (fnizkOnBackdoor R witBound proofBound q s).1).length + 1 ≤
        nizkReplyBound B Q ∧
      NIZKStateBounded B Q (k + 1) (fnizkOnBackdoor R witBound proofBound q s).2 := by
  have hack : (nizkBackPort.reply .ack).length + 1 ≤ nizkReplyBound B Q := by
    enc_len [nizkBackPort, WordPort.ofEquiv, WordPort.ofDecoder, nizkBackREquiv, encUnit_apply,
      nizkReplyBound, Function.Embedding.trans_apply, Equiv.coe_toEmbedding, Equiv.coe_fn_mk]
  have hs0 := hs
  rcases hs with ⟨hp, hv, hpe, hve⟩
  cases q with
  | poll =>
    have hPr : (encList (encProd encNat encBits) s.pendingProves).length ≤
        B * (2 * (2 * B + 3 * Q + 4) + 1) := by
      refine length_encList_le_mul _
        ((List.length_filterMap_le _ _).trans (by simpa using hp.trans hk)) fun v hvm => ?_
      obtain ⟨⟨e, h⟩, hmem, hveq⟩ := List.mem_filterMap.mp hvm
      rcases e with ⟨_, st | _⟩ <;> simp only [Option.some.injEq, reduceCtorEq] at hveq
      subst hveq
      have hlt := (List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp hmem)).1
      have hh : (encNat h).length ≤ B := (length_encNat_le_self h).trans (by omega)
      have hst : st.length ≤ Q := hpe _ (List.fst_mem_of_mem_zipIdx hmem)
      enc_len
    have hVr : (encList (encProd encNat (encProd encBits encBits)) s.pendingVerifies).length ≤
        B * (2 * (2 * B + 3 * Q + 4) + 1) := by
      refine length_encList_le_mul _
        ((List.length_filterMap_le _ _).trans (by simpa using hv.trans hk)) fun v hvm => ?_
      obtain ⟨⟨e, h⟩, hmem, hveq⟩ := List.mem_filterMap.mp hvm
      rcases e with ⟨_, ⟨st, pf⟩ | _⟩ <;> simp only [Option.some.injEq, reduceCtorEq] at hveq
      subst hveq
      have hlt := (List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp hmem)).1
      have hh : (encNat h).length ≤ B := (length_encNat_le_self h).trans (by omega)
      obtain ⟨hst, hpf⟩ : st.length ≤ Q ∧ pf.length ≤ Q := hve _ (List.fst_mem_of_mem_zipIdx hmem)
      enc_len
    refine ⟨?_, hs0.succ⟩
    dsimp only [fnizkOnBackdoor]
    enc_len [nizkBackPort, WordPort.ofEquiv, WordPort.ofDecoder, nizkBackREquiv, nizkReplyBound,
      Function.Embedding.trans_apply, Equiv.coe_toEmbedding, Equiv.coe_fn_mk]
  | deliverProof h pf =>
    dsimp only [fnizkOnBackdoor]
    rcases s.proveEntries[h]? with _ | ⟨_, _ | _⟩ <;> try exact ⟨hack, hs0.succ⟩
    dsimp only
    split_ifs <;> try exact ⟨hack, hs0.succ⟩
    have hpf : pf.length ≤ B := by
      enc_len [nizkBackPort, WordPort.ofEquiv, WordPort.ofDecoder, nizkBackQEquiv,
        Function.Embedding.trans_apply, Equiv.coe_toEmbedding, Equiv.coe_fn_mk] at hq
    refine ⟨hack, by simpa using Nat.le_succ_of_le hp, Nat.le_succ_of_le hv,
      fun e' he' => (List.mem_or_eq_of_mem_set he').elim (hpe e') fun hr => hr ▸ hpf, hve⟩
  | deliverVerify h wit? =>
    dsimp only [fnizkOnBackdoor]
    rcases s.verifyEntries[h]? with _ | ⟨_, _ | _⟩ <;> try exact ⟨hack, hs0.succ⟩
    exact ⟨hack, Nat.le_succ_of_le hp, by simpa using Nat.le_succ_of_le hv, hpe,
      fun e' he' => (List.mem_or_eq_of_mem_set he').elim (hve e') fun hr => hr ▸ trivial⟩

private theorem nizkStateBounded_routed {n : ℕ} (R : ℕ → List Bool → List Bool → Bool)
    (stmtBound witBound proofBound : ℕ → ℕ) (C : Finset (Fin (n + 1)))
    {κ B Q k b : ℕ} (hk : k ≤ B) (hBQ : B ≤ Q) {s : NIZKState n} (hs : NIZKStateBounded B Q k s)
    (jq : (Fin (n + 1) × NIZKInput) ⊕ RoutedNetQ (n + 1) NIZKInput NIZKBackQ)
    (hq : Sum.elim (fun pq => ((nizkPartyPort n).query pq).length ≤ Q)
      (fun sq => ((nizkRoutedNetPort n).query sq).length ≤ B) jq)
    {y} (hy : y ∈ OracleComp.support (ProbOracleComp.lowerWith WordInterface.empty b
      (((corruptRouter C ((fnizk n R stmtBound witBound proofBound).toProtocol κ C)).handle
        jq).run s))) :
    NIZKStateBounded B Q (k + 1) y.2 ∧
      ((WordInterface.exec (nizkPartyPort n) (nizkRoutedNetPort n)).reply jq y.1).length ≤
        Sum.elim (fun _ => B + 5) (fun _ => nizkReplyBound B Q) jq := by
  rcases jq with ⟨i, x⟩ | ⟨i, x⟩ | bq <;> dsimp only [Sum.elim_inl, Sum.elim_inr] at hq ⊢
  · dsimp only [corruptRouter, routeCorrupt, IdealFunctionality.toProtocol, fnizk] at hy
    split_ifs at hy
    · rw [WordInterface.eq_of_mem_lowerWith_pure hy]
      refine ⟨hs.succ, ?_⟩
      enc_len [WordInterface.exec, WordInterface.sum, WordInterface.net, nizkPartyPort,
        WordPort.party]
    · rw [WordInterface.eq_of_mem_lowerWith_pure hy]
      obtain ⟨hr, hs'⟩ := nizkStateBounded_onInput R stmtBound witBound proofBound hk i x hq hs
      exact ⟨hs', hr⟩
  · dsimp only [corruptRouter, routeCorrupt, routeNet, IdealFunctionality.toProtocol, fnizk] at hy
    split_ifs at hy
    · rw [StateT.run_map, ProbOracleComp.lowerWith_map] at hy
      obtain ⟨z, hz, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hy
      rw [WordInterface.eq_of_mem_lowerWith_pure hz]
      have hq' : ((nizkPartyPort n).query (i, x)).length ≤ B := by
        enc_len [nizkRoutedNetPort, WordPort.sum] at hq
      obtain ⟨hr, hs'⟩ :=
        nizkStateBounded_onInput R stmtBound witBound proofBound hk i x (hq'.trans hBQ) hs
      refine ⟨hs', ?_⟩
      enc_len [WordInterface.exec, WordInterface.sum, WordInterface.net, nizkRoutedNetPort,
        WordPort.sum, nizkReplyBound] at hr ⊢
    · rw [WordInterface.eq_of_mem_lowerWith_pure hy]
      refine ⟨hs.succ, ?_⟩
      enc_len [WordInterface.exec, WordInterface.sum, WordInterface.net, nizkRoutedNetPort,
        WordPort.sum, nizkPartyPort, WordPort.party, nizkReplyBound]
  · dsimp only [corruptRouter, routeCorrupt, routeNet, IdealFunctionality.toProtocol, fnizk] at hy
    rw [StateT.run_map, ProbOracleComp.lowerWith_map] at hy
    obtain ⟨z, hz, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hy
    rw [WordInterface.eq_of_mem_lowerWith_pure hz]
    have hq' : (nizkBackPort.query bq).length ≤ B := by
      enc_len [nizkRoutedNetPort, WordPort.sum] at hq
    obtain ⟨hr, hs'⟩ := nizkStateBounded_onBackdoor R witBound proofBound hk bq hq' hs
    refine ⟨hs', ?_⟩
    enc_len [WordInterface.exec, WordInterface.sum, WordInterface.net, nizkRoutedNetPort,
      WordPort.sum] at hr ⊢

/-! ### 6. `RepliesFitPost` lifting and single-activation joint step -/

private theorem repliesFitPost_of_party_qb {n : ℕ} {α : Type}
    {P : Machine OracleSpec.empty (execSpec (n + 1) NIZKInput NIZKOutput
      (RoutedNetQ (n + 1) NIZKInput NIZKBackQ) (RoutedNetR NIZKOutput NIZKBackR))}
    {b rb B QP L : ℕ} (hrbL : rb ≤ L) (invN : ℕ → P.State → Prop)
    (hmono : ∀ {j j' s}, j ≤ j' → invN j s → invN j' s)
    (hcall : ∀ j (pq : Fin (n + 1) × NIZKInput) s, j < B → invN j s →
      ((nizkPartyPort n).query pq).length ≤ QP →
      ∀ y ∈ OracleComp.support (ProbOracleComp.lowerWith WordInterface.empty b
        ((P.handle (.inl pq)).run s)),
        ((WordInterface.exec (nizkPartyPort n) (nizkRoutedNetPort n)).reply (.inl pq) y.1).length ≤
          rb ∧ invN (j + 1) y.2)
    (prog : ProbOracleComp (execSpec (n + 1) NIZKInput NIZKOutput
      (RoutedNetQ (n + 1) NIZKInput NIZKBackQ) (RoutedNetR NIZKOutput NIZKBackR)) α) :
    let iJ := WordInterface.exec (nizkPartyPort n) (nizkRoutedNetPort n)
    ∀ {m j : ℕ} {s : P.State}, j + m ≤ B → prog.IsQueryBounded m →
      prog.QueriesSatisfy
        (fun jq => ∃ pq, jq = .inl pq ∧ ((nizkPartyPort n).query pq).length ≤ QP) →
      invN j s →
      RepliesFitPost P WordInterface.empty iJ b L prog s fun y s' =>
        y ∈ OracleComp.support (ProbOracleComp.lowerWith iJ rb prog) ∧ invN (j + m) s' := by
  intro iJ
  induction prog using ProbOracleComp.induction with
  | pure a =>
    intro m j s _ _ _ hs
    exact .pure ⟨by simp [ProbOracleComp.lowerWith_pure], hmono (Nat.le_add_right j m) hs⟩
  | sample_bind u cont ih =>
    intro m j s hjm hqb hpo hs
    have hqb' := (OracleComp.IsCostBounded.liftBind_iff.mp hqb).2
    have hpo' := (OracleComp.QueriesSatisfy.liftBind_iff.mp hpo).2
    refine RepliesFitPost.sample_bind fun a ha =>
      (ih a hjm (by simpa using hqb' a) (hpo' a) hs).mono fun y s' ⟨hy, h1⟩ =>
        ⟨WordInterface.mem_lowerWith_bind_iff.mpr
          ⟨a, by rwa [ProbOracleComp.lowerWith_sample, ProbOracleComp.support_sample], hy⟩, h1⟩
  | query_bind jq cont ih =>
    intro m j s hjm hqb hpo hs
    obtain ⟨h1m, hqb'⟩ := OracleComp.IsCostBounded.liftBind_iff.mp hqb
    obtain ⟨⟨pq, rfl, hroot⟩, hpo'⟩ := OracleComp.QueriesSatisfy.liftBind_iff.mp hpo
    dsimp only [Sum.elim_inr] at h1m hqb'
    refine (RepliesFitPost.query (post := fun r s1 =>
        (iJ.reply (.inl pq) r).length ≤ rb ∧ invN (j + 1) s1)
      fun y hy => by
        obtain ⟨hr, hi⟩ := hcall j pq s (by omega) hs hroot y hy
        exact ⟨hr.trans hrbL, hr, hi⟩).bind fun r s1 ⟨hr, hi⟩ => ?_
    have hrS : r ∈ OracleComp.support (ProbOracleComp.lowerWith iJ rb
        (ProbOracleComp.query (.inl pq))) := by
      rw [ProbOracleComp.lowerWith, ProbOracleComp.simulate_query]
      exact WordInterface.mem_support_decodeReply_query iJ (.inl pq) r hr _
    exact (ih r (by omega) (hqb' r) (hpo' r) hi).mono fun y s' ⟨hy, hi'⟩ =>
      ⟨WordInterface.mem_lowerWith_bind_iff.mpr ⟨r, hrS, hy⟩, hmono (by omega) hi'⟩

/-- Computability-free single-activation joint `(VOLEACTState, NIZKState)` `RepliesFitPost` step for
`RepliesFitPost.runFrom_comp_of_inv`. -/
theorem voleACT_joint_step (cfg : VOLEACTConfig) {n : ℕ} (C : Finset (Fin (n + 1)))
    {κ b B QP cap rem : ℕ} (hcap : QP + nizkReplyBound B (QP + B) + (B + 5) + 2 ≤ cap)
    (invP : ℕ → VOLEACTState n → Prop)
    (hsuccP : ∀ j s, invP j s → invP (j + 1) s)
    (hactP : ∀ j q s, j < B → (∀ sq, q ≠ .inr (.inr (.inr sq))) →
      ((WordInterface.exec (actPartyPort n) (actRealNetPort n)).request q).length ≤ B →
      invP j s →
      let prog := ((routeCorrupt C (hybridWrap (voleACTHybrid cfg n κ C))).handle q).run s
      prog.IsQueryBounded 1 ∧
        prog.QueriesSatisfy (fun jq => ∃ pq, jq = .inl pq ∧
          ((nizkPartyPort n).query pq).length ≤ QP) ∧
        ∀ y ∈ OracleComp.support (ProbOracleComp.lowerWith
          (WordInterface.exec (nizkPartyPort n) (nizkRoutedNetPort n)) (B + 5) prog),
          ((WordInterface.exec (actPartyPort n) (actRealNetPort n)).reply q y.1).length ≤ QP ∧
            invP (j + 1) y.2)
    (q : (Fin (n + 1) × ACTInput) ⊕ RoutedNetQ (n + 1) ACTInput (ACTFullNetQ n))
    (sP : VOLEACTState n) (sN : NIZKState n) {j : ℕ}
    (hj : j + ((WordInterface.exec (actPartyPort n) (actRealNetPort n)).requestCost (.inr q) +
      rem) ≤ B)
    (hP : invP j sP) (hN : NIZKStateBounded B (QP + B) j sN) :
    let iJ := WordInterface.exec (nizkPartyPort n) (nizkRoutedNetPort n)
    let iE := WordInterface.exec (actPartyPort n) (actRealNetPort n)
    let P := corruptRouter C ((fnizk n (actNIZKRel cfg.toVOLEACTRelConfig) cfg.stmtBound
      cfg.witBound cfg.proofBound).toProtocol κ C)
    RepliesFitPost P WordInterface.empty iJ b cap
      (((routeCorrupt C (hybridWrap (voleACTHybrid cfg n κ C))).handle q).run sP) sN
      fun y sN' => (iE.reply q y.1).length ≤ cap ∧
        ∃ j', j' + rem ≤ B ∧ invP j' y.2 ∧ NIZKStateBounded B (QP + B) j' sN' := by
  intro iJ iE P
  dsimp only [WordInterface.requestCost, Sum.elim_inr] at hj
  by_cases hsub : ∃ sq, q = .inr (.inr (.inr sq))
  · rcases hsub with ⟨sq, rfl⟩
    have hsqL : ((nizkRoutedNetPort n).query sq).length ≤ B := by
      have hq : ((WordInterface.exec (actPartyPort n) (actRealNetPort n)).request
          (.inr (.inr (.inr sq)))).length ≤ B := by omega
      enc_len [WordInterface.exec, WordInterface.sum, WordInterface.net,
        actRealNetPort, actFullNetPort, nizkRoutedNetPort, WordPort.sum, Sum.elim_inr] at hq ⊢
    have hprog : ((routeCorrupt C (hybridWrap (NR := RoutedNetR NIZKOutput NIZKBackR)
        (voleACTHybrid cfg n κ C))).handle (.inr (.inr (.inr sq)))).run sP =
        (fun r => (Sum.inr (Sum.inr r), sP)) <$> ProbOracleComp.query (Sum.inr sq) := rfl
    rw [hprog]
    refine RepliesFitPost.map (RepliesFitPost.query fun y hy => ?_)
    obtain ⟨hN', hr⟩ := nizkStateBounded_routed _ _ _ _ C (by omega : j ≤ B)
      (Nat.le_add_left B QP) hN (.inr sq) hsqL hy
    dsimp only [Sum.elim_inr] at hr
    have houtL : (iE.reply (.inr (.inr (.inr sq))) (.inr (.inr y.1))).length ≤ cap := by
      enc_len [iE, WordInterface.exec, WordInterface.sum, WordInterface.net,
        actRealNetPort, actFullNetPort, WordPort.sum] at hr ⊢
    exact ⟨hr.trans (by omega), houtL, j + 1, by omega, hsuccP j sP hP, hN'⟩
  · obtain ⟨hqb, hpo, hpost⟩ :=
      hactP j q sP (by omega) (fun sq h => hsub ⟨sq, h⟩) (by omega) hP
    refine (repliesFitPost_of_party_qb (rb := B + 5) (B := B) (QP := QP) (by omega)
      (NIZKStateBounded B (QP + B)) (fun hle ht => ht.mono hle)
      (fun t pq s htB ht hqL y hy => ?_) _ (by omega) hqb hpo hN).mono
      fun y sN' ⟨hy, hN'⟩ =>
        ⟨(hpost y hy).1.trans (by omega), j + 1, by omega, (hpost y hy).2, hN'⟩
    obtain ⟨hN', hr⟩ := nizkStateBounded_routed _ _ _ _ C (le_of_lt htB)
      (Nat.le_add_left B QP) ht (.inl pq) (hqL.trans (Nat.le_add_right QP B)) hy
    exact ⟨hr, hN'⟩

end Cslib.Crypto.Protocols.UC.VOLEACT.Internal
