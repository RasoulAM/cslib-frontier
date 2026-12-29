/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.AnonymousCreditToken.Ports
public import CslibFrontier.Crypto.Protocols.UC.PPT.Concrete
import CslibFrontier.Computability.Probabilistic.Oracle.SubstitutionGrowth
import CslibFrontier.Crypto.Protocols.UC.Constructions.AnonymousCreditToken.Certificates.Internal.StepBounds
import CslibFrontier.Crypto.Protocols.UC.Constructions.AnonymousCreditToken.Certificates.Internal.StepPPT
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Relation, Subroutine, Reply-Cap, and Execution PPT Certificates for VOLE-ACT

This module provides polynomial-time and uniform strict-PPT certificates for the VOLE-ACT relation
`actNIZKRel`, its `fnizk` and `fanon` ideal-functionality instantiations, a computability-free
reachable `ExecCap` certificate, absorbed-hybrid and `innerTester` strict-PPT certificates, and the
closed untruncated `IsPPT encBool` output law of `voleACTProtocol` under polynomial request-cost
bounds (original library infrastructure for `#8377` and `#10521`).

## Scope and why universal-state `Protocol.IsPPT` is not claimed

`PPTCertificate.preserve` requires a state-independent additive encoded-state growth bound on
**all** (including unreachable) states. `voleACTHybrid` guards only `s.secParam = κ`: on arbitrary
unreachable states, stored fields such as `s.ck`, `s.issuerSK`, `AnonState.secParam`, `s.wallets`,
`s.issuerIssues`, and `s.spentLedger` are unguarded and may be copied or signed into new entries,
and even on reachable states sequential binary handles grow as `O(log k)` after `k` constant-length
calls while `resolveSpentEntries` writes a reply to up to `k` open handles in one activation.
Accordingly, this module neither asserts nor refutes standalone universal-state
`(voleACTHybrid cfg n).IsPPT` or `(voleACTProtocol cfg n).IsPPT` (left open under `#8377`).

Instead, privately imported internal modules under `Certificates/Internal/` certify a `VOLEACTState`
codec (reusing `fanon`'s `PPTCertificate.stateCodec` without re-encoding `AnonState`), uniform
strict-PPT initialization, single-activation strict oracle-PPT `wordHandle` for
`routeCorrupt C (hybridWrap (voleACTHybrid cfg n κ C))`, and step-indexed polynomial
reachable-state and direct query/reply-length invariants. Combining them via
`IsOraclePPTOn.run_interpret_preprocess_open_of_budget` and `RepliesFitPost.runFrom_comp_of_inv`
yields `absorbHybrid` / `innerTester` strict PPT, `ExecCap`, and the closed untruncated
`IsPPT encBool` output law of `voleACTProtocol` without any `SteadyAdversaryAdmissible` or global
`Machine.IsReplyBounded` assumption. Reachable reply-length caps (`execCap_voleACTProtocol_of_cost`
and its private `ReplyCap`/`ProtocolCap` helpers) bound replies directly from the reachable
invariants, so they require only `IsPPTOn` for `cfg.nullifierSample` and zero computability
assumptions on `VOLEACTConfig` admission bounds; the `IsPPT` theorems pass all required
configuration computability hypotheses explicitly (no `Prop`-valued bundling structures).

All results live in this library's fixed-`(n + 1)`-party, static-corruption, pull-based uniform
strict-PPT word-port UC model; no equivalence to the interactive Turing machine model of
[Canetti2020] is claimed, and no simulator or UC realization of `fact` is claimed (see
`ExecCut.lean` for the PPT-lifted separations).

## Main results

* `Cslib.Crypto.Protocols.UC.VOLEACT.computable_actCom`: polynomial-time certificate for `actCom`.
* `Cslib.Crypto.Protocols.UC.VOLEACT.computable_actNIZKRel`: polynomial-time decidability of
  `actNIZKRel` given binary-encoded `cfg.maxCredit`.
* `Cslib.Crypto.Protocols.UC.VOLEACT.fnizk_actNIZKRel_isPPT`: uniform strict-PPT certificate for
  `fnizk` at `actNIZKRel`.
* `Cslib.Crypto.Protocols.UC.VOLEACT.fanon_actAnon_isPPT`: uniform strict-PPT certificate for
  `fanon` at `actAnonReqDom` / `actAnonRepDom` given binary-encoded `encNat` bounds.
* `Cslib.Crypto.Protocols.UC.VOLEACT.isPPT_absorbHybrid_voleACTHybrid_of_cost`,
  `Cslib.Crypto.Protocols.UC.VOLEACT.isPPT_innerTester_voleACTHybrid_of_cost`: strict-PPT
  preservation through `absorbHybrid` and `Computational.innerTester` for `voleACTHybrid`.
* `Cslib.Crypto.Protocols.UC.VOLEACT.execCap_voleACTProtocol_of_cost`: steadiness-free reachable
  `ExecCap` for `voleACTProtocol` with no computability assumptions on admission bounds.
* `Cslib.Crypto.Protocols.UC.VOLEACT.isPPT_real_exec_voleACT_of_cost`: closed untruncated
  `IsPPT encBool` output law of `exec (voleACTProtocol cfg n) A C Z`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020]: UC execution and hybrid-protocol
  context.
* [*VOLE-ACT*][VOLEACT2026]: anonymous credit token relation and protocol context.
-/

public section

namespace Cslib.Crypto.Protocols.UC.VOLEACT

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Probability
open Cslib.Crypto.AnonymousToken Cslib.Crypto.AnonymousToken.Unlinkability
open Turing.MultiTapeTM

/-! ### 1. Relation and subroutine strict-PPT certificates -/

/-- Library theorem (no cited result): `actCom cfg` is computable in deterministic polynomial time
(with no extra hypotheses on `cfg`). -/
@[fun_prop]
theorem computable_actCom (cfg : VOLEACTRelConfig) {γ : Type} {encIn : γ ↪ List Bool}
    {κ bal : γ → ℕ} {ck nf ctx r : γ → List Bool}
    (hκ : ComputableInPolyTime κ encIn encUnary)
    (hck : ComputableInPolyTime ck encIn encBits)
    (hnf : ComputableInPolyTime nf encIn encBits)
    (hctx : ComputableInPolyTime ctx encIn encBits)
    (hbal : ComputableInPolyTime bal encIn encNat)
    (hr : ComputableInPolyTime r encIn encBits) :
    ComputableInPolyTime (fun a => actCom cfg (κ a) (ck a) (nf a) (ctx a) (bal a) (r a))
      encIn encBits :=
  cfg.com.computableInPolyTime_eval_comp hκ hck
    (encCommitMsg_mk_polyTime hnf hctx hbal).encoding_comp hr

/-- Library theorem (no cited result): `actNIZKRel cfg` is computable in deterministic polynomial
time on `(1^κ, stmtWord, witWord)` whenever `cfg.maxCredit` is polynomial-time computable in binary
`encNat`. -/
theorem computable_actNIZKRel (cfg : VOLEACTRelConfig)
    (hmax : ComputableInPolyTime cfg.maxCredit encUnary encNat) :
    ComputableInPolyTime (fun ⟨κ, stmt, wit⟩ => actNIZKRel cfg κ stmt wit)
      (encProd encUnary (encProd encBits encBits)) encBool := by
  have _ : ComputableInPolyTime proofStatementEquivSum encProofStatement
      (encSum encIssueStmt encSpendStmt) := .of_eq fun _ => rfl
  have _ : ComputableInPolyTime proofWitnessEquivSum encProofWitness
      (encSum encIssueWit encSpendWit) := .of_eq fun _ => rfl
  have _ := actNIZKStmtDecoder.computableInPolyTime
  have _ := proofWitnessDecoder.computableInPolyTime
  have _ := Conservation.computableInPolyTime_wordTag
  have _ : ComputableInPolyTime (fun p => encActNIZKStmt p) encActNIZKStmt encBits :=
    .of_eq fun _ => rfl
  have _ : ComputableInPolyTime (fun w => encProofWitness w) encProofWitness encBits :=
    .of_eq fun _ => rfl
  let check : ℕ × List Bool × List Bool → Bool := fun ⟨κ, stmtW, witW⟩ =>
    decide (encActNIZKStmt (actNIZKStmtDecoder.decode stmtW) = stmtW) &&
      decide (encProofWitness (proofWitnessDecoder.decode witW) = witW) &&
      Sum.elim
        (fun st => Sum.elim
          (fun w => decide (0 < st.t) && decide (st.t < cfg.maxCredit κ) &&
            decide (actCom cfg κ (actNIZKStmtDecoder.decode stmtW).1
              w.nf st.ctx st.t w.r = st.c))
          (fun _ => false) (proofWitnessEquivSum (proofWitnessDecoder.decode witW)))
        (fun st => Sum.elim (fun _ => false)
          (fun w =>
            cfg.sig.verify st.pk (Conservation.wordTag
              (actCom cfg κ (actNIZKStmtDecoder.decode stmtW).1 st.nf st.ctx w.t w.r) w.x) w.s &&
            decide (actCom cfg κ (actNIZKStmtDecoder.decode stmtW).1
              w.nfPrime st.ctx w.tPrime w.rPrime = st.cPrime) &&
            decide (st.d ≤ w.t + w.x) && decide (w.tPrime = w.t + w.x - st.d) &&
            decide (w.t < cfg.maxCredit κ) && decide (w.x < cfg.maxCredit κ) &&
            decide (w.tPrime < cfg.maxCredit κ) && decide (st.d < cfg.maxCredit κ))
          (proofWitnessEquivSum (proofWitnessDecoder.decode witW)))
        (proofStatementEquivSum (actNIZKStmtDecoder.decode stmtW).2)
  have hchk : ComputableInPolyTime check
      (encProd encUnary (encProd encBits encBits)) encBool := by
    realize_ppt [check]
  refine hchk.of_enc_eq fun ⟨κ, stmtW, witW⟩ => congrArg encBool ?_
  rw [Bool.eq_iff_iff]
  dsimp only [actNIZKRel, check]
  cases (actNIZKStmtDecoder.decode stmtW).2 <;> cases proofWitnessDecoder.decode witW <;>
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.false_eq_true, and_false,
      proofStatementEquivSum, proofWitnessEquivSum, Equiv.coe_fn_mk, Sum.elim_inl, Sum.elim_inr,
      Unlinkability.validStatement, and_assoc]
  · rfl
  · simp only [WordSignatureScheme.toScheme_verify, WordOpeningCommitment.openingCommitment, actCom]

/-- Library theorem (no cited result): uniform strict-PPT certificate for `fnizk` instantiated at
`actNIZKRel cfg.toVOLEACTRelConfig` and `cfg`'s statement, witness, and proof length bounds. -/
theorem fnizk_actNIZKRel_isPPT (cfg : VOLEACTConfig) (n : ℕ)
    (hmax : ComputableInPolyTime cfg.maxCredit encUnary encNat)
    (hstmt : ComputableInPolyTime cfg.stmtBound encUnary encUnary)
    (hwit : ComputableInPolyTime cfg.witBound encUnary encUnary)
    (hproof : ComputableInPolyTime cfg.proofBound encUnary encUnary) :
    (fnizk n (actNIZKRel cfg.toVOLEACTRelConfig) cfg.stmtBound cfg.witBound
      cfg.proofBound).IsPPT (nizkPartyPort n) nizkBackPort :=
  fnizk_isPPT n (computable_actNIZKRel cfg.toVOLEACTRelConfig hmax) hstmt hwit hproof

/-- Library theorem (no cited result): uniform strict-PPT certificate for `fanon` instantiated at
`actAnonReqDom cfg` and `actAnonRepDom cfg`, given binary-encoded `encNat` bounds
`cfg.anonReqBound` and `cfg.anonRepBound`. -/
theorem fanon_actAnon_isPPT (cfg : VOLEACTConfig) (n : ℕ)
    (hreq : ComputableInPolyTime cfg.anonReqBound encUnary encNat)
    (hrep : ComputableInPolyTime cfg.anonRepBound encUnary encNat) :
    (fanon n (actAnonReqDom cfg) (actAnonRepDom cfg)).IsPPT (anonPartyPort n) anonBackPort := by
  have _ : ComputableInPolyTime (fun p : ℕ × List Bool => p.2.length)
      (encProd encUnary encBits) encNat :=
    ComputableInPolyTime.unary_to_binary.comp (by realize_ppt)
  exact fanon_isPPT n (by realize_ppt [actAnonReqDom]) (by realize_ppt [actAnonRepDom])

/-! ### 2. Computability-free parent reply cap for `voleACTHybrid` -/

private theorem replyCap_voleACTHybrid_of_cost (cfg : VOLEACTConfig) (n : ℕ)
    (hnull : IsPPTOn encUnary encBits cfg.nullifierSample)
    {XQ XR : Type} (subNet : WordPort XQ XR) (C : Finset (Fin (n + 1)))
    (Z' : Environment (n + 1) ACTInput (ACTOutput n)
      (RoutedNetQ (n + 1) ACTInput (ACTNetQ n ⊕ RoutedNetQ (n + 1) NIZKInput XQ))
      (RoutedNetR (ACTOutput n) (ACTNetR n ⊕ RoutedNetR NIZKOutput XR)))
    (hCost : HasPolyRequestCost (actPartyPort n)
      (Computational.outerNetPort (actPartyPort n) (actNetPort n) (nizkPartyPort n) subNet) Z') :
    Computational.ReplyCap
      (fun κ set => routeCorrupt set (hybridWrap (voleACTHybrid cfg n κ set)))
      (WordInterface.exec (nizkPartyPort n) (WordPort.sum (nizkPartyPort n) subNet))
      (actPartyPort n)
      (Computational.outerNetPort (actPartyPort n) (actNetPort n) (nizkPartyPort n) subNet)
      C Z' := by
  let subR := WordPort.sum (nizkPartyPort n) subNet
  let iI := WordInterface.exec (nizkPartyPort n) subR
  let iE := WordInterface.exec (actPartyPort n)
    (Computational.outerNetPort (actPartyPort n) (actNetPort n) (nizkPartyPort n) subNet)
  obtain ⟨cQ, dQ, inv, hinit, hsucc, hstep⟩ := Internal.exists_voleACT_cap_inv cfg n hnull
  obtain ⟨cR, dR, hR⟩ := subR.exists_decodeReply_length_bound
  obtain ⟨B, hB, hZ⟩ := hCost
  let cap (e : EnvParam) : ℕ :=
    cQ * (e.secParam + e.replyBound + B (e.secParam, e.aux) + 1) ^ dQ +
      cR * (e.replyBound + 1) ^ dR + 2
  refine ⟨cap, by realize_ppt [cap], fun e State oracle sO s0 hs0 => ?_⟩
  set Be := B (e.secParam, e.aux)
  have hrec : ∀ {α : Type} {prog : ProbOracleComp _ α} {rem : ℕ},
      OracleComp.IsCostBounded iE.requestCost prog rem →
      ∀ j s sO, j + rem ≤ Be → inv e.secParam e.replyBound Be j s →
        RepliesFitOn (routeCorrupt C (hybridWrap (voleACTHybrid cfg n e.secParam C)))
          iI iE e.replyBound (cap e) oracle prog s sO := by
    intro α prog rem hcb
    induction hcb with
    | pure a _ =>
      intro _ s sO _ _
      exact RepliesFitOn.pure (m := routeCorrupt C (hybridWrap (voleACTHybrid cfg n e.secParam C)))
        a s sO
    | liftBind op cont rem _ ih =>
      intro j s sO hj hs
      cases op with
      | inl _ =>
        exact .coin fun u => ih u j s sO (by simpa [WordInterface.requestCost] using hj) hs
      | inr q =>
        dsimp only [WordInterface.requestCost, Sum.elim_inr] at hj
        have hone : ∀ y ∈ OracleComp.support (ProbOracleComp.lowerWith iI e.replyBound
            (((routeCorrupt C (hybridWrap (voleACTHybrid cfg n e.secParam C))).handle q).run s)),
            (iE.reply q y.1).length ≤ cap e ∧ inv e.secParam e.replyBound Be (j + 1) y.2 := by
          intro y hy
          by_cases hsub : ∃ sq, q = .inr (.inr (.inr sq))
          · rcases hsub with ⟨sq, rfl⟩
            change y ∈ OracleComp.support (ProbOracleComp.lowerWith iI e.replyBound
              ((fun r => (Sum.inr (Sum.inr r), s)) <$> ProbOracleComp.query (Sum.inr sq))) at hy
            simp only [ProbOracleComp.lowerWith, ProbOracleComp.simulate_map,
              ProbOracleComp.simulate_query, WordInterface.lowerQuery, Functor.map_map] at hy
            obtain ⟨w, _, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hy
            have hrL := hR e.replyBound (w.take e.replyBound) (List.length_take_le _ _)
            refine ⟨?_, hsucc _ _ _ j s hs⟩
            enc_len [iE, iI, subR, cap, WordInterface.exec, WordInterface.sum, WordInterface.net,
              Computational.outerNetPort, WordPort.sum] at hrL ⊢
          · have hqL : (iE.request q).length ≤ Be := by omega
            obtain ⟨hrL, hs'⟩ := (hstep e.secParam e.replyBound Be j C subNet q s (by omega)
              (fun sq h => hsub ⟨sq, h⟩) hqL hs).2.2 y hy
            exact ⟨hrL.trans (by
              dsimp only [cap, Be]
              omega), hs'⟩
        exact .query (fun ⟨y, _⟩ hy => (hone y (ProbOracleComp.mem_support_of_mem oracle hy)).1)
          (fun ⟨y, sO'⟩ hy => ih y.1 (j + 1) y.2 sO' (by omega)
            (hone y (ProbOracleComp.mem_support_of_mem oracle hy)).2)
  exact hrec (hZ e.secParam e.aux) 0 s0 sO (by omega) (hinit e.secParam e.replyBound Be C s0 hs0)

/-! ### 3. Strict-PPT `absorbHybrid` and `innerTester` for `voleACTHybrid` -/

private theorem isOraclePPTOn_run_voleACT_wordHandle {cfg : VOLEACTConfig} {n : ℕ}
    (certA : Internal.AnonCert cfg n)
    (hnull : IsPPTOn encUnary encBits cfg.nullifierSample)
    (hmax : ComputableInPolyTime cfg.maxCredit encUnary encNat)
    (hctx : ComputableInPolyTime cfg.ctxBound encUnary encUnary)
    {XQ XR : Type} (subNet : WordPort XQ XR) (C : Finset (Fin (n + 1)))
    {Z' : Environment (n + 1) ACTInput (ACTOutput n)
      (RoutedNetQ (n + 1) ACTInput (ACTNetQ n ⊕ RoutedNetQ (n + 1) NIZKInput XQ))
      (RoutedNetR (ACTOutput n) (ACTNetR n ⊕ RoutedNetR NIZKOutput XR))}
    (hZ' : Z'.IsPPT (actPartyPort n)
      (Computational.outerNetPort (actPartyPort n) (actNetPort n) (nizkPartyPort n) subNet))
    (cap : EnvParam → ℕ) (hcap : ComputableInPolyTime cap encEnvParam encUnary) :
    let iI := WordInterface.exec (nizkPartyPort n) (WordPort.sum (nizkPartyPort n) subNet)
    let iE := WordInterface.exec (actPartyPort n)
      (Computational.outerNetPort (actPartyPort n) (actNetPort n) (nizkPartyPort n) subNet)
    let encS := Internal.encVOLEACTState cfg n certA
    let Valid := { x : EnvParam × List Bool //
      ∃ s ∈ (voleACTInit cfg n x.1.secParam C).eval.support, x.2 = encS s }
    let encValid : Valid ↪ List Bool :=
      (Function.Embedding.subtype _).trans (encProd encEnvParam encBits)
    IsOraclePPTOn (Operation := iI.Channel) encValid (encProd encBool encBits) fun x =>
      (OracleComp.interpret
        (OracleComp.sumHandler
          (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k)))
          (wordHandle (fun κ set => routeCorrupt set (hybridWrap (voleACTHybrid cfg n κ set)))
            iI iE (fun _ _ => WordCodec.ofDecoder (Internal.voleACTStateDecoder cfg n certA))
            ⟨x.val.1.secParam, x.val.1.replyBound, C⟩))
        (ProbOracleComp.lowerWith iE (cap x.val.1)
          (Z' x.val.1.secParam x.val.1.aux))).run x.val.2 := by
  intro iI iE encS Valid encValid
  obtain ⟨cS, dS, inv, hinit, hlen, hstep⟩ :=
    Internal.exists_voleACT_state_inv cfg n certA hnull
  have hH := Internal.isOraclePPTOn_routedHybrid_wordHandle certA hnull hmax hctx subNet
  obtain ⟨cD, dD, hbounds⟩ := hZ'.query_bounds
  obtain ⟨cN, dN, hN⟩ := iE.computable_requestNormalize.polyBounded_length.exists_le
  have _ : ComputableInPolyTime (fun x : Valid => x.val) encValid (encProd encEnvParam encBits) :=
    .of_eq fun _ => rfl
  let prep (x : Valid) : EnvParam := ⟨x.val.1.secParam, cap x.val.1, x.val.1.aux⟩
  have hprep : ComputableInPolyTime prep encValid encEnvParam := by realize_ppt [prep]
  have _ := (ComputableInPolyTime.encoding_length encEnvParam).comp hprep
  let budget (x : Valid) : ℕ := cD * ((encEnvParam (prep x)).length + 1) ^ dD
  have hbudget : ComputableInPolyTime budget encValid encUnary := by realize_ppt [budget]
  let B' (x : Valid) : ℕ := budget x + cN * (2 * Nat.card iE.Channel + budget x + 2) ^ dN
  let growth (x : Valid) : ℕ := cS * (x.val.1.secParam + x.val.1.replyBound + B' x + 1) ^ dS
  have hgrowth : ComputableInPolyTime growth encValid encUnary := by realize_ppt [growth, B']
  refine hZ'.run_interpret_preprocess_open_of_budget
    (operationEncoding := encFinite iE.Channel) (stateEncoding := encBits) hprep
    (hH.preprocess (input := encHandlerCall encValid (encFinite iE.Channel) encBits)
      (prepare := fun ⟨x, rest⟩ => (⟨x.val.1.secParam, x.val.1.replyBound, C⟩, rest))
      (by realize_ppt [encHandlerCall]))
    (by realize_ppt) hbudget (fun x => (hbounds (prep x)).1) (fun x => (hbounds (prep x)).2)
    (fun x k st => ∃ s, st = encS s ∧ inv x.val.1.secParam x.val.1.replyBound (B' x) k s)
    (fun x => match x.property with | ⟨s, hs, hst⟩ => ⟨s, hst, hinit _ _ _ C s hs⟩)
    (by simpa only [encUnary_apply, List.length_replicate] using hgrowth.polyBounded_length)
    (fun x k req st hk hreq ⟨s, hst, hinv⟩ result hres => ?_)
  dsimp only [wordHandle, WordCodec.ofDecoder] at hres
  rw [hst, (Internal.voleACTStateDecoder cfg n certA).decode_enc] at hres
  obtain ⟨y, hy, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hres
  have hqL : (iE.request (iE.decodeQuery req.1 req.2)).length ≤ B' x := by
    rw [(iE.request_decodeQuery req.1 req.2).2]
    have hch := length_encFinite_lt req.1
    refine (hN req).trans ((Nat.mul_le_mul_left cN
      (Nat.pow_le_pow_left ?_ dN)).trans (Nat.le_add_left _ _))
    enc_len
  have hkB : k < B' x := lt_of_lt_of_le hk (Nat.le_add_right _ _)
  have hinv' := hstep _ _ _ k C subNet _ s y hkB hqL hinv hy
  exact ⟨⟨y.2, rfl, hinv'⟩, (hlen _ _ _ (k + 1) y.2 hkB hinv').trans (Nat.le_add_left _ _)⟩

/-- Library theorem (no cited result): absorbing `voleACTHybrid cfg n` into any strict-PPT,
`HasPolyRequestCost` outer environment `Z'` yields a strict-PPT subroutine environment over any
subroutine network port `subNet`. -/
theorem isPPT_absorbHybrid_voleACTHybrid_of_cost (cfg : VOLEACTConfig) (n : ℕ)
    (hnull : IsPPTOn encUnary encBits cfg.nullifierSample)
    (hmax : ComputableInPolyTime cfg.maxCredit encUnary encNat)
    (hctx : ComputableInPolyTime cfg.ctxBound encUnary encUnary)
    (hreq : ComputableInPolyTime cfg.anonReqBound encUnary encNat)
    (hrep : ComputableInPolyTime cfg.anonRepBound encUnary encNat)
    {XQ XR : Type} (subNet : WordPort XQ XR) (C : Finset (Fin (n + 1)))
    {Z' : Environment (n + 1) ACTInput (ACTOutput n)
      (RoutedNetQ (n + 1) ACTInput (ACTNetQ n ⊕ RoutedNetQ (n + 1) NIZKInput XQ))
      (RoutedNetR (ACTOutput n) (ACTNetR n ⊕ RoutedNetR NIZKOutput XR))}
    (hZ' : Z'.IsPPT (actPartyPort n)
      (Computational.outerNetPort (actPartyPort n) (actNetPort n) (nizkPartyPort n) subNet))
    (hCost : HasPolyRequestCost (actPartyPort n)
      (Computational.outerNetPort (actPartyPort n) (actNetPort n) (nizkPartyPort n) subNet) Z') :
    (absorbHybrid C (voleACTHybrid cfg n) Z').IsPPT
      (nizkPartyPort n) (WordPort.sum (nizkPartyPort n) subNet) := by
  classical
  obtain ⟨certA⟩ := fanon_actAnon_isPPT cfg n hreq hrep
  obtain ⟨cap, hcap, hreach⟩ :=
    replyCap_voleACTHybrid_of_cost cfg n hnull subNet C Z' hCost
  let encS := Internal.encVOLEACTState cfg n certA
  let Valid := { x : EnvParam × List Bool //
    ∃ s ∈ (voleACTInit cfg n x.1.secParam C).eval.support, x.2 = encS s }
  let encValid : Valid ↪ List Bool :=
    (Function.Embedding.subtype _).trans (encProd encEnvParam encBits)
  let tag (e : EnvParam) (s : VOLEACTState n) : Valid :=
    if h : s ∈ (voleACTInit cfg n e.secParam C).eval.support then ⟨(e, encS s), s, h, rfl⟩
    else ⟨(e, encS (voleACTInit cfg n e.secParam C).eval.support_nonempty.choose), _,
      (voleACTInit cfg n e.secParam C).eval.support_nonempty.choose_spec, rfl⟩
  have hinitE := (Internal.isPPTOn_voleACTInit certA).preprocess
    (prepare := fun e : EnvParam => (⟨e.secParam, e.replyBound, C⟩ : PPTParam (n + 1)))
    (by realize_ppt)
  have hvalid : IsPPTOn encEnvParam encValid
      (fun e => tag e <$> voleACTInit cfg n e.secParam C) := by
    have h := hinitE.keep_input
    rw [isPPTOn_iff_encoded] at h ⊢
    refine h.congr fun e => ?_
    simp only [ProbComp.eval_map, ← PMF.bind_pure_comp, PMF.bind_bind, PMF.pure_bind,
      Function.comp_apply]
    refine PMF.bind_congr_on_support _ _ _ fun s hs => ?_
    simp only [tag, hs, ↓reduceDIte]
    rfl
  have hsub := isOraclePPTOn_run_voleACT_wordHandle certA hnull hmax hctx
    subNet C hZ' cap hcap
  refine ((hvalid.isOraclePPTOn.bind hsub).map (f := Prod.fst) (by realize_ppt)).congr
    fun e State oracle sO => ?_
  dsimp only [absorbHybrid, Machine.link]
  simp only [ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind,
    ProbOracleComp.simulate_sample, ProbOracleComp.simulate_map, ProbOracleComp.runWith_map,
    ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample, ProbComp.eval_map, PMF.bind_map,
    PMF.map_bind, Function.comp_def]
  refine PMF.bind_congr_on_support _ _ _ fun s0 hs0 => ?_
  simp only [tag, hs0, ↓reduceDIte]
  have hfit := congrArg (PMF.map (Prod.map Prod.fst _root_.id))
    (runWith_wordHandle_lowerWith_eq_runWith_lowerWith_runFrom_of_repliesFit
      (fun κ set => routeCorrupt set (hybridWrap (voleACTHybrid cfg n κ set))) _ _
      (fun _ _ => WordCodec.ofDecoder (Internal.voleACTStateDecoder cfg n certA))
      ⟨e.secParam, e.replyBound, C⟩ (cap e) (Z' e.secParam e.aux) oracle s0 sO
      (hreach e State oracle sO s0 hs0))
  simp only [PMF.map_comp] at hfit
  exact hfit

/-- Library theorem (no cited result): `Computational.innerTester (voleACTHybrid cfg n) C A Z` is
strict PPT over any subroutine network port `subNet` for every strict-PPT
`AdversaryRequestCostBounded` adversary `A` and strict-PPT `HasPolyRequestCost` environment `Z`. -/
theorem isPPT_innerTester_voleACTHybrid_of_cost (cfg : VOLEACTConfig) (n : ℕ)
    (hnull : IsPPTOn encUnary encBits cfg.nullifierSample)
    (hmax : ComputableInPolyTime cfg.maxCredit encUnary encNat)
    (hctx : ComputableInPolyTime cfg.ctxBound encUnary encUnary)
    (hreq : ComputableInPolyTime cfg.anonReqBound encUnary encNat)
    (hrep : ComputableInPolyTime cfg.anonRepBound encUnary encNat)
    {XQ XR Q R : Type} (subNet : WordPort XQ XR) (control : WordPort Q R)
    {A : ExecAdversary (n + 1) ACTInput (ACTOutput n)
      (ACTNetQ n ⊕ RoutedNetQ (n + 1) NIZKInput XQ)
      (ACTNetR n ⊕ RoutedNetR NIZKOutput XR) Q R}
    (hA : A.IsPPT
      (Computational.outerNetPort (actPartyPort n) (actNetPort n) (nizkPartyPort n) subNet)
      control)
    (hA_cost : AdversaryRequestCostBounded
      (Computational.outerNetPort (actPartyPort n) (actNetPort n) (nizkPartyPort n) subNet)
      control A)
    (C : Finset (Fin (n + 1))) {Z : Environment (n + 1) ACTInput (ACTOutput n) Q R}
    (hZ : Z.IsPPT (actPartyPort n) control)
    (hZ_cost : HasPolyRequestCost (actPartyPort n) control Z) :
    (Computational.innerTester (voleACTHybrid cfg n) C A Z).IsPPT
      (nizkPartyPort n) (WordPort.sum (nizkPartyPort n) subNet) :=
  isPPT_absorbHybrid_voleACTHybrid_of_cost cfg n hnull hmax hctx hreq hrep subNet C
    (hZ.absorbAdversary_of_reachable hA C
      ((hA.liftAdversary (party := actPartyPort n)).replyCapOn_of_cost C Z hZ_cost))
    (hasPolyRequestCost_absorbAdversary (actPartyPort n) _ control hA_cost C Z hZ_cost)

/-! ### 4. Joint `voleACTHybrid`–`fnizk` reply caps and closed real-execution PPT -/

private theorem voleACT_joint_replyCap_of_cost (cfg : VOLEACTConfig) (n : ℕ)
    (hnull : IsPPTOn encUnary encBits cfg.nullifierSample)
    (C : Finset (Fin (n + 1)))
    (Z' : Environment (n + 1) ACTInput (ACTOutput n)
      (RoutedNetQ (n + 1) ACTInput (ACTFullNetQ n))
      (RoutedNetR (ACTOutput n) (ACTFullNetR n)))
    (hCost : HasPolyRequestCost (actPartyPort n) (actRealNetPort n) Z') :
    let F := (fnizk n (actNIZKRel cfg.toVOLEACTRelConfig) cfg.stmtBound cfg.witBound
      cfg.proofBound).toProtocol
    let iJ := WordInterface.exec (nizkPartyPort n) (nizkRoutedNetPort n)
    let iE := WordInterface.exec (actPartyPort n) (actRealNetPort n)
    ∃ cap : EnvParam → ℕ, ComputableInPolyTime cap encEnvParam encUnary ∧
      ∀ (e : EnvParam) (sP : VOLEACTState n) (sN : NIZKState n),
        sP ∈ (voleACTInit cfg n e.secParam C).eval.support →
        sN ∈ (F e.secParam C).init.eval.support →
        RepliesFitPost (corruptRouter C (F e.secParam C)) WordInterface.empty iJ e.replyBound
          (cap e) ((routeCorrupt C (hybridWrap (voleACTHybrid cfg n e.secParam C))).runFrom
            (Z' e.secParam e.aux) sP) sN (fun _ _ => True) ∧
        ∀ (State : Type)
          (oracle : WordInterface.empty.Channel × List Bool → StateT State PMF (List Bool))
          (sO : State),
          RepliesFitOn
            ((routeCorrupt C (hybridWrap (voleACTHybrid cfg n e.secParam C))).comp
              (corruptRouter C (F e.secParam C)))
            WordInterface.empty iE e.replyBound (cap e) oracle (Z' e.secParam e.aux) (sP, sN) sO :=
  by
    intro F iJ iE
    obtain ⟨cQ, dQ, inv, hinit, hsucc, hstep⟩ := Internal.exists_voleACT_cap_inv cfg n hnull
    obtain ⟨Bfn, hBfn, hZ⟩ := hCost
    let QPF (e : EnvParam) :=
      cQ * (e.secParam + (Bfn (e.secParam, e.aux) + 5) + Bfn (e.secParam, e.aux) + 1) ^ dQ
    let cap (e : EnvParam) :=
      QPF e + Internal.nizkReplyBound (Bfn (e.secParam, e.aux)) (QPF e + Bfn (e.secParam, e.aux)) +
        (Bfn (e.secParam, e.aux) + 5) + 2
    refine ⟨cap, by realize_ppt [cap, QPF, Internal.nizkReplyBound],
      fun e sP0 sN0 hsP0 hsN0 => ?_⟩
    set κ := e.secParam
    set B := Bfn (κ, e.aux)
    let jinv (rem : ℕ) (sP : VOLEACTState n) (sN : NIZKState n) : Prop :=
      ∃ j, j + rem ≤ B ∧ inv κ (B + 5) B j sP ∧ Internal.NIZKStateBounded B (QPF e + B) j sN
    have hsN0_eq : sN0 = { secParam := κ } := by
      have h : sN0 ∈ (ProbComp.eval (pure ({ secParam := κ } : NIZKState n))).support := hsN0
      rwa [ProbComp.eval_pure, PMF.mem_support_pure_iff] at h
    exact RepliesFitPost.runFrom_comp_of_inv
      (W := routeCorrupt C (hybridWrap (voleACTHybrid cfg n κ C))) (P := corruptRouter C (F κ C))
      jinv (fun rem q sP sN ⟨j, hj, hP, hN⟩ =>
        Internal.voleACT_joint_step cfg C (QP := QPF e) le_rfl (inv κ (B + 5) B)
          (hsucc κ (B + 5) B)
          (fun t q' s ht hns hqL hs => hstep κ (B + 5) B t C nizkBackPort q' s ht hns hqL hs)
          q sP sN (Nat.add_comm rem _ ▸ hj) hP hN)
      (hZ κ e.aux) sP0 sN0 ⟨0, by omega, hinit κ (B + 5) B C sP0 hsP0,
        hsN0_eq ▸ Internal.nizkStateBounded_init B (QPF e + B) κ⟩

private theorem replyCap_fnizk_absorbHybrid_voleACT_of_cost (cfg : VOLEACTConfig) (n : ℕ)
    (hnull : IsPPTOn encUnary encBits cfg.nullifierSample)
    (C : Finset (Fin (n + 1)))
    (Z' : Environment (n + 1) ACTInput (ACTOutput n)
      (RoutedNetQ (n + 1) ACTInput (ACTFullNetQ n))
      (RoutedNetR (ACTOutput n) (ACTFullNetR n)))
    (hCost : HasPolyRequestCost (actPartyPort n) (actRealNetPort n) Z') :
    Computational.ReplyCap
      (fun κ set => corruptRouter set
        ((fnizk n (actNIZKRel cfg.toVOLEACTRelConfig) cfg.stmtBound cfg.witBound
          cfg.proofBound).toProtocol κ set))
      WordInterface.empty (nizkPartyPort n) (nizkRoutedNetPort n) C
      (absorbHybrid C (voleACTHybrid cfg n) Z') := by
  obtain ⟨cap, hcap, hjoint⟩ := voleACT_joint_replyCap_of_cost cfg n hnull C Z' hCost
  refine ⟨cap, hcap, fun e State oracle sO sN hsN => ?_⟩
  exact (RepliesFitPost.sample_bind (post := fun _ _ => True) fun sP hsP =>
    RepliesFitPost.map (f := Prod.fst) (post := fun _ _ => True)
      (hjoint e sP sN hsP hsN).1).1 State oracle sO

private theorem protocolCap_voleACTProtocol_of_cost (cfg : VOLEACTConfig) (n : ℕ)
    (hnull : IsPPTOn encUnary encBits cfg.nullifierSample)
    {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary (n + 1) ACTInput (ACTOutput n) (ACTFullNetQ n) (ACTFullNetR n) Q R}
    (hA_cost : AdversaryRequestCostBounded (actRealNetPort n) control A)
    (C : Finset (Fin (n + 1))) (Z : Environment (n + 1) ACTInput (ACTOutput n) Q R)
    (hZ_cost : HasPolyRequestCost (actPartyPort n) control Z) :
    Computational.ProtocolCap (actPartyPort n) (actFullNetPort n)
      (voleACTProtocol cfg n) A C Z := by
  obtain ⟨cap, hcap, hjoint⟩ := voleACT_joint_replyCap_of_cost cfg n hnull C
    (absorbAdversary C A Z)
    (hasPolyRequestCost_absorbAdversary (actPartyPort n) (actRealNetPort n) control hA_cost C Z
      hZ_cost)
  refine ⟨cap, hcap, fun e State oracle sO => ?_⟩
  have hcomp := corruptRouter_comp C (hybridWrap (voleACTHybrid cfg n e.secParam C))
    (corruptRouter C ((fnizk n (actNIZKRel cfg.toVOLEACTRelConfig) cfg.stmtBound cfg.witBound
      cfg.proofBound).toProtocol e.secParam C))
  refine hcomp.symm.ndrec (motive := fun m => ∀ s0 ∈ m.init.eval.support,
    RepliesFitOn m WordInterface.empty (WordInterface.exec (actPartyPort n) (actRealNetPort n))
      e.replyBound (cap e) oracle (absorbAdversary C A Z e.secParam e.aux) s0 sO) ?_
  rintro ⟨sP, sN⟩ hs0
  let Finit : ProbComp (NIZKState n) :=
    ((fnizk n (actNIZKRel cfg.toVOLEACTRelConfig) cfg.stmtBound cfg.witBound
      cfg.proofBound).toProtocol e.secParam C).init
  have hs0' : ((sP, sN) : VOLEACTState n × NIZKState n) ∈
      (ProbComp.eval (do
        let a ← Finit
        let b ← voleACTInit cfg n e.secParam C
        pure (b, a))).support := hs0
  supp_cases hs0'
  exact (hjoint e sP sN ‹_› ‹_›).2 State oracle sO

/-- Library theorem (no cited result): steadiness-free reachable `Computational.ExecCap` for
`voleACTProtocol cfg n` for every strict-PPT `AdversaryRequestCostBounded` adversary `A` and
`HasPolyRequestCost` environment `Z`. Requires only `IsPPTOn` for `cfg.nullifierSample` — no
computability assumptions on `cfg.maxCredit`, `cfg.ctxBound`, `cfg.stmtBound`, `cfg.witBound`,
`cfg.proofBound`, `cfg.anonReqBound`, or `cfg.anonRepBound`, and neither `Z.IsPPT` nor
`SteadyAdversaryAdmissible`. -/
theorem execCap_voleACTProtocol_of_cost (cfg : VOLEACTConfig) (n : ℕ)
    (hnull : IsPPTOn encUnary encBits cfg.nullifierSample)
    {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary (n + 1) ACTInput (ACTOutput n) (ACTFullNetQ n) (ACTFullNetR n) Q R}
    (hA : A.IsPPT (actRealNetPort n) control)
    (hA_cost : AdversaryRequestCostBounded (actRealNetPort n) control A)
    (C : Finset (Fin (n + 1))) (Z : Environment (n + 1) ACTInput (ACTOutput n) Q R)
    (hZ_cost : HasPolyRequestCost (actPartyPort n) control Z) :
    Computational.ExecCap (actPartyPort n) (actFullNetPort n) control
      (voleACTProtocol cfg n) A C Z :=
  ⟨(hA.liftAdversary (party := actPartyPort n)).replyCapOn_of_cost C Z hZ_cost,
    protocolCap_voleACTProtocol_of_cost cfg n hnull control hA_cost C Z hZ_cost⟩

/-- Library theorem (no cited result): the untruncated real UC execution
`exec (voleACTProtocol cfg n) A C Z` has a uniform strict-PPT output law in `(1^κ, z)` for every
strict-PPT `AdversaryRequestCostBounded` adversary `A` and strict-PPT `HasPolyRequestCost`
environment `Z` (without requiring `SteadyAdversaryAdmissible` or universal-state
`Protocol.IsPPT`). -/
theorem isPPT_real_exec_voleACT_of_cost (cfg : VOLEACTConfig) (n : ℕ)
    (hnull : IsPPTOn encUnary encBits cfg.nullifierSample)
    (hmax : ComputableInPolyTime cfg.maxCredit encUnary encNat)
    (hctx : ComputableInPolyTime cfg.ctxBound encUnary encUnary)
    (hstmt : ComputableInPolyTime cfg.stmtBound encUnary encUnary)
    (hwit : ComputableInPolyTime cfg.witBound encUnary encUnary)
    (hproof : ComputableInPolyTime cfg.proofBound encUnary encUnary)
    (hreq : ComputableInPolyTime cfg.anonReqBound encUnary encNat)
    (hrep : ComputableInPolyTime cfg.anonRepBound encUnary encNat)
    {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary (n + 1) ACTInput (ACTOutput n) (ACTFullNetQ n) (ACTFullNetR n) Q R}
    (hA : A.IsPPT (actRealNetPort n) control)
    (hA_cost : AdversaryRequestCostBounded (actRealNetPort n) control A)
    (C : Finset (Fin (n + 1))) {Z : Environment (n + 1) ACTInput (ACTOutput n) Q R}
    (hZ : Z.IsPPT (actPartyPort n) control)
    (hZ_cost : HasPolyRequestCost (actPartyPort n) control Z) :
    IsPPT encBool (fun κ z => exec (voleACTProtocol cfg n) A C Z κ z) := by
  have hInner := isPPT_innerTester_voleACTHybrid_of_cost cfg n hnull hmax hctx hreq hrep
    nizkBackPort control hA hA_cost C hZ hZ_cost
  have hN := (fnizk_actNIZKRel_isPPT cfg n hmax hstmt hwit hproof).toProtocol.corruptRouter
    (WordPort.computable_partyIndex nizkInputPort)
  have hcap := replyCap_fnizk_absorbHybrid_voleACT_of_cost cfg n hnull C (absorbAdversary C A Z)
    (hasPolyRequestCost_absorbAdversary (actPartyPort n) (actRealNetPort n) control hA_cost C Z
      hZ_cost)
  refine (hInner.isPPT_run_of_reachable hN C hcap).congr fun κ z => congrArg ProbComp.eval ?_
  rw [exec_eq_exec_dummy, voleACTProtocol, exec_compose_dummy, exec_dummyAdversary]

end Cslib.Crypto.Protocols.UC.VOLEACT
