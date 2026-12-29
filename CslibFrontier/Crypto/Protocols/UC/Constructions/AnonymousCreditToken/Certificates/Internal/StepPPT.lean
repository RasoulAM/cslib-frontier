/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Computational
public import CslibFrontier.Crypto.Protocols.UC.Constructions.AnonymousCreditToken.Certificates.Internal.StateCodec
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Lookup
import CslibFrontier.Tactic.RealizePPT

/-!
# Internal Single-Activation PPT Certificates for `voleACTHybrid`

Internal uniform strict-PPT initialization and single-activation strict oracle-PPT certificates for
`voleACTInit`, `voleACTOnInput`, `voleACTOnNet`, and the routed `hybridWrap`-lifted `wordHandle` of
`voleACTHybrid cfg n`, under `Cslib.Crypto.Protocols.UC.VOLEACT.Internal` (privately imported by
`Certificates.lean`; not part of the public `VOLEACT` API).

## Main results

* `isPPTOn_voleACTInit`: uniform strict-PPT certificate for `voleACTInit`.
* `isOraclePPTOn_routedHybrid_wordHandle`: uniform strict oracle-PPT certificate for `wordHandle`
  of `routeCorrupt C (hybridWrap (voleACTHybrid cfg n κ C))` over any subroutine network port (built
  from private per-operation certificates for the party-port and network-port transitions).
-/

public section

namespace Cslib.Crypto.Protocols.UC.VOLEACT.Internal

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Probability
open Cslib.Crypto.AnonymousToken Cslib.Crypto.AnonymousToken.Unlinkability
open Turing.MultiTapeTM

noncomputable section

/-! ### 1. Shared lowered `fnizk`-call combinators -/

private theorem lowerWith_nizkQuery {n : ℕ} {α γ : Type}
    {ea : α ↪ List Bool} {ec : γ ↪ List Bool} {lim : α → ℕ}
    {q : α → Fin (n + 1) × NIZKInput} {k : α → Option NIZKOutput → γ}
    (hlim : ComputableInPolyTime lim ea encUnary)
    (hq : ComputableInPolyTime q ea (nizkPartyPort n).query)
    (hk : ComputableInPolyTime (fun p : α × Option NIZKOutput => k p.1 p.2)
      (encProd ea (nizkPartyPort n).reply) ec) :
    IsOraclePPTOn (Operation := Unit) ea ec fun a =>
      ProbOracleComp.lowerWith (WordInterface.net (nizkPartyPort n)) (lim a)
        (ProbOracleComp.query (spec := partySpec (n + 1) NIZKInput NIZKOutput) (q a) >>=
          fun out => pure (k a out)) :=
  (nizkPartyPort n).lowerWith_bind ((nizkPartyPort n).isOraclePPTOn_netCall hq hlim)
    ((nizkPartyPort n).lowerWith_pure hk)

private theorem lowerWith_optNizkQuery {n : ℕ} {α β γ : Type}
    {ea : α ↪ List Bool} (eb : β ↪ List Bool) {ec : γ ↪ List Bool} {lim : α → ℕ}
    {o : α → Option β} {dflt : α → γ}
    {q : α → β → Fin (n + 1) × NIZKInput} {k : α → β → Option NIZKOutput → γ}
    (hlim : ComputableInPolyTime lim ea encUnary)
    (ho : ComputableInPolyTime o ea (encSilentOption eb))
    (hdflt : ComputableInPolyTime dflt ea ec)
    (hq : ComputableInPolyTime (fun p : α × β => q p.1 p.2) (encProd ea eb) (nizkPartyPort n).query)
    (hk : ComputableInPolyTime (fun ⟨⟨a, b⟩, out⟩ => k a b out)
      (encProd (encProd ea eb) (nizkPartyPort n).reply) ec) :
    IsOraclePPTOn (Operation := Unit) ea ec fun a =>
      ProbOracleComp.lowerWith (WordInterface.net (nizkPartyPort n)) (lim a)
        ((o a).elim (pure (dflt a)) fun b =>
          ProbOracleComp.query (spec := partySpec (n + 1) NIZKInput NIZKOutput) (q a b) >>=
            fun out => pure (k a b out)) :=
  (WordInterface.net (nizkPartyPort n)).isOraclePPTOn_lowerWith_optionCases eb ho
    (lowerWith_nizkQuery (hlim.comp (.fst ea eb)) hq hk)
    ((nizkPartyPort n).lowerWith_pure hdflt)

private theorem lowerWith_sampleProve {cfg : VOLEACTConfig} {n : ℕ} {α γ : Type}
    (hnull : IsPPTOn encUnary encBits cfg.nullifierSample)
    {ea : α ↪ List Bool} {ec : γ ↪ List Bool} {lim sec : α → ℕ}
    {q : α → List Bool → List Bool → Fin (n + 1) × NIZKInput}
    {k : α → List Bool → List Bool → Option NIZKOutput → γ}
    (hlim : ComputableInPolyTime lim ea encUnary)
    (hsec : ComputableInPolyTime sec ea encUnary)
    (hq : ComputableInPolyTime (fun ⟨⟨a, nf⟩, r⟩ => q a nf r)
      (encProd (encProd ea encBits) encBits) (nizkPartyPort n).query)
    (hk : ComputableInPolyTime (fun ⟨⟨⟨a, nf⟩, r⟩, out⟩ => k a nf r out)
      (encProd (encProd (encProd ea encBits) encBits) (nizkPartyPort n).reply) ec) :
    IsOraclePPTOn (Operation := Unit) ea ec fun a =>
      ProbOracleComp.lowerWith (WordInterface.net (nizkPartyPort n)) (lim a)
        (ProbOracleComp.sample (cfg.nullifierSample (sec a)) >>= fun nf =>
          ProbOracleComp.sample (cfg.com.openSample (sec a)) >>= fun r =>
            ProbOracleComp.query (spec := partySpec (n + 1) NIZKInput NIZKOutput) (q a nf r) >>=
              fun out => pure (k a nf r out)) :=
  (nizkPartyPort n).lowerWith_sampleBind (hnull.preprocess hsec)
    ((nizkPartyPort n).lowerWith_sampleBind
      (cfg.com.openSample_ppt.preprocess
        (by realize_ppt : ComputableInPolyTime (fun p : α × List Bool => sec p.1)
          (encProd ea encBits) encUnary))
      (lowerWith_nizkQuery
        (by realize_ppt : ComputableInPolyTime (fun p : (α × List Bool) × List Bool => lim p.1.1)
          (encProd (encProd ea encBits) encBits) encUnary) hq hk))

private theorem lowerWith_optSignPure {cfg : VOLEACTConfig} {n : ℕ} {α β γ : Type}
    {ea : α ↪ List Bool} (eb : β ↪ List Bool) {ec : γ ↪ List Bool} {lim : α → ℕ}
    {o : α → Option β} {dflt : α → γ}
    {sk msg : α → β → List Bool} {k : α → β → List Bool → γ}
    (ho : ComputableInPolyTime o ea (encSilentOption eb))
    (hdflt : ComputableInPolyTime dflt ea ec)
    (hsk : ComputableInPolyTime (fun p : α × β => sk p.1 p.2) (encProd ea eb) encBits)
    (hmsg : ComputableInPolyTime (fun p : α × β => msg p.1 p.2) (encProd ea eb) encBits)
    (hk : ComputableInPolyTime (fun ⟨⟨a, b⟩, σ⟩ => k a b σ)
      (encProd (encProd ea eb) encBits) ec) :
    IsOraclePPTOn (Operation := Unit) ea ec fun a =>
      ProbOracleComp.lowerWith (WordInterface.net (nizkPartyPort n)) (lim a)
        ((o a).elim (pure (dflt a)) fun b =>
          ProbOracleComp.sample (cfg.sig.sign (sk a b) (msg a b)) >>= fun σ => pure (k a b σ)) :=
  (WordInterface.net (nizkPartyPort n)).isOraclePPTOn_lowerWith_optionCases eb ho
    ((nizkPartyPort n).lowerWith_sampleBind (cfg.sig.isPPTOn_sign_comp hsk hmsg)
      ((nizkPartyPort n).lowerWith_pure hk))
    ((nizkPartyPort n).lowerWith_pure hdflt)

private abbrev ackR (n : ℕ) : ACTNetR n :=
  (actNetREquiv n).symm (.inr (.inr (.inr (.inr ()))))

private def emptyWallets (n : ℕ) : Fin (n + 1) → List VOLEACTNote := fun _ => []

private def u2b (k : ℕ) : ℕ := k

@[local fun_prop]
private theorem computable_u2b {γ : Type} {encIn : γ ↪ List Bool} {f : γ → ℕ}
    (hf : ComputableInPolyTime f encIn encUnary) :
    ComputableInPolyTime (fun x => u2b (f x)) encIn encNat :=
  ComputableInPolyTime.unary_to_binary.comp hf

private def mkNizkIn (x : (List Bool × List Bool) ⊕ ℕ ⊕ (List Bool × List Bool) ⊕ ℕ) : NIZKInput :=
  nizkInputEquiv.symm x

@[local fun_prop]
private theorem computable_mkNizkIn {γ : Type} {encIn : γ ↪ List Bool}
    {f : γ → (List Bool × List Bool) ⊕ ℕ ⊕ (List Bool × List Bool) ⊕ ℕ}
    (hf : ComputableInPolyTime f encIn
      (encSum (encProd encBits encBits)
        (encSum encNat (encSum (encProd encBits encBits) encNat)))) :
    ComputableInPolyTime (fun x => mkNizkIn (f x)) encIn nizkInputPort.query :=
  computable_nizkIn_symm hf

private def mkActOut (n : ℕ) (x : ACTOutSum n) : ACTOutput n := (actOutputEquiv n).symm x

@[local fun_prop]
private theorem computable_mkActOut {γ : Type} {encIn : γ ↪ List Bool} {n : ℕ}
    {f : γ → ACTOutSum n}
    (hf : ComputableInPolyTime f encIn
      (encSum encNat (encSum (encSilentOption encNat) (encSum encNat
        (encSum (encSilentOption encACTSpendResult)
          (encSum (encProd encNat (encProd (encFinEnum (Fin (n + 1))) (encProd encBits encNat)))
            (encProd encNat (encProd encBits encNat)))))))) :
    ComputableInPolyTime (fun x => mkActOut n (f x)) encIn (actInputPort n).reply :=
  computable_actOut_symm hf

private def mkActNetR (n : ℕ) (x : ACTNetRSum n) : ACTNetR n := (actNetREquiv n).symm x

@[local fun_prop]
private theorem computable_mkActNetR {γ : Type} {encIn : γ ↪ List Bool} {n : ℕ}
    {f : γ → ACTNetRSum n}
    (hf : ComputableInPolyTime f encIn
      (encSum (encProd encBits (encSilentOption encBits))
        (encSum (encSilentOption (encIssueReqWire n))
          (encSum (encSilentOption (encSilentOption encBits))
            (encSum (encSum (encSilentOption anonInputPort.reply) anonBackPort.reply)
              encUnit))))) :
    ComputableInPolyTime (fun x => mkActNetR n (f x)) encIn (actNetPort n).reply :=
  computable_actNetR_symm hf

private def mkCIP (x : ClientIssuePhaseSum) : ClientIssuePhase := clientIssuePhaseEquiv.symm x

@[local fun_prop]
private theorem computable_mkCIP {γ : Type} {encIn : γ ↪ List Bool} {f : γ → ClientIssuePhaseSum}
    (hf : ComputableInPolyTime f encIn
      (encSum (encProd encNat encClientIssueCore)
        (encSum (encProd encClientIssueCore encBits)
          (encSum encClientIssueCore (encSilentOption encNat))))) :
    ComputableInPolyTime (fun x => mkCIP (f x)) encIn encClientIssuePhase :=
  computable_clientIssuePhase_symm hf

private def mkIIP (x : IssuerIssuePhaseSum) : IssuerIssuePhase := issuerIssuePhaseEquiv.symm x

@[local fun_prop]
private theorem computable_mkIIP {γ : Type} {encIn : γ ↪ List Bool} {f : γ → IssuerIssuePhaseSum}
    (hf : ComputableInPolyTime f encIn
      (encSum encNat (encSum encUnit (encSilentOption encBits)))) :
    ComputableInPolyTime (fun x => mkIIP (f x)) encIn encIssuerIssuePhase :=
  computable_issuerIssuePhase_symm hf

private def mkCSP (x : ClientSpendPhaseSum) : ClientSpendPhase := clientSpendPhaseEquiv.symm x

@[local fun_prop]
private theorem computable_mkCSP {γ : Type} {encIn : γ ↪ List Bool} {f : γ → ClientSpendPhaseSum}
    (hf : ComputableInPolyTime f encIn
      (encSum (encProd encNat (encProd encBits encClientSpendCore))
        (encSum (encProd encNat encClientSpendCore) (encSilentOption encACTSpendResult)))) :
    ComputableInPolyTime (fun x => mkCSP (f x)) encIn encClientSpendPhase :=
  computable_clientSpendPhase_symm hf

private def mkISP (x : IssuerSpendPhaseSum) : IssuerSpendPhase := issuerSpendPhaseEquiv.symm x

@[local fun_prop]
private theorem computable_mkISP {γ : Type} {encIn : γ ↪ List Bool} {f : γ → IssuerSpendPhaseSum}
    (hf : ComputableInPolyTime f encIn
      (encSum (encProd encNat encIssuerSpendData)
        (encSum encIssuerSpendData (encSum encIssuerSpendData (encSilentOption encNat))))) :
    ComputableInPolyTime (fun x => mkISP (f x)) encIn encIssuerSpendPhase :=
  computable_issuerSpendPhase_symm hf

private def mkCom (cfg : VOLEACTConfig) (κ : ℕ) (ck nf ctx : List Bool) (bal : ℕ)
    (r : List Bool) : List Bool :=
  cfg.com.eval κ ck (encCommitMsg ⟨nf, ctx, bal⟩) r

@[local fun_prop]
private theorem computable_mkCom {cfg : VOLEACTConfig} {γ : Type} {encIn : γ ↪ List Bool}
    {κ bal : γ → ℕ} {ck nf ctx r : γ → List Bool}
    (hκ : ComputableInPolyTime κ encIn encUnary) (hck : ComputableInPolyTime ck encIn encBits)
    (hnf : ComputableInPolyTime nf encIn encBits) (hctx : ComputableInPolyTime ctx encIn encBits)
    (hbal : ComputableInPolyTime bal encIn encNat) (hr : ComputableInPolyTime r encIn encBits) :
    ComputableInPolyTime (fun x => mkCom cfg (κ x) (ck x) (nf x) (ctx x) (bal x) (r x))
      encIn encBits :=
  cfg.com.computableInPolyTime_eval_comp hκ hck
    (encCommitMsg_mk_polyTime hnf hctx hbal).encoding_comp hr

private def mkStmtW (ck : List Bool)
    (st : ProofStatement (List Bool) (List Bool) (List Bool) (List Bool)) : List Bool :=
  encActNIZKStmt (ck, st)

@[local fun_prop]
private theorem computable_mkStmtW {γ : Type} {encIn : γ ↪ List Bool}
    {ck : γ → List Bool}
    {st : γ → ProofStatement (List Bool) (List Bool) (List Bool) (List Bool)}
    (hck : ComputableInPolyTime ck encIn encBits)
    (hst : ComputableInPolyTime st encIn encProofStatement) :
    ComputableInPolyTime (fun x => mkStmtW (ck x) (st x)) encIn encBits :=
  (hck.prod hst).encoding_comp

private def mkWitW (w : ProofWitness (List Bool) (List Bool) (List Bool)) : List Bool :=
  encProofWitness w

@[local fun_prop]
private theorem computable_mkWitW {γ : Type} {encIn : γ ↪ List Bool}
    {w : γ → ProofWitness (List Bool) (List Bool) (List Bool)}
    (hw : ComputableInPolyTime w encIn encProofWitness) :
    ComputableInPolyTime (fun x => mkWitW (w x)) encIn encBits :=
  hw.encoding_comp

/-! ### 2. Initialization and `voleACTOnInput` certificates -/

/-- Uniform strict-PPT certificate for `voleACTInit` encoded via `encVOLEACTState`. -/
theorem isPPTOn_voleACTInit {cfg : VOLEACTConfig} {n : ℕ} (certA : AnonCert cfg n) :
    IsPPTOn (encPPTParam (n + 1)) encBits
      (fun p => encVOLEACTState cfg n certA <$> voleACTInit cfg n p.secParam p.corrupted) := by
  have _ := computable_fanonInit certA
  have hck : IsPPTOn (encPPTParam (n + 1)) encBits (fun p => cfg.com.keyGen p.secParam) :=
    cfg.com.keyGen_ppt.preprocess (by realize_ppt)
  have hcor : ComputableInPolyTime
      (fun x : PPTParam (n + 1) × List Bool => decide ((0 : Fin (n + 1)) ∈ x.1.corrupted))
      (encProd (encPPTParam (n + 1)) encBits) encBool :=
    computable_finset_mem (encI := encFinEnum (Fin (n + 1))) (by realize_ppt) (.const 0)
  have hyes : ComputableInPolyTime (fun x : PPTParam (n + 1) × List Bool =>
      ({ secParam := x.1.secParam, corrupt := x.1.corrupted, ck := x.2, issuerPK := none,
         issuerSK := none, anon := { secParam := x.1.secParam },
         wallets := emptyWallets n } : VOLEACTState n))
      (encProd (encPPTParam (n + 1)) encBits) (encVOLEACTState cfg n certA) := by realize_ppt
  have hkg : IsPPTOn (encProd (encPPTParam (n + 1)) encBits) (encProd encBits encBits)
      (fun x => cfg.sig.keyGen x.1.secParam) :=
    cfg.sig.keyGen_ppt.preprocess (by realize_ppt)
  have hno : ComputableInPolyTime
      (fun ⟨⟨p, ck⟩, pk, sk⟩ =>
        ({ secParam := p.secParam, corrupt := p.corrupted, ck, issuerPK := some pk,
           issuerSK := some sk, anon := { secParam := p.secParam },
           wallets := emptyWallets n } : VOLEACTState n))
      (encProd (encProd (encPPTParam (n + 1)) encBits) (encProd encBits encBits))
      (encVOLEACTState cfg n certA) := by realize_ppt
  exact (hck.bind_with (IsPPTOn.ite hcor hyes.isPPTOn (hkg.bind_with hno.isPPTOn))).map
    (.of_eq fun _ => rfl)

/-- Lowered strict oracle-PPT certificate for `voleACTOnInput` on `.issueReq`. -/
private theorem ppt_onInput_issueReq {cfg : VOLEACTConfig} {n : ℕ} (certA : AnonCert cfg n)
    (hnull : IsPPTOn encUnary encBits cfg.nullifierSample)
    (hmax : ComputableInPolyTime cfg.maxCredit encUnary encNat)
    (hctx : ComputableInPolyTime cfg.ctxBound encUnary encUnary) :
    IsOraclePPTOn (encProd (encPartyCtx cfg n certA) (encProd encBits encNat)) (encPartyOut certA)
      fun ⟨pc, ctx, amt⟩ =>
        ProbOracleComp.lowerWith (WordInterface.net (nizkPartyPort n)) pc.rb
          ((voleACTOnInput cfg pc.party (.issueReq ctx amt)).run pc.state) := by
  let ea := encProd (encPartyCtx cfg n certA) (encProd encBits encNat)
  let I := WordInterface.net (nizkPartyPort n)
  let c : PartyCtx n × List Bool × ℕ → Bool := fun ⟨pc, ctx, amt⟩ =>
    decide (pc.party ≠ 0) && decide (ctx.length ≤ cfg.ctxBound pc.state.secParam) &&
      decide (1 ≤ amt ∧ amt < cfg.maxCredit pc.state.secParam)
  have hyes := lowerWith_sampleProve (cfg := cfg) (n := n) (ea := ea) (ec := encPartyOut certA)
    hnull (lim := fun ⟨pc, _⟩ => pc.rb) (sec := fun ⟨pc, _⟩ => pc.state.secParam)
    (q := fun ⟨pc, ctx, amt⟩ nf r =>
      let cm := mkCom cfg pc.state.secParam pc.state.ck nf ctx amt r
      (pc.party, mkNizkIn (.inl
        (mkStmtW pc.state.ck (.issue ⟨ctx, cm, amt⟩), mkWitW (.issue ⟨nf, r⟩)))))
    (k := fun ⟨pc, ctx, amt⟩ nf r out =>
      (nizkProveHandle? out).elim (none, pc.state) fun hP =>
        let cm := mkCom cfg pc.state.secParam pc.state.ck nf ctx amt r
        let e : ClientIssueEntry n := ⟨pc.party, mkCIP (.inl (hP, ⟨ctx, amt, nf, r, cm⟩))⟩
        (some (mkActOut n (.inl (u2b pc.state.clientIssues.length))),
          { pc.state with clientIssues := pc.state.clientIssues ++ [e] }))
    (by realize_ppt [ea]) (by realize_ppt [ea])
    (by realize_ppt [ea, nizkPartyPort, WordPort.party])
    (by realize_ppt [ea, encPartyOut, actPartyPort, WordPort.party])
  refine (I.isOraclePPTOn_lowerWith_cond (c := c) (by realize_ppt [ea, c]) hyes
    ((nizkPartyPort n).lowerWith_pure (ea := ea) (lim := fun ⟨pc, _⟩ => pc.rb)
      (f := fun ⟨pc, _⟩ => (none, pc.state))
      (by realize_ppt [ea, encPartyOut]))).of_eq fun ⟨pc, ctx, amt⟩ => ?_
  congr 1
  dsimp only [voleACTOnInput, StateT.run, c, actCom, mkCom, mkNizkIn, mkStmtW, mkWitW, mkCIP,
    mkActOut, u2b]
  by_cases hi : pc.party = 0 <;> simp only [hi, ne_eq, not_true_eq_false, not_false_eq_true,
    decide_false, decide_true, Bool.false_and, Bool.true_and, Bool.false_eq_true, ↓reduceIte]
  split_ifs <;> try rfl
  refine congrArg _ (funext fun _ => congrArg _ (funext fun _ =>
    congrArg _ (funext fun out => by rcases out with _ | (_ | _ | _ | _) <;> rfl)))

/-- Lowered strict oracle-PPT certificate for `voleACTOnInput` on `.spendReq`. -/
private theorem ppt_onInput_spendReq {cfg : VOLEACTConfig} {n : ℕ} (certA : AnonCert cfg n)
    (hnull : IsPPTOn encUnary encBits cfg.nullifierSample)
    (hmax : ComputableInPolyTime cfg.maxCredit encUnary encNat)
    (hctx : ComputableInPolyTime cfg.ctxBound encUnary encUnary) :
    IsOraclePPTOn (encProd (encPartyCtx cfg n certA) (encProd encNat (encProd encBits encNat)))
      (encPartyOut certA) fun ⟨pc, nid, ctx, d⟩ =>
        ProbOracleComp.lowerWith (WordInterface.net (nizkPartyPort n)) pc.rb
          ((voleACTOnInput cfg pc.party (.spendReq nid ctx d)).run pc.state) := by
  let ea := encProd (encPartyCtx cfg n certA) (encProd encNat (encProd encBits encNat))
  let eb := encProd encBits encVOLEACTNote
  let I := WordInterface.net (nizkPartyPort n)
  let pick : PartyCtx n × ℕ × List Bool × ℕ → Option (List Bool × VOLEACTNote) :=
    fun ⟨pc, nid, ctx, d⟩ =>
      if decide (pc.party ≠ 0) && decide (ctx.length ≤ cfg.ctxBound pc.state.secParam) then
        pc.state.issuerPK.bind fun pk =>
          (findVOLEACTNoteIdx (walletOf pc.state pc.party) nid ctx).bind fun ⟨old, _⟩ =>
            if old.canSpend (cfg.maxCredit pc.state.secParam) d then some (pk, old) else none
      else none
  let limA : PartyCtx n × ℕ × List Bool × ℕ → ℕ := fun a => a.1.rb
  let secA : PartyCtx n × ℕ × List Bool × ℕ → ℕ := fun a => a.1.state.secParam
  let qS : (PartyCtx n × ℕ × List Bool × ℕ) → (List Bool × VOLEACTNote) →
      List Bool → List Bool → Fin (n + 1) × NIZKInput := fun ⟨pc, _, ctx, d⟩ ⟨pk, old⟩ nf' r' =>
    let t' := old.credit + old.refund - d
    let c' := mkCom cfg pc.state.secParam pc.state.ck nf' ctx t' r'
    (pc.party, mkNizkIn (.inl (mkStmtW pc.state.ck (.spend ⟨pk, ctx, old.nf, d, c'⟩),
      mkWitW (.spend ⟨old.credit, old.opening, old.refund, old.sig, nf', t', r'⟩))))
  let kS : (PartyCtx n × ℕ × List Bool × ℕ) → (List Bool × VOLEACTNote) →
      List Bool → List Bool → Option NIZKOutput → PartyOut n :=
    fun ⟨pc, nid, ctx, d⟩ ⟨_, old⟩ nf' r' out =>
      (nizkProveHandle? out).elim (none, pc.state) fun hP =>
        let t' := old.credit + old.refund - d
        let c' := mkCom cfg pc.state.secParam pc.state.ck nf' ctx t' r'
        let e : ClientSpendEntry n := ⟨pc.party, mkCSP
          (.inl (hP, old.nf, ⟨nid, ctx, d, nf', t', r', c'⟩))⟩
        (some (mkActOut n (.inr (.inr (.inl (u2b pc.state.clientSpends.length))))),
          { pc.state with clientSpends := pc.state.clientSpends ++ [e] })
  have hsome := lowerWith_sampleProve (cfg := cfg) (n := n) (ea := encProd ea eb)
    (ec := encPartyOut certA) hnull (lim := fun p => limA p.1) (sec := fun p => secA p.1)
    (q := fun p => qS p.1 p.2) (k := fun p => kS p.1 p.2)
    (by realize_ppt [ea, eb, limA]) (by realize_ppt [ea, eb, secA])
    (by realize_ppt [ea, eb, qS, nizkPartyPort, WordPort.party])
    (by realize_ppt [ea, eb, kS, encPartyOut, actPartyPort, WordPort.party])
  refine (I.isOraclePPTOn_lowerWith_optionCases (ea := ea) eb (lim := limA) (o := pick)
    (hs := fun a b => ProbOracleComp.sample (cfg.nullifierSample (secA a)) >>= fun nf' =>
      ProbOracleComp.sample (cfg.com.openSample (secA a)) >>= fun r' =>
        ProbOracleComp.query (qS a b nf' r') >>= fun out => pure (kS a b nf' r' out))
    (by realize_ppt [ea, eb, pick, VOLEACTNote.canSpend, VOLEACTNote.balance]) hsome
    ((nizkPartyPort n).lowerWith_pure (ea := ea) (lim := limA)
      (f := fun ⟨pc, _⟩ => (none, pc.state))
      (by realize_ppt [ea, encPartyOut]))).of_eq fun ⟨pc, nid, ctx, d⟩ => ?_
  congr 1
  dsimp only [voleACTOnInput, StateT.run, pick, secA, qS, kS, walletOf, actCom, mkCom, mkNizkIn,
    mkStmtW, mkWitW, mkCSP, mkActOut, u2b]
  by_cases hi : pc.party = 0 <;> simp only [hi, ne_eq, not_true_eq_false, not_false_eq_true,
    decide_false, decide_true, Bool.false_and, Bool.true_and, Bool.false_eq_true, ↓reduceIte,
    Option.elim_none]
  by_cases hc : ctx.length ≤ cfg.ctxBound pc.state.secParam <;>
    simp only [hc, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte, Option.elim_none]
  cases pc.state.issuerPK <;>
    rcases findVOLEACTNoteIdx (pc.state.wallets pc.party) nid ctx with _ | ⟨old, _⟩ <;> try rfl
  dsimp only [Option.bind_some]
  cases old.canSpend (cfg.maxCredit pc.state.secParam) d <;> try rfl
  simp only [↓reduceIte, Option.elim_some, VOLEACTNote.balance]
  refine congrArg _ (funext fun _ => congrArg _ (funext fun _ =>
    congrArg _ (funext fun out => by rcases out with _ | (_ | _ | _ | _) <;> rfl)))

/-- Lowered strict oracle-PPT certificate for `voleACTOnInput` on `.issueDecide`. -/
private theorem ppt_onInput_issueDecide {cfg : VOLEACTConfig} {n : ℕ} (certA : AnonCert cfg n) :
    IsOraclePPTOn (encProd (encPartyCtx cfg n certA) (encProd encNat encBool)) (encPartyOut certA)
      fun ⟨pc, idx, acc⟩ =>
        ProbOracleComp.lowerWith (WordInterface.net (nizkPartyPort n)) pc.rb
          ((voleACTOnInput cfg pc.party (.issueDecide idx acc)).run pc.state) := by
  have _ := Conservation.computableInPolyTime_wordTag
  let ea := encProd (encPartyCtx cfg n certA) (encProd encNat encBool)
  let eb := encProd (encIssuerIssueEntry n) encBits
  let pend : PartyCtx n → ℕ → Option (IssuerIssueEntry n) := fun pc idx =>
    if pc.party = 0 then pc.state.issuerIssues[idx]?.bind fun e =>
      Sum.elim (fun _ => none) (Sum.elim (fun _ => some e) (fun _ => none))
        (issuerIssuePhaseEquiv e.phase)
    else none
  let signIn : PartyCtx n × ℕ × Bool → Option (IssuerIssueEntry n × List Bool) :=
    fun ⟨pc, idx, acc⟩ =>
      if acc then (pend pc idx).bind fun e => pc.state.issuerSK.elim none fun sk => some (e, sk)
      else none
  refine (lowerWith_optSignPure (cfg := cfg) (n := n) (ea := ea) eb (ec := encPartyOut certA)
    (lim := fun a => a.1.rb) (o := signIn)
    (dflt := fun ⟨pc, idx, acc⟩ =>
      (none, if acc then pc.state else (pend pc idx).elim pc.state fun e =>
        { pc.state with
          issuerIssues := pc.state.issuerIssues.set idx
            { e with phase := mkIIP (.inr (.inr none)) } }))
    (sk := fun _ ⟨_, sk⟩ => sk) (msg := fun _ ⟨e, _⟩ => Conservation.wordTag e.com 0)
    (k := fun ⟨pc, idx, _⟩ ⟨e, _⟩ σ =>
      (none, { pc.state with
        issuerIssues := pc.state.issuerIssues.set idx
          { e with phase := mkIIP (.inr (.inr (some σ))) } }))
    (by realize_ppt [ea, eb, signIn, pend]) (by realize_ppt [ea, encPartyOut, pend])
    (by realize_ppt [ea, eb]) (by realize_ppt [ea, eb])
    (by realize_ppt [ea, eb, encPartyOut])).of_eq fun ⟨pc, idx, acc⟩ => ?_
  congr 1
  dsimp only [voleACTOnInput, StateT.run, signIn, pend]
  by_cases hi : pc.party = 0 <;> simp only [hi, ↓reduceIte, Option.bind_none, Option.elim_none]
  · rcases pc.state.issuerIssues[idx]? with _ | ⟨_, _, _, _, _, _ | _ | _⟩ <;>
      cases acc <;> cases pc.state.issuerSK <;> rfl
  · cases acc <;> rfl

/-- Lowered strict oracle-PPT certificate for `voleACTOnInput` on `.spendRefund`. -/
private theorem ppt_onInput_spendRefund {cfg : VOLEACTConfig} {n : ℕ} (certA : AnonCert cfg n)
    (hmax : ComputableInPolyTime cfg.maxCredit encUnary encNat) :
    IsOraclePPTOn (encProd (encPartyCtx cfg n certA) (encProd encNat (encSilentOption encNat)))
      (encPartyOut certA) fun ⟨pc, sid, r?⟩ =>
        ProbOracleComp.lowerWith (WordInterface.net (nizkPartyPort n)) pc.rb
          ((voleACTOnInput cfg pc.party (.spendRefund sid r?)).run pc.state) := by
  have _ := Conservation.computableInPolyTime_wordTag
  let ea := encProd (encPartyCtx cfg n certA) (encProd encNat (encSilentOption encNat))
  let eb := encProd encIssuerSpendData (encProd encNat encBits)
  let pend : PartyCtx n → ℕ → Option IssuerSpendData := fun pc sid =>
    if pc.party = 0 then pc.state.issuerSpends[sid]?.bind fun ph =>
      Sum.elim (fun _ => none) (Sum.elim (fun _ => none) (Sum.elim some (fun _ => none)))
        (issuerSpendPhaseEquiv ph)
    else none
  let signIn : PartyCtx n × ℕ × Option ℕ → Option (IssuerSpendData × ℕ × List Bool) :=
    fun ⟨pc, sid, r?⟩ => (pend pc sid).bind fun d =>
      if (pc.state.findSpentRecord d.ctx d.nf).isNone &&
          !pc.state.isRejectedSpend d.ctx d.nf d.debit d.changeCom then
        r?.bind fun r => if decide (r < cfg.maxCredit pc.state.secParam) then
          pc.state.issuerSK.elim none fun sk => some (d, r, sk) else none
      else none
  let detOut : PartyCtx n × ℕ × Option ℕ → PartyOut n := fun ⟨pc, sid, r?⟩ =>
    (none, (pend pc sid).elim pc.state fun d =>
      (pc.state.findSpentRecord d.ctx d.nf).elim
        (if pc.state.isRejectedSpend d.ctx d.nf d.debit d.changeCom then
          rejectSpendState cfg pc.state sid d false
        else r?.elim (rejectSpendState cfg pc.state sid d true) fun _ => pc.state)
        (replaySpentState cfg pc.state sid d))
  refine (lowerWith_optSignPure (cfg := cfg) (n := n) (ea := ea) eb (ec := encPartyOut certA)
    (lim := fun a => a.1.rb) (o := signIn) (dflt := detOut)
    (sk := fun _ ⟨_, _, sk⟩ => sk) (msg := fun _ ⟨d, r, _⟩ => Conservation.wordTag d.changeCom r)
    (k := fun ⟨pc, sid, _⟩ ⟨d, r, _⟩ σ' =>
      let repW := encSpendRepWire (some (r, σ'))
      if fanonCanSendReply cfg d.hAnon repW pc.state.anon then
        let rc : SpentRecord := ⟨d.ctx, d.nf, d.debit, d.changeCom, r, σ'⟩
        let res := resolveSpentEntries cfg rc (anonSendReply cfg d.hAnon repW pc.state.anon)
          (pc.state.issuerSpends.set sid (IssuerSpendPhase.decided (some r)))
        (none, { pc.state with
          anon := res.1, issuerSpends := res.2, spentLedger := rc :: pc.state.spentLedger })
      else (none, pc.state))
    (by realize_ppt [ea, eb, signIn, pend]) (by realize_ppt [ea, encPartyOut, detOut, pend])
    (by realize_ppt [ea, eb]) (by realize_ppt [ea, eb])
    (by realize_ppt [ea, eb, encPartyOut])).of_eq fun ⟨pc, sid, r?⟩ => ?_
  congr 1
  dsimp only [voleACTOnInput, StateT.run, signIn, detOut, pend]
  by_cases hi : pc.party = 0 <;> simp only [hi, ↓reduceIte, Option.bind_none, Option.elim_none]
  rcases pc.state.issuerSpends[sid]? with _ | (_ | _ | d | _) <;> try rfl
  dsimp only [Option.bind_some, issuerSpendPhaseEquiv, Equiv.coe_fn_mk, Sum.elim_inr,
    Sum.elim_inl, Option.elim_some]
  cases pc.state.findSpentRecord d.ctx d.nf with
  | some rc =>
    dsimp only [Option.isNone_some, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
      Option.elim_none, Option.elim_some, replaySpentState]
    cases spentReplyFor rc d.debit d.changeCom <;> rfl
  | none =>
    cases pc.state.isRejectedSpend d.ctx d.nf d.debit d.changeCom <;> try rfl
    rcases r? with _ | r <;> try rfl
    dsimp only [Option.isNone_none, Bool.not_false, Bool.and_self, ↓reduceIte,
      Option.bind_some, Option.elim_some]
    cases decide (r < cfg.maxCredit pc.state.secParam) <;> cases pc.state.issuerSK <;> rfl

/-- `VOLEACTState.nextPendingIssue` is polynomial-time. -/
private theorem computable_nextPendingIssue {cfg : VOLEACTConfig} {n : ℕ} (certA : AnonCert cfg n) :
    ComputableInPolyTime (VOLEACTState.nextPendingIssue (n := n))
      (encVOLEACTState cfg n certA) (actPartyPort n).reply :=
  (ComputableInPolyTime.listFindSome?_with (encB := (actInputPort n).reply)
    (list := fun s : VOLEACTState n => s.issuerIssues.zipIdx)
    (f := fun _ ⟨e, idx⟩ => Sum.elim (fun _ => none) (Sum.elim (fun _ =>
      some (mkActOut n
        (.inr (.inr (.inr (.inr (.inl (u2b idx, e.client, e.ctx, e.amt))))))))
      (fun _ => none)) (issuerIssuePhaseEquiv e.phase))
    (by realize_ppt) (by realize_ppt)).of_enc_eq fun s => congrArg _ <|
      congrArg (List.findSome? · s.issuerIssues.zipIdx)
        (funext fun ⟨⟨_, _, _, _, _, ph⟩, _⟩ => by cases ph <;> rfl)

/-- `VOLEACTState.nextPendingSpend` is polynomial-time. -/
private theorem computable_nextPendingSpend {cfg : VOLEACTConfig} {n : ℕ} (certA : AnonCert cfg n) :
    ComputableInPolyTime (VOLEACTState.nextPendingSpend (n := n))
      (encVOLEACTState cfg n certA) (actPartyPort n).reply :=
  (ComputableInPolyTime.listFindSome?_with (encB := (actInputPort n).reply)
    (list := fun s : VOLEACTState n => s.issuerSpends.zipIdx)
    (f := fun _ ⟨ph, sid⟩ => Sum.elim (fun _ => none) (Sum.elim (fun _ => none)
      (Sum.elim (fun d => some (mkActOut n
        (.inr (.inr (.inr (.inr (.inr (u2b sid, d.ctx, d.debit)))))))) (fun _ => none)))
      (issuerSpendPhaseEquiv ph))
    (by realize_ppt) (by realize_ppt)).of_enc_eq fun s => congrArg _ <|
      congrArg (List.findSome? · s.issuerSpends.zipIdx)
        (funext fun ⟨ph, _⟩ => by cases ph <;> rfl)

/-- Uniform strict oracle-PPT certificate for lowered `voleACTOnInput`. -/
private theorem isOraclePPTOn_voleACTOnInput {cfg : VOLEACTConfig} {n : ℕ} (certA : AnonCert cfg n)
    (hnull : IsPPTOn encUnary encBits cfg.nullifierSample)
    (hmax : ComputableInPolyTime cfg.maxCredit encUnary encNat)
    (hctx : ComputableInPolyTime cfg.ctxBound encUnary encUnary) :
    IsOraclePPTOn (encProd (encPartyCtx cfg n certA) (actInputPort n).query) (encPartyOut certA)
      fun ⟨pc, x⟩ =>
        ProbOracleComp.lowerWith (WordInterface.net (nizkPartyPort n)) pc.rb
          ((voleACTOnInput cfg pc.party x).run pc.state) := by
  have _ := computable_nextPendingIssue certA
  have _ := computable_nextPendingSpend certA
  let eN := encProd (encPartyCtx cfg n certA) encNat
  let eU := encProd (encPartyCtx cfg n certA) encUnit
  have hpI : IsOraclePPTOn eN (encPartyOut certA) fun ⟨pc, rid⟩ =>
      ProbOracleComp.lowerWith (WordInterface.net (nizkPartyPort n)) pc.rb
        ((voleACTOnInput cfg pc.party (.pollIssue rid)).run pc.state) :=
    ((nizkPartyPort n).lowerWith_pure (ea := eN) (lim := fun p => p.1.rb) (f := fun ⟨pc, rid⟩ =>
      (if pc.party = 0 then none else pc.state.clientIssues[rid]?.bind fun e =>
        Sum.elim (fun _ => none) (Sum.elim (fun _ => none) (Sum.elim (fun _ => none) fun nid? =>
          if e.client == pc.party then some (mkActOut n (.inr (.inl nid?)))
          else none)) (clientIssuePhaseEquiv e.phase), pc.state))
      (by realize_ppt [eN, encPartyOut, actPartyPort, WordPort.party])).of_eq fun ⟨pc, rid⟩ => by
        congr 1
        by_cases hi : pc.party = 0 <;> simp only [voleACTOnInput, StateT.run, hi, ↓reduceIte]
        rcases pc.state.clientIssues[rid]? with _ | ⟨_, _ | _ | _ | _⟩ <;> rfl
  have hpS : IsOraclePPTOn eN (encPartyOut certA) fun ⟨pc, sid⟩ =>
      ProbOracleComp.lowerWith (WordInterface.net (nizkPartyPort n)) pc.rb
        ((voleACTOnInput cfg pc.party (.pollSpend sid)).run pc.state) :=
    ((nizkPartyPort n).lowerWith_pure (ea := eN) (lim := fun p => p.1.rb) (f := fun ⟨pc, sid⟩ =>
      (if pc.party = 0 then none else pc.state.clientSpends[sid]?.bind fun e =>
        Sum.elim (fun _ => none) (Sum.elim (fun _ => none) fun res? =>
          if e.client == pc.party then some (mkActOut n (.inr (.inr (.inr (.inl res?)))))
          else none) (clientSpendPhaseEquiv e.phase), pc.state))
      (by realize_ppt [eN, encPartyOut, actPartyPort, WordPort.party])).of_eq fun ⟨pc, sid⟩ => by
        congr 1
        by_cases hi : pc.party = 0 <;> simp only [voleACTOnInput, StateT.run, hi, ↓reduceIte]
        rcases pc.state.clientSpends[sid]? with _ | ⟨_, _ | _ | _⟩ <;> rfl
  have hppI : IsOraclePPTOn eU (encPartyOut certA) fun ⟨pc, _⟩ =>
      ProbOracleComp.lowerWith (WordInterface.net (nizkPartyPort n)) pc.rb
        ((voleACTOnInput cfg pc.party .pollPendingIssue).run pc.state) :=
    ((nizkPartyPort n).lowerWith_pure (ea := eU) (lim := fun p => p.1.rb)
      (f := fun ⟨pc, _⟩ => (if pc.party = 0 then pc.state.nextPendingIssue else none, pc.state))
      (by realize_ppt [eU, encPartyOut])).of_eq fun ⟨pc, _⟩ => by
        by_cases hi : pc.party = 0 <;>
          simp only [voleACTOnInput, StateT.run, hi, ↓reduceIte] <;> rfl
  have hppS : IsOraclePPTOn eU (encPartyOut certA) fun ⟨pc, _⟩ =>
      ProbOracleComp.lowerWith (WordInterface.net (nizkPartyPort n)) pc.rb
        ((voleACTOnInput cfg pc.party .pollPendingSpend).run pc.state) :=
    ((nizkPartyPort n).lowerWith_pure (ea := eU) (lim := fun p => p.1.rb)
      (f := fun ⟨pc, _⟩ => (if pc.party = 0 then pc.state.nextPendingSpend else none, pc.state))
      (by realize_ppt [eU, encPartyOut])).of_eq fun ⟨pc, _⟩ => by
        by_cases hi : pc.party = 0 <;>
          simp only [voleACTOnInput, StateT.run, hi, ↓reduceIte] <;> rfl
  refine IsOraclePPTOn.transport_snd actInputEquiv (eb' := encACTInSum) (.of_eq fun _ => rfl) ?_
  unfold encACTInSum
  exact ((ppt_onInput_issueReq certA hnull hmax hctx).sumElimSnd
    (hpI.sumElimSnd ((ppt_onInput_spendReq certA hnull hmax hctx).sumElimSnd
      (hpS.sumElimSnd (hppI.sumElimSnd ((ppt_onInput_issueDecide certA).sumElimSnd
        (hppS.sumElimSnd (ppt_onInput_spendRefund certA hmax)))))))).of_eq fun ⟨_, x⟩ => by
    rcases x with ⟨_, _⟩ | _ | ⟨_, _, _⟩ | _ | ⟨⟩ | ⟨_, _⟩ | ⟨⟩ | ⟨_, _⟩ <;> rfl

/-! ### 3. `voleACTOnNet` certificates -/

/-- Lowered strict oracle-PPT certificate for `voleACTOnNet` on `.clientSendIssue`. -/
private theorem ppt_onNet_clientSendIssue {cfg : VOLEACTConfig} {n : ℕ} (certA : AnonCert cfg n) :
    IsOraclePPTOn (encProd (encNetCtx cfg n certA) encNat) (encNetOut certA)
      fun ⟨nc, rid⟩ => ProbOracleComp.lowerWith (WordInterface.net (nizkPartyPort n)) nc.rb
        ((voleACTOnNet cfg (.clientSendIssue rid)).run nc.state) := by
  let ea := encProd (encNetCtx cfg n certA) encNat
  refine (lowerWith_optNizkQuery (n := n) (ea := ea) (ec := encNetOut certA)
    (encProd (encFinEnum (Fin (n + 1))) (encProd encNat encClientIssueCore))
    (lim := fun ⟨nc, _⟩ => nc.rb)
    (o := fun ⟨nc, rid⟩ => nc.state.clientIssues[rid]?.bind fun e =>
      Sum.elim (fun p => some (e.client, p)) (fun _ => none) (clientIssuePhaseEquiv e.phase))
    (dflt := fun ⟨nc, _⟩ => (mkActNetR n (.inr (.inl none)), nc.state))
    (q := fun _ ⟨cl, hP, _⟩ => (cl, mkNizkIn (.inr (.inl hP))))
    (k := fun ⟨nc, rid⟩ ⟨cl, _, c⟩ out => (nizkProof? out).elim
      (mkActNetR n (.inr (.inl none)), nc.state) fun pf =>
        (mkActNetR n (.inr (.inl (some ⟨cl, c.ctx, c.amt, c.com, pf⟩))),
          { nc.state with
            clientIssues := nc.state.clientIssues.set rid ⟨cl, mkCIP (.inr (.inl (c, pf)))⟩ }))
    (by realize_ppt [ea]) (by realize_ppt [ea]) (by realize_ppt [ea, encNetOut])
    (by realize_ppt [ea, nizkPartyPort, WordPort.party])
    (by realize_ppt [ea, encNetOut])).of_eq fun ⟨nc, rid⟩ => ?_
  congr 1
  dsimp only [voleACTOnNet, StateT.run]
  rcases nc.state.clientIssues[rid]? with _ | ⟨_, _ | _ | _ | _⟩ <;> try rfl
  dsimp only [Option.bind_some, Option.elim_some, clientIssuePhaseEquiv, Equiv.coe_fn_mk,
    Sum.elim_inl]
  exact congrArg _ (funext fun out => by rcases out with _ | (_ | _ | _ | _) <;> rfl)

/-- Lowered strict oracle-PPT certificate for `voleACTOnNet` on `.deliverIssueReq`. -/
private theorem ppt_onNet_deliverIssueReq {cfg : VOLEACTConfig} {n : ℕ} (certA : AnonCert cfg n) :
    IsOraclePPTOn (encProd (encNetCtx cfg n certA) encNat) (encNetOut certA)
      fun ⟨nc, rid⟩ => ProbOracleComp.lowerWith (WordInterface.net (nizkPartyPort n)) nc.rb
        ((voleACTOnNet cfg (.deliverIssueReq rid)).run nc.state) := by
  let ea := encProd (encNetCtx cfg n certA) encNat
  refine (lowerWith_optNizkQuery (n := n) (ea := ea) (ec := encNetOut certA)
    (encProd (encFinEnum (Fin (n + 1))) (encProd encClientIssueCore encBits))
    (lim := fun ⟨nc, _⟩ => nc.rb)
    (o := fun ⟨nc, rid⟩ => if (0 : Fin (n + 1)) ∉ nc.state.corrupt then
      nc.state.clientIssues[rid]?.bind fun e =>
        Sum.elim (fun _ => none) (Sum.elim (fun p => some (e.client, p)) (fun _ => none))
          (clientIssuePhaseEquiv e.phase) else none)
    (dflt := fun ⟨nc, _⟩ => (ackR n, nc.state))
    (q := fun ⟨nc, _⟩ ⟨_, c, pf⟩ => (0, mkNizkIn (.inr (.inr (.inl
      (mkStmtW nc.state.ck (.issue ⟨c.ctx, c.com, c.amt⟩), pf))))))
    (k := fun ⟨nc, rid⟩ ⟨cl, c, _⟩ out => (nizkVerifyHandle? out).elim (ackR n, nc.state) fun hV =>
      (ackR n, { nc.state with
        clientIssues := nc.state.clientIssues.set rid ⟨cl, mkCIP (.inr (.inr (.inl c)))⟩
        issuerIssues := nc.state.issuerIssues ++
          [⟨some rid, cl, c.ctx, c.amt, c.com, mkIIP (.inl hV)⟩] }))
    (by realize_ppt [ea]) (by realize_ppt [ea]) (by realize_ppt [ea, encNetOut])
    (by realize_ppt [ea, nizkPartyPort, WordPort.party])
    (by realize_ppt [ea, encNetOut])).of_eq fun ⟨nc, rid⟩ => ?_
  congr 1
  dsimp only [voleACTOnNet, StateT.run]
  by_cases h0 : (0 : Fin (n + 1)) ∈ nc.state.corrupt <;>
    simp only [h0, not_true_eq_false, not_false_eq_true, ↓reduceIte]
  · rfl
  · rcases nc.state.clientIssues[rid]? with _ | ⟨_, _ | _ | _ | _⟩ <;> try rfl
    dsimp only [Option.bind_some, Option.elim_some, clientIssuePhaseEquiv, Equiv.coe_fn_mk,
      Sum.elim_inr, Sum.elim_inl]
    exact congrArg _ (funext fun out => by rcases out with _ | (_ | _ | _ | _) <;> rfl)

/-- Lowered strict oracle-PPT certificate for `voleACTOnNet` on `.corruptIssueReq`. -/
private theorem ppt_onNet_corruptIssueReq {cfg : VOLEACTConfig} {n : ℕ} (certA : AnonCert cfg n)
    (hmax : ComputableInPolyTime cfg.maxCredit encUnary encNat)
    (hctx : ComputableInPolyTime cfg.ctxBound encUnary encUnary) :
    IsOraclePPTOn (encProd (encNetCtx cfg n certA) (encIssueReqWire n)) (encNetOut certA)
      fun ⟨nc, w⟩ => ProbOracleComp.lowerWith (WordInterface.net (nizkPartyPort n)) nc.rb
        ((voleACTOnNet cfg
          (.corruptIssueReq w.client w.ctx w.amt w.com w.proof)).run nc.state) := by
  let ea := encProd (encNetCtx cfg n certA) (encIssueReqWire n)
  refine (lowerWith_optNizkQuery (n := n) (ea := ea) (ec := encNetOut certA) encUnit
    (lim := fun ⟨nc, _⟩ => nc.rb)
    (o := fun ⟨nc, w⟩ => if (0 : Fin (n + 1)) ∉ nc.state.corrupt ∧ w.client ∈ nc.state.corrupt ∧
        w.client ≠ 0 ∧ w.ctx.length ≤ cfg.ctxBound nc.state.secParam ∧
        1 ≤ w.amt ∧ w.amt < cfg.maxCredit nc.state.secParam then some () else none)
    (dflt := fun ⟨nc, _⟩ => (ackR n, nc.state))
    (q := fun ⟨nc, w⟩ _ => (0, mkNizkIn (.inr (.inr (.inl
      (mkStmtW nc.state.ck (.issue ⟨w.ctx, w.com, w.amt⟩), w.proof))))))
    (k := fun ⟨nc, w⟩ _ out => (nizkVerifyHandle? out).elim (ackR n, nc.state) fun hV =>
      (ackR n, { nc.state with
        issuerIssues := nc.state.issuerIssues ++
          [⟨none, w.client, w.ctx, w.amt, w.com, mkIIP (.inl hV)⟩] }))
    (by realize_ppt [ea]) (by realize_ppt [ea]) (by realize_ppt [ea, encNetOut])
    (by realize_ppt [ea, nizkPartyPort, WordPort.party])
    (by realize_ppt [ea, encNetOut])).of_eq fun ⟨nc, w⟩ => ?_
  congr 1
  dsimp only [voleACTOnNet, StateT.run]
  split_ifs <;> try rfl
  dsimp only [Option.elim_some]
  exact congrArg _ (funext fun out => by rcases out with _ | (_ | _ | _ | _) <;> rfl)

/-- Lowered strict oracle-PPT certificate for `voleACTOnNet` on `.deliverIssueReply`. -/
private theorem ppt_onNet_deliverIssueReply {cfg : VOLEACTConfig} {n : ℕ} (certA : AnonCert cfg n) :
    IsOraclePPTOn (encProd (encNetCtx cfg n certA)
        (encProd encNat (encProd encNat (encSilentOption encBits))))
      (encNetOut certA) fun ⟨nc, rid, idx, csig?⟩ =>
        ProbOracleComp.lowerWith (WordInterface.net (nizkPartyPort n)) nc.rb
          ((voleACTOnNet cfg (.deliverIssueReply rid idx csig?)).run nc.state) := by
  let eD := encProd (encNetCtx cfg n certA)
    (encProd encNat (encProd encNat (encSilentOption encBits)))
  refine ((nizkPartyPort n).lowerWith_pure (ea := eD) (lim := fun p => p.1.rb)
    (f := fun ⟨nc, rid, idx, csig?⟩ =>
    let s := nc.state
    let go (cl : Fin (n + 1)) (c : ClientIssueCore) (sig? : Option (List Bool)) :=
      settleClientIssue cfg s rid cl c.ctx c.amt c.nf c.opening c.com sig?
    (ackR n, (s.clientIssues[rid]?).elim s fun e =>
      Sum.elim (fun _ => s)
        (Sum.elim (fun ⟨c, _⟩ => if (0 : Fin (n + 1)) ∈ s.corrupt then go e.client c csig? else s)
          (Sum.elim (fun c => if (0 : Fin (n + 1)) ∈ s.corrupt then go e.client c csig?
            else (s.issuerIssues[idx]?).elim s fun ie => ie.clientReqId.elim s fun r2 =>
              Sum.elim (fun _ => s) (Sum.elim (fun _ => s) fun sig? =>
                if r2 = rid then go e.client c sig? else s) (issuerIssuePhaseEquiv ie.phase))
            (fun _ => s))) (clientIssuePhaseEquiv e.phase)))
    (by realize_ppt [eD, encNetOut])).of_eq fun ⟨nc, rid, idx, _⟩ => ?_
  congr 1
  dsimp only [voleACTOnNet, StateT.run]
  rcases nc.state.clientIssues[rid]? with _ | ⟨_, _ | _ | _ | _⟩ <;> try rfl
  by_cases h0 : (0 : Fin (n + 1)) ∈ nc.state.corrupt
  · simp [h0, ackR, actNetREquiv, clientIssuePhaseEquiv]
  · simp only [h0, ↓reduceIte, Option.elim_some, clientIssuePhaseEquiv, Equiv.coe_fn_mk,
      Sum.elim_inr, Sum.elim_inl]
    rcases nc.state.issuerIssues[idx]? with _ | ⟨_ | _, _, _, _, _, _ | _ | _⟩ <;> rfl

/-- Lowered strict oracle-PPT certificate for the named-issuance leg of `voleACTOnNet`. -/
private theorem ppt_onNet_issue {cfg : VOLEACTConfig} {n : ℕ} (certA : AnonCert cfg n)
    (hmax : ComputableInPolyTime cfg.maxCredit encUnary encNat)
    (hctx : ComputableInPolyTime cfg.ctxBound encUnary encUnary) :
    IsOraclePPTOn (encProd (encNetCtx cfg n certA)
        (encSum encNat (encSum encNat (encSum (encIssueReqWire n) (encSum encNat (encSum encNat
          (encProd encNat (encProd encNat (encSilentOption encBits)))))))))
      (encNetOut certA) fun ⟨nc, q⟩ =>
        ProbOracleComp.lowerWith (WordInterface.net (nizkPartyPort n)) nc.rb
          ((voleACTOnNet cfg ((actNetQEquiv n).symm (.inr (.inl q)))).run nc.state) := by
  let eN := encProd (encNetCtx cfg n certA) encNat
  have h4 : IsOraclePPTOn eN (encNetOut certA) fun ⟨nc, idx⟩ =>
      ProbOracleComp.lowerWith (WordInterface.net (nizkPartyPort n)) nc.rb
        ((voleACTOnNet cfg (.issuerFinishVerifyIssue idx)).run nc.state) :=
    (lowerWith_optNizkQuery (n := n) (ea := eN) (ec := encNetOut certA)
      (encProd (encIssuerIssueEntry n) encNat) (lim := fun ⟨nc, _⟩ => nc.rb)
      (o := fun ⟨nc, idx⟩ => nc.state.issuerIssues[idx]?.bind fun e =>
        Sum.elim (fun hV => some (e, hV)) (fun _ => none) (issuerIssuePhaseEquiv e.phase))
      (dflt := fun ⟨nc, _⟩ => (ackR n, nc.state))
      (q := fun _ ⟨_, hV⟩ => (0, mkNizkIn (.inr (.inr (.inr hV)))))
      (k := fun ⟨nc, idx⟩ ⟨e, _⟩ out => (nizkVerified? out).elim (ackR n, nc.state) fun ok =>
        (ackR n, { nc.state with
          issuerIssues := nc.state.issuerIssues.set idx
            { e with phase := mkIIP (if ok then .inr (.inl ()) else .inr (.inr none)) } }))
      (by realize_ppt [eN]) (by realize_ppt [eN]) (by realize_ppt [eN, encNetOut])
      (by realize_ppt [eN, nizkPartyPort, WordPort.party])
      (by realize_ppt [eN, encNetOut])).of_eq fun ⟨nc, idx⟩ => by
        congr 1
        dsimp only [voleACTOnNet, StateT.run]
        rcases nc.state.issuerIssues[idx]? with _ | ⟨_, _, _, _, _, _ | _ | _⟩ <;> try rfl
        dsimp only [Option.bind_some, Option.elim_some, issuerIssuePhaseEquiv, Equiv.coe_fn_mk,
          Sum.elim_inl]
        exact congrArg _ (funext fun out => by rcases out with _ | (_ | _ | _ | (_ | _)) <;> rfl)
  have h5 : IsOraclePPTOn eN (encNetOut certA) fun ⟨nc, idx⟩ =>
      ProbOracleComp.lowerWith (WordInterface.net (nizkPartyPort n)) nc.rb
        ((voleACTOnNet cfg (.readIssueReply idx)).run nc.state) :=
    ((nizkPartyPort n).lowerWith_pure (ea := eN) (lim := fun p => p.1.rb) (f := fun ⟨nc, idx⟩ =>
      (mkActNetR n (.inr (.inr (.inl (nc.state.issuerIssues[idx]?.bind fun e =>
        Sum.elim (fun _ => none) (Sum.elim (fun _ => none) some)
          (issuerIssuePhaseEquiv e.phase))))), nc.state))
      (by realize_ppt [eN, encNetOut])).of_eq fun ⟨nc, idx⟩ => by
        congr 1
        dsimp only [voleACTOnNet, StateT.run]
        rcases nc.state.issuerIssues[idx]? with _ | ⟨_, _, _, _, _, _ | _ | _⟩ <;> rfl
  exact ((ppt_onNet_clientSendIssue certA).sumElimSnd ((ppt_onNet_deliverIssueReq certA).sumElimSnd
    ((ppt_onNet_corruptIssueReq certA hmax hctx).sumElimSnd
      (h4.sumElimSnd (h5.sumElimSnd (ppt_onNet_deliverIssueReply certA)))))).of_eq fun ⟨_, q⟩ => by
    rcases q with _ | _ | ⟨_, _, _, _, _⟩ | _ | _ | ⟨_, _, _⟩ <;> rfl

/-- Lowered strict oracle-PPT certificate for `voleACTOnNet` on `.clientSendSpend`. -/
private theorem ppt_onNet_clientSendSpend {cfg : VOLEACTConfig} {n : ℕ} (certA : AnonCert cfg n) :
    IsOraclePPTOn (encProd (encNetCtx cfg n certA) encNat) (encNetOut certA)
      fun ⟨nc, sid⟩ => ProbOracleComp.lowerWith (WordInterface.net (nizkPartyPort n)) nc.rb
        ((voleACTOnNet cfg (.clientSendSpend sid)).run nc.state) := by
  let ea := encProd (encNetCtx cfg n certA) encNat
  refine (lowerWith_optNizkQuery (n := n) (ea := ea) (ec := encNetOut certA)
    (encProd (encFinEnum (Fin (n + 1))) (encProd encNat (encProd encBits encClientSpendCore)))
    (lim := fun ⟨nc, _⟩ => nc.rb)
    (o := fun ⟨nc, sid⟩ => nc.state.clientSpends[sid]?.bind fun e =>
      Sum.elim (fun p => some (e.client, p)) (fun _ => none) (clientSpendPhaseEquiv e.phase))
    (dflt := fun ⟨nc, _⟩ => (ackR n, nc.state))
    (q := fun _ ⟨cl, hP, _⟩ => (cl, mkNizkIn (.inr (.inl hP))))
    (k := fun ⟨nc, sid⟩ ⟨cl, _, onf, c⟩ out => (nizkProof? out).elim (ackR n, nc.state) fun pf =>
      let res := fanonOnInput (actAnonReqDom cfg) (actAnonRepDom cfg) cl
        (anonInputEquiv.symm (.inl (encSpendReqWire ⟨c.ctx, onf, c.debit, c.newCom, pf⟩)))
        nc.state.anon
      let h? := res.1.bind fun x => Sum.elim some (fun _ => none) (anonOutputEquiv x)
      (ackR n, h?.elim { nc.state with anon := res.2 } fun hA =>
        { nc.state with
          anon := res.2
          clientSpends := nc.state.clientSpends.set sid ⟨cl, mkCSP (.inr (.inl (hA, c)))⟩ }))
    (by realize_ppt [ea]) (by realize_ppt [ea]) (by realize_ppt [ea, encNetOut])
    (by realize_ppt [ea, nizkPartyPort, WordPort.party])
    (by realize_ppt [ea, encNetOut])).of_eq fun ⟨nc, sid⟩ => ?_
  congr 1
  dsimp only [voleACTOnNet, StateT.run]
  rcases nc.state.clientSpends[sid]? with _ | ⟨cl, _ | _ | _⟩ <;> try rfl
  dsimp only [Option.bind_some, Option.elim_some, clientSpendPhaseEquiv, Equiv.coe_fn_mk,
    Sum.elim_inl]
  refine congrArg _ (funext fun out => ?_)
  rcases out with _ | (_ | _ | _ | _) <;> try rfl
  dsimp only [nizkProof?, nizkOutputEquiv, anonInputEquiv, Option.bind_some, Option.elim_some,
    Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk, Sum.elim_inr, Sum.elim_inl]
  rcases (fanonOnInput (actAnonReqDom cfg) (actAnonRepDom cfg) cl _ nc.state.anon).1 with
    _ | (_ | _ | _) <;> rfl

private def pollSpendClassify (cfg : VOLEACTConfig) {n : ℕ} (s : VOLEACTState n) :
    (List Bool × ℕ × SpendReqWire × AnonState n) ⊕ VOLEACTState n :=
  if (0 : Fin (n + 1)) ∉ s.corrupt then s.issuerPK.elim (.inr s) fun pk =>
    let res := fanonOnInput (actAnonReqDom cfg) (actAnonRepDom cfg) 0
      (anonInputEquiv.symm (.inr (.inr (.inl ())))) s.anon
    let req? := res.1.bind fun x =>
      Sum.elim (fun _ => none) (Sum.elim some (fun _ => none)) (anonOutputEquiv x)
    req?.elim (.inr { s with anon := res.2 }) fun ⟨hA, pl⟩ =>
      if s.seenAnonHandles.any (· == hA) then .inr { s with anon := res.2 }
      else
        let w := spendReqWireDecoder.decode pl
        let reply (rep? : Option (ℕ × List Bool)) :=
          Sum.inr { s with
            anon := anonSendReply cfg hA (encSpendRepWire rep?) res.2
            seenAnonHandles := hA :: s.seenAnonHandles }
        if decide (encSpendReqWire w = pl ∧ w.ctx.length ≤ cfg.ctxBound s.secParam ∧
            w.debit < cfg.maxCredit s.secParam) then
          (s.findSpentRecord w.ctx w.nf).elim
            (if s.isRejectedSpend w.ctx w.nf w.debit w.changeCom then reply none
            else .inl (pk, hA, w, res.2))
            (fun rec => reply (spentReplyFor rec w.debit w.changeCom))
        else reply none
  else .inr s

/-- Lowered strict oracle-PPT certificate for `voleACTOnNet` on `.issuerPollSpend`. -/
private theorem ppt_onNet_issuerPollSpend {cfg : VOLEACTConfig} {n : ℕ} (certA : AnonCert cfg n)
    (hmax : ComputableInPolyTime cfg.maxCredit encUnary encNat)
    (hctx : ComputableInPolyTime cfg.ctxBound encUnary encUnary) :
    IsOraclePPTOn (encProd (encNetCtx cfg n certA) encUnit) (encNetOut certA)
      fun ⟨nc, _⟩ => ProbOracleComp.lowerWith (WordInterface.net (nizkPartyPort n)) nc.rb
        ((voleACTOnNet cfg .issuerPollSpend).run nc.state) := by
  have _ := spendReqWireDecoder.computableInPolyTime
  let ea := encProd (encNetCtx cfg n certA) encUnit
  let eL := encProd encBits (encProd encNat (encProd encSpendReqWire (anonEnc certA)))
  have hcls : ComputableInPolyTime (fun x : NetCtx n × Unit => pollSpendClassify cfg x.1.state)
      ea (encSum eL (encVOLEACTState cfg n certA)) := by
    realize_ppt [ea, eL, pollSpendClassify]
  have hL := lowerWith_nizkQuery (n := n) (ea := encProd ea eL) (ec := encNetOut certA)
    (lim := fun ⟨⟨nc, _⟩, _⟩ => nc.rb)
    (q := fun ⟨⟨nc, _⟩, pk, _, w, _⟩ => (0, mkNizkIn (.inr (.inr (.inl
      (mkStmtW nc.state.ck (.spend ⟨pk, w.ctx, w.nf, w.debit, w.changeCom⟩), w.proof))))))
    (k := fun ⟨⟨nc, _⟩, _, hA, w, a₂⟩ out => (nizkVerifyHandle? out).elim
      (ackR n, { nc.state with
        anon := anonSendReply cfg hA (encSpendRepWire none) a₂
        seenAnonHandles := hA :: nc.state.seenAnonHandles })
      fun hV => (ackR n, { nc.state with
        anon := a₂
        seenAnonHandles := hA :: nc.state.seenAnonHandles
        issuerSpends := nc.state.issuerSpends ++
          [mkISP (.inl (hV, ⟨hA, w.ctx, w.nf, w.debit, w.changeCom⟩))] }))
    (by realize_ppt [ea, eL]) (by realize_ppt [ea, eL, nizkPartyPort, WordPort.party])
    (by realize_ppt [ea, eL, encNetOut])
  have hR := (nizkPartyPort n).lowerWith_pure
    (ea := encProd ea (encVOLEACTState cfg n certA)) (eb := encNetOut certA)
    (lim := fun ⟨⟨nc, _⟩, _⟩ => nc.rb) (f := fun ⟨_, s'⟩ => (ackR n, s'))
    (by realize_ppt [ea, encNetOut])
  refine (IsOraclePPTOn.sumElim hcls hL hR).of_eq fun ⟨nc, _⟩ => ?_
  dsimp only [voleACTOnNet, StateT.run, pollSpendClassify]
  by_cases h0 : (0 : Fin (n + 1)) ∈ nc.state.corrupt <;>
    simp only [h0, not_true_eq_false, not_false_eq_true, ↓reduceIte]
  · rfl
  · cases nc.state.issuerPK <;> try rfl
    dsimp only [Option.elim_some, anonInputEquiv, Equiv.coe_fn_symm_mk]
    rcases (fanonOnInput (actAnonReqDom cfg) (actAnonRepDom cfg) 0 .pollReq nc.state.anon).1 with
      _ | (_ | ⟨hA, pl⟩ | _) <;> try rfl
    have hcnt : nc.state.seenAnonHandles.any (· == hA) = nc.state.seenAnonHandles.contains hA := by
      rw [Bool.eq_iff_iff]
      simp
    dsimp only [Option.bind_some, Option.elim_some, anonOutputEquiv, Equiv.coe_fn_mk,
      Sum.elim_inr, Sum.elim_inl]
    rw [hcnt]
    cases nc.state.seenAnonHandles.contains hA <;> try rfl
    set w := spendReqWireDecoder.decode pl
    cases decide (encSpendReqWire w = pl ∧ w.ctx.length ≤ cfg.ctxBound nc.state.secParam ∧
      w.debit < cfg.maxCredit nc.state.secParam) <;> try rfl
    cases nc.state.findSpentRecord w.ctx w.nf <;> try rfl
    cases nc.state.isRejectedSpend w.ctx w.nf w.debit w.changeCom <;> try rfl
    simp only [Bool.false_eq_true, ↓reduceIte, Option.elim_none]
    change ProbOracleComp.lowerWith (WordInterface.net (nizkPartyPort n)) nc.rb _ = _
    congr 1
    exact congrArg _ (funext fun out => by rcases out with _ | (_ | _ | _ | _) <;> rfl)

/-- Lowered strict oracle-PPT certificate for `voleACTOnNet` on `.issuerFinishVerifySpend`. -/
private theorem ppt_onNet_issuerFinishVerifySpend {cfg : VOLEACTConfig} {n : ℕ}
    (certA : AnonCert cfg n) :
    IsOraclePPTOn (encProd (encNetCtx cfg n certA) encNat) (encNetOut certA)
      fun ⟨nc, sid⟩ => ProbOracleComp.lowerWith (WordInterface.net (nizkPartyPort n)) nc.rb
        ((voleACTOnNet cfg (.issuerFinishVerifySpend sid)).run nc.state) := by
  let ea := encProd (encNetCtx cfg n certA) encNat
  refine (lowerWith_optNizkQuery (n := n) (ea := ea) (ec := encNetOut certA)
    (encProd encNat encIssuerSpendData) (lim := fun ⟨nc, _⟩ => nc.rb)
    (o := fun ⟨nc, sid⟩ => nc.state.issuerSpends[sid]?.bind fun ph =>
      Sum.elim some (fun _ => none) (issuerSpendPhaseEquiv ph))
    (dflt := fun ⟨nc, _⟩ => (ackR n, nc.state))
    (q := fun _ ⟨hV, _⟩ => (0, mkNizkIn (.inr (.inr (.inr hV)))))
    (k := fun ⟨nc, sid⟩ ⟨_, d⟩ out =>
      let s := nc.state
      let rejS : VOLEACTState n := { s with
        anon := anonSendReply cfg d.hAnon (encSpendRepWire none) s.anon
        issuerSpends := s.issuerSpends.set sid (IssuerSpendPhase.decided none) }
      (ackR n, (nizkVerified? out).elim s fun ok =>
        if ok then (s.findSpentRecord d.ctx d.nf).elim
          (if s.isRejectedSpend d.ctx d.nf d.debit d.changeCom then rejS
          else { s with
            issuerSpends := s.issuerSpends.set sid (mkISP
              (if s.hasPendingNullifier d.ctx d.nf then .inr (.inl d)
              else .inr (.inr (.inl d)))) })
          (replaySpentState cfg s sid d)
        else rejS))
    (by realize_ppt [ea]) (by realize_ppt [ea]) (by realize_ppt [ea, encNetOut])
    (by realize_ppt [ea, nizkPartyPort, WordPort.party])
    (by realize_ppt [ea, encNetOut])).of_eq fun ⟨nc, sid⟩ => ?_
  congr 1
  dsimp only [voleACTOnNet, StateT.run]
  rcases nc.state.issuerSpends[sid]? with _ | (⟨_, d⟩ | _ | _ | _) <;> try rfl
  dsimp only [Option.bind_some, Option.elim_some, issuerSpendPhaseEquiv, Equiv.coe_fn_mk,
    Sum.elim_inl]
  refine congrArg _ (funext fun out => ?_)
  rcases out with _ | (_ | _ | _ | (_ | _)) <;> try rfl
  dsimp only [nizkVerified?, nizkOutputEquiv, Option.bind_some, Option.elim_some,
    Equiv.coe_fn_mk, Sum.elim_inr, ↓reduceIte]
  cases nc.state.findSpentRecord d.ctx d.nf with
  | some rc =>
    dsimp only [Option.elim_some, replaySpentState]
    cases spentReplyFor rc d.debit d.changeCom <;> rfl
  | none =>
    cases nc.state.isRejectedSpend d.ctx d.nf d.debit d.changeCom <;> try rfl
    cases nc.state.hasPendingNullifier d.ctx d.nf <;> rfl

/-- Lowered strict oracle-PPT certificate for the anonymous-spend leg of `voleACTOnNet`. -/
private theorem ppt_onNet_spend {cfg : VOLEACTConfig} {n : ℕ} (certA : AnonCert cfg n)
    (hmax : ComputableInPolyTime cfg.maxCredit encUnary encNat)
    (hctx : ComputableInPolyTime cfg.ctxBound encUnary encUnary) :
    IsOraclePPTOn (encProd (encNetCtx cfg n certA)
        (encSum encNat (encSum (anonRoutedNetPort n).query
          (encSum encUnit (encSum encNat encNat)))))
      (encNetOut certA) fun ⟨nc, q⟩ =>
        ProbOracleComp.lowerWith (WordInterface.net (nizkPartyPort n)) nc.rb
          ((voleACTOnNet cfg ((actNetQEquiv n).symm (.inr (.inr q)))).run nc.state) := by
  have _ := computable_settleClientSpend certA hmax
  have _ := spendRepWireDecoder.computableInPolyTime
  let eA := encProd (encNetCtx cfg n certA) (anonRoutedNetPort n).query
  let eN := encProd (encNetCtx cfg n certA) encNat
  have h2 : IsOraclePPTOn eA (encNetOut certA) fun ⟨nc, qA⟩ =>
      ProbOracleComp.lowerWith (WordInterface.net (nizkPartyPort n)) nc.rb
        ((voleACTOnNet cfg (.anon qA)).run nc.state) :=
    ((nizkPartyPort n).lowerWith_pure (ea := eA) (lim := fun p => p.1.rb) (f := fun ⟨nc, qA⟩ =>
      let res : RoutedNetR AnonOutput AnonBackR × AnonState n :=
        Sum.elim (fun ⟨i, x⟩ => if i ∈ nc.state.corrupt then
            let r := fanonOnInput (actAnonReqDom cfg) (actAnonRepDom cfg) i x nc.state.anon
            (.inl r.1, r.2)
          else (.inl none, nc.state.anon))
          (fun b =>
            let r := fanonOnBackdoor b nc.state.anon
            (.inr r.1, r.2)) qA
      (mkActNetR n (.inr (.inr (.inr (.inl res.1)))), { nc.state with anon := res.2 }))
      (by realize_ppt [eA, encNetOut, anonRoutedNetPort, WordPort.sum, anonPartyPort,
        WordPort.party])).of_eq fun ⟨nc, qA⟩ => by
        rcases qA with ⟨i, x⟩ | b
        · by_cases hi : i ∈ nc.state.corrupt <;>
            simp only [voleACTOnNet, StateT.run, routedPure, routeNet, hi, ↓reduceIte,
              Sum.elim_inl] <;> rfl
        · rfl
  have h5 : IsOraclePPTOn eN (encNetOut certA) fun ⟨nc, sid⟩ =>
      ProbOracleComp.lowerWith (WordInterface.net (nizkPartyPort n)) nc.rb
        ((voleACTOnNet cfg (.clientFinishSpend sid)).run nc.state) :=
    ((nizkPartyPort n).lowerWith_pure (ea := eN) (lim := fun p => p.1.rb) (f := fun ⟨nc, sid⟩ =>
      let s := nc.state
      (ackR n, (s.clientSpends[sid]?).elim s fun e =>
        Sum.elim (fun _ => s) (Sum.elim (fun ⟨hA, c⟩ =>
          let res := fanonOnInput (actAnonReqDom cfg) (actAnonRepDom cfg) e.client
            (anonInputEquiv.symm (.inr (.inl hA))) s.anon
          let rw? := res.1.bind fun x =>
            Sum.elim (fun _ => none) (Sum.elim (fun _ => none) some) (anonOutputEquiv x)
          rw?.elim { s with anon := res.2 } fun repW =>
            let rep? := spendRepWireDecoder.decode repW
            let rv? := if encSpendRepWire rep? = repW then rep? else none
            settleClientSpend cfg { s with anon := res.2 } sid e.client c.noteId c.ctx c.newNf
              c.newCredit c.newOpening c.newCom rv?) (fun _ => s))
          (clientSpendPhaseEquiv e.phase)))
      (by realize_ppt [eN, encNetOut])).of_eq fun ⟨nc, sid⟩ => by
        congr 1
        dsimp only [voleACTOnNet, StateT.run]
        rcases nc.state.clientSpends[sid]? with _ | ⟨cl, _ | _ | _⟩ <;> try rfl
        dsimp only [Option.elim_some, clientSpendPhaseEquiv, anonInputEquiv, Equiv.coe_fn_mk,
          Equiv.coe_fn_symm_mk, Sum.elim_inr, Sum.elim_inl]
        rcases (fanonOnInput (actAnonReqDom cfg) (actAnonRepDom cfg) cl _ nc.state.anon).1 with
          _ | (_ | _ | _) <;> rfl
  exact ((ppt_onNet_clientSendSpend certA).sumElimSnd (h2.sumElimSnd
    ((ppt_onNet_issuerPollSpend certA hmax hctx).sumElimSnd
      ((ppt_onNet_issuerFinishVerifySpend certA).sumElimSnd h5)))).of_eq
    fun ⟨_, q⟩ => by rcases q with _ | _ | ⟨⟩ | _ | _ <;> rfl

/-- Uniform strict oracle-PPT certificate for lowered `voleACTOnNet`. -/
private theorem isOraclePPTOn_voleACTOnNet {cfg : VOLEACTConfig} {n : ℕ} (certA : AnonCert cfg n)
    (hmax : ComputableInPolyTime cfg.maxCredit encUnary encNat)
    (hctx : ComputableInPolyTime cfg.ctxBound encUnary encUnary) :
    IsOraclePPTOn (encProd (encNetCtx cfg n certA) (actNetPort n).query) (encNetOut certA)
      fun ⟨nc, q⟩ =>
        ProbOracleComp.lowerWith (WordInterface.net (nizkPartyPort n)) nc.rb
          ((voleACTOnNet cfg q).run nc.state) := by
  have hget : IsOraclePPTOn (encProd (encNetCtx cfg n certA) encUnit) (encNetOut certA)
      fun ⟨nc, _⟩ => ProbOracleComp.lowerWith (WordInterface.net (nizkPartyPort n)) nc.rb
        ((voleACTOnNet cfg .getParams).run nc.state) :=
    ((nizkPartyPort n).lowerWith_pure (ea := encProd (encNetCtx cfg n certA) encUnit)
      (eb := encNetOut certA) (lim := fun p => p.1.rb)
      (f := fun ⟨nc, _⟩ => (mkActNetR n (.inl (nc.state.ck, nc.state.issuerPK)), nc.state))
      (by realize_ppt [encNetOut])).of_eq fun ⟨_, _⟩ => rfl
  have hset : IsOraclePPTOn (encProd (encNetCtx cfg n certA) encBits) (encNetOut certA)
      fun ⟨nc, pk⟩ => ProbOracleComp.lowerWith (WordInterface.net (nizkPartyPort n)) nc.rb
        ((voleACTOnNet cfg (.setCorruptPK pk)).run nc.state) :=
    ((nizkPartyPort n).lowerWith_pure (ea := encProd (encNetCtx cfg n certA) encBits)
      (eb := encNetOut certA) (lim := fun p => p.1.rb)
      (f := fun ⟨nc, pk⟩ =>
        (ackR n, if (0 : Fin (n + 1)) ∈ nc.state.corrupt ∧ nc.state.issuerPK.isNone then
          { nc.state with issuerPK := some pk } else nc.state))
      (by realize_ppt [encNetOut])).of_eq fun ⟨_, _⟩ => rfl
  refine IsOraclePPTOn.transport_snd (actNetQEquiv n) (eb' := encACTNetQSum n)
    (.of_eq fun _ => rfl) ?_
  exact ((hget.sumElimSnd hset).sumElimSnd
    ((ppt_onNet_issue certA hmax hctx).sumElimSnd (ppt_onNet_spend certA hmax hctx))).of_eq
    fun ⟨_, q⟩ => by rcases q with (⟨⟩ | _) | _ | _ <;> rfl

/-! ### 4. Routed `hybridWrap` word-handler certificate -/

private theorem liftParty_guarded_ppt {n : ℕ} {α β NQ NR : Type}
    (subR : WordPort NQ NR) {ea : α ↪ List Bool} {eb : β ↪ List Bool}
    {lim : α → ℕ} {c : α → Prop} [∀ a, Decidable (c a)]
    {body : α → ProbOracleComp (partySpec (n + 1) NIZKInput NIZKOutput) β} {dflt : α → β}
    (hlim : ComputableInPolyTime lim ea encUnary)
    (hc : ComputableInPolyTime (fun a => decide (c a)) ea encBool)
    (hbody : IsOraclePPTOn ea eb fun a =>
      ProbOracleComp.lowerWith (WordInterface.net (nizkPartyPort n)) (lim a) (body a))
    (hdflt : ComputableInPolyTime dflt ea eb) :
    IsOraclePPTOn ea eb fun a =>
      ProbOracleComp.lowerWith (WordInterface.exec (nizkPartyPort n) subR) (lim a)
        (liftParty (if c a then body a else pure (dflt a))) := by
  let pm := WordInterface.PortMap.inl (WordInterface.net (nizkPartyPort n)) (WordInterface.net subR)
  have hbase := (WordInterface.net (nizkPartyPort n)).isOraclePPTOn_lowerWith_ite hc hbody
    ((nizkPartyPort n).lowerWith_pure hdflt)
  refine (WordInterface.isOraclePPTOn_lowerWith_adapt pm hbase hlim
    fun _ _ w => List.length_take_le _ w).of_eq fun a => ?_
  congr 1
  rw [WordInterface.PortMap.adapt, ProbOracleComp.simulate, OracleComp.substitute_eq_interpret]
  exact congrArg (OracleComp.interpret · _) (funext fun | .inl _ => rfl | .inr _ => id_map _)

/-- Guarded, `liftParty`-adapted party-port activation of `voleACTHybrid cfg n` is uniform strict
oracle PPT. -/
private theorem ppt_lifted_onInput {cfg : VOLEACTConfig} {n : ℕ} (certA : AnonCert cfg n)
    (hnull : IsPPTOn encUnary encBits cfg.nullifierSample)
    (hmax : ComputableInPolyTime cfg.maxCredit encUnary encNat)
    (hctx : ComputableInPolyTime cfg.ctxBound encUnary encUnary)
    {NQ NR : Type} (subR : WordPort NQ NR) :
    IsOraclePPTOn
      (encProd (encPPTParam (n + 1))
        (encProd (actPartyPort n).query (encVOLEACTState cfg n certA)))
      (encPartyOut certA) fun ⟨p, ⟨i, x⟩, s⟩ =>
        ProbOracleComp.lowerWith (WordInterface.exec (nizkPartyPort n) subR) p.replyBound
          (liftParty (if s.secParam = p.secParam then (voleACTOnInput cfg i x).run s
            else pure (none, s))) :=
  (liftParty_guarded_ppt subR
    (ea := encProd (encPPTParam (n + 1))
      (encProd (actPartyPort n).query (encVOLEACTState cfg n certA)))
    (eb := encPartyOut certA) (lim := fun ⟨p, _⟩ => p.replyBound)
    (c := fun ⟨p, _, s⟩ => s.secParam = p.secParam) (dflt := fun ⟨_, _, s⟩ => (none, s))
    (by realize_ppt) (by realize_ppt)
    ((isOraclePPTOn_voleACTOnInput certA hnull hmax hctx).preprocess
      (input := encProd (encPPTParam (n + 1))
        (encProd (actPartyPort n).query (encVOLEACTState cfg n certA)))
      (prepare := fun ⟨p, ⟨i, x⟩, s⟩ => (⟨p.replyBound, i, s⟩, x))
      (by realize_ppt [actPartyPort, WordPort.party]))
    (by realize_ppt [encPartyOut])).of_eq fun ⟨_, ⟨_, _⟩, _⟩ => rfl

/-- Guarded, `liftParty`-adapted network-port activation of `voleACTHybrid cfg n` is uniform strict
oracle PPT. -/
private theorem ppt_lifted_onNet {cfg : VOLEACTConfig} {n : ℕ} (certA : AnonCert cfg n)
    (hmax : ComputableInPolyTime cfg.maxCredit encUnary encNat)
    (hctx : ComputableInPolyTime cfg.ctxBound encUnary encUnary)
    {NQ NR : Type} (subR : WordPort NQ NR) :
    IsOraclePPTOn
      (encProd (encPPTParam (n + 1))
        (encProd (actNetPort n).query (encVOLEACTState cfg n certA)))
      (encNetOut certA) fun ⟨p, q, s⟩ =>
        ProbOracleComp.lowerWith (WordInterface.exec (nizkPartyPort n) subR) p.replyBound
          (liftParty (if s.secParam = p.secParam then (voleACTOnNet cfg q).run s
            else pure (.ack, s))) :=
  (liftParty_guarded_ppt subR
    (ea := encProd (encPPTParam (n + 1))
      (encProd (actNetPort n).query (encVOLEACTState cfg n certA)))
    (eb := encNetOut certA) (lim := fun ⟨p, _⟩ => p.replyBound)
    (c := fun ⟨p, _, s⟩ => s.secParam = p.secParam) (dflt := fun ⟨_, _, s⟩ => (ackR n, s))
    (by realize_ppt) (by realize_ppt)
    ((isOraclePPTOn_voleACTOnNet certA hmax hctx).preprocess
      (input := encProd (encPPTParam (n + 1))
        (encProd (actNetPort n).query (encVOLEACTState cfg n certA)))
      (prepare := fun ⟨p, q, s⟩ => (⟨p.replyBound, s⟩, q)) (by realize_ppt))
    (by realize_ppt [encNetOut])).of_eq fun ⟨_, _, _⟩ => rfl

/-- Subroutine-forwarding leg of the right-channel `wordHandle` for `voleACTHybrid` is uniform
strict oracle PPT. -/
private theorem ppt_routedHybrid_wordHandle_sub {cfg : VOLEACTConfig} {n : ℕ}
    (certA : AnonCert cfg n)
    {XQ XR : Type} (subNet : WordPort XQ XR) :
    let subR := WordPort.sum (nizkPartyPort n) subNet
    let outer := Computational.outerNetPort (actPartyPort n) (actNetPort n) (nizkPartyPort n) subNet
    let iI := WordInterface.exec (nizkPartyPort n) subR
    let iE := WordInterface.exec (actPartyPort n) outer
    let decS := voleACTStateDecoder cfg n certA
    let encS := encVOLEACTState cfg n certA
    let encArg := encHandlerCall (encPPTParam (n + 1)) (encFinite iE.Channel) encBits
    IsOraclePPTOn (Operation := iI.Channel) (encProd encArg subR.query) (encProd encBits encBits)
      fun ⟨⟨p, _, st⟩, sq⟩ =>
        (fun w => (outer.reply (.inr (.inr (subR.replyDecoder.decode w))), encS (decS.decode st)))
          <$> (List.take p.replyBound <$>
            ProbOracleComp.query (spec := fun _ : iI.Channel × List Bool => List Bool)
              (Sum.inr (), subR.query sq)) := by
  intro subR outer iI iE decS encS encArg
  have _ := decS.computableInPolyTime
  have _ : ComputableInPolyTime (fun s => encS s) encS encBits := .of_eq fun _ => rfl
  let eMid := encSum (actNetPort n).reply subR.reply
  have hq := IsOraclePPTOn.query_take (op := (Sum.inr () : iI.Channel))
    (input := encProd encArg subR.query)
    (ComputableInPolyTime.snd encArg subR.query).encoding_comp
    (by realize_ppt [encArg, encHandlerCall] :
      ComputableInPolyTime (fun ⟨⟨p, _, _⟩, _⟩ => p.replyBound)
        (encProd encArg subR.query) encUnary)
  let stOf : (PPTParam (n + 1) × (iE.Channel × List Bool) × List Bool) ×
      RoutedNetQ (n + 1) NIZKInput XQ → List Bool :=
    fun ⟨⟨_, _, st⟩, _⟩ => st
  have hrep : ComputableInPolyTime
      (fun x : _ × List Bool =>
        (encSum (actPartyPort n).reply eMid (.inr (.inr (subR.replyDecoder.decode x.2))),
          encS (decS.decode (stOf x.1))))
      (encProd (encProd encArg subR.query) encBits) (encProd encBits encBits) :=
    ((ComputableInPolyTime.sumInr (actPartyPort n).reply eMid).comp
      ((ComputableInPolyTime.sumInr (actNetPort n).reply subR.reply).comp
        (subR.replyDecoder.computableInPolyTime.comp (.snd _ _)))).encoding_comp.prod
      (by realize_ppt [encArg, encHandlerCall, stOf])
  refine (hq.bind_with
    (second := fun a w => pure
      (encSum (actPartyPort n).reply eMid (.inr (.inr (subR.replyDecoder.decode w))),
        encS (decS.decode (stOf a))))
    hrep.isOraclePPTOn).of_eq fun ⟨⟨_, _, _⟩, _⟩ => ?_
  simp only [map_eq_bind_pure_comp, Function.comp_def, stOf]
  rfl

/-- Right-channel (routed-network) `wordHandle` of `routeCorrupt C (hybridWrap (voleACTHybrid))`
is uniform strict oracle PPT. -/
private theorem ppt_routedHybrid_wordHandle_inr {cfg : VOLEACTConfig} {n : ℕ}
    (certA : AnonCert cfg n)
    (hnull : IsPPTOn encUnary encBits cfg.nullifierSample)
    (hmax : ComputableInPolyTime cfg.maxCredit encUnary encNat)
    (hctx : ComputableInPolyTime cfg.ctxBound encUnary encUnary)
    {XQ XR : Type} (subNet : WordPort XQ XR) :
    let subR := WordPort.sum (nizkPartyPort n) subNet
    let outer := Computational.outerNetPort (actPartyPort n) (actNetPort n) (nizkPartyPort n) subNet
    let iI := WordInterface.exec (nizkPartyPort n) subR
    let iE := WordInterface.exec (actPartyPort n) outer
    IsOraclePPTOn (encHandlerCall (encPPTParam (n + 1)) (encFinite iE.Channel) encBits)
      (encProd encBits encBits) fun ⟨p, ⟨_, w⟩, st⟩ =>
        wordHandle (fun κ C => routeCorrupt C (hybridWrap (voleACTHybrid cfg n κ C)))
          iI iE (fun _ _ => WordCodec.ofDecoder (voleACTStateDecoder cfg n certA))
          p (.inr (), w) st := by
  intro subR outer iI iE
  let decS := voleACTStateDecoder cfg n certA
  let encS := encVOLEACTState cfg n certA
  let encArg := encHandlerCall (encPPTParam (n + 1)) (encFinite iE.Channel) encBits
  let eMid := encSum (actNetPort n).reply subR.reply
  have _ := decS.computableInPolyTime
  have _ := outer.queryDecoder.computableInPolyTime
  have _ : ComputableInPolyTime (fun s => encS s) encS encBits := .of_eq fun _ => rfl
  have hRp := IsOraclePPTOn.ite (input := encProd encArg (actPartyPort n).query)
    (condition := fun ⟨⟨p, _, _⟩, ix⟩ => ix.1 ∈ p.corrupted)
    (by realize_ppt [encArg, encHandlerCall, actPartyPort, WordPort.party])
    (((ppt_lifted_onInput certA hnull hmax hctx subR).preprocess
        (input := encProd encArg (actPartyPort n).query)
        (prepare := fun ⟨⟨p, _, st⟩, ix⟩ => (p, ix, decS.decode st))
        (by realize_ppt [encArg, encHandlerCall])).map
      (((ComputableInPolyTime.sumInl (actPartyPort n).reply eMid).comp
        (.fst _ encS)).encoding_comp.prod (ComputableInPolyTime.snd _ encS).encoding_comp))
    (ComputableInPolyTime.isOraclePPTOn
      (f := fun ⟨⟨_, _, st⟩, _⟩ => (outer.reply (.inl none), encS (decS.decode st)))
      (by realize_ppt [encArg, encHandlerCall]))
  have hRo := ((ppt_lifted_onNet certA hmax hctx subR).preprocess
      (input := encProd encArg (actNetPort n).query)
      (prepare := fun ⟨⟨p, _, st⟩, oq⟩ => (p, oq, decS.decode st))
      (by realize_ppt [encArg, encHandlerCall])).map
    (((ComputableInPolyTime.sumInr (actPartyPort n).reply eMid).comp
      ((ComputableInPolyTime.sumInl (actNetPort n).reply subR.reply).comp
        (.fst _ encS))).encoding_comp.prod (ComputableInPolyTime.snd _ encS).encoding_comp)
  have hRs := ppt_routedHybrid_wordHandle_sub certA subNet
  refine ((hRp.sumElimSnd (hRo.sumElimSnd hRs)).preprocess (input := encArg)
    (prepare := fun ⟨p, ⟨ch, w⟩, st⟩ => ((p, (ch, w), st), outer.queryDecoder.decode w))
    (by realize_ppt [encArg, encHandlerCall, outer, Computational.outerNetPort,
      WordPort.sum])).of_eq fun ⟨p, ⟨_, w⟩, st⟩ => ?_
  dsimp only [Function.comp_apply]
  change _ = (fun result => (outer.reply result.1, encS result.2)) <$>
    ProbOracleComp.lowerWith iI p.replyBound
      (((routeCorrupt p.corrupted (hybridWrap (voleACTHybrid cfg n p.secParam p.corrupted))).handle
        (.inr (outer.queryDecoder.decode w))).run (decS.decode st))
  rcases outer.queryDecoder.decode w with ⟨i, x⟩ | oq | sq
  · dsimp only [routeCorrupt, routeNet, hybridWrap, hybridWrapWith, voleACTHybrid, Sum.elim_inl]
    by_cases hi : i ∈ p.corrupted
    · simp only [hi, ↓reduceIte, StateT.run_map, ProbOracleComp.lowerWith_map]
      rw [Functor.map_map]
      rfl
    · simp only [hi, ↓reduceIte, StateT.run_pure, ProbOracleComp.lowerWith_pure]
      rw [map_pure]
  · dsimp only [routeCorrupt, routeNet, hybridWrap, hybridWrapWith, voleACTHybrid, liftParty]
    simp only [StateT.run_map, ProbOracleComp.lowerWith_map, OracleComp.interpret_map]
    dsimp only [StateT.run]
    rw [ProbOracleComp.lowerWith_map, Functor.map_map, Functor.map_map]
    rfl
  · change _ = (fun result => (outer.reply result.1, encS result.2)) <$>
      ProbOracleComp.simulate (iI.lowerQuery p.replyBound)
        ((fun r => (Sum.inr (Sum.inr r), decS.decode st)) <$> ProbOracleComp.query (Sum.inr sq))
    rw [ProbOracleComp.simulate_map, ProbOracleComp.simulate_query, Functor.map_map]
    dsimp only [WordInterface.lowerQuery, iI, WordInterface.exec, WordInterface.sum,
      WordInterface.net]
    rw [Functor.map_map]
    rfl

/-- Uniform strict oracle-PPT certificate for `wordHandle` of
`routeCorrupt C (hybridWrap (voleACTHybrid cfg n κ C))` over any subroutine network port
`subNet`. -/
theorem isOraclePPTOn_routedHybrid_wordHandle {cfg : VOLEACTConfig} {n : ℕ}
    (certA : AnonCert cfg n)
    (hnull : IsPPTOn encUnary encBits cfg.nullifierSample)
    (hmax : ComputableInPolyTime cfg.maxCredit encUnary encNat)
    (hctx : ComputableInPolyTime cfg.ctxBound encUnary encUnary)
    {XQ XR : Type} (subNet : WordPort XQ XR) :
    let iI := WordInterface.exec (nizkPartyPort n) (WordPort.sum (nizkPartyPort n) subNet)
    let iE := WordInterface.exec (actPartyPort n)
      (Computational.outerNetPort (actPartyPort n) (actNetPort n) (nizkPartyPort n) subNet)
    IsOraclePPTOn (encHandlerCall (encPPTParam (n + 1)) (encFinite iE.Channel) encBits)
      (encProd encBits encBits)
      (fun ⟨p, req, st⟩ => wordHandle
        (fun κ C => routeCorrupt C (hybridWrap (voleACTHybrid cfg n κ C)))
        iI iE (fun _ _ => WordCodec.ofDecoder (voleACTStateDecoder cfg n certA)) p req st) := by
  intro iI iE
  let subR := WordPort.sum (nizkPartyPort n) subNet
  let decS := voleACTStateDecoder cfg n certA
  let encS := encVOLEACTState cfg n certA
  let encArg := encHandlerCall (encPPTParam (n + 1)) (encFinite iE.Channel) encBits
  have _ := decS.computableInPolyTime
  have _ := (actPartyPort n).queryDecoder.computableInPolyTime
  have _ : ComputableInPolyTime (fun s => encS s) encS encBits := .of_eq fun _ => rfl
  have _ : ComputableInPolyTime (fun r => (actPartyPort n).reply r) (actPartyPort n).reply
      encBits := .of_eq fun _ => rfl
  have hL : IsOraclePPTOn encArg (encProd encBits encBits) fun ⟨p, ⟨_, w⟩, st⟩ =>
      wordHandle (fun κ C => routeCorrupt C (hybridWrap (voleACTHybrid cfg n κ C)))
        iI iE (fun _ _ => WordCodec.ofDecoder decS) p (.inl (), w) st :=
    (IsOraclePPTOn.ite (input := encArg)
      (condition := fun ⟨p, ⟨_, w⟩, _⟩ => ((actPartyPort n).queryDecoder.decode w).1 ∈ p.corrupted)
      (by realize_ppt [encArg, encHandlerCall, actPartyPort, WordPort.party])
      (ComputableInPolyTime.isOraclePPTOn (f := fun ⟨_, _, st⟩ =>
        ((actPartyPort n).reply none, encS (decS.decode st)))
        (by realize_ppt [encArg, encHandlerCall]))
      (((ppt_lifted_onInput certA hnull hmax hctx subR).preprocess
          (prepare := fun ⟨p, ⟨_, w⟩, st⟩ =>
            (p, (actPartyPort n).queryDecoder.decode w, decS.decode st))
          (by realize_ppt [encArg, encHandlerCall])).map
        (f := fun r => ((actPartyPort n).reply r.1, encS r.2))
        (by realize_ppt [encPartyOut]))).of_eq fun ⟨p, ⟨_, w⟩, st⟩ => by
      dsimp only [wordHandle, iE, WordInterface.exec, WordInterface.sum, WordInterface.net,
        routeCorrupt, hybridWrap, hybridWrapWith, voleACTHybrid, WordCodec.ofDecoder,
        Function.comp_apply]
      split_ifs with hi hsec
      · simp only [StateT.run_pure, ProbOracleComp.lowerWith_pure, map_pure]
        rfl
      · simp only [StateT.run, hsec, ↓reduceIte]
        rfl
      · simp only [StateT.run, hsec, ↓reduceIte]
        rfl
  refine (IsOraclePPTOn.finite_cases (tagEncoding := encFinite iE.Channel)
    (tag := fun ⟨_, req, _⟩ => req.1)
    (branch := fun ch ⟨p, ⟨_, w⟩, st⟩ =>
      wordHandle (fun κ C => routeCorrupt C (hybridWrap (voleACTHybrid cfg n κ C)))
        iI iE (fun _ _ => WordCodec.ofDecoder decS) p (ch, w) st)
    (by realize_ppt [encHandlerCall])
    (fun ch => match ch with
      | .inl () => hL
      | .inr () => ppt_routedHybrid_wordHandle_inr certA hnull hmax hctx subNet)).of_eq
    fun ⟨_, ⟨_, _⟩, _⟩ => rfl

end

end Cslib.Crypto.Protocols.UC.VOLEACT.Internal
