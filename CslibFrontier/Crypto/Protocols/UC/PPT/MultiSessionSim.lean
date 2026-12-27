/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.MultiSessionPorts
public import CslibFrontier.Crypto.Protocols.UC.PPT.HetMultiSession
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.DPi
import CslibFrontier.Crypto.Protocols.UC.PPT.SteadyComposition
import CslibFrontier.Languages.Probabilistic.QueryCount.Scale
import CslibFrontier.Languages.Probabilistic.QueryCount.StateT
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Strict-PPT composition and simulator transport for homogeneous `MultiNetQ`

Proves strict-PPT, request-cost, and steadiness closure for `composeFamily` and `multiHybridSim`
over the canonical computable untagged word port `WordPort.multiNet` (publicly imported from
`MultiSessionPorts.lean`) for homogeneous `m`-session composed networks `MultiNetQ m NetQ SubQ`
and untagged `NetR ⊕ SubR` replies, for every fixed `m : ℕ` (including `m = 0`).

## Main results

* `Cslib.Crypto.Protocols.UC.composeFamily_isPPT_of_steady`: composing a steady, cost-bounded
  `MultiHybridProtocol` with any family of strict-PPT subroutine protocols yields a strict-PPT
  protocol over `WordPort.multiNet`.
* `Cslib.Crypto.Protocols.UC.Adversary.IsPPT.multiHybridSim`: `multiHybridSim` preserves
  `Adversary.IsPPT` over `WordPort.multiNet` for every fixed `m : ℕ` (including `m = 0`).
* `Cslib.Crypto.Protocols.UC.isCostBounded_liftPkgMultiSubNet`: request-cost scaling for
  `liftPkgMultiSubNet` under a per-query multiplicative encoding bound.
* `Cslib.Crypto.Protocols.UC.AdversaryRequestCostBounded.multiHybridSim`: `multiHybridSim` preserves
  `AdversaryRequestCostBounded` over `WordPort.multiNet` for every fixed `m : ℕ`.
* `Cslib.Crypto.Protocols.UC.SteadyAdversaryAdmissible.multiHybridSim`: `multiHybridSim` preserves
  `SteadyAdversaryAdmissible` over `WordPort.multiNet` for every fixed `m : ℕ`.

These are original library constructions for strict PPT in this library's static-corruption,
pull-based word-port UC model; both `m` and `n` are fixed constants, not functions of the security
parameter.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Probability Turing.MultiTapeTM

/-! ### 1. Steady composition for `composeFamily` -/

/-- Composing a steady, request-cost-bounded `MultiHybridProtocol` `ρ` with any family of uniform
strict-PPT subroutine protocols `π : Fin m → Protocol n ...` yields a uniform strict-PPT protocol
`composeFamily ρ π` over `WordPort.multiNet`, without requiring `StepPolyBounded` on `π`. -/
theorem composeFamily_isPPT_of_steady
    {m n : ℕ} {In Out NetQ NetR SubIn SubOut NQ NR : Type}
    {ρ : MultiHybridProtocol m n In Out NetQ NetR SubIn SubOut}
    {π : Fin m → Protocol n SubIn SubOut NQ NR}
    {party : WordPort (Fin n × In) (Option Out)} {net : WordPort NetQ NetR}
    {subParty : WordPort (Fin n × SubIn) (Option SubOut)} {subNet : WordPort NQ NR}
    (cert : PPTCertificate ρ (hetMultiPartyInterface fun _ : Fin m => subParty)
      (WordInterface.protocol party net))
    (hsteady : ∀ p b w, cert.growth ⟨p.secParam, b, p.corrupted⟩ w ≤ cert.growth p w)
    (budget : PPTParam n → List Bool → ℕ)
    (hbudget : ComputableInPolyTime (fun x : PPTParam n × List Bool => budget x.1 x.2)
      (encProd (encPPTParam n) encBits) encUnary)
    (hsends : ∀ p (req : (WordInterface.protocol party net).Channel × List Bool) s,
      OracleComp.IsCostBounded (hetMultiPartyInterface fun _ : Fin m => subParty).requestCost
        (((ρ p.secParam p.corrupted).handle
          ((WordInterface.protocol party net).decodeQuery req.1 req.2)).run s)
        (budget p req.2))
    (hparty : ComputableInPolyTime (fun w => (subParty.queryDecoder.decode w).1)
      encBits (encFinite (Fin n)))
    (hπ : ∀ j : Fin m, (π j).IsPPT subParty subNet) :
    (composeFamily ρ π).IsPPT party (WordPort.multiNet m net (subParty.sum subNet)) := by
  let subR := subParty.sum subNet
  let outerNet := WordPort.multiNet m net subR
  let a := multiHybridWrapCert subR outerNet cert (fun _ => rfl) (fun _ => rfl)
    (WordPort.multiNet_decode m net subR)
  have haSteady : ∀ p b w, a.growth ⟨p.secParam, b, p.corrupted⟩ w ≤ a.growth p w := by
    intro p b w
    have hg := multiHybridWrapCert_growth subR outerNet cert (fun _ => rfl) (fun _ => rfl)
      (WordPort.multiNet_decode m net subR)
    exact (hg ⟨p.secParam, b, p.corrupted⟩ w).le.trans
      ((Nat.add_le_add (hsteady p b w) (hsteady p b w.tail)).trans (hg p w).symm.le)
  let d : ∀ j : Fin m, PPTCertificate (fun κ C => UC.corruptRouter C (π j κ C))
      WordInterface.empty (WordInterface.exec subParty subR) :=
    fun j => Classical.choice ((hπ j).corruptRouter hparty)
  let wBudget (p : PPTParam n) (w : List Bool) : ℕ :=
    budget p w + budget p w.tail +
      ((subR.query (subR.queryDecoder.decode (dropDelimited w.tail))).length + 1)
  have hwBudget : ComputableInPolyTime (fun x : PPTParam n × List Bool => wBudget x.1 x.2)
      (encProd (encPPTParam n) encBits) encUnary := by
    have hsub := subR.queryDecoder.computableInPolyTime.encoding_comp
    have hbt := hbudget.comp ((ComputableInPolyTime.fst (encPPTParam n) encBits).prod
      (ComputableInPolyTime.bitsTail.comp (ComputableInPolyTime.snd (encPPTParam n) encBits)))
    realize_ppt [wBudget]
  refine a.isPPT_comp_of_steady_cost ⟨parFinDepCert d⟩ haSteady wBudget hwBudget fun p req s => ?_
  refine isCostBounded_multiHybridWrap_handle party subParty subR outerNet _ (wBudget p req.2)
    req s (fun _ => (hsends p (.inl (), req.2) s).mono (by
      dsimp only [wBudget]
      omega))
    (fun nq _ hq => ?_) (fun j sq _ hq => ?_)
  · rw [WordPort.multiNet_decode] at hq
    have hnq : nq = net.queryDecoder.decode req.2.tail := by
      split_ifs at hq <;> cases hq <;> rfl
    subst hnq
    exact (hsends p (.inr (), req.2.tail) s).mono (by
      dsimp only [wBudget]
      omega)
  · rw [WordPort.multiNet_decode] at hq
    have hsq : sq = subR.queryDecoder.decode (dropDelimited req.2.tail) := by
      split_ifs at hq
      cases hq
      rfl
    subst hsq
    dsimp only [wBudget]
    omega

/-! ### 2. Strict-PPT closure for `multiHybridSim` -/

section MultiHybridSim

variable {m n : ℕ} {In Out NetQ NetR SubIn SubOut NQ₁ NR₁ NQ₂ NR₂ : Type}

/-- `WordInterface.PortMap` embedding session `j`'s routed network port into the composed outer
routed network port `party.sum (WordPort.multiNet m raw (sub.sum subNet))`. -/
private def multiSubNetPortMap {NQ NR : Type}
    (party : WordPort (Fin n × In) (Option Out)) (raw : WordPort NetQ NetR)
    (sub : WordPort (Fin n × SubIn) (Option SubOut)) (subNet : WordPort NQ NR) (j : Fin m) :
    WordInterface.PortMap (WordInterface.net (WordPort.sum sub subNet))
      (WordInterface.net
        (WordPort.sum party (WordPort.multiNet m raw (WordPort.sum sub subNet)))) where
  queryMap q := .inr (.sub j q)
  replyBack _ r := pkgSubReply (multiReplyPkg m SubOut NR) j r
  channelMap _ := ()
  wordMap _ w := true :: true :: (delimit (encFinEnum (Fin m) j) ++ w)
  replyMap := (subNetPortMap party raw sub subNet).replyMap
  channelMap_channel _ := rfl
  wordMap_request _ := rfl
  decodeReply_replyMap q w := by
    refine ((subNetPortMap party raw sub subNet).decodeReply_replyMap q w).trans ?_
    rcases w with _ | ⟨_ | _, _ | ⟨_ | _, _⟩⟩ <;> rfl
  wordMap_poly := by
    have : ComputableInPolyTime (fun _ : Unit × List Bool => delimit (encFinEnum (Fin m) j))
        (encProd (encFinite Unit) encBits) encBits := .const _
    realize_ppt
  replyMap_poly := (subNetPortMap party raw sub subNet).replyMap_poly

private theorem adapt_multiSubNetPortMap {NQ NR α : Type}
    (party : WordPort (Fin n × In) (Option Out)) (raw : WordPort NetQ NetR)
    (sub : WordPort (Fin n × SubIn) (Option SubOut)) (subNet : WordPort NQ NR) (j : Fin m)
    (prog : ProbOracleComp (netSpec (RoutedNetQ n SubIn NQ) (RoutedNetR SubOut NR)) α) :
    (multiSubNetPortMap party raw sub subNet j).adapt prog =
      liftPkgMultiSubNet (In := In) (Out := Out) (NetQ := NetQ) (NetR := NetR)
        (multiReplyPkg m SubOut NR) j prog := by
  rw [WordInterface.PortMap.adapt, liftPkgMultiSubNet, ProbOracleComp.simulate,
    OracleComp.substitute_eq_interpret]
  exact congrArg (OracleComp.interpret · prog) (funext fun | .inl _ => rfl | .inr _ => rfl)

/-- Word-level pass-through computation for outer party and outer network queries. -/
private def multiPassComp (party : WordPort (Fin n × In) (Option Out))
    (raw : WordPort NetQ NetR) (sub : WordPort (Fin n × SubIn) (Option SubOut))
    (subNet₂ : WordPort NQ₂ NR₂)
    {S : (j : Fin m) → Adversary n (RoutedNetQ n SubIn NQ₁) (RoutedNetR SubOut NR₁)
      (RoutedNetQ n SubIn NQ₂) (RoutedNetR SubOut NR₂)}
    {subNet₁ : WordPort NQ₁ NR₁}
    (d : ∀ j : Fin m, PPTCertificate (S j) (WordInterface.net (WordPort.sum sub subNet₂))
      (WordInterface.net (WordPort.sum sub subNet₁)))
    (call : WordCodec.Call n Unit) : FunctionOracleComp Unit (List Bool × List Bool) :=
  let net₂ := WordPort.sum party (WordPort.multiNet m raw (WordPort.sum sub subNet₂))
  let c := finPiCodec fun k => (d k).codec call.param.secParam call.param.corrupted
  let q := net₂.queryDecoder.decode (passQueryWord party raw call.request.payload)
  (fun u => (outerReplyWord party raw u, c.enc (c.decode call.stateWord))) <$>
    (net₂.reply <$> ProbOracleComp.lowerWith (WordInterface.net net₂) call.param.replyBound
      (ProbOracleComp.query q))

/-- Word-level subroutine-session computation for session `j : Fin m`. -/
private def multiSubComp (party : WordPort (Fin n × In) (Option Out))
    (raw : WordPort NetQ NetR) (sub : WordPort (Fin n × SubIn) (Option SubOut))
    (subNet₁ : WordPort NQ₁ NR₁) (subNet₂ : WordPort NQ₂ NR₂)
    {S : (j : Fin m) → Adversary n (RoutedNetQ n SubIn NQ₁) (RoutedNetR SubOut NR₁)
      (RoutedNetQ n SubIn NQ₂) (RoutedNetR SubOut NR₂)}
    (d : ∀ j : Fin m, PPTCertificate (S j) (WordInterface.net (WordPort.sum sub subNet₂))
      (WordInterface.net (WordPort.sum sub subNet₁)))
    (j : Fin m) (call : WordCodec.Call n Unit) :
    FunctionOracleComp Unit (List Bool × List Bool) :=
  let sub₁ := WordPort.sum sub subNet₁
  let net₂ := WordPort.sum party (WordPort.multiNet m raw (WordPort.sum sub subNet₂))
  let p := call.param
  let cj := (d j).codec p.secParam p.corrupted
  let sj := cj.decode ((Decoder.finFn m Decoder.bits).decode call.stateWord j)
  let qj := sub₁.queryDecoder.decode (dropDelimited call.request.payload.tail.tail)
  (fun res : List Bool × List Bool =>
      (true :: true :: res.1,
        finPiUpdateWord (fun k => (d k).codec p.secParam p.corrupted) j call.stateWord res.2)) <$>
    ((fun out => (sub₁.reply out.1, cj.enc out.2)) <$>
      ProbOracleComp.lowerWith (WordInterface.net net₂) p.replyBound
        ((multiSubNetPortMap party raw sub subNet₂ j).adapt
          (((S j p.secParam p.corrupted).handle qj).run sj)))

private theorem multiSubStep (party : WordPort (Fin n × In) (Option Out))
    (raw : WordPort NetQ NetR) (sub : WordPort (Fin n × SubIn) (Option SubOut))
    (subNet₁ : WordPort NQ₁ NR₁) (subNet₂ : WordPort NQ₂ NR₂)
    {S : (j : Fin m) → Adversary n (RoutedNetQ n SubIn NQ₁) (RoutedNetR SubOut NR₁)
      (RoutedNetQ n SubIn NQ₂) (RoutedNetR SubOut NR₂)}
    (d : ∀ j : Fin m, PPTCertificate (S j) (WordInterface.net (WordPort.sum sub subNet₂))
      (WordInterface.net (WordPort.sum sub subNet₁)))
    (j : Fin m) :
    let sub₁ := WordPort.sum sub subNet₁
    let net₂ := WordPort.sum party (WordPort.multiNet m raw (WordPort.sum sub subNet₂))
    let c₀ := ((WordPort.sum sub subNet₂).reply (.inl none)).length
    CertifiedStep (d j) (WordInterface.net net₂) (chOut := Unit)
      (fun p w => (d j).growth (p.withCap (p.replyBound + c₀)) (dropDelimited w.tail.tail))
      (fun p _ w state =>
        (fun out => (sub₁.reply out.1, ((d j).codec p.secParam p.corrupted).enc out.2)) <$>
          ProbOracleComp.lowerWith (WordInterface.net net₂) p.replyBound
            ((multiSubNetPortMap party raw sub subNet₂ j).adapt
              (((S j p.secParam p.corrupted).handle
                (sub₁.queryDecoder.decode (dropDelimited w.tail.tail))).run
                (((d j).codec p.secParam p.corrupted).decode state)))) :=
  CertifiedStep.adapt (chOut := Unit) (d j) (multiSubNetPortMap party raw sub subNet₂ j)
    (fun p => p.withCap (p.replyBound + ((WordPort.sum sub subNet₂).reply (.inl none)).length))
    (by realize_ppt [PPTParam.withCap]) (fun _ => rfl) (fun _ => rfl)
    (fun p => subNetPortMap_reply_fit party raw sub subNet₂ p.replyBound)
    () (fun w => dropDelimited w.tail.tail) (by realize_ppt) fun _ _ => le_rfl

private theorem multiPassComp_eq (party : WordPort (Fin n × In) (Option Out))
    (raw : WordPort NetQ NetR) (sub : WordPort (Fin n × SubIn) (Option SubOut))
    (subNet₁ : WordPort NQ₁ NR₁) (subNet₂ : WordPort NQ₂ NR₂)
    {S : (j : Fin m) → Adversary n (RoutedNetQ n SubIn NQ₁) (RoutedNetR SubOut NR₁)
      (RoutedNetQ n SubIn NQ₂) (RoutedNetR SubOut NR₂)}
    (d : ∀ j : Fin m, PPTCertificate (S j) (WordInterface.net (WordPort.sum sub subNet₂))
      (WordInterface.net (WordPort.sum sub subNet₁)))
    (p : PPTParam n) (w sw : List Bool)
    (hnot : ¬ (w.headD false = true ∧ w.tail.headD false = true ∧ 0 < m)) :
    let net₁ := WordPort.sum party (WordPort.multiNet m raw (WordPort.sum sub subNet₁))
    let net₂ := WordPort.sum party (WordPort.multiNet m raw (WordPort.sum sub subNet₂))
    multiPassComp party raw sub subNet₂ d ⟨p, ⟨(), w⟩, sw⟩ =
      wordHandle (UC.multiHybridSim (In := In) (Out := Out) (NetQ := NetQ) (NetR := NetR) S)
        (WordInterface.net net₂) (WordInterface.net net₁)
        (fun κ C => finPiCodec fun k => (d k).codec κ C) p ((), w) sw := by
  intro net₁ net₂
  let c := finPiCodec fun k => (d k).codec p.secParam p.corrupted
  let s := c.decode sw
  have hq : ∃ q₂, passQueryWord party raw w = net₂.query q₂ ∧
      ((UC.multiHybridSim (In := In) (Out := Out) (NetQ := NetQ) (NetR := NetR)
        S p.secParam p.corrupted).handle (net₁.queryDecoder.decode w)).run s =
      (fun r => (outerReply r, s)) <$> ProbOracleComp.query q₂ := by
    rcases w with _ | ⟨_ | _, t⟩
    · exact ⟨.inl _, rfl, StateT.run_lift_map _ _ s⟩
    · exact ⟨.inl _, rfl, StateT.run_lift_map _ _ s⟩
    · refine ⟨.inr (.outer (raw.queryDecoder.decode t.tail)), rfl, ?_⟩
      have hdec : net₁.queryDecoder.decode (true :: t) =
          .inr (.outer (raw.queryDecoder.decode t.tail)) := by
        change Sum.inr ((WordPort.multiNet m raw _).queryDecoder.decode t) = _
        rw [WordPort.multiNet_decode]
        split_ifs with ht hm <;> first | rfl | exact absurd ⟨rfl, ht, hm⟩ hnot
      rw [hdec]
      exact StateT.run_lift_map _ _ s
  obtain ⟨q₂, hq₂, hh⟩ := hq
  dsimp only [multiPassComp, wordHandle]
  have hq1 : (WordInterface.net net₁).decodeQuery () w = net₁.queryDecoder.decode w := rfl
  rw [hq₂, net₂.queryDecoder.decode_enc, hq1, hh]
  let fR : RoutedNetR Out (NetR ⊕ RoutedNetR SubOut NR₁) ×
      ((j : Fin m) → (S j p.secParam p.corrupted).State) → List Bool × List Bool :=
    fun result => (net₁.reply result.1, c.enc result.2)
  refine (Functor.map_map _ _ _).trans (Eq.trans ?_
    (congrArg (fR <$> ·) (ProbOracleComp.lowerWith_map (WordInterface.net net₂) p.replyBound
      (fun r => (outerReply (OuterR₁ := RoutedNetR SubOut NR₁) r, s))
      (ProbOracleComp.query q₂)).symm))
  refine Eq.trans ?_ (Functor.map_map _ _ _).symm
  refine congrArg (· <$> _) (funext fun r => Prod.ext ?_ rfl)
  exact (outerReplyWord_eq party raw sub subNet₁ subNet₂ (net₂.reply r)).trans
    (congrArg (fun x => net₁.reply (outerReply x)) (net₂.replyDecoder.decode_enc r))

private theorem multiSubComp_eq (hm : 0 < m)
    (party : WordPort (Fin n × In) (Option Out)) (raw : WordPort NetQ NetR)
    (sub : WordPort (Fin n × SubIn) (Option SubOut))
    (subNet₁ : WordPort NQ₁ NR₁) (subNet₂ : WordPort NQ₂ NR₂)
    {S : (j : Fin m) → Adversary n (RoutedNetQ n SubIn NQ₁) (RoutedNetR SubOut NR₁)
      (RoutedNetQ n SubIn NQ₂) (RoutedNetR SubOut NR₂)}
    (d : ∀ j : Fin m, PPTCertificate (S j) (WordInterface.net (WordPort.sum sub subNet₂))
      (WordInterface.net (WordPort.sum sub subNet₁)))
    (p : PPTParam n) (u sw : List Bool) :
    let _ : NeZero m := ⟨Nat.ne_of_gt hm⟩
    let j := (WordPort.finDecoder m).decode (undelimit u)
    let net₁ := WordPort.sum party (WordPort.multiNet m raw (WordPort.sum sub subNet₁))
    let net₂ := WordPort.sum party (WordPort.multiNet m raw (WordPort.sum sub subNet₂))
    multiSubComp party raw sub subNet₁ subNet₂ d j ⟨p, ⟨(), true :: true :: u⟩, sw⟩ =
      wordHandle (UC.multiHybridSim (In := In) (Out := Out) (NetQ := NetQ) (NetR := NetR) S)
        (WordInterface.net net₂) (WordInterface.net net₁)
        (fun κ C => finPiCodec fun k => (d k).codec κ C) p ((), true :: true :: u) sw := by
  intro _ j net₁ net₂
  have : NeZero m := ⟨Nat.ne_of_gt hm⟩
  have hdec : net₁.queryDecoder.decode (true :: true :: u) =
      .inr (.sub j ((WordPort.sum sub subNet₁).queryDecoder.decode (dropDelimited u))) := by
    change Sum.inr ((WordPort.multiNet m raw _).queryDecoder.decode (true :: u)) = _
    simp [WordPort.multiNet_decode, hm, j]
  dsimp only [multiSubComp, wordHandle, WordInterface.net]
  rw [hdec]
  dsimp only [UC.multiHybridSim, pkgMultiHybridSim, pkgMultiHybridSimMachine,
    StateT.run, List.tail_cons]
  rw [← adapt_multiSubNetPortMap party raw sub subNet₂ j, WordInterface.PortMap.adapt,
    ProbOracleComp.simulate_map, ProbOracleComp.lowerWith_map, Functor.map_map, Functor.map_map]
  exact congrArg (· <$> _) (funext fun out =>
    Prod.ext rfl (finPiUpdateWord_eq (fun k => (d k).codec p.secParam p.corrupted) j sw out.2))

private theorem multiHybridSim_handle_ppt
    (party : WordPort (Fin n × In) (Option Out)) (raw : WordPort NetQ NetR)
    (sub : WordPort (Fin n × SubIn) (Option SubOut))
    (subNet₁ : WordPort NQ₁ NR₁) (subNet₂ : WordPort NQ₂ NR₂)
    {S : (j : Fin m) → Adversary n (RoutedNetQ n SubIn NQ₁) (RoutedNetR SubOut NR₁)
      (RoutedNetQ n SubIn NQ₂) (RoutedNetR SubOut NR₂)}
    (d : ∀ j : Fin m, PPTCertificate (S j) (WordInterface.net (WordPort.sum sub subNet₂))
      (WordInterface.net (WordPort.sum sub subNet₁))) :
    let net₁ := WordPort.sum party (WordPort.multiNet m raw (WordPort.sum sub subNet₁))
    let net₂ := WordPort.sum party (WordPort.multiNet m raw (WordPort.sum sub subNet₂))
    IsOraclePPTOn (encHandlerCall (encPPTParam n) (encFinite Unit) encBits)
      (encProd encBits encBits)
      (fun x => wordHandle
        (UC.multiHybridSim (In := In) (Out := Out) (NetQ := NetQ) (NetR := NetR) S)
        (WordInterface.net net₂) (WordInterface.net net₁)
        (fun κ C => finPiCodec fun k => (d k).codec κ C) x.1 x.2.1 x.2.2) := by
  intro net₁ net₂
  let eC := WordCodec.callEnc (ch := Unit) n
  have := WordCodec.call_param_pt (n := n) (ch := Unit)
  have := WordCodec.call_pay_pt (n := n) (ch := Unit)
  have := WordCodec.call_sw_pt (n := n) (ch := Unit)
  have := computable_passQueryWord party raw
  have := computable_outerReplyWord party raw
  have := computable_finPiCodec_normalize
    (fun k (p : PPTParam n) => (d k).codec p.secParam p.corrupted) fun k => (d k).normalize
  have hpass : IsOraclePPTOn (Operation := Unit) eC (encProd encBits encBits)
      (multiPassComp party raw sub subNet₂ d) :=
    ((WordInterface.net net₂).isOraclePPTOn_lowerWith_decodeQuery (input := eC)
      (ch := fun _ => ()) (word := fun c => passQueryWord party raw c.request.payload)
      (limit := fun c => c.param.replyBound)
      (.const ()) (by realize_ppt) (by realize_ppt)).map_with (by realize_ppt)
  by_cases hm : 0 < m
  · have : NeZero m := ⟨Nat.ne_of_gt hm⟩
    have := (WordPort.finDecoder m).computableInPolyTime
    have := (Decoder.finFn m Decoder.bits).computableInPolyTime
    have hsub := IsOraclePPTOn.finite_cases (input := eC) (output := encProd encBits encBits)
      (tagEncoding := encFinEnum (Fin m))
      (tag := fun c : WordCodec.Call n Unit =>
        (WordPort.finDecoder m).decode (undelimit c.request.payload.tail.tail))
      (by realize_ppt)
      (branch := multiSubComp party raw sub subNet₁ subNet₂ d) fun j => by
        have := computable_finPiUpdateWord
          (fun k (p : PPTParam n) => (d k).codec p.secParam p.corrupted)
          (fun k => (d k).normalize) j
        exact ((multiSubStep party raw sub subNet₁ subNet₂ d j).ppt.preprocess
          (prepare := fun c : WordCodec.Call n Unit =>
            (c.param, ((), c.request.payload),
              (Decoder.finFn m Decoder.bits).decode c.stateWord j))
          (by realize_ppt)).map_with (by realize_ppt)
    have hcall := IsOraclePPTOn.cond (condition := fun c : WordCodec.Call n Unit =>
      c.request.payload.headD false && c.request.payload.tail.headD false)
      (by realize_ppt) hsub hpass
    refine (hcall.preprocess (WordCodec.callEnc_of_handler n)).of_eq fun ⟨p, ⟨⟨⟩, w⟩, sw⟩ => ?_
    rcases w with _ | ⟨_ | _, _ | ⟨_ | _, u⟩⟩
    case cons.true.cons.true => exact multiSubComp_eq hm party raw sub subNet₁ subNet₂ d p u sw
    all_goals exact multiPassComp_eq party raw sub subNet₁ subNet₂ d p _ sw (by simp)
  · exact (hpass.preprocess (WordCodec.callEnc_of_handler n)).of_eq fun ⟨p, ⟨⟨⟩, w⟩, sw⟩ =>
      multiPassComp_eq party raw sub subNet₁ subNet₂ d p w sw fun h => hm h.2.2

private theorem multiHybridSim_preserve
    (party : WordPort (Fin n × In) (Option Out)) (raw : WordPort NetQ NetR)
    (sub : WordPort (Fin n × SubIn) (Option SubOut))
    (subNet₁ : WordPort NQ₁ NR₁) (subNet₂ : WordPort NQ₂ NR₂)
    {S : (j : Fin m) → Adversary n (RoutedNetQ n SubIn NQ₁) (RoutedNetR SubOut NR₁)
      (RoutedNetQ n SubIn NQ₂) (RoutedNetR SubOut NR₂)}
    (d : ∀ j : Fin m, PPTCertificate (S j) (WordInterface.net (WordPort.sum sub subNet₂))
      (WordInterface.net (WordPort.sum sub subNet₁)))
    (p : PPTParam n) (w : List Bool)
    (s : (j : Fin m) → (S j p.secParam p.corrupted).State) (res : List Bool × List Bool)
    (hres : res ∈ OracleComp.support (wordHandle
      (UC.multiHybridSim (In := In) (Out := Out) (NetQ := NetQ) (NetR := NetR) S)
      (WordInterface.net (WordPort.sum party (WordPort.multiNet m raw (WordPort.sum sub subNet₂))))
      (WordInterface.net (WordPort.sum party (WordPort.multiNet m raw (WordPort.sum sub subNet₁))))
      (fun κ C => finPiCodec fun k => (d k).codec κ C) p ((), w)
      ((finPiCodec fun k => (d k).codec p.secParam p.corrupted).enc s))) :
    let c₀ := ((WordPort.sum sub subNet₂).reply (.inl none)).length
    res.2.length ≤
      ((finPiCodec fun k => (d k).codec p.secParam p.corrupted).enc s).length +
        2 * ∑ j : Fin m, (d j).growth (p.withCap (p.replyBound + c₀))
          (dropDelimited w.tail.tail) := by
  intro c₀
  let c := fun k => (d k).codec p.secParam p.corrupted
  by_cases hsub : w.headD false = true ∧ w.tail.headD false = true ∧ 0 < m
  · rcases w with _ | ⟨_ | _, _ | ⟨_ | _, u⟩⟩
    case cons.true.cons.true =>
      have : NeZero m := ⟨Nat.ne_of_gt hsub.2.2⟩
      let j := (WordPort.finDecoder m).decode (undelimit u)
      rw [← multiSubComp_eq hsub.2.2 party raw sub subNet₁ subNet₂ d p u] at hres
      supp_cases hres [multiSubComp, WordInterface.net] with ⟨_, ⟨⟨rj, sj'⟩, hmem, rfl⟩, rfl⟩
      have hdec :
          (Decoder.finFn m Decoder.bits).decode ((finPiCodec c).enc s) j = (c j).enc (s j) :=
        congrFun ((Decoder.finFn m Decoder.bits).decode_enc _) j
      rw [hdec] at hmem
      have hp := (multiSubStep party raw sub subNet₁ subNet₂ d j).preserve p () (true :: true :: u)
        (s j) _ (OracleComp.mem_supportWith_map_iff.mpr ⟨(rj, sj'), hmem, rfl⟩)
      dsimp only [List.tail_cons]
      rw [finPiUpdateWord_eq c j _ sj', (finPiCodec c).decode_enc s]
      exact (length_finPiCodec_update_le c s j sj' hp).trans (Nat.add_le_add_left
        (Nat.mul_le_mul_left 2 (Finset.single_le_sum
          (f := fun k : Fin m => (d k).growth (p.withCap (p.replyBound + c₀)) (dropDelimited u))
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ j))) _)
    all_goals simp at hsub
  · rw [← multiPassComp_eq party raw sub subNet₁ subNet₂ d p w _ hsub] at hres
    obtain ⟨_, _, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hres
    simpa only [WordCodec.decode_enc] using Nat.le_add_right _ _

private noncomputable def multiHybridSimCert
    (party : WordPort (Fin n × In) (Option Out)) (raw : WordPort NetQ NetR)
    (sub : WordPort (Fin n × SubIn) (Option SubOut))
    (subNet₁ : WordPort NQ₁ NR₁) (subNet₂ : WordPort NQ₂ NR₂)
    {S : (j : Fin m) → Adversary n (RoutedNetQ n SubIn NQ₁) (RoutedNetR SubOut NR₁)
      (RoutedNetQ n SubIn NQ₂) (RoutedNetR SubOut NR₂)}
    (d : ∀ j : Fin m, PPTCertificate (S j) (WordInterface.net (WordPort.sum sub subNet₂))
      (WordInterface.net (WordPort.sum sub subNet₁))) :
    PPTCertificate (UC.multiHybridSim (In := In) (Out := Out) (NetQ := NetQ) (NetR := NetR) S)
      (WordInterface.net (WordPort.sum party (WordPort.multiNet m raw (WordPort.sum sub subNet₂))))
      (WordInterface.net
        (WordPort.sum party (WordPort.multiNet m raw (WordPort.sum sub subNet₁)))) where
  codec κ C := finPiCodec fun k => (d k).codec κ C
  init := isPPTOn_finPiCodec_init (fun k (p : PPTParam n) => (S k p.secParam p.corrupted).init)
    (fun k (p : PPTParam n) => (d k).codec p.secParam p.corrupted) fun k => (d k).init
  handle := multiHybridSim_handle_ppt party raw sub subNet₁ subNet₂ d
  normalize := computable_finPiCodec_normalize
    (fun k (p : PPTParam n) => (d k).codec p.secParam p.corrupted) fun k => (d k).normalize
  growth p w := 2 * ∑ j : Fin m,
    (d j).growth (p.withCap (p.replyBound + ((WordPort.sum sub subNet₂).reply (.inl none)).length))
      (dropDelimited w.tail.tail)
  growth_poly := by
    have hprep : ComputableInPolyTime
        (fun x : PPTParam n × List Bool =>
          (x.1.withCap (x.1.replyBound + ((WordPort.sum sub subNet₂).reply (.inl none)).length),
            dropDelimited x.2.tail.tail))
        (encProd (encPPTParam n) encBits) (encProd (encPPTParam n) encBits) := by
      realize_ppt [PPTParam.withCap]
    exact (PolyBounded.const 2).mul
      (PolyBounded.sum Finset.univ fun j _ => (d j).growth_poly.comp hprep.polyBounded_length)
  preserve := fun p ⟨⟨⟩, w⟩ => multiHybridSim_preserve party raw sub subNet₁ subNet₂ d p w

/-- `multiHybridSim` preserves uniform strict-PPT simulators over `WordPort.multiNet` for every
fixed session count `m : ℕ` (including `m = 0`) and party count `n : ℕ`. -/
theorem Adversary.IsPPT.multiHybridSim
    (party : WordPort (Fin n × In) (Option Out)) (raw : WordPort NetQ NetR)
    {sub : WordPort (Fin n × SubIn) (Option SubOut)}
    {subNet₁ : WordPort NQ₁ NR₁} {subNet₂ : WordPort NQ₂ NR₂}
    {S : (j : Fin m) → Adversary n (RoutedNetQ n SubIn NQ₁) (RoutedNetR SubOut NR₁)
      (RoutedNetQ n SubIn NQ₂) (RoutedNetR SubOut NR₂)}
    (hS : ∀ j : Fin m, (S j).IsPPT (WordPort.sum sub subNet₂) (WordPort.sum sub subNet₁)) :
    (UC.multiHybridSim (In := In) (Out := Out) (NetQ := NetQ) (NetR := NetR) S).IsPPT
      (WordPort.sum party (WordPort.multiNet m raw (WordPort.sum sub subNet₂)))
      (WordPort.sum party (WordPort.multiNet m raw (WordPort.sum sub subNet₁))) :=
  ⟨multiHybridSimCert party raw sub subNet₁ subNet₂ fun j => Classical.choice (hS j)⟩

end MultiHybridSim

/-! ### 3. Request-cost and steadiness closure for `liftPkgMultiSubNet` and `multiHybridSim` -/

/-- Lifting a session-`j` subroutine-network program through `liftPkgMultiSubNet` scales its
`WordInterface.requestCost` by at most `k` whenever embedding any session-`j` query scales its
encoded length plus one by at most `k`. -/
theorem isCostBounded_liftPkgMultiSubNet
    {m n : ℕ} {In Out NetQ NetR OuterR α : Type} {SubIn SubOut NQ NR : Fin m → Type}
    (P : MultiReplyPkg m SubOut NR OuterR) (j : Fin m)
    (subPort : WordPort (RoutedNetQ n (SubIn j) (NQ j)) (RoutedNetR (SubOut j) (NR j)))
    (outerPort : WordPort
      (RoutedNetQ n In (HetMultiNetQ m NetQ fun i => RoutedNetQ n (SubIn i) (NQ i)))
      (RoutedNetR Out (NetR ⊕ OuterR)))
    (k : ℕ)
    (hscale : ∀ q, (outerPort.query (.inr (.sub j q))).length + 1 ≤
      ((subPort.query q).length + 1) * k)
    {prog : ProbOracleComp
      (netSpec (RoutedNetQ n (SubIn j) (NQ j)) (RoutedNetR (SubOut j) (NR j))) α}
    {B : ℕ}
    (h : OracleComp.IsCostBounded (WordInterface.net subPort).requestCost prog B) :
    OracleComp.IsCostBounded (WordInterface.net outerPort).requestCost
      (liftPkgMultiSubNet (In := In) (Out := Out) (NetQ := NetQ) (NetR := NetR) P j prog)
      (B * k) := by
  refine (h.mul_of_le (cost' := Sum.elim (fun _ => 0) fun q =>
      (outerPort.query (.inr (.sub j q))).length + 1) ?_).interpret ?_
  · rintro (_ | q)
    · exact Nat.zero_le _
    · exact hscale q
  · rintro (_ | _)
    · exact .query _
    · exact (OracleComp.isCostBounded_map_iff _ _ _).mpr (.query _)

private theorem length_multiNet_sub_le {m n : ℕ} {In Out NetQ NetR SubQ SubR : Type}
    (party : WordPort (Fin n × In) (Option Out)) (raw : WordPort NetQ NetR)
    (subPort : WordPort SubQ SubR) (j : Fin m) (q : SubQ) :
    ((WordPort.sum party (WordPort.multiNet m raw subPort)).query (.inr (.sub j q))).length + 1 ≤
      ((subPort.query q).length + 1) * (2 * m + 2) := by
  have hj : j.val < m := j.isLt
  have hlen :
      ((WordPort.sum party (WordPort.multiNet m raw subPort)).query (.inr (.sub j q))).length + 1 ≤
        (subPort.query q).length + 1 + (2 * m + 1) := by
    change (true :: true :: encProd (encFinEnum (Fin m)) subPort.query (j, q)).length + 1 ≤ _
    enc_len [encFinEnum_fin_apply]
  set L := (subPort.query q).length + 1
  have hL : 1 ≤ L := Nat.succ_pos _
  nlinarith

/-- `multiHybridSim` preserves `AdversaryRequestCostBounded` over `WordPort.multiNet` for every
fixed session count `m : ℕ` (including `m = 0`) and party count `n : ℕ`. -/
theorem AdversaryRequestCostBounded.multiHybridSim
    {m n : ℕ} {In Out NetQ NetR SubIn SubOut NQ₁ NR₁ NQ₂ NR₂ : Type}
    (party : WordPort (Fin n × In) (Option Out)) (raw : WordPort NetQ NetR)
    {sub : WordPort (Fin n × SubIn) (Option SubOut)}
    {subNet₁ : WordPort NQ₁ NR₁} {subNet₂ : WordPort NQ₂ NR₂}
    {S : (j : Fin m) → Adversary n (RoutedNetQ n SubIn NQ₁) (RoutedNetR SubOut NR₁)
      (RoutedNetQ n SubIn NQ₂) (RoutedNetR SubOut NR₂)}
    (hS : ∀ j : Fin m,
      AdversaryRequestCostBounded (WordPort.sum sub subNet₂) (WordPort.sum sub subNet₁) (S j)) :
    AdversaryRequestCostBounded
      (WordPort.sum party (WordPort.multiNet m raw (WordPort.sum sub subNet₂)))
      (WordPort.sum party (WordPort.multiNet m raw (WordPort.sum sub subNet₁)))
      (UC.multiHybridSim (In := In) (Out := Out) (NetQ := NetQ) (NetR := NetR) S) := by
  choose b hb hs using hS
  let sub₁ := WordPort.sum sub subNet₁
  let sub₂ := WordPort.sum sub subNet₂
  let net₁ := WordPort.sum party (WordPort.multiNet m raw sub₁)
  let net₂ := WordPort.sum party (WordPort.multiNet m raw sub₂)
  have hdrop : ComputableInPolyTime
      (fun x : PPTParam n × List Bool => (x.1, dropDelimited x.2.tail.tail))
      (encProd (encPPTParam n) encBits) (encProd (encPPTParam n) encBits) := by
    realize_ppt
  have hpass : ComputableInPolyTime
      (fun x : PPTParam n × List Bool => (passQueryWord party raw x.2).length + 1)
      (encProd (encPPTParam n) encBits) encUnary := by
    have := computable_passQueryWord party raw
    realize_ppt
  refine ⟨fun p w =>
      (∑ j : Fin m, b j p (dropDelimited w.tail.tail)) * (2 * m + 2) +
        ((passQueryWord party raw w).length + 1),
    ((PolyBounded.sum Finset.univ fun j _ => (hb j).comp hdrop.polyBounded_length).mul
      (.const _)).add hpass.polyBounded,
    fun p w s => ?_⟩
  rcases w with _ | ⟨_ | _, t⟩
  · exact (OracleComp.isCostBounded_run_lift_map s).mpr
      ((OracleComp.IsCostBounded.query _).mono (Nat.le_add_left _ _))
  · exact (OracleComp.isCostBounded_run_lift_map s).mpr
      ((OracleComp.IsCostBounded.query _).mono (Nat.le_add_left _ _))
  · by_cases hsub : t.headD false = true ∧ 0 < m
    · have : NeZero m := ⟨Nat.ne_of_gt hsub.2⟩
      let j := (WordPort.finDecoder m).decode (undelimit t.tail)
      have hdec : net₁.queryDecoder.decode (true :: t) =
          .inr (.sub j (sub₁.queryDecoder.decode (dropDelimited t.tail))) := by
        change Sum.inr ((WordPort.multiNet m raw sub₁).queryDecoder.decode t) = _
        rw [WordPort.multiNet_decode]
        simp only [hsub.1, hsub.2, ↓reduceIte, ↓reduceDIte, j]
      rw [hdec]
      refine (isCostBounded_liftPkgMultiSubNet (multiReplyPkg m SubOut NR₂) j sub₂ net₂
        (2 * m + 2) (length_multiNet_sub_le party raw sub₂ j)
        ((OracleComp.isCostBounded_map_iff _ _ _).mpr
          (hs j p (dropDelimited t.tail) (s j)))).mono ?_
      exact (Nat.mul_le_mul_right _ (Finset.single_le_sum
        (f := fun k : Fin m => b k p (dropDelimited t.tail))
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ j))).trans (Nat.le_add_right _ _)
    · have hdec : net₁.queryDecoder.decode (true :: t) =
          .inr (.outer (raw.queryDecoder.decode t.tail)) := by
        change Sum.inr ((WordPort.multiNet m raw sub₁).queryDecoder.decode t) = _
        rw [WordPort.multiNet_decode]
        split_ifs with ht hm
        · exact absurd ⟨ht, hm⟩ hsub
        · rfl
        · rfl
      rw [hdec]
      exact (OracleComp.isCostBounded_run_lift_map s).mpr
        ((OracleComp.IsCostBounded.query _).mono (Nat.le_add_left _ _))

/-- `multiHybridSim` preserves `SteadyAdversaryAdmissible` over `WordPort.multiNet` for every fixed
session count `m : ℕ` (including `m = 0`) and party count `n : ℕ`. -/
theorem SteadyAdversaryAdmissible.multiHybridSim
    {m n : ℕ} {In Out NetQ NetR SubIn SubOut NQ₁ NR₁ NQ₂ NR₂ : Type}
    (party : WordPort (Fin n × In) (Option Out)) (raw : WordPort NetQ NetR)
    {sub : WordPort (Fin n × SubIn) (Option SubOut)}
    {subNet₁ : WordPort NQ₁ NR₁} {subNet₂ : WordPort NQ₂ NR₂}
    {S : (j : Fin m) → Adversary n (RoutedNetQ n SubIn NQ₁) (RoutedNetR SubOut NR₁)
      (RoutedNetQ n SubIn NQ₂) (RoutedNetR SubOut NR₂)}
    (hS : ∀ j : Fin m,
      SteadyAdversaryAdmissible (WordPort.sum sub subNet₂) (WordPort.sum sub subNet₁) (S j)) :
    SteadyAdversaryAdmissible
      (WordPort.sum party (WordPort.multiNet m raw (WordPort.sum sub subNet₂)))
      (WordPort.sum party (WordPort.multiNet m raw (WordPort.sum sub subNet₁)))
      (UC.multiHybridSim (In := In) (Out := Out) (NetQ := NetQ) (NetR := NetR) S) := by
  choose d hd using fun j => (hS j).steady
  obtain ⟨b, hb, hs⟩ :=
    AdversaryRequestCostBounded.multiHybridSim party raw fun j => (hS j).requestCostBounded
  obtain ⟨c, e, hce⟩ := hb.exists_le
  exact ⟨⟨multiHybridSimCert party raw sub subNet₁ subNet₂ d, fun p r _ =>
      Nat.mul_le_mul_left 2 (Finset.sum_le_sum fun j _ =>
        hd j (p.withCap (p.replyBound + _)) (r + _) _)⟩,
    _, by realize_ppt, fun p w s => (hs p w s).mono (hce (p, w))⟩

end Cslib.Crypto.Protocols.UC

end
