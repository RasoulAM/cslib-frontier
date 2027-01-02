/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.PPT.JointStateExecCut
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Crypto.Protocols.UC.PPT.LinearReplyExecCut
import CslibFrontier.Crypto.Protocols.UC.PPT.SteadyComposition
import CslibFrontier.Languages.Probabilistic.QueryCount.Scale
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT

/-!
# Steady-growth transport for execution-capped joint-state UC composition

Generic fixed-`m` `SteadyMultiHybrid` bundle and cost-based `toJoint` transport helpers over
`CslibFrontier/Crypto/Protocols/UC/PPT/JointStateExecCut.lean`:

* `SteadyMultiHybrid`: steady-growth `PPTCertificate` plus per-activation subroutine request-cost
  budget (without requiring `[NeZero m]`).
* `SteadyMultiHybrid.isPPT_compose_toJoint`, `SteadyMultiHybrid.hasPolyRequestCost_innerTester`,
  `SteadyMultiHybrid.isPPT_innerTester`: strict-PPT and request-cost transport across
  `MultiHybridProtocol.toJoint` and `Computational.innerTester`.
* `adversaryRequestCostBounded_jointDemuxRelay`: companion `AdversaryRequestCostBounded` lemma for
  `jointDemuxRelay`.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Probability Turing.MultiTapeTM

/-- Steady-growth, per-activation request-cost-bounded strict-PPT certificate for a fixed-`m`
`MultiHybridProtocol` (matching the exact parent hypotheses of
`isPPT_exec_compose_toJoint_multiSession_of_execCut` and `composeFamily_isPPT_of_steady`). -/
structure SteadyMultiHybrid {m n : ℕ} [NeZero n]
    {In Out NetQ NetR SubIn SubOut : Type}
    (party : WordPort (Fin n × In) (Option Out)) (raw : WordPort NetQ NetR)
    (subIn : WordPort SubIn SubOut)
    (ρ : MultiHybridProtocol m n In Out NetQ NetR SubIn SubOut) where
  /-- Strict-PPT certificate on the multi-session party interface. -/
  cert : PPTCertificate ρ (hetMultiPartyInterface fun _ : Fin m => WordPort.party (n := n) subIn)
    (WordInterface.protocol party raw)
  /-- Additive state growth does not depend on the oracle reply bound. -/
  steady : ∀ p b w, cert.growth ⟨p.secParam, b, p.corrupted⟩ w ≤ cert.growth p w
  /-- Per-activation subroutine request-cost budget (unary output). -/
  budget : PPTParam n → List Bool → ℕ
  /-- `budget` is computable in polynomial time. -/
  budget_poly : ComputableInPolyTime (fun x : PPTParam n × List Bool => budget x.1 x.2)
    (encProd (encPPTParam n) encBits) encUnary
  /-- Every decoded activation emits subroutine queries of total request cost at most `budget`. -/
  sends : ∀ p (req : (WordInterface.protocol party raw).Channel × List Bool) s,
    OracleComp.IsCostBounded (hetMultiPartyInterface fun _ : Fin m =>
        WordPort.party (n := n) subIn).requestCost
      (((ρ p.secParam p.corrupted).handle
        ((WordInterface.protocol party raw).decodeQuery req.1 req.2)).run s)
      (budget p req.2)

section GenericSteady
variable {m n : ℕ} [NeZero m] [NeZero n] {In Out NetQ NetR SubIn SubOut NQ NR BackQ BackR
  AdvQ AdvR : Type}
  {party : WordPort (Fin n × In) (Option Out)} {raw : WordPort NetQ NetR}
  {subIn : WordPort SubIn SubOut}

private theorem toJoint_sends_le {ρ : MultiHybridProtocol m n In Out NetQ NetR SubIn SubOut}
    (hρ : SteadyMultiHybrid party raw subIn ρ) (p : PPTParam n)
    (req : (WordInterface.protocol party raw).Channel × List Bool)
    (s : (ρ p.secParam p.corrupted).State) :
    OracleComp.IsCostBounded (WordInterface.net (jointSubPartyPort m n subIn)).requestCost
      (((ρ.toJoint p.secParam p.corrupted).handle
        ((WordInterface.protocol party raw).decodeQuery req.1 req.2)).run s)
      (hρ.budget p req.2 * (2 * m + 3)) := by
  have hbase := (hρ.sends p req s).mul_of_le (c := 2 * m + 3)
    (cost' := Sum.elim (fun _ => 0) fun c =>
      ((jointSubPartyPort m n subIn).query (c.party, ⟨c.session, c.input⟩)).length + 1) fun op => by
      rcases op with _ | c
      · exact Nat.zero_le _
      · have hmod : (encFinEnum (Fin m) c.session).length < m := by
          simp [encFinEnum_fin_apply, c.session.isLt]
        have hlen : ((jointSubPartyPort m n subIn).query (c.party, ⟨c.session, c.input⟩)).length ≤
            ((WordPort.party (n := n) subIn).query (c.party, c.input)).length + 2 * m + 2 := by
          change (encProd (encFinEnum (Fin n)) (encProd (encFinEnum (Fin m)) subIn.query)
              (c.party, (c.session, c.input))).length ≤
            (encProd (encFinEnum (Fin n)) subIn.query (c.party, c.input)).length + 2 * m + 2
          enc_len
        change ((jointSubPartyPort m n subIn).query _).length + 1 ≤
          (((WordPort.party (n := n) subIn).query _).length + 1) * (2 * m + 3)
        nlinarith
  exact hbase.interpret fun
    | .inl c => OracleComp.IsCostBounded.query (spec := probOracleSpec
        (partySpec n (SubSessionInput (Fin m) SubIn) SubOut)) (Sum.inl c)
    | .inr c => OracleComp.IsCostBounded.query (spec := probOracleSpec
        (partySpec n (SubSessionInput (Fin m) SubIn) SubOut))
        (Sum.inr (c.party, SubSessionInput.mk c.session c.input))

/-- Composing `ρ.toJoint` with any strict-PPT joint subroutine `σ` stays uniform strict PPT when
`ρ` is `SteadyMultiHybrid`. -/
theorem SteadyMultiHybrid.isPPT_compose_toJoint
    {ρ : MultiHybridProtocol m n In Out NetQ NetR SubIn SubOut}
    (hρ : SteadyMultiHybrid party raw subIn ρ) {subNet : WordPort NQ NR}
    {σ : Protocol n (SubSessionInput (Fin m) SubIn) SubOut NQ NR}
    (hσ : σ.IsPPT (jointSubPartyPort m n subIn) subNet) :
    (compose ρ.toJoint σ).IsPPT party (jointRealNetPort m n raw subIn subNet) := by
  let subR := WordPort.sum (jointSubPartyPort m n subIn) subNet
  let cJ := hρ.cert.toJoint
  let cW := cJ.hybridWrap (nq := subR)
  have hsub := hσ.corruptRouter (WordPort.computable_partyIndex
    (subSessionInputPort (WordPort.finDecoder m) subIn))
  let wb (p : PPTParam n) (w : List Bool) :=
    hρ.budget p w * (2 * m + 3) + hρ.budget p w.tail * (2 * m + 3) +
      ((subR.query (subR.queryDecoder.decode w.tail)).length + 3)
  have hwb : ComputableInPolyTime (fun x : PPTParam n × List Bool => wb x.1 x.2)
      (encProd (encPPTParam n) encBits) encUnary := by
    have _ := hρ.budget_poly
    have _ := subR.queryDecoder.computableInPolyTime.encoding_comp
    realize_ppt [wb]
  refine cW.isPPT_comp_of_steady_cost hsub (fun p b w =>
      Nat.add_le_add (hρ.steady p b w) (hρ.steady p b w.tail)) wb hwb fun p req st => ?_
  rcases req with ⟨⟨⟩ | ⟨⟩, w⟩
  · dsimp only
    exact (isCostBounded_liftParty subR (toJoint_sends_le hρ p (.inl (), w) st)).mono (by
      dsimp only [wb, List.tail_cons]
      omega)
  · rcases w with _ | ⟨_ | _, u⟩
    · exact (congrArg (OracleComp.IsCostBounded _ · _) (hybridWrap_handle_inr_inl
        (ρ.toJoint p.secParam p.corrupted) _ st)).mpr (((OracleComp.isCostBounded_map_iff _ _ _).mpr
        (isCostBounded_liftParty subR (toJoint_sends_le hρ p (.inr (), []) st))).mono (by
          dsimp only [wb, List.tail_nil]
          omega))
    · exact (congrArg (OracleComp.IsCostBounded _ · _) (hybridWrap_handle_inr_inl
        (ρ.toJoint p.secParam p.corrupted) _ st)).mpr (((OracleComp.isCostBounded_map_iff _ _ _).mpr
        (isCostBounded_liftParty subR (toJoint_sends_le hρ p (.inr (), u) st))).mono (by
          dsimp only [wb, List.tail_cons]
          omega))
    · exact (congrArg (OracleComp.IsCostBounded _ · _) (hybridWrap_handle_inr_inr
        (ρ.toJoint p.secParam p.corrupted) (subR.queryDecoder.decode u) st)).mpr
        (((OracleComp.isCostBounded_map_iff _ _ _).mpr (.query
          (spec := probOracleSpec (protocolSpec n (SubSessionInput (Fin m) SubIn) SubOut
            (RoutedNetQ n (SubSessionInput (Fin m) SubIn) NQ) (RoutedNetR SubOut NR)))
          (Sum.inr (Sum.inr (subR.queryDecoder.decode u))))).mono (by
            change (subR.query (subR.queryDecoder.decode u)).length + 1 ≤ wb p (true :: u)
            dsimp only [wb, List.tail_cons]
            omega))

private theorem toJoint_requestCostBounded {ρ : MultiHybridProtocol m n In Out NetQ NetR SubIn
    SubOut} (hρ : SteadyMultiHybrid party raw subIn ρ) : Machine.IsRequestCostBounded ρ.toJoint
      (WordInterface.net (jointSubPartyPort m n subIn)) (WordInterface.protocol party raw) := by
  let b (p : PPTParam n) (w : List Bool) := hρ.budget p w * (2 * m + 3)
  have _ := hρ.budget_poly
  refine ⟨b, by simpa only [encUnary_apply, List.length_replicate] using (show ComputableInPolyTime
    (fun x : PPTParam n × List Bool => b x.1 x.2) (encProd (encPPTParam n) encBits) encUnary by
      realize_ppt [b]).polyBounded_length, fun p q s => ?_⟩
  have h := toJoint_sends_le hρ p ((WordInterface.protocol party raw).channel q,
    (WordInterface.protocol party raw).request q) s
  rwa [(WordInterface.protocol party raw).decodeQuery_request] at h

/-- `innerTester ρ.toJoint C A Z` inherits `HasPolyRequestCost`. -/
theorem SteadyMultiHybrid.hasPolyRequestCost_innerTester {ρ : MultiHybridProtocol m n In Out NetQ
    NetR SubIn SubOut} (hρ : SteadyMultiHybrid party raw subIn ρ) {subNet : WordPort NQ NR}
    {control : WordPort AdvQ AdvR} {A : ExecAdversary n In Out (NetQ ⊕ RoutedNetQ n
      (SubSessionInput (Fin m) SubIn) NQ) (NetR ⊕ RoutedNetR SubOut NR) AdvQ AdvR}
    (hA_cost : AdversaryRequestCostBounded
      (WordPort.sum party (jointRealNetPort m n raw subIn subNet)) control A)
    (C : Finset (Fin n)) {Z : Environment n In Out AdvQ AdvR}
    (hZ : HasPolyRequestCost party control Z) :
    HasPolyRequestCost (jointSubPartyPort m n subIn) (WordPort.sum (jointSubPartyPort m n subIn)
      subNet) (Computational.innerTester ρ.toJoint C A Z) :=
  ((toJoint_requestCostBounded hρ).routeCorrupt_hybridWrap
    (WordPort.sum (jointSubPartyPort m n subIn) subNet)).link C
    (hasPolyRequestCost_absorbAdversary party _ control hA_cost C Z hZ)

/-- `innerTester ρ.toJoint C A Z` inherits `Environment.IsPPT`. -/
theorem SteadyMultiHybrid.isPPT_innerTester (hparty : ComputableInPolyTime
    (fun w => (party.queryDecoder.decode w).1) encBits (encFinite (Fin n)))
    {ρ : MultiHybridProtocol m n In Out NetQ NetR SubIn SubOut}
    (hρ : SteadyMultiHybrid party raw subIn ρ) {subNet : WordPort NQ NR}
    {control : WordPort AdvQ AdvR} {A : ExecAdversary n In Out (NetQ ⊕ RoutedNetQ n
      (SubSessionInput (Fin m) SubIn) NQ) (NetR ⊕ RoutedNetR SubOut NR) AdvQ AdvR}
    (hA : A.IsPPT (WordPort.sum party (jointRealNetPort m n raw subIn subNet)) control)
    (hA_cost : AdversaryRequestCostBounded
      (WordPort.sum party (jointRealNetPort m n raw subIn subNet)) control A)
    (C : Finset (Fin n)) {Z : Environment n In Out AdvQ AdvR} (hZ : Z.IsPPT party control)
    (hZ_cost : HasPolyRequestCost party control Z) :
    (Computational.innerTester ρ.toJoint C A Z).IsPPT (jointSubPartyPort m n subIn)
      (WordPort.sum (jointSubPartyPort m n subIn) subNet) :=
  Computational.innerTester_ppt_of_cuts (HetMultiHybridProtocol.IsPPT.toJoint ⟨hρ.cert⟩) hparty
    hA hZ ((hA.liftAdversary (party := party)).replyCapOn_of_cost C Z hZ_cost)
    ((Machine.IsPPTFamily.routeCorrupt hparty ⟨hρ.cert.toJoint.hybridWrap
        (nq := WordPort.sum (jointSubPartyPort m n subIn) subNet)⟩).replyCapOn_of_cost C
      (absorbAdversary C A Z)
      (hasPolyRequestCost_absorbAdversary party _ control hA_cost C Z hZ_cost))

/-- `jointDemuxRelay` is length-preserving and satisfies `AdversaryRequestCostBounded`. -/
theorem adversaryRequestCostBounded_jointDemuxRelay (back : WordPort BackQ BackR) :
    AdversaryRequestCostBounded (WordPort.sum party (jointMultiNetPort m n raw subIn back))
      (WordPort.sum party (jointHybridNetPort m n raw subIn back))
      (jointDemuxRelay (m := m) (n := n) (In := In) (Out := Out) (NetQ := NetQ) (NetR := NetR)
        (SubIn := SubIn) (SubOut := SubOut) (BackQ := BackQ) (BackR := BackR)) := by
  let p₁ := WordPort.sum party (jointHybridNetPort m n raw subIn back)
  let p₂ := WordPort.sum party (jointMultiNetPort m n raw subIn back)
  refine ⟨fun _ w => (p₁.query (p₁.queryDecoder.decode w)).length + 1, by
      have _ := p₁.queryDecoder.computableInPolyTime.encoding_comp
      simpa only [encUnary_apply, List.length_replicate] using
        (show ComputableInPolyTime (fun x : PPTParam n × List Bool =>
          (p₁.query (p₁.queryDecoder.decode x.2)).length + 1)
          (encProd (encPPTParam n) encBits) encUnary by realize_ppt).polyBounded_length,
    fun p w _ => ?_⟩
  let q := p₁.queryDecoder.decode w
  have hle : (p₂.query (demuxNetQuery q)).length ≤ (p₁.query q).length := by
    rcases q with _ | _ | ⟨i, ⟨j, x⟩⟩ | ⟨j, bq⟩
    · exact le_rfl
    · exact le_rfl
    · change (true :: true :: (delimit (encFinEnum (Fin m) j) ++
          (false :: (delimit (encFinEnum (Fin n) i) ++ subIn.query x)))).length ≤
        (true :: true :: false :: (delimit (encFinEnum (Fin n) i) ++
          (delimit (encFinEnum (Fin m) j) ++ subIn.query x))).length
      simp only [List.length_cons, List.length_append]
      omega
    · change (true :: true :: (delimit (encFinEnum (Fin m) j) ++ (true :: back.query bq))).length ≤
        (true :: true :: true :: (delimit (encFinEnum (Fin m) j) ++ back.query bq)).length
      simp only [List.length_cons, List.length_append]
      omega
  refine ((OracleComp.isCostBounded_map_iff _ _ _).mpr (.query (Sum.inr (demuxNetQuery q)))).mono ?_
  change (p₂.query (demuxNetQuery q)).length + 1 ≤ (p₁.query q).length + 1
  omega

end GenericSteady

end Cslib.Crypto.Protocols.UC
end
