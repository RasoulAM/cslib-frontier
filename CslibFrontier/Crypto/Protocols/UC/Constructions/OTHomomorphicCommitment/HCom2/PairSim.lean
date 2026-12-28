/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTHomomorphicCommitment.HCom2.Core
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.DPi
import CslibFrontier.Crypto.Protocols.UC.PPT.MultiSessionSim
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Strict-PPT Certificates for the Two-Session `hCom2Hybrid` Hybrid Argument

Certifies, over `hCom2RealNetPort` and `hCom2RealNetPortOf`, the two ingredients of the two-session
hybrid argument for `hCom2Hybrid` that `UC.MultiSession` leaves untimed (#1212): absorbing
`hCom2Hybrid` into a strict-PPT environment, and the two-session simulator `multiHybridSim S`.

## Main results

* `Cslib.Crypto.Protocols.UC.absorbMultiHybrid_hCom2Hybrid_isPPT`,
  `Cslib.Crypto.Protocols.UC.absorbMultiHybrid_hCom2Hybrid_isCostBounded`: `absorbMultiHybrid C
  hCom2Hybrid` preserves uniform strict-PPT environments and does not increase their request cost.
* `Cslib.Crypto.Protocols.UC.hCom2_multiHybridSim_isPPT`,
  `Cslib.Crypto.Protocols.UC.adversaryRequestCostBounded_hCom2_multiHybridSim`,
  `Cslib.Crypto.Protocols.UC.steadyAdversaryAdmissible_hCom2_multiHybridSim`: `multiHybridSim S`
  preserves uniform strict PPT, `AdversaryRequestCostBounded`, and `SteadyAdversaryAdmissible`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 4: UC hybrid composition
  framework, adapted here to the library's static-corruption pull-based word-port model.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Crypto Cslib.Probability Turing.MultiTapeTM

section ComposeTwoSessions

open SSP

/-! ### Absorbing `hCom2Hybrid` into an environment -/

private theorem hCom2HybridWrap_isReplyBounded {NQ NR : Type} (subNet : WordPort NQ NR) :
    Machine.IsReplyBounded
      (fun κ C => multiHybridWrap (NQ := RoutedNetQ 2 HComInput NQ)
        (NR := RoutedNetR HComOutput NR) (hCom2Hybrid κ C))
      (depSessionInterface fun _ : Fin 2 =>
        WordInterface.protocol hcomPartyPort (hcomPartyPort.sum subNet))
      (WordInterface.protocol hcomPartyPort (hCom2CompNetPortOf subNet)) := by
  let iDep := depSessionInterface fun _ : Fin 2 =>
    WordInterface.protocol hcomPartyPort (hcomPartyPort.sum subNet)
  obtain ⟨b, hb, hle⟩ := iDep.exists_polyBounded_reply_take (n := 2)
  refine ⟨b, hb, fun p q s y hy => ?_⟩
  rcases q with ⟨i, x⟩ | ⟨⟨⟩⟩ | ⟨j, q⟩
  · obtain ⟨w, hw⟩ := exists_word_of_mem_support_lowerWith_query_bind_pure iDep p.replyBound
      ⟨if hComInputIsSender x then i else 1 - i, .inl (i, x)⟩ s (x := y) (by cases x <;> exact hy)
    rw [hw]
    exact hle p ⟨if hComInputIsSender x then i else 1 - i, .inl (i, x)⟩ w
  · have hrun := multiHybridWrap_handle_inr_sub (NR := RoutedNetR HComOutput NR)
      (hCom2Hybrid p.secParam p.corrupted) j q s
    obtain ⟨r, hr, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp
      ((congrArg (y ∈ OracleComp.support ·) ((congrArg (ProbOracleComp.lowerWith iDep p.replyBound)
        hrun).trans (ProbOracleComp.simulate_map _ _ _))).mp hy)
    obtain ⟨w, hw, rfl⟩ := iDep.exists_word_of_mem_support_lowerWith_query p.replyBound _ hr
    exact (List.take_of_length_le hw ▸ hle p ⟨j, .inr q⟩ w :)

/-- `absorbMultiHybrid C hCom2Hybrid` preserves uniform strict-PPT environments. -/
theorem absorbMultiHybrid_hCom2Hybrid_isPPT {NQ NR : Type} (subNet : WordPort NQ NR)
    (C : Finset (Fin 2))
    (Z : Environment 2 HComInput HComOutput
      (RoutedNetQ 2 HComInput (MultiNetQ 2 Empty (RoutedNetQ 2 HComInput NQ)))
      (RoutedNetR HComOutput (Empty ⊕ RoutedNetR HComOutput NR)))
    (hZ : Z.IsPPT hcomPartyPort (hCom2RealNetPortOf subNet)) :
    Probability.IsOraclePPTOn encEnvParam Encoding.encBool fun e =>
      ProbOracleComp.lowerWith
        (depSessionInterface fun _ : Fin 2 =>
          WordInterface.exec hcomPartyPort (hcomPartyPort.sum subNet))
        e.replyBound (absorbMultiHybrid C hCom2Hybrid Z e.secParam e.aux) :=
  Environment.IsPPT.isOraclePPTOn_lowerWith_link hZ
    ((hCom2HybridWrap_isPPTFamily subNet).routeCorrupt
      (WordPort.computable_partyIndex (n := 2) hcomIn))
    (hCom2HybridWrap_isReplyBounded subNet).routeCorrupt C

/-- `absorbMultiHybrid C hCom2Hybrid` does not increase the request cost of an environment: every
absorbed activation forwards at most one request, no longer than the one it answers. -/
theorem absorbMultiHybrid_hCom2Hybrid_isCostBounded {NQ NR : Type} (subNet : WordPort NQ NR)
    (C : Finset (Fin 2))
    (Z : Environment 2 HComInput HComOutput
      (RoutedNetQ 2 HComInput (MultiNetQ 2 Empty (RoutedNetQ 2 HComInput NQ)))
      (RoutedNetR HComOutput (Empty ⊕ RoutedNetR HComOutput NR)))
    (κ : ℕ) (z : List Bool) (B : ℕ)
    (hZ : OracleComp.IsCostBounded
      (WordInterface.exec hcomPartyPort (hCom2RealNetPortOf subNet)).requestCost (Z κ z) B) :
    OracleComp.IsCostBounded
      (depSessionInterface fun _ : Fin 2 =>
        WordInterface.exec hcomPartyPort (hcomPartyPort.sum subNet)).requestCost
      (absorbMultiHybrid C hCom2Hybrid Z κ z) B := by
  let iDep := depSessionInterface fun _ : Fin 2 =>
    WordInterface.exec hcomPartyPort (hcomPartyPort.sum subNet)
  let iOuter := WordInterface.exec hcomPartyPort (hCom2RealNetPortOf subNet)
  let W := multiHybridWrap (NQ := RoutedNetQ 2 HComInput NQ) (NR := RoutedNetR HComOutput NR)
    (hCom2Hybrid κ C)
  have hparty (i : Fin 2) (x : HComInput) (s : W.State) : OracleComp.IsCostBounded iDep.requestCost
      ((W.handle (.inl (i, x))).run s) ((hcomPartyPort.query (i, x)).length + 1) := by
    cases x <;> exact (OracleComp.IsCostBounded.query _).bind fun _ => .pure _ 0
  have hwrap (q) (s : W.State) : OracleComp.IsCostBounded iDep.requestCost
      (((routeCorrupt C W).handle q).run s) ((iOuter.request q).length + 1) := by
    rcases q with ⟨i, x⟩ | ⟨i, x⟩ | ⟨⟨⟩⟩ | ⟨j, q⟩
    · rw [routeCorrupt_handle_inl]
      split_ifs
      · exact .pure _ _
      · exact hparty i x s
    · rw [routeCorrupt_handle_inr_inl]
      split_ifs
      · exact (OracleComp.isCostBounded_map_iff _ _ _).mpr ((hparty i x s).mono (Nat.le_succ _))
      · exact .pure _ _
    · have hrun := multiHybridWrap_handle_inr_sub (NR := RoutedNetR HComOutput NR)
        (hCom2Hybrid κ C) j q s
      rw [routeCorrupt_handle_inr_inr]
      refine (OracleComp.isCostBounded_map_iff _ _ _).mpr
        ((congrArg (OracleComp.IsCostBounded iDep.requestCost · _) hrun).mpr
          ((OracleComp.isCostBounded_map_iff _ _ _).mpr
            ((OracleComp.IsCostBounded.query (cost := iDep.requestCost) _).mono ?_)))
      change ((hcomPartyPort.sum subNet).query q).length + 1 ≤
        (true :: (Encoding.delimit (encFinEnum (Fin 2) j) ++
          (hcomPartyPort.sum subNet).query q)).length + 1
      simp only [List.length_cons, List.length_append]
      omega
  exact ((ProbOracleComp.isCostBounded_sample (fun q => (iDep.request q).length + 1) _).bind
    fun s => (OracleComp.isCostBounded_map_iff _ _ _).mpr
      (ProbOracleComp.IsCostBounded.run_interpret
        (cost := fun q => (iOuter.request q).length + 1)
        (cost' := fun q => (iDep.request q).length + 1) hwrap hZ s)).mono (Nat.zero_add B).le

/-! ### Strict-PPT certificate for the two-session simulator -/

/-- `multiHybridSim S` on the port types of `hCom2Hybrid`. -/
private abbrev pairSim {NQ NR : Type}
    (S : Fin 2 → ExecAdversary 2 HComInput HComOutput HComBackdoor (Option HComOutput)
      (RoutedNetQ 2 HComInput NQ) (RoutedNetR HComOutput NR)) :=
  multiHybridSim (In := HComInput) (Out := HComOutput) (NetQ := Empty) (NetR := Empty) S

private noncomputable def pairPortMap (j : Fin 2) :
    WordInterface.PortMap
      (WordInterface.net (WordPort.sum hcomPartyPort hcomBackPort))
      (WordInterface.net hCom2RealNetPort) where
  queryMap q := .inr (.sub j q)
  replyBack _ r := pkgSubReply (multiReplyPkg 2 HComOutput (Option HComOutput)) j r
  channelMap _ := ()
  wordMap _ w := true :: (delimit (encFinEnum (Fin 2) j) ++ w)
  replyMap _ w := if w.headD false then w.tail
    else (WordPort.sum hcomPartyPort hcomBackPort).reply (.inl none)
  channelMap_channel _ := rfl
  wordMap_request _ := rfl
  decodeReply_replyMap _ w := by
    have hnone : (WordPort.sum hcomPartyPort hcomBackPort).replyDecoder.decode
        ((WordPort.sum hcomPartyPort hcomBackPort).reply (.inl none)) = .inl none :=
      (WordPort.sum hcomPartyPort hcomBackPort).replyDecoder.decode_enc (.inl none)
    rcases w with _ | ⟨_ | _, u⟩ <;> [exact hnone; exact hnone; rfl]
  wordMap_poly := by
    have hpre : ComputableInPolyTime (fun _ : Unit × List Bool =>
        true :: delimit (encFinEnum (Fin 2) j))
        (encProd (encFinite Unit) encBits) encBits := .const _
    realize_ppt
  replyMap_poly := by
    have hnone : ComputableInPolyTime
        (fun _ : Unit × List Bool => (WordPort.sum hcomPartyPort hcomBackPort).reply (.inl none))
        (encProd (encFinite Unit) encBits) encBits := .const _
    realize_ppt

private def pairCNone : ℕ :=
  ((WordPort.sum hcomPartyPort hcomBackPort).reply (.inl none)).length

private def pairShiftParam (p : PPTParam 2) : PPTParam 2 :=
  ⟨p.secParam, p.replyBound + pairCNone, p.corrupted⟩

private lemma pairShiftParam_pt :
    ComputableInPolyTime (fun p : PPTParam 2 => pairShiftParam p)
      (encPPTParam 2) (encPPTParam 2) := by
  change ComputableInPolyTime
    (fun p : PPTParam 2 => PPTParam.mk p.secParam (p.replyBound + pairCNone) p.corrupted)
    (encPPTParam 2) (encPPTParam 2)
  realize_ppt

private lemma pairPortMap_fit (j : Fin 2) (p : PPTParam 2) (c : Unit) (w : List Bool) :
    ((pairPortMap j).replyMap c (List.take p.replyBound w)).length ≤
      (pairShiftParam p).replyBound := by
  dsimp only [pairPortMap, pairShiftParam, pairCNone]
  by_cases hw : (List.take p.replyBound w).headD false = true
  · simp only [hw, ↓reduceIte]
    have htl : (List.take p.replyBound w).tail.length ≤ (List.take p.replyBound w).length := by
      rw [List.length_tail]; omega
    exact htl.trans ((List.length_take_le _ _).trans (Nat.le_add_right _ _))
  · simp only [hw, Bool.false_eq_true, ↓reduceIte]
    exact Nat.le_add_left _ _

private lemma liftPkgMultiSubNet_map {α β : Type} (j : Fin 2) (f : α → β)
    (p : ProbOracleComp (netSpec (RoutedNetQ 2 HComInput HComBackdoor)
      (RoutedNetR HComOutput (Option HComOutput))) α) :
    liftPkgMultiSubNet (In := HComInput) (NetQ := Empty) (NetR := Empty)
      (multiReplyPkg 2 HComOutput (Option HComOutput)) j (f <$> p) =
        f <$> (pairPortMap j).adapt p := by
  rw [liftPkgMultiSubNet, OracleComp.interpret_map, WordInterface.PortMap.adapt,
    ProbOracleComp.simulate, OracleComp.substitute_eq_interpret]
  exact congrArg (fun h => f <$> OracleComp.interpret h p)
    (funext fun | .inl _ => rfl | .inr _ => rfl)

private lemma pairSim_handle_inl {NQ NR : Type}
    (S : Fin 2 → ExecAdversary 2 HComInput HComOutput HComBackdoor (Option HComOutput)
      (RoutedNetQ 2 HComInput NQ) (RoutedNetR HComOutput NR))
    {κ : ℕ} {C : Finset (Fin 2)} (q : Fin 2 × HComInput) (s : (pairSim S κ C).State) :
    ((pairSim S κ C).handle (Sum.inl q)).run s =
      ((fun r => (outerReply r, s)) <$>
        ProbOracleComp.query
          (spec := netSpec
            (RoutedNetQ 2 HComInput (MultiNetQ 2 Empty (RoutedNetQ 2 HComInput HComBackdoor)))
            (RoutedNetR HComOutput (Empty ⊕ RoutedNetR HComOutput (Option HComOutput))))
          (Sum.inl q)) := by
  let sFn : (j : Fin 2) → (S j κ C).State := s
  change (StateT.lift (outerReply <$> ProbOracleComp.query
    (spec := netSpec
      (RoutedNetQ 2 HComInput (MultiNetQ 2 Empty (RoutedNetQ 2 HComInput HComBackdoor)))
      (RoutedNetR HComOutput (Empty ⊕ RoutedNetR HComOutput (Option HComOutput))))
    (Sum.inl q))).run sFn = _
  rw [StateT.run_lift, bind_pure_comp, Functor.map_map]
  rfl

private lemma pairSim_inl_decode {NQ NR : Type} (subNet : WordPort NQ NR)
    {w : List Bool} (hw : w.headD false = false) :
    (WordInterface.net (hCom2RealNetPortOf subNet)).decodeQuery () w =
      .inl (hcomPartyPort.queryDecoder.decode w.tail) := by
  rcases hpay : w with _ | ⟨_ | _, _⟩ <;> try rfl
  rw [hpay] at hw
  exact Bool.noConfusion hw

private lemma pairSim_inl_reply_eq {NQ NR : Type} (subNet : WordPort NQ NR)
    (q : Fin 2 × HComInput)
    (r : Option HComOutput ⊕ (Empty ⊕ RoutedNetR HComOutput (Option HComOutput))) :
    (if ((WordInterface.net hCom2RealNetPort).reply (.inl q) r).headD false then
        (hCom2RealNetPortOf subNet).reply (.inl none)
      else (hCom2RealNetPortOf subNet).reply (Sum.inl (hcomPartyPort.replyDecoder.decode
        ((WordInterface.net hCom2RealNetPort).reply (.inl q) r).tail))) =
      (WordInterface.net (hCom2RealNetPortOf subNet)).reply (.inl q) (outerReply r) := by
  rcases r with r₀ | (e | _)
  · change (hCom2RealNetPortOf subNet).reply
      (.inl (hcomPartyPort.replyDecoder.decode (hcomPartyPort.reply r₀))) = _
    rw [hcomPartyPort.replyDecoder.decode_enc r₀]
    rfl
  · exact Empty.elim e
  · rfl

private lemma pairSim_inl_post_pt {NQ NR : Type} (subNet : WordPort NQ NR)
    (S : Fin 2 → ExecAdversary 2 HComInput HComOutput HComBackdoor (Option HComOutput)
      (RoutedNetQ 2 HComInput NQ) (RoutedNetR HComOutput NR))
    (d : (j : Fin 2) → PPTCertificate (S j)
      (WordInterface.net (WordPort.sum hcomPartyPort hcomBackPort))
      (WordInterface.net (WordPort.sum hcomPartyPort subNet))) :
    let iOut := WordInterface.net (hCom2RealNetPortOf subNet)
    let codec := fun κ C => finPiCodec (fun j => (d j).codec κ C)
    ComputableInPolyTime (fun p : WordCodec.Call 2 iOut.Channel × List Bool =>
      (if p.2.headD false then (hCom2RealNetPortOf subNet).reply (.inl none)
        else (hCom2RealNetPortOf subNet).reply
          (Sum.inl (hcomPartyPort.replyDecoder.decode p.2.tail)),
        (codec p.1.param.secParam p.1.param.corrupted).enc
          ((codec p.1.param.secParam p.1.param.corrupted).decode p.1.stateWord)))
      (encProd (WordCodec.callEnc 2 (ch := iOut.Channel)) encBits) (encProd encBits encBits) := by
  intro iOut codec
  have := WordCodec.call_param_pt (n := 2) (ch := iOut.Channel)
  have := WordCodec.call_sw_pt (n := 2) (ch := iOut.Channel)
  have := hcomPartyPort.replyDecoder.computableInPolyTime.encoding_comp
  have := computable_finPiCodec_normalize
    (fun j (p : PPTParam 2) => (d j).codec p.secParam p.corrupted) (fun j => (d j).normalize)
  have : ComputableInPolyTime (fun _ : List Bool =>
      (hCom2RealNetPortOf subNet).reply (.inl none)) encBits encBits := .const _
  realize_ppt

private theorem pairSim_inl_branch_ppt {NQ NR : Type} (subNet : WordPort NQ NR)
    (S : Fin 2 → ExecAdversary 2 HComInput HComOutput HComBackdoor (Option HComOutput)
      (RoutedNetQ 2 HComInput NQ) (RoutedNetR HComOutput NR))
    (d : (j : Fin 2) → PPTCertificate (S j)
      (WordInterface.net (WordPort.sum hcomPartyPort hcomBackPort))
      (WordInterface.net (WordPort.sum hcomPartyPort subNet))) :
    let iIn := WordInterface.net hCom2RealNetPort
    let iOut := WordInterface.net (hCom2RealNetPortOf subNet)
    Probability.IsOraclePPTOn (Operation := iIn.Channel)
      (WordCodec.callEnc 2 (ch := iOut.Channel)) (encProd encBits encBits) fun call =>
        let q := hcomPartyPort.queryDecoder.decode call.request.payload.tail
        let c := finPiCodec fun j => (d j).codec call.param.secParam call.param.corrupted
        (fun r => (iOut.reply (.inl q) (outerReply r), c.enc (c.decode call.stateWord))) <$>
          ProbOracleComp.lowerWith iIn call.param.replyBound (ProbOracleComp.query (.inl q)) := by
  intro iIn iOut
  have := WordCodec.call_param_pt (n := 2) (ch := iOut.Channel)
  have := WordCodec.call_pay_pt (n := 2) (ch := iOut.Channel)
  have := hcomPartyPort.queryDecoder.computableInPolyTime.encoding_comp
  refine ((iIn.isOraclePPTOn_lowerWith_query (.const ())
    (query := fun call : WordCodec.Call 2 iOut.Channel =>
      .inl (hcomPartyPort.queryDecoder.decode call.request.payload.tail))
    (limit := fun call => call.param.replyBound)
    (by realize_ppt : ComputableInPolyTime (fun call : WordCodec.Call 2 iOut.Channel =>
      false :: hcomPartyPort.query (hcomPartyPort.queryDecoder.decode call.request.payload.tail))
        _ encBits) (by realize_ppt)).map_with
      (f := fun call w => (if w.headD false then (hCom2RealNetPortOf subNet).reply (.inl none)
          else (hCom2RealNetPortOf subNet).reply (.inl (hcomPartyPort.replyDecoder.decode w.tail)),
        (finPiCodec fun j => (d j).codec call.param.secParam call.param.corrupted).enc
          ((finPiCodec fun j => (d j).codec call.param.secParam call.param.corrupted).decode
            call.stateWord))) (pairSim_inl_post_pt subNet S d)).of_eq fun call => ?_
  rw [Functor.map_map]
  exact congrArg (· <$> _) (funext fun r => Prod.ext (pairSim_inl_reply_eq subNet _ r) rfl)

private lemma pairSim_lowerWith_sub {NQ NR : Type} (subNet : WordPort NQ NR)
    (S : Fin 2 → ExecAdversary 2 HComInput HComOutput HComBackdoor (Option HComOutput)
      (RoutedNetQ 2 HComInput NQ) (RoutedNetR HComOutput NR))
    (d : (j : Fin 2) → PPTCertificate (S j)
      (WordInterface.net (WordPort.sum hcomPartyPort hcomBackPort))
      (WordInterface.net (WordPort.sum hcomPartyPort subNet)))
    (κ b : ℕ) (C : Finset (Fin 2)) (j : Fin 2) (rq : RoutedNetQ 2 HComInput NQ)
    (sFn : (k : Fin 2) → (S k κ C).State)
    (q0 : RoutedNetQ 2 HComInput (MultiNetQ 2 Empty (RoutedNetQ 2 HComInput NQ)))
    (hq : q0 = .inr (.sub j rq)) :
    ((fun result =>
        (((WordInterface.net (hCom2RealNetPortOf subNet)).reply q0) result.1,
          (finPiCodec fun k => (d k).codec κ C).enc result.2)) <$>
      ProbOracleComp.lowerWith (WordInterface.net hCom2RealNetPort) b
        (((pairSim S κ C).handle q0).run sFn)) =
      ((fun x : RoutedNetR HComOutput NR × (S j κ C).State =>
          (((WordInterface.net (hCom2RealNetPortOf subNet)).reply (.inr (.sub j rq)))
              (Sum.inr (Sum.inr x.1)),
            (finPiCodec fun k => (d k).codec κ C).enc (Function.update sFn j x.2))) <$>
        ProbOracleComp.lowerWith (WordInterface.net hCom2RealNetPort) b
          ((pairPortMap j).adapt (((S j κ C).handle rq).run (sFn j)))) := by
  subst hq
  have h1 : ((pairSim S κ C).handle (.inr (.sub j rq))).run sFn =
      (fun x : RoutedNetR HComOutput NR × (S j κ C).State =>
        ((Sum.inr (Sum.inr x.1) : Option HComOutput ⊕ (Empty ⊕ RoutedNetR HComOutput NR)),
          Function.update sFn j x.2)) <$>
        (pairPortMap j).adapt (((S j κ C).handle rq).run (sFn j)) :=
    liftPkgMultiSubNet_map j _ _
  rw [h1]
  exact (congrArg (Functor.map _) (ProbOracleComp.simulate_map _ _ _)).trans
    (Functor.map_map _ _ _)

private lemma pairSim_sub_decode {NQ NR : Type} (subNet : WordPort NQ NR)
    {w : List Bool} {j : Fin 2} {rq : RoutedNetQ 2 HComInput NQ}
    (hq : (WordInterface.net (hCom2RealNetPortOf subNet)).decodeQuery () w = .inr (.sub j rq)) :
    rq = (WordPort.sum hcomPartyPort subNet).queryDecoder.decode
      (Encoding.dropDelimited w.tail) := by
  rcases w with _ | ⟨_ | _, t⟩
  · contradiction
  · contradiction
  · have hq' : (Sum.inr (HetMultiNetQ.sub ((WordPort.finDecoder 2).decode (Encoding.undelimit t))
        ((WordPort.sum hcomPartyPort subNet).queryDecoder.decode (Encoding.dropDelimited t))) :
      (Fin 2 × HComInput) ⊕ HetMultiNetQ 2 Empty fun _ => RoutedNetQ 2 HComInput NQ) =
      Sum.inr (HetMultiNetQ.sub j rq) := hq
    cases hq'
    rfl

private lemma pairSim_sub_decode_of_cond {NQ NR : Type} (subNet : WordPort NQ NR)
    {w : List Bool} {j : Fin 2} (h1 : w.headD false = true)
    (h2 : (WordPort.finDecoder 2).decode (Encoding.undelimit w.tail) = j) :
    (WordInterface.net (hCom2RealNetPortOf subNet)).decodeQuery () w =
      .inr (.sub j ((WordPort.sum hcomPartyPort subNet).queryDecoder.decode
        (Encoding.dropDelimited w.tail))) := by
  rcases hpay : w with _ | ⟨_ | _, _⟩ <;> [exact absurd h1 (by simp [hpay]);
    exact absurd h1 (by simp [hpay]); skip]
  rw [hpay] at h2
  change Sum.inr (HetMultiNetQ.sub (SubRoutedQ := fun _ : Fin 2 => RoutedNetQ 2 HComInput NQ)
    ((WordPort.finDecoder 2).decode _)
    ((WordPort.sum hcomPartyPort subNet).queryDecoder.decode _)) = _
  rw [h2]

private lemma pairSim_sub_branch_ppt {NQ NR : Type} (subNet : WordPort NQ NR)
    (S : Fin 2 → ExecAdversary 2 HComInput HComOutput HComBackdoor (Option HComOutput)
      (RoutedNetQ 2 HComInput NQ) (RoutedNetR HComOutput NR))
    (d : (j : Fin 2) → PPTCertificate (S j)
      (WordInterface.net (WordPort.sum hcomPartyPort hcomBackPort))
      (WordInterface.net (WordPort.sum hcomPartyPort subNet)))
    (j : Fin 2) :
    let iIn := WordInterface.net hCom2RealNetPort
    let iOut := WordInterface.net (hCom2RealNetPortOf subNet)
    Probability.IsOraclePPTOn (Operation := iIn.Channel)
      (WordCodec.callEnc 2 (ch := iOut.Channel)) (encProd encBits encBits) fun call =>
        let rq := (WordPort.sum hcomPartyPort subNet).queryDecoder.decode
          (Encoding.dropDelimited call.request.payload.tail)
        let sDecFn := (finPiCodec fun k => (d k).codec call.param.secParam
          call.param.corrupted).decode call.stateWord
        (fun x : RoutedNetR HComOutput NR × (S j call.param.secParam call.param.corrupted).State =>
            (iOut.reply (.inr (.sub j rq)) (.inr (.inr x.1)),
              (finPiCodec fun k => (d k).codec call.param.secParam call.param.corrupted).enc
                (Function.update sDecFn j x.2))) <$>
          ProbOracleComp.lowerWith iIn call.param.replyBound
            ((pairPortMap j).adapt (((S j call.param.secParam call.param.corrupted).handle
              rq).run (sDecFn j))) := by
  intro iIn iOut
  let chSub : (WordInterface.net (WordPort.sum hcomPartyPort subNet)).Channel := ()
  have had := CertifiedStep.adapt
    (chOut := (WordInterface.net (WordPort.sum hcomPartyPort subNet)).Channel)
    (d j) (pairPortMap j) pairShiftParam pairShiftParam_pt
    (fun _ => rfl) (fun _ => rfl) (pairPortMap_fit j) chSub
    (fun w => Encoding.dropDelimited w.tail) (by realize_ppt) fun _ _ => le_rfl
  have harg : ComputableInPolyTime (fun call : WordCodec.Call 2 iOut.Channel =>
      (call.param, (chSub, call.request.payload),
        (Decoder.finFn 2 Decoder.bits).decode call.stateWord j))
      (WordCodec.callEnc 2 (ch := iOut.Channel)) (Probability.encHandlerCall (encPPTParam 2)
        (encFinite (WordInterface.net (WordPort.sum hcomPartyPort subNet)).Channel) encBits) := by
    have := (Decoder.finFn 2 Decoder.bits).computableInPolyTime
    have := WordCodec.call_param_pt (n := 2) (ch := iOut.Channel)
    have := WordCodec.call_pay_pt (n := 2) (ch := iOut.Channel)
    have := WordCodec.call_sw_pt (n := 2) (ch := iOut.Channel)
    dsimp only [Probability.encHandlerCall]; realize_ppt
  have hpost : ComputableInPolyTime
      (fun z : WordCodec.Call 2 iOut.Channel × (List Bool × List Bool) =>
        (true :: z.2.1, finPiUpdateWord
          (fun k => (d k).codec z.1.param.secParam z.1.param.corrupted) j z.1.stateWord z.2.2))
      (encProd (WordCodec.callEnc 2 (ch := iOut.Channel)) (encProd encBits encBits))
      (encProd encBits encBits) := by
    have := computable_finPiUpdateWord
      (fun k (p : PPTParam 2) => (d k).codec p.secParam p.corrupted) (fun k => (d k).normalize) j
    have := WordCodec.call_param_pt (n := 2) (ch := iOut.Channel)
    have := WordCodec.call_sw_pt (n := 2) (ch := iOut.Channel)
    realize_ppt
  refine ((had.ppt.preprocess harg).map_with
    (f := fun c out => (true :: out.1, finPiUpdateWord
      (fun k => (d k).codec c.param.secParam c.param.corrupted) j c.stateWord out.2))
    hpost).congr fun call _ oracle s => ?_
  refine congrArg (fun p => ProbOracleComp.runWith oracle p s) ?_
  rw [Functor.map_map]
  refine congrArg₂ (fun f p => f <$> p) (funext fun res => Prod.ext rfl ?_) rfl
  exact (finPiUpdateWord_eq (fun k => (d k).codec call.param.secParam call.param.corrupted)
    j call.stateWord res.2)

private lemma pairSimCert_handle {NQ NR : Type} (subNet : WordPort NQ NR)
    (S : Fin 2 → ExecAdversary 2 HComInput HComOutput HComBackdoor (Option HComOutput)
      (RoutedNetQ 2 HComInput NQ) (RoutedNetR HComOutput NR))
    (d : (j : Fin 2) → PPTCertificate (S j)
      (WordInterface.net (WordPort.sum hcomPartyPort hcomBackPort))
      (WordInterface.net (WordPort.sum hcomPartyPort subNet))) :
    let iIn := WordInterface.net hCom2RealNetPort
    let iOut := WordInterface.net (hCom2RealNetPortOf subNet)
    let codec := fun κ C => finPiCodec (fun j => (d j).codec κ C)
    Probability.IsOraclePPTOn (Operation := iIn.Channel)
      (Probability.encHandlerCall (encPPTParam 2) (encFinite iOut.Channel) encBits)
      (encProd encBits encBits) fun x =>
        wordHandle (pairSim S) iIn iOut codec x.1 x.2.1 x.2.2 := by
  intro iIn iOut codec
  have := WordCodec.call_pay_pt (n := 2) (ch := iOut.Channel)
  have := (WordPort.finDecoder 2).computableInPolyTime
  have hbranch := Probability.IsOraclePPTOn.cond
    (by realize_ppt : ComputableInPolyTime
      (fun call : WordCodec.Call 2 iOut.Channel => call.request.payload.headD false)
      (WordCodec.callEnc 2) Encoding.encBool)
    (Probability.IsOraclePPTOn.finite_cases (tagEncoding := encFinEnum (Fin 2))
      (by realize_ppt : ComputableInPolyTime (fun call : WordCodec.Call 2 iOut.Channel =>
        (WordPort.finDecoder 2).decode (Encoding.undelimit call.request.payload.tail))
        (WordCodec.callEnc 2) (encFinEnum (Fin 2)))
      (pairSim_sub_branch_ppt subNet S d)) (pairSim_inl_branch_ppt subNet S d)
  refine (hbranch.of_eq (g := fun call => wordHandle (pairSim S) iIn iOut codec call.param
    (call.request.channel, call.request.payload) call.stateWord) fun call => ?_).preprocess
      (WordCodec.callEnc_of_handler 2)
  dsimp only [wordHandle]
  split_ifs with hw
  · exact (pairSim_lowerWith_sub subNet S d _ _ _ _ _ _ _
      (pairSim_sub_decode_of_cond subNet hw rfl)).symm
  · rw [show call.request.channel = () from rfl,
      pairSim_inl_decode subNet (Bool.eq_false_iff.mpr hw), pairSim_handle_inl]
    symm
    exact (congrArg (Functor.map _) (ProbOracleComp.simulate_map _ _ _)).trans
      (Functor.map_map _ _ _)

private lemma pairSimCert_preserve_sub {NQ NR : Type} (subNet : WordPort NQ NR)
    (S : Fin 2 → ExecAdversary 2 HComInput HComOutput HComBackdoor (Option HComOutput)
      (RoutedNetQ 2 HComInput NQ) (RoutedNetR HComOutput NR))
    (d : (j : Fin 2) → PPTCertificate (S j)
      (WordInterface.net (WordPort.sum hcomPartyPort hcomBackPort))
      (WordInterface.net (WordPort.sum hcomPartyPort subNet)))
    (p : PPTParam 2) (req : (WordInterface.net (hCom2RealNetPortOf subNet)).Channel × List Bool)
    (s : (pairSim S p.secParam p.corrupted).State) (j : Fin 2)
    (rq : RoutedNetQ 2 HComInput NQ)
    (hq : (WordInterface.net (hCom2RealNetPortOf subNet)).decodeQuery req.1 req.2 =
      .inr (.sub j rq))
    (res : List Bool × List Bool)
    (hres : res ∈ OracleComp.support
      (((fun result =>
          ((WordInterface.net (hCom2RealNetPortOf subNet)).reply (.inr (.sub j rq)) result.1,
            (finPiCodec fun j => (d j).codec p.secParam p.corrupted).enc result.2)) <$>
        ProbOracleComp.lowerWith (WordInterface.net hCom2RealNetPort) p.replyBound
          (((pairSim S p.secParam p.corrupted).handle (.inr (.sub j rq))).run
            ((finPiCodec fun j => (d j).codec p.secParam p.corrupted).decode
              ((finPiCodec fun j => (d j).codec p.secParam p.corrupted).enc s)))))) :
    res.2.length ≤
      ((finPiCodec fun j => (d j).codec p.secParam p.corrupted).enc s).length +
        (2 * ((d 0).growth (pairShiftParam p) (Encoding.dropDelimited req.2.tail) +
          (d 1).growth (pairShiftParam p) (Encoding.dropDelimited req.2.tail)) + 4) := by
  let c := fun k => (d k).codec p.secParam p.corrupted
  let sFn : (k : Fin 2) → (S k p.secParam p.corrupted).State :=
    (finPiCodec c).decode ((finPiCodec c).enc s)
  have hcs : ((finPiCodec c).enc sFn).length = ((finPiCodec c).enc s).length :=
    congrArg (fun t => ((finPiCodec c).enc t).length) ((finPiCodec c).decode_enc s)
  have hres' : res ∈ OracleComp.support
      ((fun x : RoutedNetR HComOutput NR × (S j p.secParam p.corrupted).State =>
          (((WordInterface.net (hCom2RealNetPortOf subNet)).reply (.inr (.sub j rq)))
              (Sum.inr (Sum.inr x.1)),
            (finPiCodec fun k => (d k).codec p.secParam p.corrupted).enc
              (Function.update sFn j x.2))) <$>
        ProbOracleComp.lowerWith (WordInterface.net hCom2RealNetPort) p.replyBound
          ((pairPortMap j).adapt (((S j p.secParam p.corrupted).handle rq).run (sFn j)))) := by
    rw [← pairSim_lowerWith_sub subNet S d _ _ _ j rq sFn _ rfl]
    exact hres
  obtain ⟨⟨r', sj'⟩, hy, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hres'
  have hpad := support_lowerWith_portMap_subset (pairPortMap j)
    (pairPortMap_fit j p) (((S j p.secParam p.corrupted).handle rq).run (sFn j)) hy
  have hdec := pairSim_sub_decode subNet hq
  let wTail : List Bool := Encoding.dropDelimited req.2.tail
  have hp : ((c j).enc sj').length ≤ ((c j).enc (sFn j)).length +
      (d j).growth (pairShiftParam p) wTail := by
    refine (d j).preserve ⟨p.secParam, p.replyBound + pairCNone, p.corrupted⟩
      ((), wTail) (sFn j) (((WordPort.sum hcomPartyPort subNet).reply r', (c j).enc sj')) ?_
    dsimp only [wordHandle]
    rw [show (WordInterface.net (WordPort.sum hcomPartyPort subNet)).decodeQuery () wTail = rq
      from hdec.symm, WordCodec.decode_enc]
    exact OracleComp.mem_supportWith_map_iff.mpr ⟨(r', sj'), hpad, rfl⟩
  have hu := (length_finPiCodec_update_le c sFn j sj' hp).trans (by rw [hcs])
  have hsum : (d j).growth (pairShiftParam p) wTail ≤
      (d 0).growth (pairShiftParam p) wTail +
      (d 1).growth (pairShiftParam p) wTail := by
    fin_cases j <;> simp
  dsimp only [c, wTail, sFn] at hu hsum
  exact hu.trans (by omega)

private lemma pairSimCert_preserve {NQ NR : Type} (subNet : WordPort NQ NR)
    (S : Fin 2 → ExecAdversary 2 HComInput HComOutput HComBackdoor (Option HComOutput)
      (RoutedNetQ 2 HComInput NQ) (RoutedNetR HComOutput NR))
    (d : (j : Fin 2) → PPTCertificate (S j)
      (WordInterface.net (WordPort.sum hcomPartyPort hcomBackPort))
      (WordInterface.net (WordPort.sum hcomPartyPort subNet)))
    (p : PPTParam 2) (req : (WordInterface.net (hCom2RealNetPortOf subNet)).Channel × List Bool)
    (s : (pairSim S p.secParam p.corrupted).State) (res : List Bool × List Bool)
    (hres : res ∈ OracleComp.support
      (wordHandle (pairSim S) (WordInterface.net hCom2RealNetPort)
        (WordInterface.net (hCom2RealNetPortOf subNet))
        (fun κ C => finPiCodec (fun j => (d j).codec κ C)) p req
        ((finPiCodec fun j => (d j).codec p.secParam p.corrupted).enc s))) :
    res.2.length ≤
      ((finPiCodec fun j => (d j).codec p.secParam p.corrupted).enc s).length +
        (2 * ((d 0).growth (pairShiftParam p) (Encoding.dropDelimited req.2.tail) +
          (d 1).growth (pairShiftParam p) (Encoding.dropDelimited req.2.tail)) + 4) := by
  let c := fun j => (d j).codec p.secParam p.corrupted
  dsimp only [wordHandle] at hres
  cases hq : (WordInterface.net (hCom2RealNetPortOf subNet)).decodeQuery req.1 req.2 with
  | inl qInl =>
    rw [hq] at hres
    rw [pairSim_handle_inl S qInl ((finPiCodec c).decode ((finPiCodec c).enc s)),
      ProbOracleComp.lowerWith, ProbOracleComp.simulate_map, Functor.map_map] at hres
    obtain ⟨_, _, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hres
    change ((finPiCodec c).enc ((finPiCodec c).decode ((finPiCodec c).enc s))).length ≤ _
    rw [(finPiCodec c).decode_enc s]
    exact Nat.le_add_right _ _
  | inr qNet =>
    rcases qNet with e | ⟨j, rq⟩
    · exact Empty.elim e
    · rw [hq] at hres
      exact pairSimCert_preserve_sub subNet S d p req s j rq hq res hres

private noncomputable def pairSimCert {NQ NR : Type} (subNet : WordPort NQ NR)
    (S : Fin 2 → ExecAdversary 2 HComInput HComOutput HComBackdoor (Option HComOutput)
      (RoutedNetQ 2 HComInput NQ) (RoutedNetR HComOutput NR))
    (d : (j : Fin 2) → PPTCertificate (S j)
      (WordInterface.net (WordPort.sum hcomPartyPort hcomBackPort))
      (WordInterface.net (WordPort.sum hcomPartyPort subNet))) :
    PPTCertificate (pairSim S) (WordInterface.net hCom2RealNetPort)
      (WordInterface.net (hCom2RealNetPortOf subNet)) where
  codec κ C := finPiCodec (fun j => (d j).codec κ C)
  init := isPPTOn_finPiCodec_init
    (fun j (p : PPTParam 2) => (S j p.secParam p.corrupted).init)
    (fun j (p : PPTParam 2) => (d j).codec p.secParam p.corrupted)
    (fun j => (d j).init)
  handle := pairSimCert_handle subNet S d
  normalize := computable_finPiCodec_normalize
    (fun (j : Fin 2) (p : PPTParam 2) => (d j).codec p.secParam p.corrupted)
    (fun j => (d j).normalize)
  growth p w :=
    2 * ((d 0).growth (pairShiftParam p) (Encoding.dropDelimited w.tail) +
      (d 1).growth (pairShiftParam p) (Encoding.dropDelimited w.tail)) + 4
  growth_poly := by
    have harg : ComputableInPolyTime
        (fun pair : PPTParam 2 × List Bool =>
          (pairShiftParam pair.1, Encoding.dropDelimited pair.2.tail))
        (encProd (encPPTParam 2) encBits) (encProd (encPPTParam 2) encBits) := by
      have hshift := pairShiftParam_pt
      realize_ppt
    have hd0 := PolyBounded.comp (d 0).growth_poly harg.polyBounded_length
    have hd1 := PolyBounded.comp (d 1).growth_poly harg.polyBounded_length
    exact ((PolyBounded.const 2).mul (hd0.add hd1)).add (PolyBounded.const 4)
  preserve := pairSimCert_preserve subNet S d

/-- The two-session simulator `multiHybridSim S` for `hCom2Hybrid` is uniform strict PPT over any
subroutine network port `subNet` whenever `S 0` and `S 1` are. -/
theorem hCom2_multiHybridSim_isPPT {NQ NR : Type} (subNet : WordPort NQ NR)
    (S : Fin 2 → ExecAdversary 2 HComInput HComOutput HComBackdoor (Option HComOutput)
      (RoutedNetQ 2 HComInput NQ) (RoutedNetR HComOutput NR))
    (hS : ∀ j : Fin 2, (S j).IsPPT (WordPort.sum hcomPartyPort hcomBackPort)
      (WordPort.sum hcomPartyPort subNet)) :
    Adversary.IsPPT (multiHybridSim S) hCom2RealNetPort (hCom2RealNetPortOf subNet) := by
  obtain ⟨d0⟩ := hS 0
  obtain ⟨d1⟩ := hS 1
  exact ⟨pairSimCert subNet S fun | ⟨0, _⟩ => d0 | ⟨1, _⟩ => d1⟩

private abbrev pairSimScale : ℕ :=
  max (Encoding.delimit (encFinEnum (Fin 2) 0)).length
    (Encoding.delimit (encFinEnum (Fin 2) 1)).length + 2

private lemma pairSim_sends {NQ NR : Type} (subNet : WordPort NQ NR)
    (S : Fin 2 → ExecAdversary 2 HComInput HComOutput HComBackdoor (Option HComOutput)
      (RoutedNetQ 2 HComInput NQ) (RoutedNetR HComOutput NR))
    {b0 b1 : PPTParam 2 → List Bool → ℕ}
    (c0 : ∀ p w s, OracleComp.IsCostBounded
      (WordInterface.net (WordPort.sum hcomPartyPort hcomBackPort)).requestCost
      (((S 0 p.secParam p.corrupted).handle
        ((WordPort.sum hcomPartyPort subNet).queryDecoder.decode w)).run s) (b0 p w))
    (c1 : ∀ p w s, OracleComp.IsCostBounded
      (WordInterface.net (WordPort.sum hcomPartyPort hcomBackPort)).requestCost
      (((S 1 p.secParam p.corrupted).handle
        ((WordPort.sum hcomPartyPort subNet).queryDecoder.decode w)).run s) (b1 p w))
    (p : PPTParam 2) (w : List Bool) (s : (pairSim S p.secParam p.corrupted).State) :
    OracleComp.IsCostBounded (WordInterface.net hCom2RealNetPort).requestCost
      (((pairSim S p.secParam p.corrupted).handle
        ((hCom2RealNetPortOf subNet).queryDecoder.decode w)).run s)
      ((b0 p (Encoding.dropDelimited w.tail) + b1 p (Encoding.dropDelimited w.tail)) *
        pairSimScale +
        ((hcomPartyPort.query (hcomPartyPort.queryDecoder.decode w.tail)).length + 2)) := by
  cases hq : (hCom2RealNetPortOf subNet).queryDecoder.decode w with
  | inl qInl =>
    have hq' : qInl = hcomPartyPort.queryDecoder.decode w.tail := by
      cases w with
      | nil => exact Sum.inl.inj hq.symm
      | cons b t => cases b <;> first | exact Sum.inl.inj hq.symm | cases hq
    rw [hq', pairSim_handle_inl (S := S)]
    exact ((OracleComp.isCostBounded_map_iff _ _ _).mpr (OracleComp.IsCostBounded.query
      (cost := (WordInterface.net hCom2RealNetPort).requestCost) (.inr (.inl _)))).mono
      (Nat.le_add_left _ _)
  | inr qNet =>
    rcases qNet with e | ⟨j, rq⟩
    · exact Empty.elim e
    · dsimp only [pairSim, multiHybridSim, pkgMultiHybridSim, pkgMultiHybridSimMachine, StateT.run]
      refine (isCostBounded_liftPkgMultiSubNet (multiReplyPkg 2 HComOutput (Option HComOutput)) j
        (WordPort.sum hcomPartyPort hcomBackPort) hCom2RealNetPort pairSimScale (fun q => ?_)
        (B := b0 p _ + b1 p _) ?_).mono (Nat.le_add_right _ _)
      · have hreq := congrArg List.length ((pairPortMap j).wordMap_request q)
        simp only [pairPortMap, WordInterface.net, List.length_cons, List.length_append] at hreq
        have hKj : 1 + (Encoding.delimit (encFinEnum (Fin 2) j)).length + 1 ≤ pairSimScale := by
          fin_cases j
          · exact Nat.add_le_add_right (le_max_left _ _) 2
          · exact Nat.add_le_add_right (le_max_right _ _) 2
        rw [Nat.succ_mul]
        exact (Nat.add_le_add_right
          (Nat.le_mul_of_pos_right _ (show 0 < pairSimScale by omega)) pairSimScale).trans'
          (by omega)
      · refine (OracleComp.isCostBounded_map_iff _ _ _).mpr ?_
        rw [pairSim_sub_decode subNet hq]
        fin_cases j
        · exact (c0 p _ (s 0)).mono (Nat.le_add_right _ _)
        · exact (c1 p _ (s 1)).mono (Nat.le_add_left _ _)

/-- The two-session simulator `multiHybridSim S` for `hCom2Hybrid` satisfies
`AdversaryRequestCostBounded` over any subroutine network port `subNet` whenever both `S 0` and
`S 1` do (without requiring `SteadyAdversaryAdmissible`). -/
theorem adversaryRequestCostBounded_hCom2_multiHybridSim {NQ NR : Type} (subNet : WordPort NQ NR)
    (S : Fin 2 → ExecAdversary 2 HComInput HComOutput HComBackdoor (Option HComOutput)
      (RoutedNetQ 2 HComInput NQ) (RoutedNetR HComOutput NR))
    (hS : ∀ j : Fin 2, AdversaryRequestCostBounded (WordPort.sum hcomPartyPort hcomBackPort)
      (WordPort.sum hcomPartyPort subNet) (S j)) :
    AdversaryRequestCostBounded hCom2RealNetPort (hCom2RealNetPortOf subNet)
      (multiHybridSim S) := by
  obtain ⟨b0, hb0, c0⟩ := hS 0
  obtain ⟨b1, hb1, c1⟩ := hS 1
  have hdrop : ComputableInPolyTime
      (fun x : PPTParam 2 × List Bool => (x.1, Encoding.dropDelimited x.2.tail))
      (encProd (encPPTParam 2) encBits) (encProd (encPPTParam 2) encBits) := by
    realize_ppt
  have hp : ComputableInPolyTime
      (fun x : PPTParam 2 × List Bool =>
        (hcomPartyPort.query (hcomPartyPort.queryDecoder.decode x.2.tail)).length + 2)
      (encProd (encPPTParam 2) encBits) encUnary := by
    have _ := hcomPartyPort.queryDecoder.computableInPolyTime.encoding_comp
    realize_ppt
  exact ⟨fun p w =>
      (b0 p (Encoding.dropDelimited w.tail) + b1 p (Encoding.dropDelimited w.tail)) * pairSimScale +
        ((hcomPartyPort.query (hcomPartyPort.queryDecoder.decode w.tail)).length + 2),
    (((hb0.comp hdrop.polyBounded_length).add (hb1.comp hdrop.polyBounded_length)).mul
      (.const pairSimScale)).add hp.polyBounded,
    pairSim_sends subNet S c0 c1⟩

/-- The two-session simulator `multiHybridSim S` for `hCom2Hybrid` is `SteadyAdversaryAdmissible`
over any subroutine network port `subNet` whenever both `S 0` and `S 1` are. -/
theorem steadyAdversaryAdmissible_hCom2_multiHybridSim {NQ NR : Type} (subNet : WordPort NQ NR)
    (S : Fin 2 → ExecAdversary 2 HComInput HComOutput HComBackdoor (Option HComOutput)
      (RoutedNetQ 2 HComInput NQ) (RoutedNetR HComOutput NR))
    (hS : ∀ j : Fin 2, SteadyAdversaryAdmissible (WordPort.sum hcomPartyPort hcomBackPort)
      (WordPort.sum hcomPartyPort subNet) (S j)) :
    SteadyAdversaryAdmissible hCom2RealNetPort (hCom2RealNetPortOf subNet) (multiHybridSim S) := by
  obtain ⟨⟨d0, hs0⟩, b0, hb0, c0⟩ := hS 0
  obtain ⟨⟨d1, hs1⟩, b1, hb1, c1⟩ := hS 1
  refine ⟨⟨pairSimCert subNet S (fun | 0 => d0 | 1 => d1), fun p b w => Nat.add_le_add_right
      (Nat.mul_le_mul_left 2 (Nat.add_le_add
        (hs0 (pairShiftParam p) (b + pairCNone) _)
        (hs1 (pairShiftParam p) (b + pairCNone) _))) 4⟩,
    fun p w =>
      (b0 p (Encoding.dropDelimited w.tail) + b1 p (Encoding.dropDelimited w.tail)) * pairSimScale +
        ((hcomPartyPort.query (hcomPartyPort.queryDecoder.decode w.tail)).length + 2),
    ?_, pairSim_sends subNet S c0 c1⟩
  have _ := hcomPartyPort.queryDecoder.computableInPolyTime.encoding_comp
  realize_ppt

end ComposeTwoSessions

end Cslib.Crypto.Protocols.UC

end
