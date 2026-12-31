/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.PPT.AdaptiveGlobalSetupExecCut.Core
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Crypto.Protocols.UC.PPT.AdaptiveGlobalSetupExecCut.Internal
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Strict-PPT and reachable reply-bound lifts for the open router and absorbed parent

Original library infrastructure (no cited theorem) proving uniform strict-PPT and `.erasing`
`Machine.IsReachableReplyBounded` closure for `adaptiveGOpenRouter` and `absorbAdaptiveGMachine` of
`CslibFrontier.Crypto.Protocols.UC.PPT.AdaptiveGlobalSetupExecCut.Core` over every shared setup
interface `iG : WordInterface GSpec` (including `WordInterface.empty` and multi-channel dependent
setups), reusing `absorbAdaptiveMachine_isPPT` through the privately imported raw bitstring tunnel
of `CslibFrontier.Crypto.Protocols.UC.PPT.AdaptiveGlobalSetupExecCut.Internal`.

## Main results

* `Cslib.Crypto.Protocols.UC.AdaptiveGlobalProtocol.IsPPT.adaptiveGOpenRouter`,
  `Cslib.Crypto.Protocols.UC.AdaptiveGlobalProtocol.IsReachableReplyBounded.adaptiveGOpenRouter`.
* `Cslib.Crypto.Protocols.UC.AdaptiveGlobalHybridProtocol.IsPPT.absorbAdaptiveGMachine`,
  `UC.AdaptiveGlobalHybridProtocol.IsReachableReplyBounded.absorbAdaptiveGMachine`.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Probability Turing.MultiTapeTM AdaptiveGlobalSetupPPTInternal

/-! ### 1. Raw party-port tunnel for `absorbAdaptiveMachine` -/

section RawPartyTunnel

private def importSimComp {ιJ ιK ιL : Type} {J : ιJ → Type} {K : ιK → Type} {L : ιL → Type}
    {iJ : WordInterface J} {iK : WordInterface K} {iL : WordInterface L}
    {τ₁ : (q : ιJ) → ProbOracleComp K (J q)} {τ₂ : (q : ιK) → ProbOracleComp L (K q)}
    (s₁ : ImportSim iJ iK τ₁) (s₂ : ImportSim iK iL τ₂) :
    ImportSim iJ iL (fun q => ProbOracleComp.simulate τ₂ (τ₁ q)) :=
  ⟨fun b => s₁.shift (s₂.shift b), s₁.shift_poly.comp s₂.shift_poly,
    fun b req => ProbOracleComp.simulate (s₂.hdl b) (s₁.hdl (s₂.shift b) req),
    s₁.hdl_ppt.isOraclePPTOn_simulate ((s₂.shift_poly.comp (.fst _ _)).prod (.snd _ _))
      (s₂.hdl_ppt.preprocess (prepare := fun x : (ℕ × _) × _ => (Prod.fst x.1, x.2))
        (((ComputableInPolyTime.fst _ _).comp (.fst _ _)).prod (.snd _ _))), fun b B hB q => by
      rw [← ProbOracleComp.simulate_simulate, s₁.sim_query (s₂.shift b) B hB q,
        s₂.simulate_lowerWith le_rfl]⟩

private def importSimSum {ι₁ ι₂ ιK : Type} {J₁ : ι₁ → Type} {J₂ : ι₂ → Type} {K : ιK → Type}
    {i₁ : WordInterface J₁} {i₂ : WordInterface J₂} {iK : WordInterface K}
    {τ₁ : (q : ι₁) → ProbOracleComp K (J₁ q)} {τ₂ : (q : ι₂) → ProbOracleComp K (J₂ q)}
    (s₁ : ImportSim i₁ iK τ₁) (s₂ : ImportSim i₂ iK τ₂) :
    ImportSim (i₁.sum i₂) iK
      (Sum.rec (motive := fun q => ProbOracleComp K ((J₁ ⊕ₒ J₂) q)) τ₁ τ₂) :=
  let hdl (b : ℕ) (req : (i₁.Channel ⊕ i₂.Channel) × List Bool) :=
    match req.1 with | .inl c => s₁.hdl b (c, req.2) | .inr c => s₂.hdl b (c, req.2)
  ⟨fun b => s₁.shift b + s₂.shift b, by
      have := s₁.shift_poly
      have := s₂.shift_poly
      realize_ppt,
    hdl, IsOraclePPTOn.finite_cases (tagEncoding := encFinite (i₁.Channel ⊕ i₂.Channel))
      (tag := fun x : ℕ × ((i₁.Channel ⊕ i₂.Channel) × List Bool) => Prod.fst x.2)
      (branch := fun ch x => hdl x.1 (ch, Prod.snd x.2))
      ((ComputableInPolyTime.fst _ _).comp (.snd _ _)) fun
        | .inl c => s₁.hdl_ppt.preprocess
            (prepare := fun x : ℕ × (_ × List Bool) => (x.1, (c, Prod.snd x.2))) (by realize_ppt)
        | .inr c => s₂.hdl_ppt.preprocess
            (prepare := fun x : ℕ × (_ × List Bool) => (x.1, (c, Prod.snd x.2))) (by realize_ppt),
    fun b B hB => fun
      | .inl q => s₁.sim_query b B ((Nat.le_add_right _ _).trans hB) q
      | .inr q => s₂.sim_query b B ((Nat.le_add_left _ _).trans hB) q⟩

variable {n : ℕ} {ι ιK α : Type} {I : ι → Type} {K : ιK → Type}

private abbrev uPort : WordPort Unit Unit := WordPort.ofDecoder Decoder.unit Decoder.unit

private noncomputable def toRawPartyMap [NeZero n] (iI : WordInterface I) :
    WordInterface.PortMap iI (WordInterface.net (WordPort.party (n := n) (rawPort iI))) :=
  ⟨fun q => (0, (some (iI.channel q), iI.request q)), fun q r => iI.decodeReply q (r.getD []),
    fun _ => (), fun c w => (WordPort.party (n := n) (rawPort iI)).query (0, (some c, w)),
    fun _ u => u.tail, fun _ => rfl, fun _ => rfl, fun _ u => by cases u <;> rfl, by
      have : ComputableInPolyTime (fun c : iI.Channel => (some c : Option iI.Channel))
          (encFinite iI.Channel) (encFinite (Option iI.Channel)) := .of_finite _
      change ComputableInPolyTime (fun x : iI.Channel × List Bool =>
        delimit (encFinEnum (Fin n) (0 : Fin n)) ++
          (delimit (encFinite (Option iI.Channel) (some x.1)) ++ x.2)) _ _
      realize_ppt,
    by realize_ppt⟩

private noncomputable def toRawHybrid [NeZero n] {In Out NetQ NetR View : Type}
    (iI : WordInterface I) (P : AdaptiveGlobalProtocol n In Out NetQ NetR View I) :
    AdaptiveHybridProtocol n In Out NetQ NetR (Option iI.Channel × List Bool) (List Bool) View :=
  ⟨fun κ => mapImport (fun q => (toRawPartyMap (n := n) iI).replyBack q <$>
      ProbOracleComp.query ((toRawPartyMap (n := n) iI).queryMap q)) (P.machine κ),
    P.view, P.onCorrupt, P.memory⟩

private def fromRawPartyQ (iI : WordInterface I) :
    (q : AdaptivePartyQ n (Option iI.Channel × List Bool)) →
      ProbOracleComp I (adaptivePartySpec n (Option iI.Channel × List Bool) (List Bool) q)
  | .party _ p => some <$> rawQuery iI p
  | .status => pure (∅ : Finset (Fin n))

private noncomputable def fromRawPartySim [NeZero n] (iI : WordInterface I) :
    ImportSim (WordInterface.adaptiveParty (WordPort.party (n := n) (rawPort iI))) iI
      (fromRawPartyQ iI) :=
  let hbd := exists_polytime_replyNorm_bound iI
  let wEmpty := encFinite (Finset (Fin n)) ∅
  let iJ := WordInterface.adaptiveParty (WordPort.party (n := n) (rawPort iI))
  let hdl₀ (b : ℕ) (c : Bool) (w : List Bool) : FunctionOracleComp iI.Channel (List Bool) :=
    if c = true then pure wEmpty else ([true] ++ ·) <$> rawReplyHdl iI iI id b (dropDelimited w)
  let hdl (b : ℕ) (req : iJ.Channel × List Bool) := hdl₀ b req.1 req.2
  { shift := fun b => hbd.choose b + wEmpty.length + 1
    shift_poly := by
      have := hbd.choose_spec.1
      realize_ppt
    hdl := hdl
    hdl_ppt := IsOraclePPTOn.cond
      ((ComputableInPolyTime.of_finite (id : Bool → Bool) :
          ComputableInPolyTime id (encFinite Bool) encBool).comp
        ((ComputableInPolyTime.fst _ _).comp (.snd _ _)))
      (ComputableInPolyTime.const wEmpty).isOraclePPTOn
      ((isOraclePPTOn_rawReplyHdl iI iI id (lim := fun x : ℕ × (Bool × List Bool) => x.1)
        (req := fun x => dropDelimited (Prod.snd x.2)) (.fst _ _)
        (by realize_ppt)).map (f := (true :: ·)) (by realize_ppt))
    sim_query := fun b B hB q => by
      rw [WordInterface.lowerQuery, ProbOracleComp.simulate_map, ProbOracleComp.simulate_map,
        ProbOracleComp.simulate_query]
      rcases q with ⟨j, p⟩ | _
      · change (WordPort.party (n := n) (rawPort iI)).replyDecoder.decode <$>
            (List.take B <$> (([true] ++ ·) <$> rawReplyHdl iI iI id b
              (dropDelimited ((WordPort.party (n := n) (rawPort iI)).query (j, p))))) =
          ProbOracleComp.lowerWith iI b (some <$> rawQuery iI p)
        rw [show dropDelimited ((WordPort.party (n := n) (rawPort iI)).query (j, p)) =
              (rawPort iI).query p from dropDelimited_delimit_append _ _,
          take_rawReplyHdl_eq iI iI id [true]
            (fun c w u => (Nat.add_le_add_right (hbd.choose_spec.2 b c w u) 1).trans
              (show hbd.choose b + 1 ≤ B by omega))
            (show 1 ≤ B by omega) p, Functor.map_map, ProbOracleComp.lowerWith_map]
        dsimp only [rawReplyHdl]
        rw [(rawPort iI).queryDecoder.decode_enc]
        rcases p with ⟨_ | c, w⟩
        · rfl
        · exact congrArg (some <$> ·) (ProbOracleComp.lowerWith_map ..).symm
      · change (Decoder.finite (Finset (Fin n))).decode <$> (List.take B <$> pure wEmpty) =
          ProbOracleComp.lowerWith iI b (pure (∅ : Finset (Fin n)))
        rw [map_pure, map_pure, List.take_of_length_le (show wEmpty.length ≤ B by omega),
          ProbOracleComp.lowerWith_pure]
        exact congrArg pure ((Decoder.finite (Finset (Fin n))).decode_enc ∅) }

private abbrev rawTau {AdvQ AdvR : Type} (iI : WordInterface I)
    (τI : (q : ι) → ProbOracleComp K (I q)) (τN : AdvQ → ProbOracleComp K AdvR) :
    (q : AdaptivePartyQ n (Option iI.Channel × List Bool) ⊕ AdvQ) →
      ProbOracleComp K ((adaptivePartySpec n (Option iI.Channel × List Bool) (List Bool) ⊕ₒ
        netSpec AdvQ AdvR) q) :=
  Sum.rec (motive := fun q => ProbOracleComp K
      ((adaptivePartySpec n (Option iI.Channel × List Bool) (List Bool) ⊕ₒ netSpec AdvQ AdvR) q))
    (fun p => ProbOracleComp.simulate τI (fromRawPartyQ iI p)) τN

private theorem simulate_fromRaw_liftSubParty [NeZero n] {AdvQ AdvR : Type} (iI : WordInterface I)
    (τI : (q : ι) → ProbOracleComp K (I q)) (τN : AdvQ → ProbOracleComp K AdvR)
    (prog : ProbOracleComp I α) :
    ProbOracleComp.simulate (rawTau (n := n) iI τI τN)
      (liftSubParty (ProbOracleComp.simulate (fun q => (toRawPartyMap (n := n) iI).replyBack q <$>
        ProbOracleComp.query ((toRawPartyMap (n := n) iI).queryMap q)) prog)) =
      ProbOracleComp.simulate τI prog := by
  induction prog using ProbOracleComp.induction with
  | pure _ => rfl
  | sample_bind _ _ ih =>
    simp only [ProbOracleComp.simulate_bind, ProbOracleComp.simulate_sample, liftSubParty_bind,
      liftSubParty_sample]
    exact bind_congr ih
  | query_bind q _ ih =>
    rw [ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query, liftSubParty_bind,
      ProbOracleComp.simulate_bind, ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query]
    refine (congrArg (· >>= _) ?_).trans (bind_congr ih)
    refine (congrArg (ProbOracleComp.simulate (rawTau (n := n) iI τI τN))
      ((congrArg liftSubParty (map_eq_pure_bind ..)).trans
        ((liftSubParty_bind ..).trans (congrArg (· >>= _) (liftSubParty_query ..))))).trans ?_
    refine (ProbOracleComp.simulate_bind ..).trans ((congrArg (· >>= _)
      ((ProbOracleComp.simulate_query ..).trans (ProbOracleComp.simulate_map ..))).trans
      ((bind_map_left ..).trans ?_))
    have hc := congrArg (ProbOracleComp.simulate τI) (rawQuery_cancel iI q)
    rw [ProbOracleComp.simulate_map, ProbOracleComp.simulate_query, map_eq_pure_bind] at hc
    exact hc

end RawPartyTunnel

/-! ### 2. Open router and absorbed hybrid parent closure -/

section RouterAndParent

variable {n : ℕ} {In Out NetQ NetR SubIn SubOut View Viewρ NQ NR View₁ ιG : Type}
  {GSpec : ιG → Type} {party : WordPort (Fin n × In) (Option Out)} {net : WordPort NetQ NetR}
  {subParty : WordPort (Fin n × SubIn) (Option SubOut)} {nq : WordPort NQ NR}
  {encView : View ↪ List Bool} {dView : Decoder encView}
  {encViewρ : Viewρ ↪ List Bool} {dViewρ : Decoder encViewρ}
  {encView₁ : View₁ ↪ List Bool} {iG : WordInterface GSpec}

private noncomputable abbrev rawAbsorbM [NeZero n] {ιI : Type} {I : ιI → Type}
    (V₁ : Type) (iI : WordInterface I) (mode : CorruptionMode) (C : Finset (Fin n))
    (P : AdaptiveGlobalProtocol n In Out NetQ NetR View I) (κ : ℕ) :=
  absorbAdaptiveMachine (NQ := Unit) (NR := Unit) (View₁ := V₁) mode C (toRawHybrid iI P) κ

private theorem lower_forward_eq {ιK α S : Type} {K : ιK → Type} (iK : WordInterface K)
    (b : ℕ) (c : ProbOracleComp K (α × S)) (rep : α → List Bool) (enc : S → List Bool)
    (s : S) (q₁ q₂ : ιK) (g : List Bool → List Bool) (hq : q₁ = q₂)
    (hc : (fun y => (rep y.1, y.2)) <$> c =
      (fun r => (g (iK.reply q₁ r), s)) <$> ProbOracleComp.query q₁) :
    (fun y => (rep y.1, enc y.2)) <$> ProbOracleComp.lowerWith iK b c =
      (fun out => (g out.1, out.2)) <$> ((fun r => (r, enc s)) <$>
        (iK.reply q₂ <$> ProbOracleComp.lowerWith iK b (ProbOracleComp.query q₂))) := by
  subst hq
  have h := congrArg (fun t => (fun y : List Bool × S => (y.1, enc y.2)) <$>
    ProbOracleComp.lowerWith iK b t) hc
  simp only [ProbOracleComp.lowerWith_map, Functor.map_map] at h ⊢
  exact h

private theorem isPPT_of_rawAbsorb [NeZero n] {ιI ιK V₁ AQ AR : Type}
    {I : ιI → Type} {K : ιK → Type} {iI : WordInterface I} {iK : WordInterface K}
    {encV₁ : V₁ ↪ List Bool} (dV₁ : Decoder encV₁) {adv : WordPort AQ AR}
    (mode : CorruptionMode) {C₀ : ℕ → Finset (Fin n)}
    (hC₀ : ComputableInPolyTime C₀ encUnary (encFinite (Finset (Fin n))))
    (hparty : ComputableInPolyTime (fun w => (party.queryDecoder.decode w).1)
      encBits (encFinite (Fin n)))
    {P : AdaptiveGlobalProtocol n In Out NetQ NetR View I} (hP : P.IsPPT party net dView iI)
    {τI : (q : ιI) → ProbOracleComp K (I q)}
    {τN : AdaptiveNetQ n (Option iI.Channel × List Bool) Unit →
      ProbOracleComp K (AdaptiveNetR (List Bool) Unit V₁)}
    (sParty : ImportSim (WordInterface.adaptiveParty (WordPort.party (n := n) (rawPort iI))) iK
      (fun p => ProbOracleComp.simulate τI (fromRawPartyQ iI p)))
    (sNet : ImportSim (WordInterface.net
      (WordPort.adaptiveNet (WordPort.party (n := n) (rawPort iI)) uPort dV₁)) iK τN)
    (hdl : (κ : ℕ) → (q : AdaptivePartyQ n In ⊕ AQ ⊕ ιG) →
      StateT (AdaptiveRouterState (P.machine κ).State View n) (ProbOracleComp K)
        (adaptiveGSpec n In Out AQ AR GSpec q))
    (chG : iG.Channel → iK.Channel)
    (hp : ∀ κ i x s, (hdl κ (.inl (.party i x))).run s =
      if i ∈ s.corrupted then pure (none, s)
      else ProbOracleComp.simulate τI (P.step κ (.inl (i, x)) s))
    (hs : ∀ κ s, (hdl κ (.inl .status)).run s = pure (s.corrupted, s))
    (hG : ∀ κ cG w s, (fun y => (iG.reply (iG.decodeQuery cG w) y.1, y.2)) <$>
        (hdl κ (.inr (.inr (iG.decodeQuery cG w)))).run s =
      (fun r => (iK.reply (iK.decodeQuery (chG cG) w) r, s)) <$>
        ProbOracleComp.query (iK.decodeQuery (chG cG) w))
    (hnet : ∀ cert : PPTCertificate (fun κ (_ : Finset (Fin 0)) =>
        mapImport (rawTau iI τI τN) (rawAbsorbM V₁ iI mode (C₀ κ) P κ)) iK
        (WordInterface.adaptiveExec party (adaptiveOuterNetPort party net
          (WordPort.party (n := n) (rawPort iI)) uPort dView dV₁)),
      ∃ g : PPTParam 0 → List Bool → ℕ,
        PolyBounded (fun x : PPTParam 0 × List Bool => (encProd (encPPTParam 0) encBits x).length)
          (fun x => g x.1 x.2) ∧ (∀ p w, cert.growth p w ≤ g p w) ∧
        CertifiedStep cert iK (chOut := (WordInterface.adaptiveGExec party adv iG).Channel) g
          (fun p _ w st => wordHandle
            (fun κ _ => ⟨_, (rawAbsorbM V₁ iI mode (C₀ κ) P κ).init, hdl κ⟩)
            iK (WordInterface.adaptiveGExec party adv iG) cert.codec p (.inr (.inl ()), w) st)) :
    Machine.IsPPTFamily (n := 0)
      (fun κ _ => ⟨_, (rawAbsorbM V₁ iI mode (C₀ κ) P κ).init, hdl κ⟩)
      iK (WordInterface.adaptiveGExec party adv iG) := by
  obtain ⟨cP⟩ := hP
  let sRaw := ImportSim.ofPortMap (toRawPartyMap (n := n) iI) 0 fun _ u => by
    simpa only [toRawPartyMap, List.length_tail, add_zero] using Nat.sub_le u.length 1
  have hR : (toRawHybrid iI P).IsPPT party net (WordPort.party (rawPort iI)) dView :=
    ⟨⟨sRaw.mapCert cP.machine, cP.view_poly, cP.viewBound, cP.viewBound_poly, cP.view_le,
      cP.onCorrupt_poly, cP.corruptGrowth, cP.corruptGrowth_poly, cP.corrupt_le⟩⟩
  obtain ⟨c₀⟩ := absorbAdaptiveMachine_isPPT (nq := uPort) mode hC₀ dV₁ hparty hR
  let cert := (importSimSum sParty sNet).mapCert c₀
  obtain ⟨g, hgP, hgle, hstepN⟩ := hnet cert
  have hstep : CertifiedStep cert iK (chOut := (WordInterface.adaptiveGExec party adv iG).Channel) g
      (fun p ch w st => wordHandle
        (fun κ _ => ⟨_, (rawAbsorbM V₁ iI mode (C₀ κ) P κ).init, hdl κ⟩)
        iK (WordInterface.adaptiveGExec party adv iG) cert.codec p (ch, w) st) := by
    refine CertifiedStep.byChannel fun ch => ?_
    rcases ch with (_ | _) | ⟨⟨⟩⟩ | cG
    · refine (CertifiedStep.pass cert (.inl false) id .id' hgle).congr fun p _ w st => ?_
      refine congrArg (fun c =>
        (fun r : Option Out × AdaptiveRouterState (P.machine p.secParam).State View n =>
          (party.reply r.1, (cert.codec p.secParam p.corrupted).enc r.2)) <$>
        ProbOracleComp.lowerWith iK p.replyBound c) ?_
      let s : AdaptiveRouterState (P.machine p.secParam).State View n :=
        (cert.codec p.secParam p.corrupted).decode st
      refine (hp p.secParam _ _ s).trans ?_
      by_cases hi : (party.queryDecoder.decode w).1 ∈ s.corrupted
      · exact (ite_eq_left hi).trans ((ProbOracleComp.simulate_pure ..).symm.trans
          (congrArg (ProbOracleComp.simulate (rawTau iI τI τN)) (ite_eq_left hi).symm))
      · refine (ite_eq_right hi).trans (Eq.trans ?_
          (congrArg (ProbOracleComp.simulate (rawTau iI τI τN)) (ite_eq_right hi).symm))
        exact (ProbOracleComp.simulate_map ..).trans ((map_eq_pure_bind ..).trans
          ((congrArg (· >>= _) (simulate_fromRaw_liftSubParty iI τI τN _).symm).trans
            ((bind_congr fun ⟨_, _⟩ => (ProbOracleComp.simulate_pure ..).symm).trans
              (ProbOracleComp.simulate_bind ..).symm)))
    · refine (CertifiedStep.pass cert (.inl true) id .id' hgle).congr fun p _ w st =>
        congrArg (fun c =>
          (fun r : Finset (Fin n) × AdaptiveRouterState (P.machine p.secParam).State View n =>
            (encFinite (Finset (Fin n)) r.1, (cert.codec p.secParam p.corrupted).enc r.2)) <$>
          ProbOracleComp.lowerWith iK p.replyBound c) (hs p.secParam _)
    · exact hstepN
    · refine (CertifiedStep.forward cert iK (chG cG) id .id').congr fun p _ w st =>
        (lower_forward_eq iK p.replyBound _ (iG.reply (iG.decodeQuery cG w))
          (cert.codec p.secParam p.corrupted).enc ((cert.codec p.secParam p.corrupted).decode st)
          (iK.decodeQuery (chG cG) w) _ id rfl (hG p.secParam cG w _)).trans (id_map _)
  exact ⟨{ cert with growth := g, growth_poly := hgP, handle := hstep.ppt
                     preserve := fun p req => hstep.preserve p req.1 req.2 }⟩

private def liftOuterQ {NQ' : Type} :
    AdaptiveNetQ n In NetQ → AdaptiveNetQ n In (NetQ ⊕ NQ')
  | .party i x => .party i x | .corrupt i => .corrupt i | .net q => .net (.inl q)

private theorem lower_rawAbsorb_net [NeZero n] {ιI ιK V₁ AR : Type} {I : ιI → Type} {K : ιK → Type}
    (iI : WordInterface I) (iK : WordInterface K) (mode : CorruptionMode) (C : Finset (Fin n))
    (P : AdaptiveGlobalProtocol n In Out NetQ NetR View I)
    (τI : (q : ιI) → ProbOracleComp K (I q))
    (τN : AdaptiveNetQ n (Option iI.Channel × List Bool) Unit →
      ProbOracleComp K (AdaptiveNetR (List Bool) Unit V₁))
    (κ b : ℕ) (s : AdaptiveRouterState (P.machine κ).State View n)
    (enc : AdaptiveRouterState (P.machine κ).State View n → List Bool) (repL : AR → List Bool)
    (repR : AdaptiveNetR Out (NetR ⊕ RoutedNetR (List Bool) Unit)
      (AdaptiveHybridView View V₁) → List Bool)
    (qL : AdaptiveNetQ n In NetQ)
    (qR : AdaptiveNetQ n In (NetQ ⊕ RoutedNetQ n (Option iI.Channel × List Bool) Unit))
    (lhs : ProbOracleComp K (AR × AdaptiveRouterState (P.machine κ).State View n))
    (hL : match qL with
      | .party i x => ∃ w : Option Out → AR, (∀ o, repL (w o) = repR (.party o)) ∧
          lhs = if i ∈ s.corrupted then
            Prod.map w id <$> ProbOracleComp.simulate τI (P.step κ (.inl (i, x)) s)
          else pure (w none, s)
      | .net qO => ∃ w : NetR → AR, (∀ r, repL (w r) = repR (.net (.inl r))) ∧
          lhs = Prod.map w id <$> ProbOracleComp.simulate τI (P.step κ (.inr qO) s)
      | .corrupt i => ∃ (c₀ : AR) (body : ProbOracleComp K
            (AR × AdaptiveRouterState (P.machine κ).State View n)),
          repL c₀ = repR (.corrupt none) ∧
          lhs = (if mode = .static ∧ i ∉ s.corrupted then pure (c₀, s) else body) ∧
          (fun y => (repL y.1, enc y.2)) <$> ProbOracleComp.lowerWith iK b body =
            (fun y => (repR y.1, enc y.2)) <$> ProbOracleComp.lowerWith iK b
              (τN (.corrupt i) >>= fun rep => pure (.corrupt (combineHybridCorruptRep
                ((toRawHybrid iI P).corruptionReport κ i
                  (corruptHybridState (toRawHybrid iI P) κ i s)) rep),
                corruptHybridState (toRawHybrid iI P) κ i s)))
    (hqR : qR = liftOuterQ qL) :
    (fun y => (repL y.1, enc y.2)) <$> ProbOracleComp.lowerWith iK b lhs =
      (fun y => (repR y.1, enc y.2)) <$> ProbOracleComp.lowerWith iK b
        (ProbOracleComp.simulate (rawTau iI τI τN)
          (((rawAbsorbM V₁ iI mode C P κ).handle (.inr qR)).run s)) := by
  subst hqR
  let S := AdaptiveRouterState (P.machine κ).State View n
  let RR := AdaptiveNetR Out (NetR ⊕ RoutedNetR (List Bool) Unit) (AdaptiveHybridView View V₁)
  let τ := rawTau (n := n) iI τI τN
  let liftL (c : ProbOracleComp K (AR × S)) :=
    (fun y => (repL y.1, enc y.2)) <$> ProbOracleComp.lowerWith iK b c
  let liftK (c : ProbOracleComp K (RR × S)) :=
    (fun y => (repR y.1, enc y.2)) <$> ProbOracleComp.lowerWith iK b c
  let liftR (c : ProbOracleComp _ (RR × S)) := liftK (ProbOracleComp.simulate τ c)
  have hpure (a : AR) (r : RR) (ha : repL a = repR r) :
      liftL (pure (a, s)) = liftR (pure (r, s)) := by
    dsimp only [liftL, liftR, liftK]
    rw [ProbOracleComp.simulate_pure, ProbOracleComp.lowerWith_pure, ProbOracleComp.lowerWith_pure,
      map_pure, map_pure, ha]
  have hstep (q₀) (wL : _ → AR) (wR : _ → RR) (hw : ∀ a, repL (wL a) = repR (wR a)) :
      liftL (Prod.map wL id <$> ProbOracleComp.simulate τI (P.step κ q₀ s)) =
      liftR (liftSubParty ((((toRawHybrid iI P).machine κ).handle q₀).run s.inner) >>= fun y =>
        pure (wR y.1, (toRawHybrid iI P).recordSnapshot κ y.2 s.corrupted s.trace)) := by
    dsimp only [liftL, liftR, liftK, τ, toRawHybrid, mapImport, AdaptiveGlobalProtocol.step,
      StateT.run]
    rw [ProbOracleComp.simulate_bind, simulate_fromRaw_liftSubParty, ProbOracleComp.simulate_map,
      Functor.map_map, ProbOracleComp.lowerWith_map, Functor.map_map, map_eq_pure_bind,
      ProbOracleComp.lowerWith_bind, map_bind]
    exact bind_congr fun y => congrArg pure (Prod.ext (hw y.1) rfl)
  rcases qL with ⟨i, x⟩ | i | qO
  · obtain ⟨w, hw, rfl⟩ := hL
    by_cases hi : i ∈ s.corrupted
    · exact (congrArg liftL (ite_eq_left hi)).trans ((hstep (.inl (i, x)) w .party hw).trans
        (congrArg liftR (ite_eq_left hi).symm))
    · exact (congrArg liftL (ite_eq_right hi)).trans ((hpure (w none) (.party none) (hw none)).trans
        (congrArg liftR (ite_eq_right hi).symm))
  · obtain ⟨c₀, body, hc₀, rfl, hbody⟩ := hL
    refine Eq.trans ?_ (congrArg liftR
      (absorbAdaptiveMachine_handle_inr_corrupt mode C (toRawHybrid iI P) κ i s).symm)
    by_cases hst : mode = .static ∧ i ∉ s.corrupted
    · exact (congrArg liftL (ite_eq_left hst)).trans ((hpure c₀ (.corrupt none) hc₀).trans
        (congrArg liftR (ite_eq_left hst).symm))
    · refine (congrArg liftL (ite_eq_right hst)).trans (hbody.trans (Eq.trans ?_
        (congrArg liftR (ite_eq_right hst).symm)))
      refine congrArg liftK (Eq.symm ?_)
      let s' := corruptHybridState (toRawHybrid iI P) κ i s
      let k (rep : AdaptiveNetR (List Bool) Unit V₁) : RR × S :=
        (.corrupt (combineHybridCorruptRep ((toRawHybrid iI P).corruptionReport κ i s') rep), s')
      exact (ProbOracleComp.simulate_bind τ (ProbOracleComp.query (.inr (.corrupt i)))
        (fun rep => pure (k rep))).trans ((congrArg
          (· >>= fun rep => ProbOracleComp.simulate τ (pure (k rep)))
          (ProbOracleComp.simulate_query τ (.inr (.corrupt i)))).trans
          (bind_congr fun rep => ProbOracleComp.simulate_pure τ (k rep)))
  · obtain ⟨w, hw, rfl⟩ := hL
    exact hstep (.inr qO) w (fun r => .net (.inl r)) hw

/-- `adaptiveGOpenRouter` preserves strict PPT for every `CorruptionMode`, `PartyMemory`, `iG`. -/
theorem AdaptiveGlobalProtocol.IsPPT.adaptiveGOpenRouter (mode : CorruptionMode)
    {C₀ : ℕ → Finset (Fin n)}
    (hC₀ : ComputableInPolyTime C₀ encUnary (encFinite (Finset (Fin n))))
    {P : AdaptiveGlobalProtocol n In Out NetQ NetR View GSpec}
    (hparty : ComputableInPolyTime (fun w => (party.queryDecoder.decode w).1)
      encBits (encFinite (Fin n))) (hP : P.IsPPT party net dView iG) :
    Machine.IsPPTFamily (n := 0) (fun κ _ => UC.adaptiveGOpenRouter mode P κ (C₀ κ)) iG
      (WordInterface.adaptiveGExec party (WordPort.adaptiveNet party net dView) iG) := by
  let : NeZero n := ⟨Nat.ne_of_gt (party.queryDecoder.decode []).1.pos⟩
  let sP := WordPort.party (n := n) (rawPort iG)
  let sN := WordPort.adaptiveNet sP uPort Decoder.unit
  let w₀ : List Bool := sN.reply (.corrupt (some ⟨(), none⟩))
  let sConst : ImportSim (WordInterface.net sN) iG (fun _ => pure (.corrupt (some ⟨(), none⟩))) :=
    ⟨fun _ => w₀.length, .const _, fun _ _ => pure w₀,
      (ComputableInPolyTime.const w₀).isOraclePPTOn, fun _ B hB _ => by
        simp only [WordInterface.lowerQuery, ProbOracleComp.simulate_map,
          ProbOracleComp.simulate_query, map_pure, ProbOracleComp.lowerWith_pure,
          List.take_of_length_le hB]
        exact congrArg pure (sN.replyDecoder.decode_enc _)⟩
  let sP₀ := fromRawPartySim (n := n) iG
  refine isPPT_of_rawAbsorb (τI := ProbOracleComp.query) .unit mode hC₀ hparty hP
    ⟨sP₀.shift, sP₀.shift_poly, sP₀.hdl, sP₀.hdl_ppt, fun b B hB q => (sP₀.sim_query b B hB q).trans
      (congrArg (ProbOracleComp.lowerWith iG b) (ProbOracleComp.simulate_query_self _).symm)⟩
    sConst (fun κ => (UC.adaptiveGOpenRouter mode P κ (C₀ κ)).handle) id
    (fun _ i _ s => congrArg (if i ∈ s.corrupted then pure (none, s) else ·)
      (ProbOracleComp.simulate_query_self _).symm) (fun _ _ => rfl) (fun _ _ _ s =>
        (congrArg _ ((StateT.run_lift _ s).trans (bind_pure_comp _ _))).trans (Functor.map_map ..))
    fun cert => ?_
  let projW (u : List Bool) := if !u.headD false then u else if !u.tail.headD false then
    if u.tail.tail.isEmpty then u
    else true :: false :: true :: undelimit (undelimit u.tail.tail.tail)
    else true :: true :: u.tail.tail.tail
  have hl (w : List Bool) : (liftNetWord w).length ≤ w.length + 3 := by
    simp only [liftNetWord, apply_ite List.length, List.length_cons, List.length_tail]
    split_ifs <;> omega
  refine ⟨fun p w => cert.growth p w + cert.growth p (liftNetWord w),
    by growth_poly [cert.growth_poly, hl], fun _ _ => Nat.le_add_right _ _,
    ((CertifiedStep.pass cert (.inr ()) liftNetWord (by realize_ppt [liftNetWord])
      (fun _ _ => Nat.le_add_left _ _)).mapReply (fun _ u => projW u)
      (by realize_ppt [projW])).congr fun p _ w st => ?_⟩
  let oR := adaptiveOuterNetPort party net sP uPort dView .unit
  let rN := WordPort.adaptiveNet party net dView
  let s : AdaptiveRouterState (P.machine p.secParam).State View n :=
    (cert.codec p.secParam p.corrupted).decode st
  refine Eq.trans ?_ (Functor.map_map _ (fun out : List Bool × List Bool => (projW out.1, out.2))
    _).symm
  refine lower_rawAbsorb_net iG iG mode _ P _ _ _ _ s _ rN.reply (fun r => projW (oR.reply r))
    (rN.queryDecoder.decode w) (oR.queryDecoder.decode (liftNetWord w))
    (((UC.adaptiveGOpenRouter mode P p.secParam (C₀ p.secParam)).handle
      (.inr (.inl (rN.queryDecoder.decode w)))).run s) ?_
    (by rcases w with _ | ⟨_ | _, _ | ⟨_ | _, _⟩⟩ <;> rfl)
  rcases rN.queryDecoder.decode w with ⟨i, x⟩ | i | _
  · exact ⟨.party, fun _ => rfl, (congrArg (fun t => if i ∈ s.corrupted then
      Prod.map (AdaptiveNetR.party (NetR := NetR) (View := View)) id <$> t
      else pure (AdaptiveNetR.party none, s))
      (ProbOracleComp.simulate_query_self (P.step p.secParam (.inl (i, x)) s))).symm⟩
  · refine ⟨.corrupt none, _, rfl, rfl, ?_⟩
    rw [pure_bind, ProbOracleComp.lowerWith_pure, ProbOracleComp.lowerWith_pure, map_pure, map_pure]
    exact congrArg pure (Prod.ext (congrArg (true :: false :: true :: ·)
      ((congrArg undelimit (undelimit_delimit_append (delimit (encCorruptionReport View
        encView _) ++ encCorruptionReport Unit encUnit ⟨(), none⟩) [])).trans
        (undelimit_delimit_append _ _))).symm rfl)
  · exact ⟨.net, fun _ => rfl, congrArg _ (ProbOracleComp.simulate_query_self _).symm⟩

private theorem isReachable_gRouter {ιK NQ' NR' V' : Type} {K : ιK → Type} {St : ℕ → Type}
    {iK : WordInterface K} {net' : WordPort NQ' NR'} {encV' : V' ↪ List Bool} {dV' : Decoder encV'}
    (init₀ : ∀ κ, ProbComp (St κ)) (onC : ∀ κ, Fin n → St κ → St κ)
    (vw : ∀ κ, Fin n → St κ → View) (C₀ : ℕ → Finset (Fin n))
    (hdl : ∀ κ (q : AdaptivePartyQ n In ⊕ AdaptiveNetQ n In NQ' ⊕ ιG),
      StateT (AdaptiveRouterState (St κ) View n) (ProbOracleComp K)
        (adaptiveGSpec n In Out (AdaptiveNetQ n In NQ') (AdaptiveNetR Out NR' V') GSpec q))
    (step : ∀ κ, Fin n → In → AdaptiveRouterState (St κ) View n →
      ProbOracleComp K (Option Out × AdaptiveRouterState (St κ) View n))
    (B : PPTParam 0 → ℕ) (hB : PolyBounded (fun p => (encPPTParam 0 p).length) B)
    (inv : ∀ p : PPTParam 0, St p.secParam → Prop)
    (hinit : ∀ (p : PPTParam 0) (s : St p.secParam), s ∈ (init₀ p.secParam).eval.support → inv p s)
    (hcor : ∀ p i s, inv p s → inv p (onC p.secParam i s))
    (hbase : ∀ p, (party.reply none).length + Nat.card (Finset (Fin n)) + 1 ≤ B p)
    (hp : ∀ κ i v s, (hdl κ (.inl (.party i v))).run s =
      if i ∈ s.corrupted then pure (none, s) else step κ i v s)
    (hs : ∀ κ s, (hdl κ (.inl .status)).run s = pure (s.corrupted, s))
    (hap : ∀ κ i v s, (hdl κ (.inr (.inl (.party i v)))).run s =
      if i ∈ s.corrupted then Prod.map AdaptiveNetR.party id <$> step κ i v s
      else pure (.party none, s))
    (hstep : ∀ p i v s, inv p s.inner → ∀ y ∈ OracleComp.support
      (ProbOracleComp.lowerWith iK p.replyBound (step p.secParam i v s)),
      (party.reply y.1).length + 1 ≤ B p ∧ inv p y.2.inner)
    (hrest : ∀ p (q : AdaptiveNetQ n In NQ' ⊕ ιG) s, inv p s.inner →
      (∀ i v, q ≠ .inl (.party i v)) → ∀ x ∈ OracleComp.support
        (ProbOracleComp.lowerWith iK p.replyBound ((hdl p.secParam (.inr q)).run s)),
      ((WordInterface.adaptiveGExec party (WordPort.adaptiveNet party net' dV') iG).reply
        (.inr q) x.1).length ≤ B p ∧ inv p x.2.inner) :
    Machine.IsReachableReplyBounded (n := 0) (fun κ _ =>
      ⟨AdaptiveRouterState (St κ) View n, do
          let s₀ ← init₀ κ
          let s₁ := (List.finRange n).foldl (fun a i => if i ∈ C₀ κ then onC κ i a else a) s₀
          return ⟨s₁, C₀ κ, fun i => [vw κ i s₁]⟩,
        hdl κ⟩) iK
      (WordInterface.adaptiveGExec party (WordPort.adaptiveNet party net' dV') iG) := by
  refine ⟨B, fun p s => inv p s.inner, hB, fun p => ?_, fun p q => ?_⟩
  · dsimp only
    intro s hsm
    supp_cases hsm [ProbComp.eval_bind, ProbComp.eval_pure] with ⟨s₀, h₀, rfl⟩
    refine List.foldl_rel (g := fun _ _ => ()) (b := ()) (r := fun a _ => inv p a)
      (hinit p s₀ h₀) fun i _ a _ ha => ?_
    by_cases hi : i ∈ C₀ p.secParam <;> simp [hi, ha, hcor p i a ha]
  · dsimp only
    intro s hsi x hx
    have hb₀ := hbase p
    rcases q with (⟨i, v⟩ | _) | (⟨i, v⟩ | i | qN) | g
    · rw [hp] at hx
      by_cases hi : i ∈ s.corrupted <;> simp only [hi, ↓reduceIte] at hx
      · exact WordInterface.eq_of_mem_lowerWith_pure hx ▸
          ⟨show (party.reply none).length ≤ B p by omega, hsi⟩
      · exact ⟨(Nat.le_succ _).trans (hstep p i v s hsi x hx).1, (hstep p i v s hsi x hx).2⟩
    · rw [hs] at hx
      exact WordInterface.eq_of_mem_lowerWith_pure hx ▸
        ⟨(length_encFinite_lt s.corrupted).le.trans (by omega), hsi⟩
    · rw [hap] at hx
      by_cases hi : i ∈ s.corrupted <;> simp only [hi, ↓reduceIte] at hx
      · obtain ⟨y, hy, rfl⟩ :=
          OracleComp.mem_supportWith_map_iff.mp (ProbOracleComp.lowerWith_map .. ▸ hx)
        exact hstep p i v s hsi y hy
      · exact WordInterface.eq_of_mem_lowerWith_pure hx ▸
          ⟨show (party.reply none).length + 1 ≤ B p by omega, hsi⟩
    all_goals exact hrest p _ s hsi (by simp) x hx

/-- An `.erasing`, reachably reply-bounded `AdaptiveGlobalProtocol` gives a reachably reply-bounded
`adaptiveGOpenRouter`. -/
theorem AdaptiveGlobalProtocol.IsReachableReplyBounded.adaptiveGOpenRouter
    {P : AdaptiveGlobalProtocol n In Out NetQ NetR View GSpec} (dView : Decoder encView)
    (hP : P.IsReachableReplyBounded party net encView iG) (herasing : P.memory = .erasing)
    (mode : CorruptionMode) (C₀ : ℕ → Finset (Fin n)) :
    Machine.IsReachableReplyBounded (n := 0) (fun κ _ => UC.adaptiveGOpenRouter mode P κ (C₀ κ))
      iG (WordInterface.adaptiveGExec party (WordPort.adaptiveNet party net dView) iG) := by
  obtain ⟨b, inv, hb, hinit, hcor, hview, hstep⟩ := hP
  obtain ⟨bG, hbG, hleG⟩ := iG.exists_polyBounded_reply_take (n := 0)
  let c0 := (party.reply none).length + Nat.card (Finset (Fin n)) + 6
  refine isReachable_gRouter (fun κ => (P.machine κ).init) P.onCorrupt P.view C₀
    (fun κ => (UC.adaptiveGOpenRouter mode P κ (C₀ κ)).handle)
    (fun κ i v s => P.step κ (.inl (i, v)) s) (fun p => 2 * b p + bG p + c0)
    (by growth_poly [hb, hbG]) inv hinit hcor (fun _ => by omega)
    (fun _ _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ _ => rfl)
    (fun p i v s hs _ hx => by
      obtain ⟨y, hy, rfl⟩ :=
        OracleComp.mem_supportWith_map_iff.mp (ProbOracleComp.lowerWith_map .. ▸ hx)
      obtain ⟨hl, hi'⟩ := hstep p (.inl (i, v)) s.inner hs y hy
      exact ⟨(Nat.add_le_add_right hl 1).trans (by omega), hi'⟩)
    fun p q s hs hne x hx => ?_
  rcases q with (⟨i, v⟩ | i | qN) | g
  · exact absurd rfl (hne i v)
  · dsimp only [UC.adaptiveGOpenRouter, StateT.run] at hx
    by_cases hst : mode = .static ∧ i ∉ s.corrupted <;> simp only [hst, ↓reduceIte] at hx
    · exact WordInterface.eq_of_mem_lowerWith_pure hx ▸ ⟨show 2 ≤ _ by omega, hs⟩
    · cases WordInterface.eq_of_mem_lowerWith_pure hx
      have hs' : inv p (if i ∈ s.corrupted then s else
          ⟨P.onCorrupt p.secParam i s.inner, insert i s.corrupted, s.trace⟩).inner := by
        by_cases hi : i ∈ s.corrupted <;> simp [hi, hs, hcor p i s.inner hs]
      rw [ite_eq_right (show P.memory ≠ .nonErasing by simp [herasing])]
      have h1 := length_erasing_corruptionReport_le _ (hview p i _ hs')
      exact ⟨show (encCorruptionReport View encView _).length + 3 ≤ _ by omega, hs'⟩
  · supp_cases hx [UC.adaptiveGOpenRouter, AdaptiveGlobalProtocol.step, StateT.run,
      Functor.map_map, ProbOracleComp.lowerWith_map] with ⟨y, hy, rfl⟩
    obtain ⟨hl, hi'⟩ := hstep p (.inr qN) s.inner hs y hy
    exact ⟨(Nat.add_le_add_right hl 2).trans (by omega), hi'⟩
  · supp_cases hx [UC.adaptiveGOpenRouter, StateT.run_lift, bind_pure_comp,
      ProbOracleComp.lowerWith_map] with ⟨_, hr, rfl⟩
    exact ⟨(reply_le_of_mem_lowerWith_query iG hleG p g hr).trans (by omega), hs⟩

private noncomputable def subGToExecSim {Q R : Type}
    (subParty : WordPort (Fin n × SubIn) (Option SubOut)) (adv : WordPort Q R)
    (iG : WordInterface GSpec) :
    ImportSim (WordInterface.adaptiveGSub subParty iG)
      (WordInterface.adaptiveGExec subParty adv iG) subGToExec :=
  let iK := WordInterface.adaptiveGExec subParty adv iG
  let mL : WordInterface.PortMap (WordInterface.net subParty) iK :=
    ⟨fun q => .inl (.party q.1 q.2), fun _ r => r, fun _ => .inl false, fun _ w => w, fun _ w => w,
      fun _ => rfl, fun _ => rfl, fun _ _ => rfl, .snd _ _, .snd _ _⟩
  let sL := ImportSim.ofPortMap mL 0 fun _ _ => le_rfl
  let qK (c : iK.Channel) (w : List Bool) :=
    ProbOracleComp.query (spec := fun _ : iK.Channel × List Bool => List Bool) (c, w)
  let body (b : ℕ) (j : Fin n) (cG : iG.Channel) (w : List Bool) := do
    let uC ← List.take b <$> qK (.inl true) []
    if j ∈ (Decoder.finite (Finset (Fin n))).decode uC then pure []
    else (true :: ·) <$> (List.take b <$> qK (.inr (.inr cG)) w)
  let sR : ImportSim (iG.partyGated n) iK (fun q => subGToExec (Sum.inr q)) :=
    { shift := fun b => b + 1, shift_poly := by realize_ppt
      hdl := fun b ⟨⟨j, cG⟩, w⟩ => body b j cG w
      hdl_ppt := IsOraclePPTOn.finite_cases (tagEncoding := encFinite (Fin n × iG.Channel))
        (tag := fun x : ℕ × ((Fin n × iG.Channel) × List Bool) => Prod.fst x.2)
        (branch := fun ⟨j, cG⟩ x => body x.1 j cG (Prod.snd x.2))
        ((ComputableInPolyTime.fst _ _).comp (.snd _ _)) fun ⟨j, cG⟩ =>
          (IsOraclePPTOn.query_take (Operation := iK.Channel) (.inl true) (.const [])
            (.fst _ _)).bind_with <| IsOraclePPTOn.ite
              (computable_finset_mem
                ((Decoder.finite (Finset (Fin n))).computableInPolyTime.comp (.snd _ _))
                (.const (encOut := encFinite (Fin n)) j))
              (ComputableInPolyTime.const ([] : List Bool)).isOraclePPTOn
              ((IsOraclePPTOn.query_take (Operation := iK.Channel) (.inr (.inr cG))
                (((ComputableInPolyTime.snd _ _).comp (.snd _ _)).comp (.fst _ _))
                ((ComputableInPolyTime.fst _ _).comp (.fst _ _))).map (by realize_ppt))
      sim_query := fun b B hB ⟨j, g⟩ => by
        rw [WordInterface.lowerQuery, ProbOracleComp.simulate_map, ProbOracleComp.simulate_map,
          ProbOracleComp.simulate_query]
        let sp := adaptiveGSpec n SubIn SubOut Q R GSpec
        have hR : ProbOracleComp.lowerWith iK b (subGToExec (Sum.inr (j, g))) =
            qK (.inl true) [] >>= fun uC => ProbOracleComp.lowerWith iK b
              (if j ∈ (Decoder.finite (Finset (Fin n))).decode (uC.take b) then pure none
                else some <$> ProbOracleComp.query (spec := sp) (.inr (.inr g))) :=
          (ProbOracleComp.lowerWith_bind ..).trans ((congrArg (· >>= _)
            (ProbOracleComp.simulate_query ..)).trans ((bind_map_left ..).trans (bind_map_left ..)))
        refine ((congrArg ((iG.partyGated n).decodeReply (j, g) <$> ·) (map_bind ..)).trans
          ((map_bind ..).trans (bind_map_left ..))).trans (Eq.trans ?_ hR.symm)
        refine bind_congr fun uC => ?_
        by_cases hj : j ∈ (Decoder.finite (Finset (Fin n))).decode (uC.take b)
        · rw [ite_eq_left hj, map_pure, map_pure, List.take_nil]
          exact (ProbOracleComp.lowerWith_pure iK b none).symm.trans
            (congrArg (ProbOracleComp.lowerWith iK b) (ite_eq_left hj)).symm
        · rw [ite_eq_right hj]
          refine Eq.trans ?_ (congrArg (ProbOracleComp.lowerWith iK b) (ite_eq_right hj)).symm
          rw [ProbOracleComp.lowerWith_map, ProbOracleComp.lowerWith,
            ProbOracleComp.simulate_query, WordInterface.lowerQuery]
          simp only [Functor.map_map]
          exact congrArg (· <$> _) (funext fun u => by
            rw [List.take_of_length_le (show (true :: u.take b).length ≤ B from
              (Nat.succ_le_succ (List.length_take_le b u)).trans hB)]
            rfl) }
  let s := importSimSum sL sR
  ⟨s.shift, s.shift_poly, s.hdl, s.hdl_ppt, fun b B hB => fun
    | .inl ⟨j, x⟩ => (s.sim_query b B hB (.inl (j, x))).trans
        (congrArg (ProbOracleComp.lowerWith iK b) (id_map _))
    | .inr q => s.sim_query b B hB (.inr q)⟩

private noncomputable def corruptOnlyMap [NeZero n] {SI SO : Type}
    (sP : WordPort (Fin n × SI) (Option SO)) (dView₁ : Decoder encView₁) :
    WordInterface.PortMap (WordInterface.net (WordPort.adaptiveNet sP uPort dView₁))
      (WordInterface.adaptiveGExec subParty (WordPort.adaptiveNet subParty nq dView₁) iG) :=
  ⟨fun q => .inr (.inl (.corrupt (match q with | .corrupt i => i | _ => 0))),
    fun _ => fun | .corrupt c => .corrupt c | _ => .corrupt none, fun _ => .inr (.inl ()),
    fun _ w => if w.headD false && !w.tail.headD false then w
      else (WordPort.adaptiveNet subParty nq dView₁).query (.corrupt 0),
    fun _ u => if u.headD false && !u.tail.headD false then u else [true, false],
    fun _ => rfl, fun | .party _ _ | .corrupt _ | .net _ => rfl,
    fun _ u => by rcases u with _ | ⟨_ | _, _ | ⟨_ | _, _⟩⟩ <;> rfl,
    by realize_ppt, by realize_ppt⟩

/-- `absorbAdaptiveGMachine` preserves strict PPT across `CorruptionMode`, `PartyMemory`, `iG`. -/
theorem AdaptiveGlobalHybridProtocol.IsPPT.absorbAdaptiveGMachine (mode : CorruptionMode)
    {C₀ : ℕ → Finset (Fin n)}
    (hC₀ : ComputableInPolyTime C₀ encUnary (encFinite (Finset (Fin n))))
    {ρ : AdaptiveGlobalHybridProtocol n In Out NetQ NetR SubIn SubOut Viewρ GSpec}
    (dView₁ : Decoder encView₁)
    (hparty : ComputableInPolyTime (fun w => (party.queryDecoder.decode w).1)
      encBits (encFinite (Fin n))) (hρ : ρ.IsPPT party net subParty dViewρ iG) :
    Machine.IsPPTFamily (n := 0) (fun κ _ => UC.absorbAdaptiveGMachine mode (C₀ κ) ρ κ)
      (WordInterface.adaptiveGExec subParty (WordPort.adaptiveNet subParty nq dView₁) iG)
      (WordInterface.adaptiveGExec party
        (adaptiveOuterNetPort party net subParty nq dViewρ dView₁) iG) := by
  let : NeZero n := ⟨Nat.ne_of_gt (party.queryDecoder.decode []).1.pos⟩
  let iI := WordInterface.adaptiveGSub subParty iG
  let subNet := WordPort.adaptiveNet subParty nq dView₁
  let iK := WordInterface.adaptiveGExec subParty subNet iG
  let cm := corruptOnlyMap (subParty := subParty) (nq := nq) (iG := iG)
    (WordPort.party (n := n) (rawPort iI)) dView₁
  refine isPPT_of_rawAbsorb (iK := iK) (τI := subGToExec) dView₁ mode hC₀ hparty hρ
    (importSimComp (fromRawPartySim (n := n) iI) (subGToExecSim subParty subNet iG))
    (ImportSim.ofPortMap cm 2 fun _ u => show (if _ then u else [true, false]).length ≤ _ by
      split_ifs <;> simp)
    (fun κ => (UC.absorbAdaptiveGMachine mode (C₀ κ) ρ κ).handle) (fun c => .inr (.inr c))
    (fun _ _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ s => (congrArg _
      ((StateT.run_lift _ s).trans (bind_pure_comp _ _))).trans (Functor.map_map ..)) fun cert => ?_
  let rReq (u : List Bool) := if !u.headD false then false :: u.tail else true :: true :: u.tail
  let rRep (u : List Bool) := if !u.headD false then true :: true :: true :: false :: u.tail
    else if !u.tail.headD false then true :: true :: true :: false :: subParty.reply none
    else true :: true :: true :: true :: u.tail.tail
  refine ⟨cert.growth, cert.growth_poly, fun _ _ => le_rfl,
    (CertifiedStep.cond (fun _ w => w.headD false && w.tail.headD false && w.tail.tail.headD false)
      (by realize_ppt) ((CertifiedStep.forward cert iK (.inr (.inl ()))
        (fun w => rReq w.tail.tail.tail) (by realize_ppt [rReq])).mapReply (fun _ u => rRep u)
        (by realize_ppt [rRep]))
      (CertifiedStep.pass cert (.inr ()) id .id' (fun _ _ => le_rfl))).congr fun p _ w st => ?_⟩
  let s := (cert.codec p.secParam p.corrupted).decode st
  let oP := adaptiveOuterNetPort party net subParty nq dViewρ dView₁
  let oR := adaptiveOuterNetPort party net (WordPort.party (rawPort iI)) uPort dViewρ dView₁
  by_cases h3 : (w.headD false && w.tail.headD false && w.tail.tail.headD false) = true
  · rw [ite_eq_left h3]
    rcases w with _ | ⟨_ | _, _ | ⟨_ | _, _ | ⟨_ | _, u⟩⟩⟩ <;> cases h3
    refine lower_forward_eq iK p.replyBound _ oP.reply (cert.codec p.secParam p.corrupted).enc s
      (.inr (.inl (routedToAdaptiveNetQ ((subParty.sum nq).queryDecoder.decode u)))) _ rRep
      (congrArg (fun q => Sum.inr (Sum.inl q)) (by rcases u with _ | ⟨_ | _, _⟩ <;> rfl)) ?_
    exact ((congrArg _ (((StateT.run_lift _ s).trans (bind_pure_comp _ _)).trans
      (Functor.map_map ..))).trans (Functor.map_map ..)).trans
      (congrArg (· <$> _) (funext fun r => by rcases r with _ | _ | _ <;> rfl))
  · rw [ite_eq_right h3]
    obtain ⟨qL, h1, h2⟩ : ∃ qL : AdaptiveNetQ n In NetQ,
        oP.queryDecoder.decode w = liftOuterQ qL ∧ oR.queryDecoder.decode w = liftOuterQ qL := by
      rcases w with _ | ⟨_ | _, _ | ⟨_ | _, _ | ⟨_ | _, _⟩⟩⟩
      case cons.true.cons.true.cons.true => exact absurd rfl h3
      all_goals first
        | exact ⟨.party _ _, rfl, rfl⟩ | exact ⟨.corrupt _, rfl, rfl⟩ | exact ⟨.net _, rfl, rfl⟩
    refine lower_rawAbsorb_net iI iK mode _ ρ.toTyped _ _ _ _ s _ oP.reply oR.reply qL _
      (((UC.absorbAdaptiveGMachine mode (C₀ p.secParam) ρ p.secParam).handle
        (.inr (.inl (oP.queryDecoder.decode w)))).run s) ?_ h2
    rw [h1]
    rcases qL with ⟨_, _⟩ | i | _
    · exact ⟨.party, fun _ => rfl, rfl⟩
    · exact ⟨.corrupt none, _, rfl, rfl, ((congrArg _ (ProbOracleComp.lowerWith_bind ..)).trans
        (map_bind ..)).trans ((bind_congr fun r => by rcases r with _ | (_ | _) | _ <;> rfl).trans
          ((congrArg _ ((congrArg _ (bind_map_left ..)).trans
            (ProbOracleComp.lowerWith_bind ..))).trans (map_bind ..)).symm)⟩
    · exact ⟨fun r => .net (.inl r), fun _ => rfl, rfl⟩

/-- An `.erasing`, reachably reply-bounded `AdaptiveGlobalHybridProtocol` yields a reachably
reply-bounded `absorbAdaptiveGMachine`. -/
theorem AdaptiveGlobalHybridProtocol.IsReachableReplyBounded.absorbAdaptiveGMachine
    {ρ : AdaptiveGlobalHybridProtocol n In Out NetQ NetR SubIn SubOut Viewρ GSpec}
    (dViewρ : Decoder encViewρ) (nq : WordPort NQ NR) (dView₁ : Decoder encView₁)
    (hρ : ρ.IsReachableReplyBounded party net subParty encViewρ iG)
    (herasing : ρ.memory = .erasing) (mode : CorruptionMode) (C₀ : ℕ → Finset (Fin n)) :
    Machine.IsReachableReplyBounded (n := 0) (fun κ _ => UC.absorbAdaptiveGMachine mode (C₀ κ) ρ κ)
      (WordInterface.adaptiveGExec subParty (WordPort.adaptiveNet subParty nq dView₁) iG)
      (WordInterface.adaptiveGExec party
        (adaptiveOuterNetPort party net subParty nq dViewρ dView₁) iG) := by
  obtain ⟨b, inv, hb, hinit, hcor, hview, hstep⟩ := hρ
  let subNet := WordPort.adaptiveNet subParty nq dView₁
  let iK := WordInterface.adaptiveGExec subParty subNet iG
  let sSim := subGToExecSim subParty subNet iG
  let sh (p : PPTParam 0) : PPTParam 0 := ⟨p.secParam, sSim.shift p.replyBound, p.corrupted⟩
  obtain ⟨bK, hbK, hleK⟩ := iK.exists_polyBounded_reply_take (n := 0)
  let c0 := (party.reply none).length + (subParty.reply none).length +
    Nat.card (Finset (Fin n)) + 20
  have hsub (p : PPTParam 0) (q₀) (s : AdaptiveRouterState (ρ.machine p.secParam).State Viewρ n)
      (hs : inv (sh p) s.inner) {y} (hy : y ∈ OracleComp.support (ProbOracleComp.lowerWith iK
        p.replyBound (ProbOracleComp.simulate subGToExec (ρ.toTyped.step p.secParam q₀ s)))) :
      ((WordInterface.protocol party net).reply q₀ y.1).length ≤ b (sh p) ∧ inv (sh p) y.2.inner :=
    let ⟨z, hz, he⟩ := OracleComp.mem_supportWith_map_iff.mp
      (ProbOracleComp.lowerWith_map .. ▸ sSim.support_subset le_rfl _ hy)
    he ▸ hstep (sh p) q₀ s.inner hs z hz
  refine isReachable_gRouter (fun κ => (ρ.machine κ).init) ρ.onCorrupt ρ.view C₀
    (fun κ => (UC.absorbAdaptiveGMachine mode (C₀ κ) ρ κ).handle)
    (fun κ i v s => ProbOracleComp.simulate subGToExec (ρ.toTyped.step κ (.inl (i, v)) s))
    (fun p => 8 * b (sh p) + 2 * bK p + c0)
    (by growth_poly [hb.comp sSim.shiftParam_poly.polyBounded_length, hbK])
    (fun p => inv (sh p)) (fun p => hinit (sh p)) (fun p => hcor (sh p)) (fun _ => by omega)
    (fun _ _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ _ => rfl) (fun p i v s hs _ hy =>
      ⟨(Nat.add_le_add_right (hsub p (.inl (i, v)) s hs hy).1 1).trans (by omega),
        (hsub p (.inl (i, v)) s hs hy).2⟩) fun p q s hs hne x hx => ?_
  have hq := fun q₀ {r} hr => reply_le_of_mem_lowerWith_query iK hleK p q₀ (r := r) hr
  rcases q with (⟨i, v⟩ | i | (qO | qS)) | g
  · exact absurd rfl (hne i v)
  · dsimp only [UC.absorbAdaptiveGMachine, StateT.run] at hx
    by_cases hst : mode = .static ∧ i ∉ s.corrupted <;> simp only [hst, ↓reduceIte] at hx
    · exact WordInterface.eq_of_mem_lowerWith_pure hx ▸ ⟨show 2 ≤ _ by omega, hs⟩
    · obtain ⟨rep, hrep, hret⟩ := WordInterface.mem_lowerWith_bind_iff.mp hx
      cases WordInterface.eq_of_mem_lowerWith_pure hret
      have hs' : inv (sh p) (corruptHybridState ρ p.secParam i s).inner := by
        by_cases hi : i ∈ s.corrupted <;> simp only [corruptHybridState, hi, ↓reduceIte] <;>
          first | exact hs | exact hcor (sh p) i s.inner hs
      have hcr : (encCorruptionReport Viewρ encViewρ (ρ.corruptionReport p.secParam i
          (corruptHybridState ρ p.secParam i s))).length ≤ 2 * b (sh p) + 2 := by
        rw [AdaptiveHybridProtocol.corruptionReport, ite_eq_right (by simp [herasing])]
        exact length_erasing_corruptionReport_le _ (show (encViewρ (ρ.view p.secParam i _)).length ≤
          b (sh p) from hview (sh p) i _ hs')
      exact ⟨(length_combineHybridCorruptRep_le party net subParty nq dViewρ dView₁ _ rep hcr
        (hq (.inr (.inl (.corrupt i))) hrep)).trans (by omega), hs'⟩
  · obtain ⟨y, hy, rfl⟩ :=
      OracleComp.mem_supportWith_map_iff.mp (ProbOracleComp.lowerWith_map .. ▸ hx)
    exact ⟨(Nat.add_le_add_right (hsub p (.inr qO) s hs hy).1 3).trans (by omega),
      (hsub p (.inr qO) s hs hy).2⟩
  · supp_cases hx [UC.absorbAdaptiveGMachine, StateT.run_lift, bind_pure_comp, Functor.map_map,
      ProbOracleComp.lowerWith_map] with ⟨rep, hrep, rfl⟩
    have hl : (subNet.reply rep).length ≤ bK p := hq (.inr (.inl (routedToAdaptiveNetQ qS))) hrep
    refine ⟨?_, hs⟩
    rcases rep with o | _ | nr
    · exact (Nat.add_le_add_right hl 3).trans (by omega)
    · exact show (subParty.reply none).length + 4 ≤ _ by omega
    · exact (Nat.add_le_add_right (show (nq.reply nr).length + 2 ≤ _ from hl) 2).trans (by omega)
  · supp_cases hx [UC.absorbAdaptiveGMachine, StateT.run_lift, bind_pure_comp,
      ProbOracleComp.lowerWith_map] with ⟨_, hr, rfl⟩
    exact ⟨(hq (.inr (.inr g)) hr).trans (by omega), hs⟩

end RouterAndParent

end Cslib.Crypto.Protocols.UC
