/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.PPT.AdaptiveExecCut
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Crypto.Protocols.UC.PPT.Concrete
import CslibFrontier.Crypto.Protocols.UC.PPT.SteadyComposition
import CslibFrontier.Tactic.RealizePPT

/-!
# Strict-PPT certificates for erasing-router adaptive protocols with state-growing views

Original library infrastructure (no cited theorem) in this library's
fixed-`n`-party (`n ≥ 1`), single-session, pull-only, snapshot adaptive-corruption word-port UC
model. No equivalence is claimed to Canetti's ITM UC model ([Canetti2020]) or to `UC.Adaptive`'s
call-budget predicates. `ErasingRouterPPTCert` drops the state-independent `view_le` bound for
`memory = .erasing` protocols (which never expose the router's global `trace`), moving `view` onto
a read-only `Fin n → View` network branch with `Unit` router view behind a stateless two-query
relay so `absorbAdaptiveMachine_isPPT`, `AdaptiveProtocol.IsPPT.adaptiveRouter`, and
`PPTCertificate.isPPT_comp_of_steady_cost` apply directly.

## Main definitions and results

* `ErasingRouterPPTCert`, `AdaptiveHybridProtocol.IsErasingRouterPPT`,
  `AdaptiveProtocol.IsErasingRouterPPT`, `Computational.AdaptiveHasPolyRequestCost`.
* `AdaptiveEnvironment.IsPPT.absorbAdaptiveHybrid_of_erasingRouter`,
  `Computational.adaptiveAdversaryCap_of_requestCost`,
  `Computational.adaptiveParentCap_of_requestCost`,
  `Computational.adaptiveProtocolCap_of_requestCost`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], J. ACM 67(5), Article 28, 2020,
  Section 2.3: background model context only.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Probability Turing.MultiTapeTM

/-- Strict-PPT certificate for an erasing-router adaptive (hybrid) protocol, omitting
state-independent `viewBound`/`view_le` so `view` may grow with state (e.g. write-once tapes). -/
structure ErasingRouterPPTCert {n : ℕ} {ιI : Type} {I : ιI → Type} {In Out NetQ NetR View : Type}
    (M : ℕ → Machine I (protocolSpec n In Out NetQ NetR))
    (view : (κ : ℕ) → Fin n → (M κ).State → View)
    (onCorrupt : (κ : ℕ) → Fin n → (M κ).State → (M κ).State)
    (iI : WordInterface I) (party : WordPort (Fin n × In) (Option Out))
    (net : WordPort NetQ NetR) (encView : View ↪ List Bool) : Type where
  /-- Strict-PPT certificate for the underlying protocol machine family. -/
  machine : UC.PPTCertificate (n := 0) (fun κ _ => M κ) iI (WordInterface.protocol party net)
  /-- Projecting party `i`'s view from a decoded inner state is polynomial time. -/
  view_poly : ComputableInPolyTime (fun x : AdaptiveStateArg n =>
      view x.secParam x.party ((machine.codec x.secParam ∅).decode x.stateWord))
    (encAdaptiveStateArg n) encView
  /-- Applying `onCorrupt` to a decoded inner state and re-encoding is polynomial time. -/
  onCorrupt_poly : ComputableInPolyTime (fun x : AdaptiveStateArg n =>
      (machine.codec x.secParam ∅).enc
        (onCorrupt x.secParam x.party ((machine.codec x.secParam ∅).decode x.stateWord)))
    (encAdaptiveStateArg n) encBits
  /-- Additive encoded-state growth bound for one `onCorrupt` transition. -/
  corruptGrowth : ℕ → ℕ
  /-- `corruptGrowth` is polynomially bounded in unary `κ`. -/
  corruptGrowth_poly : Turing.MultiTapeTM.PolyBounded (fun κ => (encUnary κ).length) corruptGrowth
  /-- Corrupting a party grows the encoded inner state by at most `corruptGrowth κ` bits. -/
  corrupt_le : ∀ κ i s, ((machine.codec κ ∅).enc (onCorrupt κ i s)).length ≤
    ((machine.codec κ ∅).enc s).length + corruptGrowth κ

/-- Strict-PPT predicate for an erasing-router `AdaptiveHybridProtocol` (state-growing `view`). -/
@[expose] def AdaptiveHybridProtocol.IsErasingRouterPPT
    {n : ℕ} {In Out NetQ NetR SubIn SubOut View : Type}
    (ρ : AdaptiveHybridProtocol n In Out NetQ NetR SubIn SubOut View)
    (party : WordPort (Fin n × In) (Option Out)) (net : WordPort NetQ NetR)
    (subParty : WordPort (Fin n × SubIn) (Option SubOut)) (encView : View ↪ List Bool) : Prop :=
  ρ.memory = .erasing ∧ Nonempty (ErasingRouterPPTCert ρ.machine ρ.view ρ.onCorrupt
    (WordInterface.net subParty) party net encView)

/-- Strict-PPT predicate for an erasing-router `AdaptiveProtocol` (state-growing `view`). -/
@[expose] def AdaptiveProtocol.IsErasingRouterPPT {n : ℕ} {In Out NetQ NetR View : Type}
    (P : AdaptiveProtocol n In Out NetQ NetR View)
    (party : WordPort (Fin n × In) (Option Out)) (net : WordPort NetQ NetR)
    (encView : View ↪ List Bool) : Prop :=
  P.memory = .erasing ∧ Nonempty (ErasingRouterPPTCert P.machine P.view P.onCorrupt
    WordInterface.empty party net encView)

noncomputable section ViewRelay

variable {n : ℕ} {ιI ιE : Type} {I : ιI → Type} {E : ιE → Type}
  {In Out NetQ NetR View Q R Q' R' : Type}
  {iI : WordInterface I} {party : WordPort (Fin n × In) (Option Out)} {net : WordPort NetQ NetR}
  {encV : View ↪ List Bool} {M : ℕ → Machine I (protocolSpec n In Out NetQ NetR)}
  {view : (κ : ℕ) → Fin n → (M κ).State → View}
  {onC : (κ : ℕ) → Fin n → (M κ).State → (M κ).State}

private abbrev HasPPTSim (M₀ : ℕ → Machine I E) (iI : WordInterface I)
    (iE : WordInterface E) : Prop :=
  ∃ M' : ℕ → Machine I E, Machine.IsPPTFamily (n := 0) (fun κ _ => M' κ) iI iE ∧
    (∀ κ (p : ProbOracleComp E Bool), (M₀ κ).link p = (M' κ).link p) ∧
    ∀ Z, Computational.ReplyCapOn (n := 0) (fun κ _ => M₀ κ) iI iE ∅ Z ↔
      Computational.ReplyCapOn (n := 0) (fun κ _ => M' κ) iI iE ∅ Z

private theorem repliesFitOn_of_hom {α St : Type} {M₁ M₂ : Machine I E} (f : M₁.State → M₂.State)
    (hstep : ∀ q s, Prod.map _root_.id f <$> (M₁.handle q).run s = (M₂.handle q).run (f s))
    (iI : WordInterface I) (iE : WordInterface E) (b L : ℕ)
    (o : iI.Channel × List Bool → StateT St PMF (List Bool)) (prog : ProbOracleComp E α)
    (s : M₁.State) (sO : St) :
    RepliesFitOn M₁ iI iE b L o prog s sO ↔ RepliesFitOn M₂ iI iE b L o prog (f s) sO := by
  induction prog generalizing s sO with
  | pure a => exact ⟨fun _ => .pure a (f s) sO, fun _ => .pure a s sO⟩
  | liftBind op cont ih =>
    rcases op with _ | q
    · exact ⟨fun | .coin h => .coin fun u => (ih u s sO).mp (h u),
             fun | .coin h => .coin fun u => (ih u s sO).mpr (h u)⟩
    · have hr : ProbOracleComp.runWith o (ProbOracleComp.lowerWith iI b ((M₂.handle q).run (f s)))
          sO = (ProbOracleComp.runWith o (ProbOracleComp.lowerWith iI b ((M₁.handle q).run s))
          sO).map (fun ((r, s'), t) => ((r, f s'), t)) := by
        rw [← hstep q s, ProbOracleComp.lowerWith_map, ProbOracleComp.runWith_map]
        rfl
      refine ⟨fun | .query hf hn => ?_, fun | .query hf hn => ?_⟩
      · refine .query (fun y hy => ?_) (fun y hy => ?_) <;>
          (rw [hr, PMF.mem_support_map_iff] at hy
           rcases hy with ⟨⟨⟨r, s'⟩, t⟩, hx, rfl⟩)
        · exact hf _ hx
        · exact (ih r s' t).mp (hn _ hx)
      · have hm (r s' t) (hx : ((r, s'), t) ∈ _) : ((r, f s'), t) ∈ _ :=
          hr.symm ▸ (PMF.mem_support_map_iff _ _ _).mpr ⟨((r, s'), t), hx, rfl⟩
        exact .query (fun ⟨⟨r, s'⟩, t⟩ hx => hf _ (hm r s' t hx))
          fun ⟨⟨r, s'⟩, t⟩ hx => (ih r s' t).mpr (hn _ (hm r s' t hx))

private theorem sim_of_hom {M₁ M₂ : ℕ → Machine I E} (f : ∀ κ, (M₁ κ).State → (M₂ κ).State)
    (hinit : ∀ κ, f κ <$> (M₁ κ).init = (M₂ κ).init)
    (hstep : ∀ κ q s,
      Prod.map _root_.id (f κ) <$> ((M₁ κ).handle q).run s = ((M₂ κ).handle q).run (f κ s)) :
    (∀ κ (prog : ProbOracleComp E Bool), (M₁ κ).link prog = (M₂ κ).link prog) ∧
    (∀ (iI : WordInterface I) (iE : WordInterface E) (Z : ℕ → List Bool → ProbOracleComp E Bool),
      Computational.ReplyCapOn (n := 0) (fun κ _ => M₁ κ) iI iE ∅ Z ↔
        Computational.ReplyCapOn (n := 0) (fun κ _ => M₂ κ) iI iE ∅ Z) := by
  refine ⟨fun κ prog => ?_, fun iI iE Z => ?_⟩
  · dsimp only [Machine.link]
    rw [← hinit κ, ProbOracleComp.sample_map, bind_map_left]
    refine bind_congr fun s => ?_
    rw [Machine.runFrom_map_state (M₂ κ) (M₁ κ) (f κ) (fun q t => (hstep κ q t).symm) prog s,
      Functor.map_map]
    rfl
  · constructor <;> rintro ⟨cap, hcap, hfit⟩ <;> refine ⟨cap, hcap, fun e St o sO s hs => ?_⟩
    · rw [← hinit e.secParam, ProbComp.eval_map, PMF.mem_support_map_iff] at hs
      rcases hs with ⟨s₁, hs₁, rfl⟩
      exact (repliesFitOn_of_hom (f _) (hstep _) iI iE _ _ o _ s₁ sO).mp (hfit e St o sO s₁ hs₁)
    · refine (repliesFitOn_of_hom (f _) (hstep _) iI iE _ _ o _ s sO).mpr (hfit e St o sO _ ?_)
      rw [← hinit e.secParam, ProbComp.eval_map, PMF.mem_support_map_iff]
      exact ⟨s, hs, rfl⟩

private def withViewMachine (M₀ : Machine I (protocolSpec n In Out NetQ NetR))
    (v : Fin n → M₀.State → View) :
    Machine I (protocolSpec n In Out (NetQ ⊕ Fin n) (NetR ⊕ View)) :=
  { State := M₀.State, init := M₀.init, handle := fun
      | .inl pq => M₀.handle (.inl pq)
      | .inr (.inl q) => fun s => (fun y => (.inl y.1, y.2)) <$> (M₀.handle (.inr q)).run s
      | .inr (.inr i) => fun s => pure (.inr (v i s), s) }

private theorem withView_step [Nonempty (Fin n)] (dV : Decoder encV)
    (cert : ErasingRouterPPTCert M view onC iI party net encV) :
    CertifiedStep cert.machine iI (chOut := Unit ⊕ Unit)
      (fun p w => cert.machine.growth p w + cert.machine.growth p w.tail)
      (fun p ch w sw => wordHandle (fun κ _ => withViewMachine (M κ) (view κ)) iI
        (WordInterface.protocol party (net.sum (WordPort.ofDecoder (Decoder.finite (Fin n)) dV)))
        cert.machine.codec p (ch, w) sw) := by
  have hp := WordCodec.call_param_pt (n := 0) (ch := Unit ⊕ Unit)
  have _ := WordCodec.call_pay_pt (n := 0) (ch := Unit ⊕ Unit)
  have hsw := WordCodec.call_sw_pt (n := 0) (ch := Unit ⊕ Unit)
  have _ := (Decoder.finite (Fin n)).computableInPolyTime
  have harg : ComputableInPolyTime (fun c : WordCodec.Call 0 (Unit ⊕ Unit) =>
      (⟨c.param.secParam, (Decoder.finite (Fin n)).decode c.request.payload.tail, c.stateWord⟩ :
        AdaptiveStateArg n)) (WordCodec.callEnc 0) (encAdaptiveStateArg n) := by realize_ppt
  have _ := (cert.view_poly.comp harg).encoding_comp
  have htag : ComputableInPolyTime (fun c : WordCodec.Call 0 (Unit ⊕ Unit) =>
      true :: encV (view c.param.secParam ((Decoder.finite (Fin n)).decode c.request.payload.tail)
        ((cert.machine.codec c.param.secParam ∅).decode c.stateWord)))
      (WordCodec.callEnc 0) encBits := by realize_ppt
  have hview : CertifiedStep cert.machine iI (chOut := Unit ⊕ Unit)
      (fun p w => cert.machine.growth p w + cert.machine.growth p w.tail)
      (fun p _ w sw => pure (true :: encV (view p.secParam
          ((Decoder.finite (Fin n)).decode w.tail) ((cert.machine.codec p.secParam ∅).decode sw)),
        (cert.machine.codec p.secParam p.corrupted).enc
          ((cert.machine.codec p.secParam p.corrupted).decode sw))) :=
    ⟨((htag.prod (cert.machine.normalize.comp (hp.prod hsw))).comp
        (WordCodec.callEnc_of_handler 0)).isOraclePPTOn, fun p _ _ s r hr => by
      rw [(cert.machine.codec _ _).decode_enc] at hr
      exact OracleComp.eq_of_mem_supportWith_pure hr ▸ Nat.le_add_right _ _⟩
  refine CertifiedStep.byChannel fun
    | .inl () => CertifiedStep.pass cert.machine (.inl ()) id .id' (fun _ _ => Nat.le_add_right _ _)
    | .inr () => (CertifiedStep.condHead hview ((CertifiedStep.pass cert.machine (.inr ()) List.tail
        .bitsTail (fun _ _ => Nat.le_add_left _ _)).tagReply false)).congr fun p _ w sw => ?_
  dsimp only [wordHandle, WordInterface.protocol, WordInterface.sum, WordInterface.net,
    WordPort.sum, WordPort.ofDecoder, Decoder.sum, protocolSpec, Sum.elim, netSpec]
  let cd := cert.machine.codec p.secParam p.corrupted
  let g (r : (NetR ⊕ View) × (M p.secParam).State) := (encSum net.reply encV r.1, cd.enc r.2)
  cases hw : w.headD false
  · change g <$> ProbOracleComp.lowerWith iI p.replyBound ((fun y => (Sum.inl y.1, y.2)) <$>
      ((M p.secParam).handle (.inr (net.queryDecoder.decode w.tail))).run (cd.decode sw)) = _
    simp only [ProbOracleComp.lowerWith_map, Functor.map_map, Bool.false_eq_true, ↓reduceIte]
    rfl
  · change g <$> ProbOracleComp.lowerWith iI p.replyBound (pure (Sum.inr (view p.secParam
      ((Decoder.finite (Fin n)).decode w.tail) (cd.decode sw)), cd.decode sw)) = _
    simp only [ProbOracleComp.lowerWith_pure, map_pure, g, cd]
    rw [Subsingleton.elim p.corrupted ∅]
    rfl

private def withViewCert [Nonempty (Fin n)] (dV : Decoder encV)
    (cert : ErasingRouterPPTCert M view onC iI party net encV) :
    UC.PPTCertificate (n := 0) (fun κ _ => withViewMachine (M κ) (view κ)) iI
      (WordInterface.protocol party (net.sum (WordPort.ofDecoder (Decoder.finite (Fin n)) dV))) :=
  { codec := cert.machine.codec, init := cert.machine.init, normalize := cert.machine.normalize
    growth := fun p w => cert.machine.growth p w + cert.machine.growth p w.tail
    growth_poly := by growth_poly [cert.machine.growth_poly, List.length_tail]
    handle := (withView_step dV cert).ppt
    preserve := fun p ⟨ch, w⟩ => (withView_step dV cert).preserve p ch w }

private def twoQueryRelay (q₁ q₂ : Q → Q') (comb : R' → R' → R) :
    Machine (netSpec Q' R') (netSpec Q R) :=
  { State := PUnit, init := pure PUnit.unit
    handle := fun q _ => queryNet (q₁ q) >>= fun r₁ =>
      queryNet (q₂ q) >>= fun r₂ => pure (comb r₁ r₂, PUnit.unit) }

private theorem isPPT_comp_twoQueryRelay
    (party : WordPort (Fin n × In) (Option Out)) (pIn : WordPort Q' R') (pOut : WordPort Q R)
    {D : ℕ → Finset (Fin 0) → Machine I (adaptiveExecSpec n In Out Q' R')}
    (hD : Machine.IsPPTFamily D iI (WordInterface.adaptiveExec party pIn))
    {q₁ q₂ : Q → Q'} {comb : R' → R' → R}
    (hq₁ : ComputableInPolyTime q₁ pOut.query pIn.query)
    (hq₂ : ComputableInPolyTime q₂ pOut.query pIn.query)
    (hcomb : ComputableInPolyTime (fun z : R' × R' => comb z.1 z.2)
      (encProd pIn.reply pIn.reply) pOut.reply) :
    Machine.IsPPTFamily (fun κ C => (liftAdaptiveAdversary (twoQueryRelay q₁ q₂ comb)).comp (D κ C))
      iI (WordInterface.adaptiveExec party pOut) := by
  let C := WordCodec.Call 0 Unit
  let eC := WordCodec.callEnc 0 (ch := Unit)
  let iN := WordInterface.net pIn
  let iE := WordInterface.adaptiveExec party pIn
  have _ := WordCodec.call_param_pt (n := 0) (ch := Unit)
  have hq := pOut.queryDecoder.computableInPolyTime.comp
    (WordCodec.call_pay_pt (n := 0) (ch := Unit))
  have hlim : ComputableInPolyTime (fun c : C => c.param.replyBound) eC encUnary := by realize_ppt
  have hfst : ComputableInPolyTime (Prod.fst : C × R' → C) (encProd eC pIn.reply) eC := .fst _ _
  have hret := (hcomb.comp (((ComputableInPolyTime.snd eC pIn.reply).comp (.fst _ pIn.reply)).prod
    (.snd _ _))).encoding_comp.prod (.const (encOut := encBits) ([] : List Bool))
  have hbody := iN.isOraclePPTOn_lowerWith_bind (pIn.isOraclePPTOn_netCall (hq₁.comp hq) hlim)
    (k := fun (c : C) (r₁ : R') => queryNet (q₂ (pOut.queryDecoder.decode c.request.payload)) >>=
      fun r₂ => pure (pOut.reply (comb r₁ r₂), ([] : List Bool)))
    (iN.isOraclePPTOn_lowerWith_bind
      (pIn.isOraclePPTOn_netCall (hq₂.comp (hq.comp hfst)) (hlim.comp hfst))
      (k := fun (z : C × R') (r₂ : R') => pure (pOut.reply (comb z.2 r₂), ([] : List Bool)))
      (iN.isOraclePPTOn_lowerWith_pure hret))
  have hR : Machine.IsPPTFamily (n := 0) (fun _ _ => twoQueryRelay q₁ q₂ comb)
      iN (WordInterface.net pOut) := ⟨{
    codec := fun _ _ => punitWordCodec, normalize := .const []
    init := (ComputableInPolyTime.const ([] : List Bool)).isPPTOn.congr fun _ => rfl
    growth := fun _ _ => 0, growth_poly := .const 0
    handle := (hbody.preprocess (WordCodec.callEnc_of_handler 0)).of_eq fun ⟨_, ⟨_, _⟩, _⟩ => by
      dsimp only [wordHandle, WordInterface.net, twoQueryRelay, StateT.run, punitWordCodec, iN]
      simp only [ProbOracleComp.lowerWith_bind, ProbOracleComp.lowerWith_pure, map_bind, map_pure]
      rfl
    preserve := fun _ _ _ _ hr => (OracleComp.mem_supportWith_map_iff.mp hr).choose_spec.2 ▸ le_rfl
  }⟩
  obtain ⟨cL⟩ := hR.liftRight (iL := WordInterface.adaptiveParty party)
  obtain ⟨cS, hst⟩ := cL.exists_steady_of_subsingleton fun _ _ =>
    inferInstanceAs (Subsingleton PUnit)
  have _ := party.queryDecoder.computableInPolyTime.encoding_comp
  have _ := (hq₁.comp pOut.queryDecoder.computableInPolyTime).encoding_comp
  have _ := (hq₂.comp pOut.queryDecoder.computableInPolyTime).encoding_comp
  let B (_ : PPTParam 0) (w : List Bool) : ℕ := (party.query (party.queryDecoder.decode w)).length +
    ((pIn.query (q₁ (pOut.queryDecoder.decode w))).length +
      (pIn.query (q₂ (pOut.queryDecoder.decode w))).length) + 3
  refine cS.isPPT_comp_of_steady_cost hD hst B (by realize_ppt [B]) fun _ ⟨ch, w⟩ _ => ?_
  rcases ch with (_ | _) | ⟨⟩
  · exact ((OracleComp.isCostBounded_map_iff _ _ _).mpr (OracleComp.IsCostBounded.query
      (cost := iE.requestCost) (.inr (.inl (.party (party.queryDecoder.decode w).1
        (party.queryDecoder.decode w).2))))).mono
      (Nat.add_le_add (Nat.le_add_right _ _) (by decide))
  · exact ((OracleComp.isCostBounded_map_iff _ _ _).mpr (OracleComp.IsCostBounded.query
      (cost := iE.requestCost) (.inr (.inl .status)))).mono
      ((Nat.le_add_left 1 _).trans (Nat.add_le_add_left (by decide) _))
  · refine (isCostBounded_liftRightProgram (WordInterface.adaptiveParty party) iN
      ((OracleComp.IsCostBounded.query _).bind fun _ =>
        (OracleComp.IsCostBounded.query _).bind fun _ => .pure _ 0)).mono ?_
    let a := (pIn.query (q₁ (pOut.queryDecoder.decode w))).length
    let b := (pIn.query (q₂ (pOut.queryDecoder.decode w))).length
    change a + 1 + (b + 1 + 0) ≤ (party.query (party.queryDecoder.decode w)).length + (a + b) + 3
    omega

private theorem hasPPTSim_of_twoQueryRelay {pOut : WordPort Q R}
    {M₁ : ℕ → Machine I (adaptiveExecSpec n In Out Q R)}
    {D : ℕ → Machine I (adaptiveExecSpec n In Out Q' R')} {T : ℕ → Type}
    {q₁ q₂ : Q → Q'} {comb : R' → R' → R}
    (hM' : Machine.IsPPTFamily (n := 0)
      (fun κ _ => (liftAdaptiveAdversary (twoQueryRelay q₁ q₂ comb)).comp (D κ))
      iI (WordInterface.adaptiveExec party pOut))
    (f₁ : ∀ κ, (M₁ κ).State → T κ) (f₂ : ∀ κ, (D κ).State → T κ) (sec : ∀ κ, T κ → (M₁ κ).State)
    (hinit : ∀ κ, f₁ κ <$> (M₁ κ).init = f₂ κ <$> (D κ).init)
    (hstep₁ : ∀ κ q s, Prod.map _root_.id (f₁ κ) <$> ((M₁ κ).handle q).run s =
      Prod.map _root_.id (f₁ κ) <$> ((M₁ κ).handle q).run (sec κ (f₁ κ s)))
    (hInl : ∀ κ pq s, (fun y => (y.1, f₂ κ y.2)) <$> ((D κ).handle (.inl pq)).run s =
      Prod.map _root_.id (f₁ κ) <$> ((M₁ κ).handle (.inl pq)).run (sec κ (f₂ κ s)))
    (hInr : ∀ κ q s, (((D κ).handle (.inr (q₁ q))).run s >>= fun y₁ =>
        ((D κ).handle (.inr (q₂ q))).run y₁.2 >>= fun y₂ => pure (comb y₁.1 y₂.1, f₂ κ y₂.2)) =
      Prod.map _root_.id (f₁ κ) <$> ((M₁ κ).handle (.inr q)).run (sec κ (f₂ κ s))) :
    HasPPTSim M₁ iI (WordInterface.adaptiveExec party pOut) := by
  let M' (κ : ℕ) := (liftAdaptiveAdversary (twoQueryRelay q₁ q₂ comb)).comp (D κ)
  let M₀ (κ : ℕ) : Machine I (adaptiveExecSpec n In Out Q R) :=
    ⟨T κ, f₁ κ <$> (M₁ κ).init, fun q t => Prod.map _root_.id (f₁ κ) <$>
      ((M₁ κ).handle q).run (sec κ t)⟩
  have h₁ := sim_of_hom (M₂ := M₀) f₁ (fun _ => rfl) hstep₁
  have h₂ := sim_of_hom (M₁ := M') (M₂ := M₀) (fun κ (p : PUnit × (D κ).State) => f₂ κ p.2)
    (fun κ => by
      dsimp only [M', M₀, Machine.comp, liftAdaptiveAdversary, Machine.liftRight, twoQueryRelay]
      rw [hinit κ, map_bind, map_eq_pure_bind]
      exact bind_congr fun _ => by rw [pure_bind, map_pure])
    (fun κ q ⟨⟨⟩, s⟩ => by
      rcases q with pq | q
      · refine Eq.trans ?_ (hInl κ pq s)
        dsimp only [M', Machine.comp, liftAdaptiveAdversary, Machine.liftRight, twoQueryRelay,
          StateT.run, StateT.lift]
        simp only [Machine.runFrom_bind, Machine.runFrom_query, Machine.runFrom_pure,
          map_eq_pure_bind, bind_assoc, pure_bind]
        rfl
      · refine Eq.trans ?_ (hInr κ q s)
        dsimp only [M', Machine.comp, liftAdaptiveAdversary, Machine.liftRight, twoQueryRelay,
          queryNet, StateT.run]
        simp only [Machine.liftRightProgram_bind, Machine.liftRightProgram_query,
          Machine.liftRightProgram_pure, Machine.runFrom_bind, Machine.runFrom_query,
          Machine.runFrom_pure, map_bind, map_pure]
        rfl)
  exact ⟨M', hM', fun κ p => (h₁.1 κ p).trans (h₂.1 κ p).symm,
    fun Z => (h₁.2 _ _ Z).trans (h₂.2 _ _ Z).symm⟩

private def adaptiveViewQ₁ (liftQ : Q → Q') : AdaptiveNetQ n In Q → AdaptiveNetQ n In Q'
  | .party i x => .party i x | .corrupt i => .corrupt i | .net q => .net (liftQ q)

private def adaptiveViewQ₂ (i₀ : Fin n) (viewQ : Fin n → Q') :
    AdaptiveNetQ n In Q → AdaptiveNetQ n In Q'
  | .corrupt i => .net (viewQ i) | _ => .net (viewQ i₀)

private def adaptiveViewComb {V VIn VOut : Type} (projR : R' → Option R) (projV : R' → Option V)
    (mkRep : CorruptionReport VIn → V → CorruptionReport VOut) :
    AdaptiveNetR Out R' VIn → AdaptiveNetR Out R' VIn → AdaptiveNetR Out R VOut
  | .party o, _ => .party o | .net r, _ => (projR r).elim (.corrupt none) .net
  | .corrupt (some rep), .net r₂ => (projV r₂).elim (.corrupt none) (.corrupt ∘ some ∘ mkRep rep)
  | _, _ => .corrupt none

private theorem computable_of_word {α β : Type} {eA : α ↪ List Bool} {eB : β ↪ List Bool}
    {f : α → β} (fw : List Bool → List Bool) (hfw : ComputableInPolyTime fw encBits encBits)
    (heq : ∀ a, eB (f a) = fw (eA a)) : ComputableInPolyTime f eA eB :=
  (hfw.comp (ComputableInPolyTime.of_eq (encIn := eA) (encOut := encBits) fun _ => rfl)).of_enc_eq
    heq

private theorem adaptiveViewRelay_poly {V VIn VOut : Type}
    (party : WordPort (Fin n × In) (Option Out)) (nIn : WordPort Q' R') (nOut : WordPort Q R)
    {eV : V ↪ List Bool} {eVI : VIn ↪ List Bool} (dVI : Decoder eVI)
    {eVO : VOut ↪ List Bool} (dVO : Decoder eVO) (i₀ : Fin n)
    {liftQ : Q → Q'} {viewQ : Fin n → Q'} {projR : R' → Option R} {projV : R' → Option V}
    {mkRep : CorruptionReport VIn → V → CorruptionReport VOut}
    {fq₁ fq₂ fr fv : List Bool → List Bool} {fm : List Bool × List Bool → List Bool}
    (hfq₁ : ComputableInPolyTime fq₁ encBits encBits)
    (hfq₂ : ComputableInPolyTime fq₂ encBits encBits)
    (hfr : ComputableInPolyTime fr encBits encBits) (hfv : ComputableInPolyTime fv encBits encBits)
    (hfm : ComputableInPolyTime fm (encProd encBits encBits) encBits)
    (eq₁ : ∀ q, nIn.query (liftQ q) = fq₁ (nOut.query q))
    (eq₂ : ∀ i, nIn.query (viewQ i) = fq₂ (encFinite (Fin n) i))
    (er : ∀ r, encSilentOption nOut.reply (projR r) = fr (nIn.reply r))
    (ev : ∀ r, encSilentOption eV (projV r) = fv (nIn.reply r))
    (em : ∀ rep v, encCorruptionReport VOut eVO (mkRep rep v) =
      fm (encCorruptionReport VIn eVI rep, eV v)) :
    let pIn := party.adaptiveNet nIn dVI
    let pOut := party.adaptiveNet nOut dVO
    ComputableInPolyTime (adaptiveViewQ₁ liftQ) pOut.query pIn.query ∧
    ComputableInPolyTime (adaptiveViewQ₂ i₀ viewQ) pOut.query pIn.query ∧
    ComputableInPolyTime (fun z => adaptiveViewComb projR projV mkRep z.1 z.2)
      (encProd pIn.reply pIn.reply) pOut.reply := by
  let c2 (t : List Bool) := true :: true :: t
  refine ⟨computable_of_word (fun w =>
      if w.headD false && w.tail.headD false then c2 (fq₁ w.tail.tail) else w) (by realize_ppt [c2])
      (fun | .net q => congrArg c2 (eq₁ q) | .party _ _ => rfl | .corrupt _ => rfl),
    computable_of_word (fun w => c2 (fq₂
      (if w.headD false && !w.tail.headD false then w.tail.tail else encFinite (Fin n) i₀)))
      (by realize_ppt [c2]) (fun
        | .corrupt i => congrArg c2 (eq₂ i)
        | .party _ _ => congrArg c2 (eq₂ i₀) | .net _ => congrArg c2 (eq₂ i₀)),
    computable_of_word (fun w =>
      let u := undelimit w
      let v := dropDelimited w
      if !u.headD false then u
      else if u.tail.headD false then
        if (fr u.tail.tail).headD false then c2 (fr u.tail.tail).tail else [true, false]
      else if u.tail.tail.headD false && v.headD false && v.tail.headD false &&
          (fv v.tail.tail).headD false then
        true :: false :: true :: fm (u.tail.tail.tail, (fv v.tail.tail).tail)
      else [true, false]) (by realize_ppt [c2]) fun ⟨r₁, r₂⟩ => ?_⟩
  simp only [encProd_apply, undelimit_delimit_append, dropDelimited_delimit_append]
  rcases r₁ with _ | (_ | rep) | r
  · rfl
  · rfl
  · rcases r₂ with _ | _ | r₂
    · rfl
    · rfl
    · change _ = if (fv (nIn.reply r₂)).headD false then
        true :: false :: true :: fm (encCorruptionReport VIn eVI rep, (fv (nIn.reply r₂)).tail)
        else [true, false]
      dsimp only [adaptiveViewComb]
      rw [← ev r₂]
      cases projV r₂ with
      | none => rfl
      | some vw => exact congrArg (fun t => true :: false :: true :: t) (em rep vw)
  · change _ = if (fr (nIn.reply r)).headD false then c2 (fr (nIn.reply r)).tail else [true, false]
    dsimp only [adaptiveViewComb]
    rw [← er r]
    cases projR r <;> rfl

private def absorbProjR {R V S : Type} : (R ⊕ V) ⊕ S → Option (R ⊕ S)
  | .inl (.inl r) => some (.inl r) | .inr r => some (.inr r) | _ => none

private def absorbProjV {R V S : Type} : (R ⊕ V) ⊕ S → Option V
  | .inl (.inr v) => some v | _ => none

private def absorbMkRep {V V₁ : Type} (rep : CorruptionReport (AdaptiveHybridView Unit V₁))
    (v : V) : CorruptionReport (AdaptiveHybridView V V₁) := ⟨⟨⟨v, none⟩, rep.current.sub⟩, none⟩

open AdaptiveHybridProtocol in
private theorem exists_ppt_sim_absorb {SubIn SubOut NQ NR View₁ : Type}
    (mode : CorruptionMode) {C₀ : ℕ → Finset (Fin n)}
    (hC₀ : ComputableInPolyTime C₀ encUnary (encFinite (Finset (Fin n))))
    {ρ : AdaptiveHybridProtocol n In Out NetQ NetR SubIn SubOut View}
    {subParty : WordPort (Fin n × SubIn) (Option SubOut)} {nq : WordPort NQ NR}
    (dV : Decoder encV) {encV₁ : View₁ ↪ List Bool} (dV₁ : Decoder encV₁)
    (hparty : ComputableInPolyTime (fun w => (party.queryDecoder.decode w).1)
      encBits (encFinite (Fin n))) (hρ : ρ.IsErasingRouterPPT party net subParty encV) :
    HasPPTSim (fun κ => absorbAdaptiveMachine mode (C₀ κ) ρ κ)
      (WordInterface.adaptiveExec subParty (subParty.adaptiveNet nq dV₁))
      (WordInterface.adaptiveExec party (adaptiveOuterNetPort party net subParty nq dV dV₁)) := by
  let i₀ : Fin n := (party.queryDecoder.decode []).1
  let _ : Nonempty (Fin n) := ⟨i₀⟩
  obtain ⟨hmem, ⟨cert⟩⟩ := hρ
  let ρ' : AdaptiveHybridProtocol n In Out (NetQ ⊕ Fin n) (NetR ⊕ View) SubIn SubOut Unit :=
    ⟨fun κ => withViewMachine (ρ.machine κ) (ρ.view κ), fun _ _ _ => (), ρ.onCorrupt, .erasing⟩
  let net' := net.sum (WordPort.ofDecoder (Decoder.finite (Fin n)) dV)
  have hρ' : ρ'.IsPPT party net' subParty .unit :=
    ⟨⟨withViewCert dV cert, .const (), fun _ => 0, .const 0, fun _ _ _ => le_rfl,
      cert.onCorrupt_poly, cert.corruptGrowth, cert.corruptGrowth_poly, cert.corrupt_le⟩⟩
  obtain ⟨hq₁, hq₂, hcomb⟩ := adaptiveViewRelay_poly party (net'.sum (subParty.sum nq))
    (net.sum (subParty.sum nq)) (eV := encV) (adaptiveHybridViewDecoder .unit dV₁)
    (adaptiveHybridViewDecoder dV dV₁) i₀ (liftQ := Sum.map .inl id) (viewQ := Sum.inl ∘ Sum.inr)
    (projR := absorbProjR) (projV := absorbProjV) (mkRep := absorbMkRep)
    (fq₁ := fun w => if !w.headD false then false :: w else w) (fq₂ := fun w => false :: true :: w)
    (fr := fun w => if w.headD false then true :: w
      else if !w.tail.headD false then true :: false :: w.tail.tail else [])
    (fv := fun w => if !w.headD false && w.tail.headD false then w.tail else [])
    (fm := fun z => delimit (delimit (delimit z.2) ++ dropDelimited (undelimit z.1)))
    (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt)
    (fun q => by cases q <;> rfl) (fun _ => rfl)
    (fun r => by rcases r with (_ | _) | _ <;> rfl) (fun r => by rcases r with (_ | _) | _ <;> rfl)
    (fun ⟨⟨_, _⟩, _⟩ _ => by
      change delimit (delimit (delimit _ ++ []) ++ _) ++ [] =
        delimit (delimit (delimit _) ++ dropDelimited (undelimit (delimit (delimit _ ++ _) ++ _)))
      simp only [List.append_nil, undelimit_delimit_append, dropDelimited_delimit_append]
      rfl)
  refine hasPPTSim_of_twoQueryRelay (T := fun κ => (ρ.machine κ).State × Finset (Fin n))
    (D := fun κ => absorbAdaptiveMachine (NQ := NQ) (NR := NR) (View₁ := View₁) mode (C₀ κ) ρ' κ)
    (isPPT_comp_twoQueryRelay party _ _ (absorbAdaptiveMachine_isPPT mode hC₀ dV₁ hparty hρ')
      hq₁ hq₂ hcomb) (fun _ s => (s.inner, s.corrupted)) (fun _ s => (s.inner, s.corrupted))
    (fun _ t => ⟨t.1, t.2, fun _ => []⟩)
    (fun _ => by simp only [absorbAdaptiveMachine, ρ', withViewMachine, hybridRouterInit,
      applyInitialCorruptions, map_bind, map_pure])
    (fun _ q s => by
      rcases q with (⟨i, _⟩ | _) | (⟨i, _⟩ | i | (_ | _)) <;>
        dsimp only [absorbAdaptiveMachine, StateT.run, StateT.lift] <;> cases mode <;>
        (try by_cases hi : i ∈ s.corrupted) <;>
        simp [*, Prod.map, recordSnapshot, corruptionReport, corruptHybridState])
    (fun _ pq s => by
      rcases pq with ⟨i, _⟩ | _ <;>
        dsimp only [absorbAdaptiveMachine, ρ', withViewMachine, StateT.run] <;>
        (try by_cases hi : i ∈ s.corrupted) <;> simp [*, Prod.map, recordSnapshot] <;> rfl)
    (fun _ nq s => by
      have hc (v : View) (r : AdaptiveNetR SubOut NR View₁) :
          adaptiveViewComb (Out := Out) (R := NetR ⊕ RoutedNetR SubOut NR) absorbProjR absorbProjV
            absorbMkRep (.corrupt (combineHybridCorruptRep ⟨(), none⟩ r)) (.net (.inl (.inr v))) =
          .corrupt (combineHybridCorruptRep ⟨v, none⟩ r) := by rcases r with _ | (_ | _) | _ <;> rfl
      rcases nq with ⟨i, _⟩ | i | (_ | _) <;>
        dsimp only [adaptiveViewQ₁, adaptiveViewQ₂, Sum.map, Function.comp_apply,
          absorbAdaptiveMachine, ρ', withViewMachine, StateT.run]
      · by_cases hi : i ∈ s.corrupted <;> simp [hi, adaptiveViewComb, Prod.map, recordSnapshot]
      · cases mode <;> by_cases hi : i ∈ s.corrupted <;>
          simp [hi, hmem, hc, corruptHybridState, Prod.map, recordSnapshot, corruptionReport]
        rfl
      · simp [-bind_pure_comp, map_eq_pure_bind, adaptiveViewComb, absorbProjR, Prod.map,
          recordSnapshot]
      · simp [StateT.lift, adaptiveViewComb, absorbProjR, Prod.map, recordSnapshot])

open AdaptiveProtocol in
private theorem exists_ppt_sim_router (mode : CorruptionMode) {C₀ : ℕ → Finset (Fin n)}
    (hC₀ : ComputableInPolyTime C₀ encUnary (encFinite (Finset (Fin n))))
    {P : AdaptiveProtocol n In Out NetQ NetR View} (dV : Decoder encV)
    (hparty : ComputableInPolyTime (fun w => (party.queryDecoder.decode w).1)
      encBits (encFinite (Fin n))) (hP : P.IsErasingRouterPPT party net encV) :
    HasPPTSim (fun κ => adaptiveRouter mode P κ (C₀ κ)) WordInterface.empty
      (WordInterface.adaptiveExec party (party.adaptiveNet net dV)) := by
  let i₀ : Fin n := (party.queryDecoder.decode []).1
  let _ : Nonempty (Fin n) := ⟨i₀⟩
  obtain ⟨hmem, ⟨cert⟩⟩ := hP
  let P' : AdaptiveProtocol n In Out (NetQ ⊕ Fin n) (NetR ⊕ View) Unit :=
    ⟨fun κ => withViewMachine (P.machine κ) (P.view κ), fun _ _ _ => (), P.onCorrupt, .erasing⟩
  let net' := net.sum (WordPort.ofDecoder (Decoder.finite (Fin n)) dV)
  have hP' : P'.IsPPT party net' .unit :=
    ⟨⟨withViewCert dV cert, .const (), fun _ => 0, .const 0, fun _ _ _ => le_rfl,
      cert.onCorrupt_poly, cert.corruptGrowth, cert.corruptGrowth_poly, cert.corrupt_le⟩⟩
  obtain ⟨hq₁, hq₂, hcomb⟩ := adaptiveViewRelay_poly party net' net (eV := encV) .unit dV i₀
    (liftQ := Sum.inl) (viewQ := Sum.inr) (projR := Sum.elim some fun _ => none)
    (projV := Sum.elim (fun _ => none) some) (mkRep := fun _ v => ⟨v, none⟩)
    (fq₁ := fun w => false :: w) (fq₂ := fun w => true :: w)
    (fr := fun w => if !w.headD false then true :: w.tail else [])
    (fv := fun w => if w.headD false then w else []) (fm := fun z => delimit z.2)
    (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt)
    (fun _ => rfl) (fun _ => rfl) (fun r => by cases r <;> rfl) (fun r => by cases r <;> rfl)
    (fun _ v => List.append_nil (delimit (encV v)))
  exact hasPPTSim_of_twoQueryRelay (T := fun κ => (P.machine κ).State × Finset (Fin n))
    (D := fun κ => adaptiveRouter mode P' κ (C₀ κ))
    (isPPT_comp_twoQueryRelay party _ _ (hP'.adaptiveRouter mode hC₀ hparty) hq₁ hq₂ hcomb)
    (fun _ s => (s.inner, s.corrupted)) (fun _ s => (s.inner, s.corrupted))
    (fun _ t => ⟨t.1, t.2, fun _ => []⟩)
    (fun _ => by simp [adaptiveRouter, P', withViewMachine, applyInitialCorruptions])
    (fun _ q s => by
      rcases q with (⟨i, _⟩ | _) | (⟨i, _⟩ | i | _) <;> dsimp only [adaptiveRouter, StateT.run] <;>
        cases mode <;> (try by_cases hi : i ∈ s.corrupted) <;>
        simp [*, Prod.map, recordSnapshot, corruptionReport])
    (fun _ pq s => by
      rcases pq with ⟨i, _⟩ | _ <;> dsimp only [adaptiveRouter, P', withViewMachine, StateT.run] <;>
        (try by_cases hi : i ∈ s.corrupted) <;> simp [*, Prod.map, recordSnapshot] <;> rfl)
    (fun _ nq s => by
      rcases nq with ⟨i, _⟩ | i | _ <;> dsimp only [adaptiveViewQ₁, adaptiveViewQ₂, adaptiveRouter,
        P', withViewMachine, StateT.run] <;> cases mode <;> (try by_cases hi : i ∈ s.corrupted) <;>
        simp [*, adaptiveViewComb, Prod.map, recordSnapshot, corruptionReport])

end ViewRelay

section ErasingRouterAPI

variable {n : ℕ} {In Out NetQ NetR SubIn SubOut Viewρ NQ NR View₁ Q R : Type}
  {party : WordPort (Fin n × In) (Option Out)} {net : WordPort NetQ NetR}
  {subParty : WordPort (Fin n × SubIn) (Option SubOut)} {nq : WordPort NQ NR}
  {encV : Viewρ ↪ List Bool} {dV : Decoder encV} {encV₁ : View₁ ↪ List Bool}
  {C₀ : ℕ → Finset (Fin n)} {control : WordPort Q R}
  {ρ : AdaptiveHybridProtocol n In Out NetQ NetR SubIn SubOut Viewρ}
  {P : AdaptiveProtocol n In Out NetQ NetR Viewρ}
  {A : AdaptiveAdversary n In Out NetQ NetR Viewρ Q R} {Z : AdaptiveEnvironment n In Out Q R}
  {Z₀ : AdaptiveEnvironment n In Out (AdaptiveNetQ n In (NetQ ⊕ RoutedNetQ n SubIn NQ))
    (AdaptiveNetR Out (NetR ⊕ RoutedNetR SubOut NR) (AdaptiveHybridView Viewρ View₁))}

/-- Absorbing an `IsErasingRouterPPT` hybrid preserves `IsPPT` under `AdaptiveParentCap`. -/
theorem AdaptiveEnvironment.IsPPT.absorbAdaptiveHybrid_of_erasingRouter (mode : CorruptionMode)
    (hC₀ : ComputableInPolyTime C₀ encUnary (encFinite (Finset (Fin n)))) (dV₁ : Decoder encV₁)
    (hparty : ComputableInPolyTime (fun w => (party.queryDecoder.decode w).1)
      encBits (encFinite (Fin n)))
    (hZ : Z₀.IsPPT party (adaptiveOuterNetPort party net subParty nq dV dV₁))
    (hρ : ρ.IsErasingRouterPPT party net subParty encV)
    (hcap : Computational.AdaptiveParentCap mode C₀ ρ party net subParty nq dV dV₁ Z₀) :
    (absorbAdaptiveHybrid mode C₀ ρ Z₀).IsPPT subParty (subParty.adaptiveNet nq dV₁) := by
  obtain ⟨_, hM, hlink, hiff⟩ := exists_ppt_sim_absorb (nq := nq) mode hC₀ dV dV₁ hparty hρ
  obtain ⟨cap, hcapP, hfit⟩ := (hiff Z₀).mp hcap
  exact (Machine.isOraclePPTOn_lowerWith_link_of_reachable hZ hM ∅ cap hcapP hfit).of_eq fun e => by
    rw [absorbAdaptiveHybrid_apply, hlink]

namespace Computational

/-- Uniform poly-time bound on an `AdaptiveEnvironment`'s total `WordInterface.requestCost`. -/
abbrev AdaptiveHasPolyRequestCost (party : WordPort (Fin n × In) (Option Out))
    (control : WordPort Q R) (Z : AdaptiveEnvironment n In Out Q R) : Prop :=
  ∃ B : ℕ × List Bool → ℕ, ComputableInPolyTime B (encProd encUnary encBits) encUnary ∧
    ∀ κ z, OracleComp.IsCostBounded (WordInterface.adaptiveExec party control).requestCost
      (Z κ z) (B (κ, z))

/-- Discharge `AdaptiveAdversaryCap` for a strict-PPT adversary from request cost. -/
theorem adaptiveAdversaryCap_of_requestCost
    {aNet : WordPort (AdaptiveNetQ n In NetQ) (AdaptiveNetR Out NetR Viewρ)}
    (hA : A.IsPPT aNet control) (hZ : AdaptiveHasPolyRequestCost party control Z) :
    AdaptiveAdversaryCap party aNet control A Z :=
  (hA.liftRight (iL := WordInterface.adaptiveParty party)).replyCapOn_of_cost ∅ Z hZ

/-- Discharge `AdaptiveParentCap` for an `IsErasingRouterPPT` hybrid from request cost. -/
theorem adaptiveParentCap_of_requestCost (mode : CorruptionMode)
    (hC₀ : ComputableInPolyTime C₀ encUnary (encFinite (Finset (Fin n))))
    (dV : Decoder encV) (dV₁ : Decoder encV₁)
    (hparty : ComputableInPolyTime (fun w => (party.queryDecoder.decode w).1)
      encBits (encFinite (Fin n))) (hρ : ρ.IsErasingRouterPPT party net subParty encV)
    (hZ : AdaptiveHasPolyRequestCost party (adaptiveOuterNetPort party net subParty nq dV dV₁) Z₀) :
    AdaptiveParentCap mode C₀ ρ party net subParty nq dV dV₁ Z₀ :=
  let ⟨_, hM, _, hiff⟩ := exists_ppt_sim_absorb (nq := nq) mode hC₀ dV dV₁ hparty hρ
  (hiff Z₀).mpr (hM.replyCapOn_of_cost ∅ Z₀ hZ)

/-- Discharge `AdaptiveProtocolCap` for an `IsErasingRouterPPT` protocol from request cost. -/
theorem adaptiveProtocolCap_of_requestCost (mode : CorruptionMode) (dV : Decoder encV)
    (hAinit : ComputableInPolyTime A.initial encUnary (encFinite (Finset (Fin n))))
    (hparty : ComputableInPolyTime (fun w => (party.queryDecoder.decode w).1)
      encBits (encFinite (Fin n))) (hP : P.IsErasingRouterPPT party net encV)
    (hZ : AdaptiveHasPolyRequestCost party (party.adaptiveNet net dV)
      (absorbAdaptiveAdversary A Z)) :
    AdaptiveProtocolCap mode party net dV P A Z :=
  let ⟨_, hM, _, hiff⟩ := exists_ppt_sim_router mode hAinit dV hparty hP
  (hiff _).mpr (hM.replyCapOn_of_cost ∅ _ hZ)

end Computational
end ErasingRouterAPI

end Cslib.Crypto.Protocols.UC
