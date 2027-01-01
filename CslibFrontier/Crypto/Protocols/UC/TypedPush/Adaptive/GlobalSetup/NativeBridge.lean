/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.TypedPush.Adaptive.GlobalSetup.Defs
public import CslibFrontier.Crypto.Protocols.UC.TypedPush.Adaptive.NativeBridge
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.SuppCases

/-!
# Native Push-to-Pull Bridge for Adaptive UC with a Shared Global Setup

Running `adaptiveGPushProtocol mode P C₀` and `ucGSetupComp G` in `gExecSystem` against any
call-bounded native four-role push adversary and environment (including yielding, halting, and
direct `G` queries) matches `UC.adaptiveGExec` on their pull views once fuel reaches
`gPushExecFuel (m κ) (t κ) qP`, with no query bound on `G`. Conversely, `pullToPushGAdv` and
`pullToPushGEnv` convert call-bounded pull participants into native four-role push participants
bounded from every state, reusing `pushPullAdvPoly` and `pushPullEnvPoly` unchanged.

## Model and scope

Original library infrastructure (no cited theorem) in the statistical, unbounded-local-computation,
call-bounded, single-token push runtime and `UC.AdaptiveGlobalSetup`; not the PPT ITM models of
[CanettiDPW2007] or [Canetti2020]. `pullToPushGAdv` and `pullToPushGEnv` are `noncomputable`
(classical `OracleComp.IsQueryBounded` guard and `Sigma GSpec` tag check without `DecidableEq ιG`).

## Main definitions

* `gAdvOutcomeDelivery`, `pushToPullGAdvLoop`, `pushToPullGAdv`, `pushToPullGEnvLoop`,
  `pushToPullGEnv`: pull views of native four-role push participants.
* `AdaptiveGAdvState`, `AdaptiveGEnvCont`, `pullGAdvOutcome`, `adaptiveGEnvAction`,
  `pullToPushGAdv`, `pullToPushGEnv`: call-bounded native views of pull participants.

## Main results

* `eval_run_gExecSystem_eq_adaptiveGExec`, `eval_gPushExec_eq_adaptiveGExec`,
  `eval_run_gExecSystem_adaptiveG_none_eq_zero`: exact push-to-pull agreement and zero timeout mass.
* `pushToPullGEnv_pullToPushGEnv`, `eval_adaptiveGExec_pushToPullGAdv_pullToPushGAdv`,
  `eval_adaptiveGExec_pushToPullGAdv_dummy`: round-trip and dummy-adversary preservation.
* `pushToPullGAdv_polyBounded`, `pushToPullGEnv_polyBounded`, `pullToPushGAdv_polyBounded`,
  `pullToPushGEnv_polyBounded`: polynomial budgets of all four translations.

## References

* [R. Canetti, Y. Dodis, R. Pass, S. Walfish, *Universally Composable Security with Global
  Setup*][CanettiDPW2007]: background for shared non-programmable global setup.
* [R. Canetti, *Universally Composable Security*][Canetti2020], §3.1.2 and §7.1: background only.
-/

public section

namespace Cslib.Crypto.Protocols.UC.TypedPush

open Cslib.Crypto Cslib.Probability

/-! ### Pull views of native four-role participants -/

section PullViews

variable {n : ℕ} {In Out NetQ NetR View AIn AOut R ιG : Type} {GSpec : ιG → Type}

/-- Delivery seen by a four-role environment when an adversary cascade ends (`none` → `.resume`). -/
@[expose] def gAdvOutcomeDelivery {PIn POut GIn GOut : Type} :
    Option AOut → EnvDelivery (gPushEnvSig PIn POut AIn AOut GIn GOut)
  | some r => .deliver ⟨.advReply, r⟩ | none => .resume

/-- Run a native four-role push adversary until it returns control, answering at most `j` downward
calls (protocol network and shared setup combined). -/
@[expose] def pushToPullGAdvLoop
    (S : PushComponent (adaptiveGAdvSig n In Out NetQ NetR View AIn AOut GSpec))
    (out : Option AOut → R) (j : ℕ)
    (inp : PortInput (adaptiveGAdvSig n In Out NetQ NetR View AIn AOut GSpec))
    (s : HybridSimState S.State) :
    ProbOracleComp
      (UC.netSpec (UC.AdaptiveNetQ n In NetQ) (UC.AdaptiveNetR Out NetR View) ⊕ₒ GSpec)
      (R × HybridSimState S.State) :=
  if s.halted then pure (out none, s) else
    ProbOracleComp.sample (S.handle inp s.sim) >>= fun ⟨o, s'⟩ => match o with
      | .emit .advReply r => pure (out (some r), ⟨s', false⟩)
      | .emit .netQuery q => match j with
          | 0 => pure (out none, ⟨s', false⟩)
          | k + 1 => ProbOracleComp.query (Sum.inl q) >>= fun r =>
              pushToPullGAdvLoop S out k ⟨.netReply, r⟩ ⟨s', false⟩
      | .emit .globalQuery g => match j with
          | 0 => pure (out none, ⟨s', false⟩)
          | k + 1 => ProbOracleComp.query (Sum.inr g) >>= fun r =>
              pushToPullGAdvLoop S out k ⟨.globalReply, ⟨g, r⟩⟩ ⟨s', false⟩
      | .yield => pure (out none, ⟨s', false⟩) | .halt => pure (out none, ⟨s', true⟩)

/-- Pull-model `UC.AdaptiveGlobalAdversary` running `S` with initial schedule `C₀` and at most
`t κ + 1` downward calls per cascade. -/
@[expose] def pushToPullGAdv
    (S : GPushAdversary AIn AOut (UC.AdaptiveNetQ n In NetQ) (UC.AdaptiveNetR Out NetR View)
      ιG (Sigma GSpec)) (C₀ : ℕ → Finset (Fin n)) (t : ℕ → ℕ) (out : Option AOut → R) :
    UC.AdaptiveGlobalAdversary n In Out NetQ NetR View AIn R GSpec :=
  ⟨C₀, fun κ => ⟨HybridSimState (S κ).State, (fun s => ⟨s, false⟩) <$> (S κ).init,
    fun q s => pushToPullGAdvLoop (S κ) out (t κ + 1) ⟨.advQuery, q⟩ s⟩⟩

/-- Run a native four-role push environment from delivery `d` for at most `k` emissions. -/
@[expose] def pushToPullGEnvLoop (Z : EnvComponent (adaptiveGEnvSig n In Out AIn AOut GSpec))
    (back : R → Option AOut) (k : ℕ) (d : EnvDelivery (adaptiveGEnvSig n In Out AIn AOut GSpec))
    (s : Z.State) : ProbOracleComp (UC.adaptiveGSpec n In Out AIn R GSpec) Bool :=
  ProbOracleComp.sample (Z.handle d s) >>= fun ⟨o, s'⟩ => match o with
    | .decide b => pure b
    | .emit p msg => match k with
        | 0 => pure false
        | k' + 1 => match p, msg with
            | .partyQuery, q => ProbOracleComp.query (Sum.inl q) >>= fun r =>
                pushToPullGEnvLoop Z back k' (.deliver ⟨.partyReply, .ofSpec q r⟩) s'
            | .advQuery, q => ProbOracleComp.query (Sum.inr (Sum.inl q)) >>= fun r =>
                pushToPullGEnvLoop Z back k' (gAdvOutcomeDelivery (back r)) s'
            | .globalQuery, g => ProbOracleComp.query (Sum.inr (Sum.inr g)) >>= fun r =>
                pushToPullGEnvLoop Z back k' (.deliver ⟨.globalReply, ⟨g, r⟩⟩) s'

/-- Pull-model `UC.AdaptiveGlobalEnvironment` running `Z` for at most `m κ` emissions. -/
@[expose] def pushToPullGEnv
    (Z : GPushEnvironment (UC.AdaptivePartyQ n In) (AdaptivePartyR n Out) AIn AOut
      ιG (Sigma GSpec)) (m : ℕ → ℕ) (back : R → Option AOut) :
    UC.AdaptiveGlobalEnvironment n In Out AIn R GSpec :=
  fun κ z => ProbOracleComp.sample (Z κ).init >>= pushToPullGEnvLoop (Z κ) back (m κ) (.start z)

end PullViews

/-! ### Exact agreement of native four-role push executions with `UC.adaptiveGExec` -/

section StepLaws

variable {n : ℕ} {In Out NetQ NetR View AIn AOut R ιG : Type} {GSpec : ιG → Type}
  {mode : UC.CorruptionMode} {G : UC.GlobalSetup GSpec}
  {P : UC.AdaptiveGlobalProtocol n In Out NetQ NetR View GSpec} {κ : ℕ} {C : Finset (Fin n)}
  {S : PushComponent (adaptiveGAdvSig n In Out NetQ NetR View AIn AOut GSpec)}
  {Z : EnvComponent (adaptiveGEnvSig n In Out AIn AOut GSpec)}

private abbrev GSched (n : ℕ) (In Out NetQ NetR View AIn AOut : Type) (GSpec : ιG → Type) :=
  SchedulerState (adaptiveGEnvSig n In Out AIn AOut GSpec)
    (adaptiveGNodeSig n In Out NetQ NetR View AIn AOut GSpec)

private abbrev gHalted (b : Bool) : Finset GPushRole := if b then {.adv} else ∅

private abbrev GReady (ts : GSched n In Out NetQ NetR View AIn AOut GSpec) (b : Bool) : Prop :=
  ts.output = none ∧ ts.halted = gHalted b

variable (mode G P κ C S Z) in
private noncomputable abbrev gSys :=
  gExecSystem (ucGSetupComp G κ) (adaptiveGProtoComp mode P κ C) S Z

private abbrev GProtoSt (P : UC.AdaptiveGlobalProtocol n In Out NetQ NetR View GSpec) (κ : ℕ) :=
  AdaptiveGProtoState n Out NetR View (UC.AdaptiveRouterState (P.machine κ).State View n) GSpec

private abbrev gSt (e : Z.State) (sG : (G κ).State) (sP : GProtoSt P κ) (a : S.State) :
    SystemState (gSys mode G P κ C S Z) := ⟨e, fun i => GPushRole.casesOn i sG sP a⟩

variable (mode G P κ C S Z) in
private noncomputable def gOut (f : ℕ) (ts : GSched n In Out NetQ NetR View AIn AOut GSpec)
    (e : Z.State) (sG : (G κ).State) (sP : GProtoSt P κ) (a : S.State) : PMF (Option Bool) :=
  (runFrom (gSys mode G P κ C S Z) f ts (gSt e sG sP a)).eval.map fun x => x.1.output

private theorem gOut_node {f : ℕ} {ts : GSched n In Out NetQ NetR View AIn AOut GSpec}
    (i : GPushRole) {inp} {st : SystemState (gSys mode G P κ C S Z)}
    {mk : ((gSys mode G P κ C S Z).comp i).State → SystemState (gSys mode G P κ C S Z)}
    (ho : ts.output = none) (ht : ts.token = .node i inp) (hh : i ∉ ts.halted)
    (he : ∀ s, st.env = (mk s).env) (hn : ∀ s j, (st.updateNode i s).node j = (mk s).node j) :
    (runFrom (gSys mode G P κ C S Z) (f + 1) ts st).eval.map (fun x => x.1.output) =
      (((gSys mode G P κ C S Z).comp i).handle inp (st.node i)).eval.bind fun x =>
        (runFrom (gSys mode G P κ C S Z) f
          (ts.stepNode (adaptiveGWiring ..) i x.1) (mk x.2)).eval.map fun x => x.1.output := by
  have hmk : ∀ s, st.updateNode i s = mk s := fun s =>
    congrArg₂ (SystemState.mk (S := gSys mode G P κ C S Z)) (he s) (funext (hn s))
  simp only [runFrom_succ_node (gSys mode G P κ C S Z) f ho ht hh, ProbComp.eval_bind,
    PMF.map_bind, hmk]
  rfl

private theorem gOut_setup {f : ℕ} {ts : GSched n In Out NetQ NetR View AIn AOut GSpec}
    {e sG sP a} {hb : Bool} (c : GCaller) (g : ιG) (hf : 1 ≤ f) (hr : GReady ts hb)
    (ht : ts.token = .node .setup ⟨c, g⟩) :
    gOut mode G P κ C S Z f ts e sG sP a =
      (UC.Machine.closeEval (((G κ).handle g).run sG)).bind fun y =>
        gOut mode G P κ C S Z (f - 1)
          (ts.stepNode (adaptiveGWiring ..) .setup (.emit c ⟨g, y.1⟩)) e y.2 sP a := by
  obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
  refine (gOut_node .setup (st := gSt e sG sP a) (mk := fun s => gSt e s sP a) hr.1 ht
    (by cases hb <;> simp [hr.2, gHalted]) (fun _ => rfl) fun _ j => by cases j <;> rfl).trans ?_
  simp only [gSys, gExecSystem, ucGSetupComp, gSt, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.bind_bind, PMF.pure_bind, Nat.add_sub_cancel]
  rfl

private theorem gOut_setup_call {rem f : ℕ} {ts : GSched n In Out NetQ NetR View AIn AOut GSpec}
    {e sG sP a} {hb : Bool} (c : GCaller) (g : ιG) {K}
    (hK : ∀ r sG' f' (ts' : GSched n In Out NetQ NetR View AIn AOut GSpec), GReady ts' hb →
      ts'.token = (ts.stepNode (adaptiveGWiring ..) .setup (.emit c ⟨g, r⟩)).token → rem ≤ f' →
      gOut mode G P κ C S Z f' ts' e sG' (.idle sP) a = K (r, packAdaptiveGState sP sG'))
    (hr : GReady ts hb) (ht : ts.token = .node .setup ⟨c, g⟩) (hf : 1 + rem ≤ f) :
    gOut mode G P κ C S Z f ts e sG (.idle sP) a =
      (UC.Machine.closeEval (UC.setupStep (G κ) g (packAdaptiveGState sP sG))).bind K := by
  refine (gOut_setup c g (by omega) hr ht).trans ?_
  rw [UC.setupStep, UC.Machine.closeEval_map, PMF.bind_map]
  exact congrArg _ (funext fun ⟨r, sG'⟩ => hK r sG' (f - 1) _ ⟨hr.1, hr.2⟩ rfl (by omega))

private theorem gOut_proto_step {f : ℕ} {ts : GSched n In Out NetQ NetR View AIn AOut GSpec}
    {e sG sP a} {hb : Bool} {inp} (hf : 1 ≤ f) (hr : GReady ts hb)
    (ht : ts.token = .node .proto inp) :
    gOut mode G P κ C S Z f ts e sG sP a =
      ((adaptiveGProtoComp mode P κ C).handle inp sP).eval.bind fun x =>
        gOut mode G P κ C S Z (f - 1)
          (ts.stepNode (adaptiveGWiring ..) .proto x.1) e sG x.2 a := by
  obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
  exact gOut_node .proto (st := gSt e sG sP a) (mk := fun s => gSt e sG s a) hr.1 ht
    (by cases hb <;> simp [hr.2, gHalted]) (fun _ => rfl) fun _ j => by cases j <;> rfl

private theorem gOut_proto_adv {α : Type} (dp : GPushProtoOut)
    (mapR : α → (adaptiveGProtoSig n In Out NetQ NetR View GSpec).outMsg dp)
    (act : UC.CompStep GSpec ((adaptiveGProtoSig n In Out NetQ NetR View GSpec).outMsg dp ×
        UC.AdaptiveRouterState (P.machine κ).State View n) →
      PushOutcome (adaptiveGProtoSig n In Out NetQ NetR View GSpec) × GProtoSt P κ)
    (wst : (g : ιG) → (GSpec g → ProbOracleComp GSpec
        ((adaptiveGProtoSig n In Out NetQ NetR View GSpec).outMsg dp ×
          UC.AdaptiveRouterState (P.machine κ).State View n)) → GProtoSt P κ)
    (hDone : ∀ r s', act (.done (r, s')) = (.emit dp r, .idle s'))
    (hWait : ∀ g k, act (.wait g k) = (.emit .globalQuery g, wst g k))
    (hRes : ∀ g k r, (adaptiveGProtoComp mode P κ C).handle ⟨.globalReply, ⟨g, r⟩⟩ (wst g k) =
      act <$> UC.advance (k r))
    {sub : ProbOracleComp GSpec (α × UC.AdaptiveRouterState (P.machine κ).State View n)}
    {K e a} {hb : Bool} {bP rem : ℕ} (hsub : ProbOracleComp.IsQueryBounded sub bP)
    (hK : ∀ r sP' sG' f' (ts' : GSched n In Out NetQ NetR View AIn AOut GSpec),
      GReady ts' hb → rem ≤ f' →
      gOut mode G P κ C S Z f' (ts'.stepNode (adaptiveGWiring ..) .proto (.emit dp (mapR r)))
        e sG' (.idle sP') a = K ((r, sP'), sG'))
    {f : ℕ} {ts : GSched n In Out NetQ NetR View AIn AOut GSpec} {sG}
    (hr : GReady ts hb) (hf : 2 * bP + rem ≤ f) :
    (act <$> UC.advance (Prod.map mapR id <$> sub)).eval.bind (fun x =>
        gOut mode G P κ C S Z f (ts.stepNode (adaptiveGWiring ..) .proto x.1) e sG x.2 a) =
      (UC.Machine.closeEval ((G κ).runFrom sub sG)).bind K := by
  induction sub using OracleComp.induction generalizing bP f ts sG with
  | pure res =>
    rcases res with ⟨r, s'⟩
    simp only [map_pure, UC.advance_pure, Prod.map_apply, id_eq, hDone, ProbComp.eval_pure,
      PMF.pure_bind]
    exact (hK r s' sG f ts hr (by omega)).trans (PMF.pure_bind ((r, s'), sG) K).symm
  | query_bind u kP ih =>
    obtain ⟨hle, hk⟩ := OracleComp.IsCostBounded.liftBind_iff.mp hsub
    have hm : Prod.map mapR id <$> PFunctor.FreeM.bind (OracleComp.query u) kP =
        PFunctor.FreeM.bind (OracleComp.query (spec := probOracleSpec GSpec) u)
          (fun v => Prod.map mapR id <$> kP v) :=
      map_bind (Prod.map mapR id) (OracleComp.query u) kP
    rw [hm]
    rcases u with k | g
    · rw [UC.advance_sample k, map_bind, ProbComp.eval_bind, PMF.bind_bind,
        UC.machine_runFrom_sample (G κ) k kP sG, UC.Machine.closeEval_bind,
        UC.Machine.closeEval_sample, PMF.bind_bind]
      exact congrArg _ (funext fun v => ih v (hk v) hr hf)
    · simp only [Sum.elim_inr] at hle hk
      rw [UC.advance_query g, map_pure, hWait, ProbComp.eval_pure, PMF.pure_bind]
      refine Eq.trans (gOut_setup .proto g (by omega) ⟨hr.1, hr.2⟩ rfl) ?_
      refine Eq.trans ?_ ((congrArg (PMF.bind · K)
        (UC.Machine.closeEval_runFrom_query_bind (G κ) g kP sG)).trans (PMF.bind_bind ..)).symm
      refine congrArg _ (funext fun ⟨r, sG'⟩ => ?_)
      refine Eq.trans (gOut_proto_step (by omega) ⟨hr.1, hr.2⟩ rfl) ?_
      exact Eq.trans (congrArg (PMF.bind · _) (congrArg ProbComp.eval (hRes g _ r)))
        (ih r (hk r) ⟨hr.1, hr.2⟩ (by omega))

private abbrev protoInp : UC.AdaptivePartyQ n In ⊕ UC.AdaptiveNetQ n In NetQ →
    PortInput (adaptiveGProtoSig n In Out NetQ NetR View GSpec)
  | .inl pq => ⟨.partyQuery, pq⟩ | .inr nq => ⟨.netQuery, nq⟩

private abbrev protoOut : (q : UC.AdaptivePartyQ n In ⊕ UC.AdaptiveNetQ n In NetQ) →
    UC.adaptiveProtocolSpec n In Out NetQ NetR View q →
    PushOutcome (adaptiveGProtoSig n In Out NetQ NetR View GSpec)
  | .inl pq, r => .emit .partyReply (.ofSpec pq r) | .inr _, r => .emit .netReply r

private theorem gOut_proto_call {qP rem f : ℕ} {e a sP sG} {hb : Bool}
    {ts : GSched n In Out NetQ NetR View AIn AOut GSpec}
    (hP : (P.machine κ).IsExtQueryBounded qP)
    (q : UC.AdaptivePartyQ n In ⊕ UC.AdaptiveNetQ n In NetQ) {K}
    (hK : ∀ r sP' sG' f' (ts' : GSched n In Out NetQ NetR View AIn AOut GSpec), GReady ts' hb →
      ts'.token = (ts.stepNode (adaptiveGWiring ..) .proto (protoOut q r)).token → rem ≤ f' →
      gOut mode G P κ C S Z f' ts' e sG' (.idle sP') a = K (r, packAdaptiveGState sP' sG'))
    (hr : GReady ts hb) (ht : ts.token = .node .proto (protoInp q)) (hf : 2 * qP + 1 + rem ≤ f) :
    gOut mode G P κ C S Z f ts e sG (.idle sP) a =
      (UC.Machine.closeEval (((UC.adaptiveRouter mode (P.close G) κ C).handle q).run
        (packAdaptiveGState sP sG))).bind K := by
  have hR := isExtQueryBounded_adaptiveGOpenRouter mode C hP q sP
  refine (gOut_proto_step (by omega) hr ht).trans ?_
  rw [adaptiveRouter_close_handle_eq, UC.Machine.closeEval_map, PMF.bind_map]
  rcases q with pq | nq
  · exact gOut_proto_adv (rem := rem) .partyReply (AdaptivePartyR.ofSpec pq)
      adaptiveGProtoPartyAction .waitingParty (fun _ _ => rfl) (fun _ _ => rfl)
      (fun _ _ _ => dite_eq_left rfl) hR
      (fun r sP' sG' f' ts' hr' => hK r sP' sG' f'
        (ts'.stepNode (adaptiveGWiring ..) .proto (.emit .partyReply (.ofSpec pq r)))
        ⟨hr'.1, hr'.2⟩ rfl) hr (by omega)
  · have h := gOut_proto_adv (mode := mode) (G := G) (C := C) (S := S) (Z := Z) (sG := sG)
      (K := fun ⟨⟨r, sP'⟩, sG'⟩ => K (r, packAdaptiveGState sP' sG')) (rem := rem) (f := f - 1)
      .netReply id adaptiveGProtoNetAction .waitingNet (fun _ _ => rfl) (fun _ _ => rfl)
      (fun _ _ _ => dite_eq_left rfl) hR
      (fun r sP' sG' f' ts' hr' => hK r sP' sG' f'
        (ts'.stepNode (adaptiveGWiring ..) .proto (.emit .netReply r)) ⟨hr'.1, hr'.2⟩ rfl)
      hr (by omega)
    have hid : Prod.map (id : UC.AdaptiveNetR Out NetR View → _)
          (id : UC.AdaptiveRouterState (P.machine κ).State View n → _) <$>
        ((adaptiveGOpenRouter mode P κ C).handle (.inr nq)).run sP =
        ((adaptiveGOpenRouter mode P κ C).handle (.inr nq)).run sP :=
      (congrArg (· <$> _) Prod.map_id).trans (id_map _)
    exact Eq.trans (congrArg (fun p => (adaptiveGProtoNetAction <$> UC.advance p).eval.bind _)
      hid.symm) h

private theorem closeEval_comp_pass {ι₁ ι₂ β : Type} {E₁ : ι₁ → Type} {E₂ : ι₂ → Type}
    (L : UC.Machine E₁ E₂) (M : UC.Machine OracleSpec.empty E₁) (q₁ : ι₁) (q₂ : ι₂)
    (cont : E₂ q₂ → ProbOracleComp E₂ β) (sL : L.State) (sM : M.State) (fn : E₁ q₁ → E₂ q₂)
    (hL : (L.handle q₂).run sL = (fun a => (fn a, sL)) <$> ProbOracleComp.query q₁) :
    (UC.Machine.closeEval ((L.comp M).runFrom (ProbOracleComp.query q₂ >>= cont) (sL, sM))).map
        (fun y => some y.1) =
      (UC.Machine.closeEval ((M.handle q₁).run sM)).bind fun y =>
        (UC.Machine.closeEval ((L.comp M).runFrom (cont (fn y.1)) (sL, y.2))).map
          fun y => some y.1 := by
  refine (congrArg (PMF.map _)
    (UC.Machine.closeEval_runFrom_query_bind (L.comp M) q₂ cont (sL, sM))).trans ?_
  rw [PMF.map_bind]
  change (UC.Machine.closeEval (Equiv.prodAssoc _ _ _ <$> M.runFrom ((L.handle q₂).run sL) sM)).bind
    _ = _
  rw [hL, UC.Machine.runFrom_map, UC.Machine.runFrom_query, Functor.map_map,
    UC.Machine.closeEval_map]
  exact PMF.bind_map ..

private abbrev GCascadeOk
    (S : PushComponent (adaptiveGAdvSig n In Out NetQ NetR View AIn AOut GSpec))
    (Inv : ℕ → S.State → Prop) (t j : ℕ)
    (inp : PortInput (adaptiveGAdvSig n In Out NetQ NetR View AIn AOut GSpec))
    (s : S.State) : Prop :=
  ∀ o s', (o, s') ∈ (S.handle inp s).eval.support → match o with
    | .emit .netQuery _ | .emit .globalQuery _ => 1 ≤ j ∧ Inv (j - 1) s'
    | _ => Inv t s'

private theorem gCascadeOk_step {Inv : ℕ → S.State → Prop} {t j : ℕ} {s : S.State}
    (hS : CascadeStep S (gPushAdvCascadeSpec ..) t Inv)
    (inp : PortInput (adaptiveGAdvSig n In Out NetQ NetR View AIn AOut GSpec))
    (hs : if (gPushAdvCascadeSpec ..).isReplyIn inp.1 then Inv j s else j = t + 1 ∧ Inv t s) :
    GCascadeOk S Inv t j inp s := fun o s' hm => by
  rcases inp with ⟨_ | _ | _, _⟩ <;> dsimp only [gPushAdvCascadeSpec, ↓reduceIte] at hs
  · rcases hs with ⟨rfl, hs⟩
    have hc := hS hs hm
    rcases o with (_ | _ | _) | _ | _ <;> simpa [gPushAdvCascadeSpec] using hc
  all_goals
    have hc := hS hs hm
    rcases o with (_ | _ | _) | _ | _ <;> simpa [gPushAdvCascadeSpec] using hc

variable (mode G P) in
private noncomputable abbrev gPullOut
    (B : UC.AdaptiveGlobalAdversary n In Out NetQ NetR View AIn R GSpec) (κ : ℕ)
    (prog : ProbOracleComp (UC.adaptiveGSpec n In Out AIn R GSpec) Bool) (s : (B.machine κ).State)
    (rs : UC.AdaptiveRouterState ((P.machine κ).State × (G κ).State) View n) : PMF (Option Bool) :=
  (UC.Machine.closeEval (((UC.adaptiveGLift B κ).comp
    (UC.adaptiveGRouter mode G P κ (B.initial κ))).runFrom prog (s, rs))).map fun y => some y.1

private theorem gPullOut_sample {B : UC.AdaptiveGlobalAdversary n In Out NetQ NetR View AIn R GSpec}
    {α : Type} (p : ProbComp α)
    (k : α → ProbOracleComp (UC.adaptiveGSpec n In Out AIn R GSpec) Bool) (s rs) :
    gPullOut mode G P B κ (ProbOracleComp.sample p >>= k) s rs =
      p.eval.bind fun x => gPullOut mode G P B κ (k x) s rs :=
  (congrArg (PMF.map _) (UC.Machine.closeEval_runFrom_sample_bind ..)).trans (PMF.map_bind ..)

private theorem gPullOut_query (B : UC.AdaptiveGlobalAdversary n In Out NetQ NetR View AIn R GSpec)
    (q : UC.AdaptivePartyQ n In ⊕ AIn ⊕ ιG) (s rs) :
    match q with
    | .inl pq => ∀ cont, gPullOut mode G P B κ (ProbOracleComp.query (Sum.inl pq) >>= cont) s rs =
        (UC.Machine.closeEval (((UC.adaptiveRouter mode (P.close G) κ (B.initial κ)).handle
          (.inl pq)).run rs)).bind fun y => gPullOut mode G P B κ (cont y.1) s y.2
    | .inr (.inl aq) => ∀ cont, gPullOut mode G P B κ
          (ProbOracleComp.query (Sum.inr (Sum.inl aq)) >>= cont) s rs =
        (UC.Machine.closeEval ((UC.adaptiveGRouter mode G P κ (B.initial κ)).runFrom
          (UC.Machine.liftRightProgram _ (((B.machine κ).handle aq).run s)) rs)).bind
          fun ⟨⟨r, s'⟩, rs'⟩ => gPullOut mode G P B κ (cont r) s' rs'
    | .inr (.inr g) => ∀ cont, gPullOut mode G P B κ
          (ProbOracleComp.query (Sum.inr (Sum.inr g)) >>= cont) s rs =
        (UC.Machine.closeEval (UC.setupStep (G κ) g rs)).bind
          fun y => gPullOut mode G P B κ (cont y.1) s y.2 := by
  let M := UC.adaptiveGRouter mode G P κ (B.initial κ)
  rcases q with pq | (aq | g) <;> intro cont <;> dsimp only [gPullOut]
  · exact closeEval_comp_pass (UC.adaptiveGLift B κ) M (.inl pq) (.inl pq) cont s rs id
      ((StateT.run_lift _ s).trans (bind_pure_comp _ _))
  · exact (congrArg (PMF.map _)
      (UC.Machine.closeEval_runFrom_query_bind ((UC.adaptiveGLift B κ).comp M)
        (.inr (.inl aq)) cont (s, rs))).trans ((PMF.map_bind ..).trans
      ((congrArg (PMF.bind · _) (UC.Machine.closeEval_map (Equiv.prodAssoc _ _ _) _)).trans
        (PMF.bind_map ..)))
  · refine closeEval_comp_pass (UC.adaptiveGLift B κ) M (.inr (.inr g)) (.inr (.inr g)) cont s rs id
      ?_
    refine Eq.trans (congrArg (UC.Machine.liftRightProgram _)
      ((StateT.run_lift _ s).trans (bind_pure_comp _ _))) ?_
    exact (UC.Machine.liftRightProgram_map _ (fun a => (a, s)) _).trans
      (congrArg ((fun a => (a, s)) <$> ·) (UC.Machine.liftRightProgram_query _ (Sum.inr g)))

variable (mode G P κ C S Z) in
private abbrev GAdvAgree (out : Option AOut → R) (Inv : ℕ → S.State → Prop) (t qP F : ℕ)
    (e : Z.State) (K : (R × HybridSimState S.State) ×
      UC.AdaptiveRouterState ((P.machine κ).State × (G κ).State) View n → PMF (Option Bool)) :
    Prop :=
  (∀ x s {sP sG ts f}, GReady ts s.halted → ts.token = .env (gAdvOutcomeDelivery x) →
      Inv t s.sim → F ≤ f →
      gOut mode G P κ C S Z f ts e sG (.idle sP) s.sim = K ((out x, s), packAdaptiveGState sP sG)) →
    ∀ j inp (s : HybridSimState S.State) {sP sG ts f}, GReady ts s.halted →
      ts.token = .node .adv inp → (s.halted = true → Inv t s.sim) →
      GCascadeOk S Inv t j inp s.sim → (2 * qP + 2) * j + 1 + F ≤ f →
      gOut mode G P κ C S Z f ts e sG (.idle sP) s.sim =
        (UC.Machine.closeEval ((UC.adaptiveGRouter mode G P κ C).runFrom
          (UC.Machine.liftRightProgram _ (pushToPullGAdvLoop S out j inp s))
          (packAdaptiveGState sP sG))).bind K

open UC UC.Machine in
private theorem gOut_adv_eq (out : Option AOut → R) {Inv t qP F e K}
    (hS : CascadeStep S (gPushAdvCascadeSpec ..) t Inv) (hP : (P.machine κ).IsExtQueryBounded qP) :
    GAdvAgree mode G P κ C S Z out Inv t qP F e K := fun hK j => by
  induction j using Nat.strongRecOn with | ind j ih =>
  intro inp s sP sG ts f hr ht hInv hok hf
  obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
  have hd x s' {ts'} h' ht' h1 := (hK x s' (sP := sP) (sG := sG) (ts := ts') h' ht' h1
    (by omega : F ≤ f)).trans (PMF.pure_bind _ K).symm
  rw [pushToPullGAdvLoop]
  rcases s with ⟨a, _ | _⟩
  · refine Eq.trans (gOut_node .adv (st := gSt e sG (.idle sP) a) (mk := gSt e sG (.idle sP)) hr.1
      ht (hr.2 ▸ Finset.notMem_empty _) (fun _ => rfl) fun _ i => by cases i <;> rfl) ?_
    refine Eq.trans ?_ ((congrArg (PMF.bind · K) ((congrArg closeEval
      (runFrom_liftRightProgram_sample_bind ..)).trans ((closeEval_bind ..).trans
        (congrArg (PMF.bind · _) (closeEval_sample _))))).trans (PMF.bind_bind ..)).symm
    refine PMF.bind_congr_on_support _ _ _ fun ⟨o, s'⟩ hm => ?_
    rcases o with ⟨_ | _ | _, msg⟩ | _ | _
    · exact hd (some msg) ⟨s', false⟩ ⟨hr.1, hr.2⟩ rfl (hok _ _ hm)
    · obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, (Nat.sub_add_cancel (hok _ _ hm).1).symm⟩
      refine Eq.trans ?_ (closeEval_lift_query_bind (adaptiveGRouter ..) (.inl msg) _ _ K).symm
      exact gOut_proto_call (rem := (2 * qP + 2) * k + 1 + F) hP (.inr msg) (fun r _ _ _ _ hr' h =>
        ih k k.lt_succ_self ⟨.netReply, r⟩ ⟨s', false⟩ hr' h nofun
          (gCascadeOk_step hS _ (hok _ _ hm).2)) ⟨hr.1, hr.2⟩ rfl (by nlinarith)
    · obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, (Nat.sub_add_cancel (hok _ _ hm).1).symm⟩
      refine Eq.trans ?_ (closeEval_lift_query_bind (adaptiveGRouter ..) (.inr msg) _ _ K).symm
      exact gOut_setup_call (rem := (2 * qP + 2) * k + 1 + F) .adv msg (fun r _ _ _ hr' h =>
        ih k k.lt_succ_self ⟨.globalReply, ⟨msg, r⟩⟩ ⟨s', false⟩ hr' h nofun
          (gCascadeOk_step hS _ (hok _ _ hm).2)) ⟨hr.1, hr.2⟩ rfl (by nlinarith)
    · exact hd none ⟨s', false⟩ ⟨hr.1, hr.2⟩ rfl (hok _ _ hm)
    · exact hd none ⟨s', true⟩ ⟨hr.1, congrArg (insert .adv) hr.2⟩ rfl (hok _ _ hm)
  · rw [gOut, runFrom_succ_node_of_mem_halted _ f hr.1 ht (hr.2 ▸ Finset.mem_singleton_self _)]
    exact hd none ⟨a, true⟩ ⟨hr.1, hr.2⟩ rfl (hInv rfl)

variable (mode G P κ) in
private abbrev GEnvAgree
    (A : GPushAdversary AIn AOut (UC.AdaptiveNetQ n In NetQ) (UC.AdaptiveNetR Out NetR View)
      ιG (Sigma GSpec)) (Z : EnvComponent (adaptiveGEnvSig n In Out AIn AOut GSpec))
    (C₀ : ℕ → Finset (Fin n)) (t : ℕ → ℕ) (out : Option AOut → R) (back : R → Option AOut)
    (qP : ℕ) (InvS : ℕ → (A κ).State → Prop) (InvZ : ℕ → Z.State → Prop) : Prop :=
  (∀ {k s d o s'}, InvZ k s → (o, s') ∈ (Z.handle d s).eval.support →
      match o with | .emit _ _ => 1 ≤ k ∧ InvZ (k - 1) s' | .decide _ => True) →
    (∀ x s, Z.handle (gAdvOutcomeDelivery (back (out x))) s =
      Z.handle (gAdvOutcomeDelivery x) s) →
    ∀ k d {e} {s : HybridSimState (A κ).State} {sP sG ts f}, InvZ k e → GReady ts s.halted →
      ts.token = .env d → InvS (t κ) s.sim → gPushExecFuel k (t κ) qP ≤ f →
      gOut mode G P κ (C₀ κ) (A κ) Z f ts e sG (.idle sP) s.sim =
        gPullOut mode G P (pushToPullGAdv A C₀ t out) κ (pushToPullGEnvLoop Z back k d e) s
          (packAdaptiveGState sP sG)

private theorem gOut_env_eq {A C₀ t qP InvS InvZ} {out : Option AOut → R} {back : R → Option AOut}
    (hP : (P.machine κ).IsExtQueryBounded qP)
    (hS : CascadeStep (A κ) (gPushAdvCascadeSpec ..) (t κ) InvS) :
    GEnvAgree mode G P κ A Z C₀ t out back qP InvS InvZ := fun hZ hback k => by
  induction k using Nat.strongRecOn with | ind k ih =>
  intro d e s sP sG ts f hk hr ht hs hf
  simp only [gPushExecFuel, gPushBurstFuel, reactiveGlobalFuel] at hf
  obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
  rw [gOut, runFrom_succ_env _ f hr.1 ht, ProbComp.eval_bind, PMF.map_bind, pushToPullGEnvLoop]
  refine Eq.trans ?_ (gPullOut_sample ..).symm
  refine PMF.bind_congr_on_support _ _ _ fun ⟨o, e'⟩ hm => ?_
  rcases o with ⟨p, q⟩ | b
  · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, (Nat.sub_add_cancel (hZ hk hm).1).symm⟩
    have hfk : gPushExecFuel k' (t κ) qP = k' * ((2 * qP + 2) * (t κ + 1) + 1 + 1) + 1 := rfl
    let B := pushToPullGAdv A C₀ t out
    rcases p with _ | _ | _
    · refine Eq.trans ?_ (gPullOut_query B (.inl q) s _ _).symm
      exact gOut_proto_call (rem := gPushExecFuel k' (t κ) qP) hP (.inl q) (fun _ _ _ _ _ r h =>
        ih k' k'.lt_succ_self _ (hZ hk hm).2 r h hs) ⟨hr.1, hr.2⟩ rfl (by nlinarith)
    · refine Eq.trans ?_ (gPullOut_query B (.inr (.inl q)) s _ _).symm
      exact gOut_adv_eq out hS hP (F := gPushExecFuel k' (t κ) qP)
        (fun x s' {sP' sG' _ _} r h hs' hf' => Eq.trans
          (ih k' k'.lt_succ_self _ (hZ hk hm).2 r h hs' hf')
          (congrArg (fun p => gPullOut mode G P B κ p s' (packAdaptiveGState sP' sG'))
            ((pushToPullGEnvLoop.eq_1 Z back k' _ e').trans ((congrArg (fun q =>
              ProbOracleComp.sample q >>= _) (hback x e').symm).trans
              (pushToPullGEnvLoop.eq_1 Z back k' _ e').symm))))
        (t κ + 1) ⟨.advQuery, q⟩ s ⟨hr.1, hr.2⟩ rfl (fun _ => hs)
        (gCascadeOk_step hS _ ⟨rfl, hs⟩) (by nlinarith)
    · refine Eq.trans ?_ (gPullOut_query B (.inr (.inr q)) s _ _).symm
      exact gOut_setup_call (rem := gPushExecFuel k' (t κ) qP) .env q (fun _ _ _ _ r h =>
        ih k' k'.lt_succ_self _ (hZ hk hm).2 r h hs) ⟨hr.1, hr.2⟩ rfl (by nlinarith)
  · rw [runFrom_of_output_isSome _ f (by simp), ProbComp.eval_pure, PMF.pure_map]
    exact (PMF.pure_map (fun y => some y.1) (b, (s, packAdaptiveGState sP sG))).symm

section MainBridge

variable (mode : UC.CorruptionMode) (G : UC.GlobalSetup GSpec)
  (P : UC.AdaptiveGlobalProtocol n In Out NetQ NetR View GSpec) (κ : ℕ)
  (out : Option AOut → R) (back : R → Option AOut)
  (A : GPushAdversary AIn AOut (UC.AdaptiveNetQ n In NetQ) (UC.AdaptiveNetR Out NetR View)
    ιG (Sigma GSpec))
  (Z : GPushEnvironment (UC.AdaptivePartyQ n In) (AdaptivePartyR n Out) AIn AOut ιG (Sigma GSpec))
  (C₀ : ℕ → Finset (Fin n)) (m t : ℕ → ℕ) {qP fuel : ℕ} (z : List Bool)
  (hP : (P.machine κ).IsExtQueryBounded qP) (hZ : (Z κ).EmitBounded (m κ))
  (hA : (A κ).CascadeBounded (gPushAdvCascadeSpec ..) (t κ))
  (hback : ∀ x s, (Z κ).handle (gAdvOutcomeDelivery (back (out x))) s =
    (Z κ).handle (gAdvOutcomeDelivery x) s) (hf : gPushExecFuel (m κ) (t κ) qP ≤ fuel)

include hP hZ hA hback hf

open UC in
/-- **Every native four-role push execution is a pull execution.** Once
`gPushExecFuel (m κ) (t κ) qP ≤ fuel`, `gExecSystem` matches `UC.adaptiveGExec` on the pull views of
`A` and `Z`, with no query bound on `G`. -/
theorem eval_run_gExecSystem_eq_adaptiveGExec :
    (run (gExecSystem (ucGSetupComp G κ) (adaptiveGPushProtocol mode P C₀ κ) (A κ) (Z κ))
        z fuel).eval = (adaptiveGExec mode G P (pushToPullGAdv A C₀ t out)
      (pushToPullGEnv Z m back) κ z).eval.map some := by
  obtain ⟨⟨InvS, hSi, hSs⟩, ⟨InvZ, hZi, hZs⟩⟩ := And.intro hA hZ
  let rs s₁ : AdaptiveRouterState (P.machine κ).State View n := ⟨s₁, C₀ κ, fun i => [P.view κ i s₁]⟩
  let B := pushToPullGAdv A C₀ t out
  let F e sG s₀ a := gPullOut mode G P B κ (pushToPullGEnvLoop (Z κ) back (m κ) (.start z) e)
    ⟨a, false⟩ (packAdaptiveGState (rs (adaptiveGApplyInit P κ (C₀ κ) s₀)) sG)
  rw [eval_run, eval_init_gExecSystem, adaptiveGExec, Machine.eval_run_eq_bind_closeEval]
  simp only [ucGSetupComp, adaptiveGPushProtocol, adaptiveGProtoComp, adaptiveGOpenRouter,
    Machine.comp, adaptiveGLift, Machine.liftRight, passRight, adaptiveGRouter, adaptiveRouter,
    AdaptiveGlobalProtocol.close, pushToPullGAdv, pushToPullGEnv, pmf_norm, Function.comp_def]
  refine (PMF.bind_congr_on_support _ _ (fun e => (G κ).init.eval.bind fun sG =>
      (P.machine κ).init.eval.bind fun s₀ => (A κ).init.eval.bind fun a => F e sG s₀ a)
    fun e he => congrArg _ (funext fun sG => congrArg _ (funext fun s₀ =>
      PMF.bind_congr_on_support _ _ _ fun a ha => gOut_env_eq hP hSs
        (fun {_ _ _ o _} h hm => by cases o <;> exact hZs h hm) hback (m κ) (.start z)
        (hZi e he) ⟨rfl, rfl⟩ rfl (hSi a ha) hf))).trans ?_
  refine Eq.trans (by pmf_swap) (congrArg _ (funext fun sG => congrArg _ (funext fun s₀ =>
    congrArg _ (funext fun a => (gPullOut_sample (B := B) ..).symm.trans (congrArg (fun p =>
      gPullOut mode G P B κ (pushToPullGEnv Z m back κ z) ⟨a, false⟩
        ⟨p, C₀ κ, fun i => [P.view κ i p.1]⟩)
      (applyInitialCorruptions_close G P κ (C₀ κ) s₀ sG).symm)))))

/-- Boolean `gPushExec` form of `eval_run_gExecSystem_eq_adaptiveGExec`. -/
theorem eval_gPushExec_eq_adaptiveGExec :
    (gPushExec (ucGSetupComp G) (adaptiveGPushProtocol mode P C₀) A Z κ z fuel).eval =
      (UC.adaptiveGExec mode G P (pushToPullGAdv A C₀ t out)
        (pushToPullGEnv Z m back) κ z).eval := by
  rw [gPushExec, eval_exec, eval_run_gExecSystem_eq_adaptiveGExec mode G P κ out back A Z C₀ m t z
    hP hZ hA hback hf, PMF.map_comp]
  exact PMF.map_id _

end MainBridge

/-- Zero timeout mass for `gExecSystem` running `adaptiveGProtoComp` at `gPushExecFuel m tA qP`. -/
theorem eval_run_gExecSystem_adaptiveG_none_eq_zero (mode : UC.CorruptionMode)
    (G : UC.GlobalSetup GSpec) (P : UC.AdaptiveGlobalProtocol n In Out NetQ NetR View GSpec)
    (κ : ℕ) (C : Finset (Fin n))
    (A : PushComponent (adaptiveGAdvSig n In Out NetQ NetR View AIn AOut GSpec))
    (Z : EnvComponent (adaptiveGEnvSig n In Out AIn AOut GSpec)) {m tA qP fuel : ℕ}
    (hP : (P.machine κ).IsExtQueryBounded qP) (hZ : Z.EmitBounded m)
    (hA : A.CascadeBounded (gPushAdvCascadeSpec ..) tA)
    (hf : gPushExecFuel m tA qP ≤ fuel) (aux : List Bool) :
    (run (gExecSystem (ucGSetupComp G κ) (adaptiveGProtoComp mode P κ C) A Z) aux fuel).eval
      none = 0 := by
  simpa [adaptiveGPushProtocol, PMF.map_apply] using congrArg (· none)
    (eval_run_gExecSystem_eq_adaptiveGExec mode G P κ id id (fun _ => A) (fun _ => Z)
      (fun _ => C) (fun _ => m) (fun _ => tA) aux hP hZ hA (fun _ _ => rfl) hf)

end StepLaws

/-! ### Call-bounded native views of pull participants -/

/-- State of `pullToPushGAdv`: idle, awaiting `.netReply`, or awaiting a tagged `.globalReply`. -/
inductive AdaptiveGAdvState (n : ℕ) (In Out NetQ NetR View AdvR StateA : Type) {ιG : Type}
    (GSpec : ιG → Type) : Type where
  /-- Ready to accept a new `.advQuery`. -/
  | idle (sA : StateA)
  /-- Suspended waiting for a protocol `.netReply`. -/
  | waitingNet (cont : UC.AdaptiveNetR Out NetR View → ProbOracleComp
      (UC.netSpec (UC.AdaptiveNetQ n In NetQ) (UC.AdaptiveNetR Out NetR View) ⊕ₒ GSpec)
      (AdvR × StateA))
  /-- Suspended waiting for a tagged `.globalReply` to setup query `g`. -/
  | waitingGlobal (g : ιG) (cont : GSpec g → ProbOracleComp
      (UC.netSpec (UC.AdaptiveNetQ n In NetQ) (UC.AdaptiveNetR Out NetR View) ⊕ₒ GSpec)
      (AdvR × StateA))

/-- Saved continuation of a pull `UC.AdaptiveGlobalEnvironment` awaiting a reply. -/
abbrev AdaptiveGEnvCont (n : ℕ) (In Out AIn AOut : Type) {ιG : Type} (GSpec : ιG → Type) : Type :=
  (q : UC.AdaptivePartyQ n In ⊕ AIn ⊕ ιG) ×
    (UC.adaptiveGSpec n In Out AIn AOut GSpec q →
      ProbOracleComp (UC.adaptiveGSpec n In Out AIn AOut GSpec) Bool)

section PullToPush

variable {n : ℕ} {In Out NetQ NetR View AIn AOut R ιG : Type} {GSpec : ιG → Type}

/-- Push outcome of one advance of a pull adversary with `Option AOut` replies (`none` yields). -/
@[expose] def pullGAdvOutcome {St : Type} :
    UC.CompStep (UC.netSpec (UC.AdaptiveNetQ n In NetQ) (UC.AdaptiveNetR Out NetR View) ⊕ₒ GSpec)
        (Option AOut × St) →
      PushOutcome (adaptiveGAdvSig n In Out NetQ NetR View AIn AOut GSpec) ×
        AdaptiveGAdvState n In Out NetQ NetR View (Option AOut) St GSpec
  | .done (some r, a) => (.emit .advReply r, .idle a)
  | .done (none, a) => (.yield, .idle a)
  | .wait (.inl q) c => (.emit .netQuery q, .waitingNet c)
  | .wait (.inr g) c => (.emit .globalQuery g, .waitingGlobal g c)

/-- Convert a `UC.CompStep` of a pull environment into an `EnvOutcome` and saved continuation. -/
@[expose] def adaptiveGEnvAction :
    UC.CompStep (UC.adaptiveGSpec n In Out AIn AOut GSpec) Bool →
      EnvOutcome (adaptiveGEnvSig n In Out AIn AOut GSpec) ×
        Option (AdaptiveGEnvCont n In Out AIn AOut GSpec)
  | .done b => (.decide b, none)
  | .wait (.inl pq) c => (.emit .partyQuery pq, some ⟨.inl pq, c⟩)
  | .wait (.inr (.inl q)) c => (.emit .advQuery q, some ⟨.inr (.inl q), c⟩)
  | .wait (.inr (.inr g)) c => (.emit .globalQuery g, some ⟨.inr (.inr g), c⟩)

open Classical in
/-- Native four-role push adversary running `B`, guarding every continuation by `t κ` total calls.
`noncomputable` due to the classical query-bound guard and `Sigma GSpec` tag check. -/
@[expose] noncomputable def pullToPushGAdv
    (B : UC.AdaptiveGlobalAdversary n In Out NetQ NetR View AIn (Option AOut) GSpec)
    (t : ℕ → ℕ) :
    GPushAdversary AIn AOut (UC.AdaptiveNetQ n In NetQ) (UC.AdaptiveNetR Out NetR View)
      ιG (Sigma GSpec) := fun κ =>
  { State := AdaptiveGAdvState n In Out NetQ NetR View (Option AOut) (B.machine κ).State GSpec
    init := .idle <$> (B.machine κ).init
    handle := fun inp s =>
      let go prog := if OracleComp.IsQueryBounded prog (t κ) then
        pullGAdvOutcome <$> UC.advance prog else pure (.yield, s)
      match inp, s with
      | ⟨.advQuery, q⟩, .idle a => go (((B.machine κ).handle q).run a)
      | ⟨.netReply, r⟩, .waitingNet c => go (c r)
      | ⟨.globalReply, ⟨g', r⟩⟩, .waitingGlobal g c =>
        if h : g' = g then go (c (h ▸ r)) else pure (.yield, s)
      | _, _ => pure (.yield, s) }

open Classical in
/-- Native four-role push environment running `Z`, treating bare resumption of a pending adversary
query as `dflt` and guarding every continuation by `m κ` total calls. `noncomputable` due to the
classical query-bound guard and `Sigma GSpec` tag check. -/
@[expose] noncomputable def pullToPushGEnv
    (Z : UC.AdaptiveGlobalEnvironment n In Out AIn AOut GSpec) (dflt : AOut) (m : ℕ → ℕ) :
    GPushEnvironment (UC.AdaptivePartyQ n In) (AdaptivePartyR n Out) AIn AOut
      ιG (Sigma GSpec) := fun κ =>
  { State := Option (AdaptiveGEnvCont n In Out AIn AOut GSpec)
    init := pure none
    handle := fun d s =>
      let go prog := if OracleComp.IsQueryBounded prog (m κ) then
        adaptiveGEnvAction <$> UC.advance prog else pure (.decide false, s)
      match d, s with
      | .start z, none => go (Z κ z)
      | .deliver ⟨.partyReply, .party o⟩, some ⟨.inl (.party _ _), c⟩ => go (c o)
      | .deliver ⟨.partyReply, .status D⟩, some ⟨.inl .status, c⟩ => go (c D)
      | .deliver ⟨.advReply, r⟩, some ⟨.inr (.inl _), c⟩ => go (c r)
      | .resume, some ⟨.inr (.inl _), c⟩ => go (c dflt)
      | .deliver ⟨.globalReply, ⟨g', r⟩⟩, some ⟨.inr (.inr g), c⟩ =>
        if h : g' = g then go (c (h ▸ r)) else pure (.decide false, s)
      | _, _ => pure (.decide false, s) }

/-- `pullToPushGEnv` treats a bare resumption identically to `dflt`. -/
theorem pullToPushGEnv_handle_getD (Z : UC.AdaptiveGlobalEnvironment n In Out AIn AOut GSpec)
    (dflt : AOut) (m : ℕ → ℕ) (κ : ℕ) (x : Option AOut) (s : (pullToPushGEnv Z dflt m κ).State) :
    (pullToPushGEnv Z dflt m κ).handle (gAdvOutcomeDelivery (some (x.getD dflt))) s =
      (pullToPushGEnv Z dflt m κ).handle (gAdvOutcomeDelivery x) s := by
  rcases x with _ | _ <;> rcases s with _ | ⟨_ | (_ | _), _⟩ <;> rfl

/-- Round-tripping a call-bounded pull `UC.AdaptiveGlobalEnvironment` recovers it identically. -/
theorem pushToPullGEnv_pullToPushGEnv {Z : UC.AdaptiveGlobalEnvironment n In Out AIn AOut GSpec}
    (dflt : AOut) {m : ℕ → ℕ} (hZ : ∀ κ z, OracleComp.IsQueryBounded (Z κ z) (m κ)) :
    pushToPullGEnv (pullToPushGEnv Z dflt m) m some = Z := by
  funext κ z
  have hloop : ∀ j i d st prog,
      (pullToPushGEnv Z dflt m κ).handle d st = adaptiveGEnvAction <$> UC.advance prog →
      OracleComp.IsQueryBounded prog i → i ≤ j → i ≤ m κ →
      pushToPullGEnvLoop (pullToPushGEnv Z dflt m κ) some j d st = id <$> prog := by
    intro j
    induction j using Nat.strongRecOn with
    | ind j ih =>
      intro i d st prog hh hp hi him
      rw [pushToPullGEnvLoop]
      refine sample_advance_bind hh hp (fun _ => rfl) fun q c h1 hc => ?_
      obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
      rcases q with pq | (q | g) <;> refine bind_congr fun r =>
        ih k k.lt_succ_self (i - 1) _ _ (c r) ?_ (hc r) (by omega) (by omega)
      · cases pq <;> exact ite_eq_left ((hc r).mono (by omega))
      · exact ite_eq_left ((hc r).mono (by omega))
      · exact (dite_eq_left rfl).trans (ite_eq_left ((hc r).mono (by omega)))
  exact (hloop (m κ) (m κ) (.start z) none (Z κ z)
    (ite_eq_left (hZ κ z)) (hZ κ z) le_rfl le_rfl).trans (id_map _)

variable (mode : UC.CorruptionMode) (G : UC.GlobalSetup GSpec)
  (P : UC.AdaptiveGlobalProtocol n In Out NetQ NetR View GSpec)

private theorem eval_adaptiveGExec_map_state
    (A₁ A₂ : UC.AdaptiveGlobalAdversary n In Out NetQ NetR View AIn R GSpec) (κ : ℕ)
    (h0 : A₁.initial κ = A₂.initial κ) (f : (A₂.machine κ).State → (A₁.machine κ).State)
    (hinit : (A₁.machine κ).init.eval = (A₂.machine κ).init.eval.map f)
    (hstep : ∀ q s, ((A₁.machine κ).handle q).run (f s) =
      Prod.map id f <$> ((A₂.machine κ).handle q).run s)
    (Z : UC.AdaptiveGlobalEnvironment n In Out AIn R GSpec) (z : List Bool) :
    (UC.adaptiveGExec mode G P A₁ Z κ z).eval = (UC.adaptiveGExec mode G P A₂ Z κ z).eval := by
  rw [UC.adaptiveGExec, UC.adaptiveGExec, h0]
  refine UC.Machine.comp_right_eval_run_map_state (UC.adaptiveGLift A₁ κ) (UC.adaptiveGLift A₂ κ)
    _ f hinit (fun q s => ?_) _
  rcases q with _ | (q | _)
  exacts [rfl, (congrArg (UC.Machine.liftRightProgram _) (hstep q s)).trans
    (UC.Machine.liftRightProgram_map _ _ _), rfl]

/-- Round-tripping a call-bounded pull adversary preserves `UC.adaptiveGExec` when
`C₀ κ = B.initial κ`. -/
theorem eval_adaptiveGExec_pushToPullGAdv_pullToPushGAdv
    (B : UC.AdaptiveGlobalAdversary n In Out NetQ NetR View AIn (Option AOut) GSpec)
    {t : ℕ → ℕ} {κ : ℕ} (hB : (B.machine κ).IsBounded (t κ)) {C₀ : ℕ → Finset (Fin n)}
    (h₀ : C₀ κ = B.initial κ) (Z : UC.AdaptiveGlobalEnvironment n In Out AIn (Option AOut) GSpec)
    (z : List Bool) :
    (UC.adaptiveGExec mode G P (pushToPullGAdv (pullToPushGAdv B t) C₀ t id) Z κ z).eval =
      (UC.adaptiveGExec mode G P B Z κ z).eval := by
  have hloop : ∀ j i inp st prog,
      (pullToPushGAdv B t κ).handle inp st = pullGAdvOutcome <$> UC.advance prog →
      OracleComp.IsQueryBounded prog i → i ≤ j → i ≤ t κ →
      pushToPullGAdvLoop (pullToPushGAdv B t κ) id j inp ⟨st, false⟩ =
        (fun y => (y.1, ⟨.idle y.2, false⟩)) <$> prog := by
    intro j
    induction j using Nat.strongRecOn with
    | ind j ih =>
      intro i inp st prog hh hp hi hit
      rw [pushToPullGAdvLoop]
      refine (ite_eq_right Bool.false_ne_true).trans (sample_advance_bind hh hp
        (fun ⟨o, _⟩ => by cases o <;> rfl) fun q c h1 hc => ?_)
      obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
      rcases q with _ | _ <;> refine bind_congr fun r =>
        ih k k.lt_succ_self (i - 1) _ _ (c r) ?_ (hc r) (by omega) (by omega)
      · exact ite_eq_left ((hc r).mono (by omega))
      · exact (dite_eq_left rfl).trans (ite_eq_left ((hc r).mono (by omega)))
  refine eval_adaptiveGExec_map_state mode G P (pushToPullGAdv (pullToPushGAdv B t) C₀ t id) B κ h₀
    (fun s => HybridSimState.mk (.idle s) false) ?_
    (fun q s => hloop (t κ + 1) (t κ) ⟨.advQuery, q⟩ (.idle s) _
      (ite_eq_left (hB.2 q s)) (hB.2 q s) (Nat.le_succ _) le_rfl) Z z
  simp only [pushToPullGAdv, pullToPushGAdv, ProbComp.eval_map, PMF.map_comp]
  rfl

/-- The pull view of `gPushDummyAdversary` agrees with `UC.adaptiveGDummyAdversary`. -/
theorem eval_adaptiveGExec_pushToPullGAdv_dummy
    (C₀ : ℕ → Finset (Fin n)) (t : ℕ → ℕ) (dflt : UC.AdaptiveNetR Out NetR View)
    (Z : UC.AdaptiveGlobalEnvironment n In Out (UC.AdaptiveNetQ n In NetQ)
      (UC.AdaptiveNetR Out NetR View) GSpec) (κ : ℕ) (z : List Bool) :
    (UC.adaptiveGExec mode G P
        (pushToPullGAdv (gPushDummyAdversary _ _ _ _) C₀ t (·.getD dflt)) Z κ z).eval =
      (UC.adaptiveGExec mode G P (UC.adaptiveGDummyAdversary C₀ NetQ NetR GSpec) Z κ z).eval := by
  refine eval_adaptiveGExec_map_state mode G P
    (pushToPullGAdv (gPushDummyAdversary _ _ _ _) C₀ t (·.getD dflt))
    (UC.adaptiveGDummyAdversary C₀ NetQ NetR GSpec) κ rfl (fun _ => HybridSimState.mk () false)
    ((ProbComp.eval_pure _).trans
      (PMF.pure_map (fun _ => HybridSimState.mk () false) PUnit.unit).symm)
    (fun q _ => Eq.trans ?_ (map_bind (Prod.map id fun _ : PUnit => HybridSimState.mk () false)
      _ _).symm) Z z
  dsimp only [pushToPullGAdv, StateT.run]
  rw [pushToPullGAdvLoop]
  simp only [Bool.false_eq_true, ↓reduceIte, gPushDummyAdversary, gDummyAdvComp,
    PushComponent.stateless, PushComponent.ofPure, ProbOracleComp.sample_pure, pure_bind]
  exact bind_congr fun r => by
    rw [pushToPullGAdvLoop]
    rfl

end PullToPush

/-! ### Polynomial call budgets of the four translations -/

section Budgets

variable {n : ℕ} {In Out NetQ NetR View AIn AOut R ιG : Type} {GSpec : ιG → Type}

/-- The pull view of a `p`-bounded native `GPushAdversary` is `pushPullAdvPoly p`-bounded. -/
theorem pushToPullGAdv_polyBounded
    {S : GPushAdversary AIn AOut (UC.AdaptiveNetQ n In NetQ) (UC.AdaptiveNetR Out NetR View)
      ιG (Sigma GSpec)} {p : Polynomial ℕ} (hS : S.PolyBounded p)
    (C₀ : ℕ → Finset (Fin n)) (out : Option AOut → R) :
    (pushToPullGAdv S C₀ p.eval out).PolyBounded (pushPullAdvPoly p) := by
  intro κ
  obtain ⟨⟨hinit, hstep⟩, _⟩ := hS κ
  have hloop : ∀ j inp s, OracleComp.IsQueryBounded (pushToPullGAdvLoop (S κ) out j inp s)
      ((j + 1) * p.eval κ + j) := fun j => by
    induction j using Nat.strongRecOn with | ind j ih =>
    intro inp s
    rw [pushToPullGAdvLoop]
    split_ifs
    · exact .pure _ _
    · refine ((UC.Machine.isQueryBounded_sample (hstep inp s.sim)).bind
        (m := j * (p.eval κ + 1)) fun ⟨o, _⟩ => ?_).mono (by nlinarith)
      rcases o with (_ | _ | _) | _ | _ <;> cases j <;> first | exact .pure _ _ |
        exact ((OracleComp.IsCostBounded.query _).bind fun _ =>
          ih _ (Nat.lt_succ_self _) _ _).mono (by nlinarith)
  have hb : (pushPullAdvPoly p).eval κ = (p.eval κ + 1 + 1) * p.eval κ + (p.eval κ + 1) := by
    simp only [pushPullAdvPoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_one,
      Polynomial.eval_ofNat]
    ring
  rw [hb]
  exact ⟨(OracleComp.isCostBounded_map_iff _ _ _).mpr (hinit.mono (by nlinarith)),
    fun _ s => hloop _ _ s⟩

/-- The pull view of a `p`-bounded native `GPushEnvironment` is `pushPullEnvPoly p`-bounded. -/
theorem pushToPullGEnv_polyBounded
    {Z : GPushEnvironment (UC.AdaptivePartyQ n In) (AdaptivePartyR n Out) AIn AOut
      ιG (Sigma GSpec)} {p : Polynomial ℕ} (hZ : Z.PolyBounded p) (back : R → Option AOut) :
    (pushToPullGEnv Z p.eval back).PolyBounded (pushPullEnvPoly p) := by
  intro κ z
  obtain ⟨⟨hinit, hstep⟩, _⟩ := hZ κ
  have hloop : ∀ k d s, OracleComp.IsQueryBounded (pushToPullGEnvLoop (Z κ) back k d s)
      ((k + 1) * p.eval κ + k) := fun k => by
    induction k using Nat.strongRecOn with | ind k ih =>
    intro d s
    rw [pushToPullGEnvLoop]
    refine ((UC.Machine.isQueryBounded_sample (hstep d s)).bind
      (m := k * (p.eval κ + 1)) fun ⟨o, _⟩ => ?_).mono (by nlinarith)
    rcases o with (_ | _ | _) | _ <;> cases k <;> first | exact .pure _ _ |
      exact ((OracleComp.IsCostBounded.query _).bind fun _ =>
        ih _ (Nat.lt_succ_self _) _ _).mono (by nlinarith)
  refine ((UC.Machine.isQueryBounded_sample hinit).bind fun s => hloop _ _ s).mono ?_
  simp only [pushPullEnvPoly, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_ofNat]
  nlinarith

private def GAdvContBounded {St : Type} (t k : ℕ) :
    AdaptiveGAdvState n In Out NetQ NetR View (Option AOut) St GSpec → Prop
  | .idle _ => k ≤ t
  | .waitingNet c => k ≤ t ∧ ∀ r, OracleComp.IsQueryBounded (c r) k
  | .waitingGlobal _ c => k ≤ t ∧ ∀ r, OracleComp.IsQueryBounded (c r) k

/-- `pullToPushGAdv` preserves the polynomial call budget `p`. -/
theorem pullToPushGAdv_polyBounded
    {B : UC.AdaptiveGlobalAdversary n In Out NetQ NetR View AIn (Option AOut) GSpec}
    {p : Polynomial ℕ} (hB : B.PolyBounded p) : (pullToPushGAdv B p.eval).PolyBounded p := by
  classical
  intro κ
  let St := AdaptiveGAdvState n In Out NetQ NetR View (Option AOut) (B.machine κ).State GSpec
  have htop : ∀ {k} {s : St}, GAdvContBounded (p.eval κ) k s →
      GAdvContBounded (p.eval κ) (p.eval κ) s := fun {_ s} h => match s with
    | .idle _ => le_rfl
    | .waitingNet _ | .waitingGlobal _ _ => ⟨le_rfl, fun r => (h.2 r).mono h.1⟩
  have hrun : ∀ {i prog} {s s' : St}
      {o : PushOutcome (adaptiveGAdvSig n In Out NetQ NetR View AIn AOut GSpec)},
      OracleComp.IsQueryBounded prog i → i ≤ p.eval κ →
      (o, s') ∈ (if OracleComp.IsQueryBounded prog (p.eval κ) then
        pullGAdvOutcome (AIn := AIn) <$> UC.advance prog else pure (.yield, s)).eval.support →
      match o with
      | .emit .netQuery _ | .emit .globalQuery _ => 1 ≤ i ∧ GAdvContBounded (p.eval κ) (i - 1) s'
      | _ => GAdvContBounded (p.eval κ) (p.eval κ) s' := by
    intro i prog s s' o hp hi hm
    rw [ite_eq_left (hp.mono hi)] at hm
    supp_cases hm with ⟨cs, hcs, heq⟩
    rcases cs with ⟨_ | _, _⟩ | ⟨_ | _, _⟩ <;> cases heq <;> first | exact le_rfl |
      (obtain ⟨h1, hc⟩ := UC.mem_support_advance_wait_isCostBounded hp hcs
       exact ⟨h1, by omega, hc⟩)
  refine ⟨⟨(OracleComp.isCostBounded_map_iff _ _ _).mpr (hB κ).1, fun ⟨q, m⟩ s => ?_⟩,
    GAdvContBounded (p.eval κ), fun s hs => ?_, fun {k s inp o s'} hs hm => ?_⟩
  · cases q <;> cases s <;> dsimp only [pullToPushGAdv]
    all_goals try exact .pure _ _
    all_goals try exact isQueryBounded_guard (fun h =>
      (OracleComp.isCostBounded_map_iff _ _ _).mpr (UC.isCostBounded_advance h)) (.pure _ _)
    split <;> first | exact .pure _ _ | exact isQueryBounded_guard (fun h =>
      (OracleComp.isCostBounded_map_iff _ _ _).mpr (UC.isCostBounded_advance h)) (.pure _ _)
  · have hs' : s ∈ (AdaptiveGAdvState.idle <$> (B.machine κ).init).eval.support := hs
    rw [ProbComp.eval_map] at hs'
    obtain ⟨_, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hs'
    exact le_rfl
  · rcases inp with ⟨q, m⟩
    cases q <;> cases s <;> dsimp only [pullToPushGAdv, gPushAdvCascadeSpec] at hm ⊢
    case advQuery.idle a =>
      have h := hrun ((hB κ).2 m a) le_rfl hm
      rcases o with (_ | _ | _) | _ | _ <;> first | exact h | exact htop h.2
    case netReply.waitingNet c =>
      have h := hrun (hs.2 m) hs.1 hm
      rcases o with (_ | _ | _) | _ | _ <;> exact h
    case globalReply.waitingGlobal g c =>
      rcases m with ⟨g', r⟩
      by_cases hg : g' = g
      · rw [dite_eq_left hg] at hm
        have h := hrun (hs.2 (hg ▸ r)) hs.1 hm
        rcases o with (_ | _ | _) | _ | _ <;> exact h
      · rw [dite_eq_right hg] at hm
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj ((PMF.mem_support_pure_iff _ _).mp hm)
        exact htop hs
    all_goals
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj ((PMF.mem_support_pure_iff _ _).mp hm)
      exact htop hs

/-- `pullToPushGEnv` preserves the polynomial call budget `p`. -/
theorem pullToPushGEnv_polyBounded {Z : UC.AdaptiveGlobalEnvironment n In Out AIn AOut GSpec}
    {p : Polynomial ℕ} (hZ : Z.PolyBounded p) (dflt : AOut) :
    (pullToPushGEnv Z dflt p.eval).PolyBounded p := by
  classical
  intro κ
  let Inv (k : ℕ) : Option (AdaptiveGEnvCont n In Out AIn AOut GSpec) → Prop
    | none => k = p.eval κ | some ⟨_, c⟩ => ∀ r, OracleComp.IsQueryBounded (c r) k
  have hrun : ∀ {k prog s o s'}, OracleComp.IsQueryBounded prog k →
      (o, s') ∈ (if OracleComp.IsQueryBounded prog (p.eval κ) then
        adaptiveGEnvAction <$> UC.advance prog else pure (.decide false, s)).eval.support →
      match o with | .emit _ _ => 1 ≤ k ∧ Inv (k - 1) s' | .decide _ => True := by
    intro k prog s o s' hp hm
    split_ifs at hm
    · supp_cases hm with ⟨cs, hcs, heq⟩
      rcases cs with _ | ⟨_ | (_ | _), _⟩ <;> cases heq <;>
        first | trivial | exact UC.mem_support_advance_wait_isCostBounded hp hcs
    · cases (PMF.mem_support_pure_iff _ _).mp hm
      trivial
  refine ⟨⟨.pure _ _, fun d s => ?_⟩, Inv,
    fun _ hs => (PMF.mem_support_pure_iff _ _).mp hs ▸ rfl, fun {k s d o s'} hs hm => ?_⟩
  · rcases d with _ | ⟨_ | _ | _, m⟩ | _ <;> rcases s with _ | ⟨(_ | _) | (_ | _), _⟩ <;>
      dsimp only [pullToPushGEnv] <;> try cases m
    all_goals try exact .pure _ _
    all_goals try exact isQueryBounded_guard (fun h =>
      (OracleComp.isCostBounded_map_iff _ _ _).mpr (UC.isCostBounded_advance h)) (.pure _ _)
    split <;> first | exact .pure _ _ | exact isQueryBounded_guard (fun h =>
      (OracleComp.isCostBounded_map_iff _ _ _).mpr (UC.isCostBounded_advance h)) (.pure _ _)
  · have hstop : (o, s') = (.decide false, s) →
        match o with | .emit _ _ => 1 ≤ k ∧ Inv (k - 1) s' | .decide _ => True := fun h => by
      cases h
      trivial
    rcases d with _ | ⟨_ | _ | _, m⟩ | _ <;> rcases s with _ | ⟨(_ | _) | (_ | _), _⟩ <;>
      dsimp only [pullToPushGEnv] at hm <;> try cases m
    all_goals first
      | (cases o <;> exact hstop ((PMF.mem_support_pure_iff _ _).mp hm))
      | (cases o <;> exact hrun (hs _) hm)
      | (obtain rfl : k = p.eval κ := hs
         cases o <;> exact hrun (hZ κ _) hm)
      | (split at hm <;> cases o <;>
          first | exact hrun (hs _) hm | exact hstop ((PMF.mem_support_pure_iff _ _).mp hm))

end Budgets

end Cslib.Crypto.Protocols.UC.TypedPush
