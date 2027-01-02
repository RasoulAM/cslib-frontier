/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.AdaptiveDummyAdversary
public import CslibFrontier.Crypto.Protocols.UC.TypedPush.Adaptive.PullBridge
public import CslibFrontier.Crypto.Protocols.UC.TypedPush.UCCompose.Defs
import CslibFrontier.Crypto.Protocols.UC.LinkingConcrete
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.SuppCases

/-!
# Native Push Executions of Adaptive Protocols are Pull Executions

`CslibFrontier/Crypto/Protocols/UC/TypedPush/Adaptive/PullBridge.lean` embeds each pull execution
`UC.adaptiveExec` into the typed push runtime. This module goes the other way: running a routed
adaptive protocol against *any* call-bounded native push adversary and environment, including ones
that yield, halt, or are never obtained from a pull participant, has exactly the output law of a
pull execution. It also translates pull participants into native ones that are call-bounded from
every state, and shows that the two translations are inverse on executions.

The pull view of a native adversary answers each environment query with an activation outcome: a
reply, or `none` after a yield or halt. A native environment sees `none` as a bare resumption.

## Model and scope

All definitions and theorems are original library infrastructure (no cited theorem) in the
statistical, unbounded-local-computation, call-bounded, single-token push runtime and the snapshot
adaptive-corruption model of `UC.Adaptive`. Budgets count sampling calls, network calls, reply
rounds, and environment emissions. They do not bound Turing-machine or Word-RAM running time, and
the model does not enforce the write-once storage of [Canetti2020] §7.1.1.

## Main definitions

* `Cslib.Crypto.Protocols.UC.TypedPush.adaptivePushProtocol`: the routed adaptive protocol with a
  fixed initial corruption schedule as a `PushProtocol`.
* `Cslib.Crypto.Protocols.UC.TypedPush.pushToPullAdv`, `pushToPullEnv`: pull views of native push
  adversaries and environments.
* `Cslib.Crypto.Protocols.UC.TypedPush.pullToPushAdv`, `pullToPushEnv`: call-bounded native views of
  pull adversaries and environments.
* `Cslib.Crypto.Protocols.UC.TypedPush.pushPullAdvPoly`: call budget of the pull view of a native
  adversary.

## Main results

* `Cslib.Crypto.Protocols.UC.TypedPush.eval_run_execSystem_eq_adaptiveExec`,
  `eval_pushExec_eq_adaptiveExec`: exact agreement of native push executions with pull executions
  at every fuel of at least `pushExecFuel`, with no timeout mass.
* `Cslib.Crypto.Protocols.UC.TypedPush.pushToPullEnv_pullToPushEnv`,
  `eval_adaptiveExec_pushToPullAdv_pullToPushAdv`, `eval_adaptiveExec_pushToPullAdv_dummy`: the
  round trip through the push runtime preserves pull environments, pull executions, and the dummy
  adversary.
* `Cslib.Crypto.Protocols.UC.TypedPush.pushToPullAdv_polyBounded`, `pushToPullEnv_polyBounded`,
  `pullToPushAdv_polyBounded`, `pullToPushEnv_polyBounded`: polynomial budgets of all four
  translations.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], §3.1.2 (single-token activation)
  and §7.1 (adaptive corruption), as background only.
-/

public section

namespace Cslib.Crypto.Protocols.UC.TypedPush

open Cslib.Crypto
open Cslib.Probability
open scoped NNReal

/-! ### Adaptive push protocols and pull views of native participants -/

section Defs

variable {n : ℕ} {In Out NetQ NetR View AIn AOut R : Type}

/-- The routed adaptive protocol `P` with initial corruption schedule `C₀` as a `PushProtocol`. -/
@[expose] def adaptivePushProtocol (mode : UC.CorruptionMode)
    (P : UC.AdaptiveProtocol n In Out NetQ NetR View) (C₀ : ℕ → Finset (Fin n)) :
    PushProtocol (UC.AdaptivePartyQ n In) (AdaptivePartyR n Out)
      (UC.AdaptiveNetQ n In NetQ) (UC.AdaptiveNetR Out NetR View) :=
  fun κ => adaptiveProtoComp mode P κ (C₀ κ)

/-- What the environment receives when the adversary's activation ends: its reply `some r`, or a
bare resumption `none` after the adversary yields, halts, or has already halted. -/
@[expose] def advOutcomeDelivery {PIn POut : Type} :
    Option AOut → EnvDelivery (pushEnvSig PIn POut AIn AOut)
  | some r => .deliver ⟨.advReply, r⟩
  | none => .resume

/-- One activation of a native push adversary as a pull program. A call `q` to the protocol network
is handed to `next`; a reply, yield, or halt ends the activation through `out`. A halted adversary
only resumes the environment. -/
@[expose] def pushToPullAdvStep
    (S : PushComponent (adaptiveAdvSig n In Out NetQ NetR View AIn AOut))
    (out : Option AOut → R) (inp : PortInput (adaptiveAdvSig n In Out NetQ NetR View AIn AOut))
    (s : HybridSimState S.State)
    (next : UC.AdaptiveNetQ n In NetQ → S.State → ProbOracleComp
      (UC.netSpec (UC.AdaptiveNetQ n In NetQ) (UC.AdaptiveNetR Out NetR View))
      (R × HybridSimState S.State)) :
    ProbOracleComp (UC.netSpec (UC.AdaptiveNetQ n In NetQ) (UC.AdaptiveNetR Out NetR View))
      (R × HybridSimState S.State) :=
  if s.halted then pure (out none, s) else
    ProbOracleComp.sample (S.handle inp s.sim) >>= fun x => match x.1 with
      | .emit .netQuery q => next q x.2
      | .emit .advReply r => pure (out (some r), ⟨x.2, false⟩)
      | .yield => pure (out none, ⟨x.2, false⟩)
      | .halt => pure (out none, ⟨x.2, true⟩)

/-- Run a native push adversary until it returns control, answering at most `k` network calls. -/
@[expose] def pushToPullAdvLoop
    (S : PushComponent (adaptiveAdvSig n In Out NetQ NetR View AIn AOut))
    (out : Option AOut → R) :
    ℕ → PortInput (adaptiveAdvSig n In Out NetQ NetR View AIn AOut) → HybridSimState S.State →
      ProbOracleComp (UC.netSpec (UC.AdaptiveNetQ n In NetQ) (UC.AdaptiveNetR Out NetR View))
        (R × HybridSimState S.State)
  | 0, inp, s => pushToPullAdvStep S out inp s fun _ s' => pure (out none, ⟨s', false⟩)
  | k + 1, inp, s => pushToPullAdvStep S out inp s fun q s' =>
      ProbOracleComp.query q >>= fun r => pushToPullAdvLoop S out k ⟨.netReply, r⟩ ⟨s', false⟩

/-- The pull-model adaptive adversary running the native push adversary `S` with initial corruption
schedule `C₀`. Each environment query is one `S`-cascade of at most `t κ + 1` network calls, and
`out` translates its outcome (`none` for a yield or halt) into the pull reply. -/
@[expose] def pushToPullAdv
    (S : PushAdversary AIn AOut (UC.AdaptiveNetQ n In NetQ) (UC.AdaptiveNetR Out NetR View))
    (C₀ : ℕ → Finset (Fin n)) (t : ℕ → ℕ) (out : Option AOut → R) :
    UC.AdaptiveAdversary n In Out NetQ NetR View AIn R where
  initial := C₀
  machine κ :=
    { State := HybridSimState (S κ).State
      init := (fun s => ⟨s, false⟩) <$> (S κ).init
      handle := fun q s => pushToPullAdvLoop (S κ) out (t κ + 1) ⟨.advQuery, q⟩ s }

/-- One activation of a native push environment as a pull program. A decision ends the run, and an
emission is handed to `next`. -/
@[expose] def pushToPullEnvStep (Z : EnvComponent (adaptiveEnvSig n In Out AIn AOut))
    (d : EnvDelivery (adaptiveEnvSig n In Out AIn AOut)) (s : Z.State)
    (next : (p : PushEnvOut) → (adaptiveEnvSig n In Out AIn AOut).outMsg p → Z.State →
      ProbOracleComp (UC.adaptiveExecSpec n In Out AIn R) Bool) :
    ProbOracleComp (UC.adaptiveExecSpec n In Out AIn R) Bool :=
  ProbOracleComp.sample (Z.handle d s) >>= fun x => match x.1 with
    | .decide b => pure b
    | .emit p msg => next p msg x.2

/-- Run a native push environment from delivery `d` as a pull program with at most `k` calls;
`back` translates pull adversary replies into activation outcomes. -/
@[expose] def pushToPullEnvLoop (Z : EnvComponent (adaptiveEnvSig n In Out AIn AOut))
    (back : R → Option AOut) :
    ℕ → EnvDelivery (adaptiveEnvSig n In Out AIn AOut) → Z.State →
      ProbOracleComp (UC.adaptiveExecSpec n In Out AIn R) Bool
  | 0, d, s => pushToPullEnvStep Z d s fun _ _ _ => pure false
  | k + 1, d, s => pushToPullEnvStep Z d s fun
      | .partyQuery, q, s' => ProbOracleComp.query (Sum.inl q) >>= fun r =>
          pushToPullEnvLoop Z back k (.deliver ⟨.partyReply, AdaptivePartyR.ofSpec q r⟩) s'
      | .advQuery, q, s' => ProbOracleComp.query (Sum.inr q) >>= fun r =>
          pushToPullEnvLoop Z back k (advOutcomeDelivery (back r)) s'

/-- The pull-model adaptive environment running a native push environment for at most `m κ`
emissions. -/
@[expose] def pushToPullEnv
    (Z : PushEnvironment (UC.AdaptivePartyQ n In) (AdaptivePartyR n Out) AIn AOut) (m : ℕ → ℕ)
    (back : R → Option AOut) : UC.AdaptiveEnvironment n In Out AIn R :=
  fun κ z => ProbOracleComp.sample (Z κ).init >>= pushToPullEnvLoop (Z κ) back (m κ) (.start z)

end Defs

/-! ### Exact agreement of native push executions with pull executions -/

section Native

variable {PIn POut AIn AOut NIn NOut : Type}

private noncomputable def outDist (P : PushComponent (pushProtoSig PIn POut NIn NOut))
    (A : PushComponent (pushAdvSig AIn AOut NIn NOut))
    (Z : EnvComponent (pushEnvSig PIn POut AIn AOut)) (f : ℕ)
    (ts : SchedulerState (pushEnvSig PIn POut AIn AOut) (pushNodeSig PIn POut AIn AOut NIn NOut))
    (e : Z.State) (a : A.State) (p : P.State) : PMF (Option Bool) :=
  (runFrom (execSystem P A Z) f ts ⟨e, fun i => PushRole.casesOn i a p⟩).eval.map
    fun x => x.1.output

variable (P : PushComponent (pushProtoSig PIn POut NIn NOut))
  (A : PushComponent (pushAdvSig AIn AOut NIn NOut))
  (Z : EnvComponent (pushEnvSig PIn POut AIn AOut)) (f : ℕ)
  {ts : SchedulerState (pushEnvSig PIn POut AIn AOut) (pushNodeSig PIn POut AIn AOut NIn NOut)}
  (e : Z.State) (a : A.State) (p : P.State)

private theorem outDist_decided {b : Bool} (ho : ts.output = some b) :
    outDist P A Z f ts e a p = PMF.pure (some b) := by
  rw [outDist, runFrom_of_output_isSome _ _ (Option.isSome_of_eq_some ho), ProbComp.eval_pure,
    PMF.pure_map, ho]

private theorem outDist_env {d : EnvDelivery (pushEnvSig PIn POut AIn AOut)}
    (ho : ts.output = none) (ht : ts.token = .env d) :
    outDist P A Z (f + 1) ts e a p = (Z.handle d e).eval.bind fun x =>
      outDist P A Z f (ts.stepEnv (pushWiring PIn POut AIn AOut NIn NOut) x.1) x.2 a p := by
  rw [outDist, runFrom_succ_env (execSystem P A Z) f ho ht, ProbComp.eval_bind, PMF.map_bind]
  rfl

omit e a p in
private theorem runFrom_node_output {i : PushRole} {inp : PortInput (pushNodeSig PIn POut AIn AOut
      NIn NOut i)} {st : SystemState (execSystem P A Z)}
    {mk : ((execSystem P A Z).comp i).State → SystemState (execSystem P A Z)}
    (ho : ts.output = none) (ht : ts.token = .node i inp) (hh : i ∉ ts.halted)
    (hmk : ∀ s, st.updateNode i s = mk s) :
    (runFrom (execSystem P A Z) (f + 1) ts st).eval.map (fun x => x.1.output) =
      (((execSystem P A Z).comp i).handle inp (st.node i)).eval.bind fun x =>
        (runFrom (execSystem P A Z) f (ts.stepNode (execSystem P A Z).wiring i x.1)
          (mk x.2)).eval.map fun x => x.1.output := by
  simp only [runFrom_succ_node (execSystem P A Z) f ho ht hh, ProbComp.eval_bind, PMF.map_bind, hmk]

private theorem outDist_adv {inp : PortInput (pushAdvSig AIn AOut NIn NOut)}
    (ho : ts.output = none) (ht : ts.token = .node .adv inp) (hh : .adv ∉ ts.halted) :
    outDist P A Z (f + 1) ts e a p = (A.handle inp a).eval.bind fun x =>
      outDist P A Z f (ts.stepNode (pushWiring PIn POut AIn AOut NIn NOut) .adv x.1) e x.2 p :=
  runFrom_node_output P A Z f (st := ⟨e, fun i => PushRole.casesOn i a p⟩)
    (mk := fun s => SystemState.mk (S := execSystem P A Z) e fun i => PushRole.casesOn i s p)
    ho ht hh fun _ => congrArg (SystemState.mk (S := execSystem P A Z) e)
      (funext fun | .adv => rfl | .proto => rfl)

private theorem outDist_proto {inp : PortInput (pushProtoSig PIn POut NIn NOut)}
    (ho : ts.output = none) (ht : ts.token = .node .proto inp) (hh : .proto ∉ ts.halted) :
    outDist P A Z (f + 1) ts e a p = (P.handle inp p).eval.bind fun x =>
      outDist P A Z f (ts.stepNode (pushWiring PIn POut AIn AOut NIn NOut) .proto x.1) e a x.2 :=
  runFrom_node_output P A Z f (st := ⟨e, fun i => PushRole.casesOn i a p⟩)
    (mk := fun s => SystemState.mk (S := execSystem P A Z) e fun i => PushRole.casesOn i a s)
    ho ht hh fun _ => congrArg (SystemState.mk (S := execSystem P A Z) e)
      (funext fun | .adv => rfl | .proto => rfl)

end Native

section Agreement

variable {n : ℕ} {In Out NetQ NetR View AIn AOut R : Type}
  (mode : UC.CorruptionMode) (P : UC.AdaptiveProtocol n In Out NetQ NetR View)
  (κ : ℕ) (C : Finset (Fin n))
  (S : PushComponent (adaptiveAdvSig n In Out NetQ NetR View AIn AOut))
  (Z : EnvComponent (adaptiveEnvSig n In Out AIn AOut))
  (out : Option AOut → R) (back : R → Option AOut)

private abbrev haltedSet (b : Bool) : Finset PushRole := if b then {.adv} else ∅

private theorem adaptiveProtoComp_net_bind {β : Type} (nq : UC.AdaptiveNetQ n In NetQ)
    (sP : UC.AdaptiveRouterState (P.machine κ).State View n)
    (g : PushOutcome (adaptiveProtoSig n In Out NetQ NetR View) ×
      UC.AdaptiveRouterState (P.machine κ).State View n → PMF β) :
    ((adaptiveProtoComp mode P κ C).handle ⟨.netQuery, nq⟩ sP).eval.bind g =
      (UC.Machine.closeEval (((UC.adaptiveRouter mode P κ C).handle (.inr nq)).run sP)).bind
        fun y => g (.emit .netReply y.1, y.2) := by
  simp only [adaptiveProtoComp, adaptiveClosedProtoComp, ProbComp.eval_bind, ProbComp.eval_pure]
  exact (PMF.bind_bind _ _ _).trans (congrArg _ (funext fun _ => PMF.pure_bind _ _))

private theorem adaptiveProtoComp_party_bind {β : Type} (pq : UC.AdaptivePartyQ n In)
    (sP : UC.AdaptiveRouterState (P.machine κ).State View n)
    (g : PushOutcome (adaptiveProtoSig n In Out NetQ NetR View) ×
      UC.AdaptiveRouterState (P.machine κ).State View n → PMF β) :
    ((adaptiveProtoComp mode P κ C).handle ⟨.partyQuery, pq⟩ sP).eval.bind g =
      (UC.Machine.closeEval (((UC.adaptiveRouter mode P κ C).handle (.inl pq)).run sP)).bind
        fun y => g (.emit .partyReply (AdaptivePartyR.ofSpec pq y.1), y.2) := by
  simp only [adaptiveProtoComp, adaptiveClosedProtoComp, ProbComp.eval_bind, ProbComp.eval_pure]
  exact (PMF.bind_bind _ _ _).trans (congrArg _ (funext fun _ => PMF.pure_bind _ _))

private theorem closeEval_sample_bind_map {ι β γ δ : Type} {E : ι → Type}
    (M : UC.Machine OracleSpec.empty E) (p : ProbComp β) (k : β → ProbOracleComp E γ)
    (s : M.State) (g : γ × M.State → δ) :
    (UC.Machine.closeEval (M.runFrom (ProbOracleComp.sample p >>= k) s)).map g =
      p.eval.bind fun x => (UC.Machine.closeEval (M.runFrom (k x) s)).map g := by
  rw [UC.Machine.closeEval_runFrom_sample_bind, PMF.map_bind]

private theorem closeEval_lift_sample_bind {ιL ιR β γ δ : Type} {L : ιL → Type} {E : ιR → Type}
    (M : UC.Machine OracleSpec.empty (L ⊕ₒ E)) (p : ProbComp β) (k : β → ProbOracleComp E γ)
    (s : M.State) (g : γ × M.State → PMF δ) :
    (UC.Machine.closeEval (M.runFrom (UC.Machine.liftRightProgram L
        (ProbOracleComp.sample p >>= k)) s)).bind g =
      p.eval.bind fun x => (UC.Machine.closeEval (M.runFrom
        (UC.Machine.liftRightProgram L (k x)) s)).bind g := by
  rw [UC.Machine.runFrom_liftRightProgram_sample_bind, UC.Machine.closeEval_bind,
    UC.Machine.closeEval_sample, PMF.bind_bind]

private theorem closeEval_lift_pure_bind {ιL ιR γ δ : Type} {L : ιL → Type} {E : ιR → Type}
    (M : UC.Machine OracleSpec.empty (L ⊕ₒ E)) (a : γ) (s : M.State) (g : γ × M.State → PMF δ) :
    (UC.Machine.closeEval (M.runFrom (UC.Machine.liftRightProgram L (pure a)) s)).bind g =
      g (a, s) :=
  PMF.pure_bind _ _

/-- Unfold a bound `closeEval` across a `liftRightProgram` query step on the right port. -/
theorem closeEval_lift_query_bind {ιL ιR γ δ : Type} {L : ιL → Type} {E : ιR → Type}
    (M : UC.Machine OracleSpec.empty (L ⊕ₒ E)) (q : ιR) (k : E q → ProbOracleComp E γ)
    (s : M.State) (g : γ × M.State → PMF δ) :
    (UC.Machine.closeEval (M.runFrom (UC.Machine.liftRightProgram L
        (ProbOracleComp.query q >>= k)) s)).bind g =
      (UC.Machine.closeEval ((M.handle (.inr q)).run s)).bind fun y =>
        (UC.Machine.closeEval (M.runFrom (UC.Machine.liftRightProgram L (k y.1)) y.2)).bind g := by
  rw [UC.Machine.liftRightProgram_bind, UC.Machine.liftRightProgram_query,
    UC.Machine.closeEval_runFrom_query_bind, PMF.bind_bind]

/-- One activation either calls the network within the remaining budget `j` or ends the cascade. -/
private def CascadeOk (Inv : ℕ → S.State → Prop) (t j : ℕ)
    (inp : PortInput (adaptiveAdvSig n In Out NetQ NetR View AIn AOut)) (s : S.State) : Prop :=
  ∀ o s', (o, s') ∈ (S.handle inp s).eval.support → match o with
    | .emit .netQuery _ => 1 ≤ j ∧ Inv (j - 1) s'
    | _ => Inv t s'

private theorem cascadeOk_netReply {Inv : ℕ → S.State → Prop} {t : ℕ}
    (hS : CascadeStep S (pushAdvCascadeSpec ..) t Inv) {j : ℕ} {s : S.State} (hs : Inv j s)
    (r : UC.AdaptiveNetR Out NetR View) : CascadeOk S Inv t j ⟨.netReply, r⟩ s := by
  intro o s' h
  have := hS hs h
  rcases o with (_ | _) | _ | _ <;> simpa [pushAdvCascadeSpec] using this

private theorem outDist_advStep_eq {Inv : ℕ → S.State → Prop} {t F j f : ℕ} {e : Z.State}
    {G : R → HybridSimState S.State → UC.AdaptiveRouterState (P.machine κ).State View n →
      PMF (Option Bool)}
    (hG : ∀ x (s : HybridSimState S.State) sP ts f, ts.output = none →
      ts.token = .env (advOutcomeDelivery x) → ts.halted = haltedSet s.halted → Inv t s.sim →
      F ≤ f → outDist (adaptiveProtoComp mode P κ C) S Z f ts e s.sim sP = G (out x) s sP)
    {next : UC.AdaptiveNetQ n In NetQ → S.State → ProbOracleComp
      (UC.netSpec (UC.AdaptiveNetQ n In NetQ) (UC.AdaptiveNetR Out NetR View))
      (R × HybridSimState S.State)} {sP : UC.AdaptiveRouterState (P.machine κ).State View n}
    (hnext : ∀ q s' ts, ts.output = none → ts.token = .node .proto ⟨.netQuery, q⟩ →
      ts.halted = ∅ → 1 ≤ j → Inv (j - 1) s' →
      outDist (adaptiveProtoComp mode P κ C) S Z f ts e s' sP =
        (UC.Machine.closeEval ((UC.adaptiveRouter mode P κ C).runFrom
          (UC.liftAdaptiveNet (next q s')) sP)).bind fun ⟨⟨r, s''⟩, sP'⟩ => G r s'' sP')
    {inp : PortInput (adaptiveAdvSig n In Out NetQ NetR View AIn AOut)}
    {s : HybridSimState S.State} {ts : SchedulerState (adaptiveEnvSig n In Out AIn AOut)
      (adaptiveNodeSig n In Out NetQ NetR View AIn AOut)}
    (ho : ts.output = none) (ht : ts.token = .node .adv inp)
    (hh : ts.halted = haltedSet s.halted) (hInv : s.halted = true → Inv t s.sim)
    (hok : CascadeOk S Inv t j inp s.sim) (hf : F ≤ f) :
    outDist (adaptiveProtoComp mode P κ C) S Z (f + 1) ts e s.sim sP =
      (UC.Machine.closeEval ((UC.adaptiveRouter mode P κ C).runFrom
        (UC.liftAdaptiveNet (pushToPullAdvStep S out inp s next)) sP)).bind
          fun ⟨⟨r, s'⟩, sP'⟩ => G r s' sP' := by
  rcases s with ⟨a, _ | _⟩
  · refine (outDist_adv _ _ _ _ _ _ _ ho ht (hh ▸ Finset.notMem_empty _)).trans
      (Eq.trans ?_ (closeEval_lift_sample_bind _ _ _ _ _).symm)
    refine PMF.bind_congr_on_support _ _ _ fun ⟨o, s'⟩ hm => ?_
    have hstep := hok o s' hm
    rcases o with (_ | _) | _ | _
    · refine Eq.trans ?_ (closeEval_lift_pure_bind _ _ _ _).symm
      exact hG (some _) ⟨s', false⟩ sP _ _ ho rfl hh hstep hf
    · exact hnext _ s' _ ho rfl hh hstep.1 hstep.2
    · refine Eq.trans ?_ (closeEval_lift_pure_bind _ _ _ _).symm
      exact hG none ⟨s', false⟩ sP _ _ ho rfl hh hstep hf
    · refine Eq.trans ?_ (closeEval_lift_pure_bind _ _ _ _).symm
      exact hG none ⟨s', true⟩ sP _ _ ho rfl (congrArg (insert .adv) hh) hstep hf
  · refine (congrArg (fun q => (ProbComp.eval q).map fun x => x.1.output)
      (runFrom_succ_node_of_mem_halted _ f ho ht (hh ▸ Finset.mem_singleton_self _) _)).trans ?_
    refine Eq.trans ?_ (closeEval_lift_pure_bind _ _ _ _).symm
    exact hG none ⟨a, true⟩ sP _ _ ho rfl hh (hInv rfl) hf

private theorem outDist_adv_eq {Inv : ℕ → S.State → Prop} {t : ℕ}
    (hS : CascadeStep S (pushAdvCascadeSpec ..) t Inv) {F : ℕ} {e : Z.State}
    {G : R → HybridSimState S.State → UC.AdaptiveRouterState (P.machine κ).State View n →
      PMF (Option Bool)}
    (hG : ∀ x (s : HybridSimState S.State) sP ts f, ts.output = none →
      ts.token = .env (advOutcomeDelivery x) → ts.halted = haltedSet s.halted → Inv t s.sim →
      F ≤ f → outDist (adaptiveProtoComp mode P κ C) S Z f ts e s.sim sP = G (out x) s sP) :
    ∀ (j : ℕ) inp (s : HybridSimState S.State) sP ts f, ts.output = none →
      ts.token = .node .adv inp → ts.halted = haltedSet s.halted →
      (s.halted = true → Inv t s.sim) → CascadeOk S Inv t j inp s.sim → 2 * j + 1 + F ≤ f →
      outDist (adaptiveProtoComp mode P κ C) S Z f ts e s.sim sP =
        (UC.Machine.closeEval ((UC.adaptiveRouter mode P κ C).runFrom
          (UC.liftAdaptiveNet (pushToPullAdvLoop S out j inp s)) sP)).bind
            fun ⟨⟨r, s'⟩, sP'⟩ => G r s' sP' := by
  intro j
  induction j with
  | zero =>
    intro inp s sP ts f ho ht hh hInv hok hf
    obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
    exact outDist_advStep_eq mode P κ C S Z out hG (fun _ _ _ _ _ _ h => absurd h (by omega))
      ho ht hh hInv hok (by omega)
  | succ j ih =>
    intro inp s sP ts f ho ht hh hInv hok hf
    obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 + 1 := ⟨f - 2, by omega⟩
    refine outDist_advStep_eq mode P κ C S Z out hG (fun q s' ts' ho' ht' hh' _ hs' => ?_)
      ho ht hh hInv hok (by omega)
    refine (outDist_proto _ _ _ _ _ _ _ ho' ht' (hh' ▸ Finset.notMem_empty _)).trans
      ((adaptiveProtoComp_net_bind mode P κ C q sP _).trans
        (Eq.trans ?_ (closeEval_lift_query_bind _ _ _ _ _).symm))
    refine congrArg _ (funext fun y => ?_)
    exact ih ⟨.netReply, y.1⟩ ⟨s', false⟩ y.2 _ f ho' rfl hh' (fun h => nomatch h)
      (cascadeOk_netReply S hS hs' y.1) (by omega)

private theorem closeEval_execMachine_party {β : Type}
    (B : UC.AdaptiveAdversary n In Out NetQ NetR View AIn R) (pq : UC.AdaptivePartyQ n In)
    (cont : UC.adaptivePartySpec n In Out pq →
      ProbOracleComp (UC.adaptiveExecSpec n In Out AIn R) β)
    (s : (B.machine κ).State) (sP : UC.AdaptiveRouterState (P.machine κ).State View n) :
    UC.Machine.closeEval ((UC.adaptiveExecMachine mode P B κ).runFrom
        (ProbOracleComp.query (Sum.inl pq) >>= cont) (s, sP)) =
      (UC.Machine.closeEval (((UC.adaptiveRouter mode P κ (B.initial κ)).handle (.inl pq)).run
        sP)).bind fun y => UC.Machine.closeEval ((UC.adaptiveExecMachine mode P B κ).runFrom
          (cont y.1) (s, y.2)) := by
  uc_norm [UC.adaptiveExecMachine, UC.liftAdaptiveAdversary, Machine.comp, Machine.liftRight,
    StateT.lift, StateT.run, Equiv.prodAssoc_apply]

private theorem closeEval_execMachine_adv {β : Type}
    (B : UC.AdaptiveAdversary n In Out NetQ NetR View AIn R) (q : AIn)
    (cont : R → ProbOracleComp (UC.adaptiveExecSpec n In Out AIn R) β)
    (s : (B.machine κ).State) (sP : UC.AdaptiveRouterState (P.machine κ).State View n) :
    UC.Machine.closeEval ((UC.adaptiveExecMachine mode P B κ).runFrom
        (ProbOracleComp.query (Sum.inr q) >>= cont) (s, sP)) =
      (UC.Machine.closeEval ((UC.adaptiveRouter mode P κ (B.initial κ)).runFrom
        (UC.liftAdaptiveNet (((B.machine κ).handle q).run s)) sP)).bind
          fun ⟨⟨r, s'⟩, sP'⟩ => UC.Machine.closeEval ((UC.adaptiveExecMachine mode P B κ).runFrom
            (cont r) (s', sP')) := by
  uc_norm [UC.adaptiveExecMachine, UC.liftAdaptiveAdversary, Machine.comp, Machine.liftRight,
    StateT.run, Equiv.prodAssoc_apply]

private theorem outDist_envStep_eq (M : UC.Machine OracleSpec.empty (UC.adaptiveExecSpec n In Out
      AIn R)) {k f : ℕ} {InvZ : ℕ → Z.State → Prop}
    (hZ : ∀ {k s d o s'}, InvZ k s → (o, s') ∈ (Z.handle d s).eval.support →
      match o with | .emit _ _ => 1 ≤ k ∧ InvZ (k - 1) s' | .decide _ => True)
    {next : (p : PushEnvOut) → (adaptiveEnvSig n In Out AIn AOut).outMsg p → Z.State →
      ProbOracleComp (UC.adaptiveExecSpec n In Out AIn R) Bool} {a : S.State}
    {sP : UC.AdaptiveRouterState (P.machine κ).State View n} {sM : M.State} {d e}
    {ts : SchedulerState (adaptiveEnvSig n In Out AIn AOut)
      (adaptiveNodeSig n In Out NetQ NetR View AIn AOut)}
    (hk : InvZ k e) (ho : ts.output = none) (ht : ts.token = .env d)
    (hnext : ∀ p msg e', 1 ≤ k → InvZ (k - 1) e' →
      outDist (adaptiveProtoComp mode P κ C) S Z f
          (ts.stepEnv (adaptiveWiring n In Out NetQ NetR View AIn AOut) (.emit p msg)) e' a sP =
        (UC.Machine.closeEval (M.runFrom (next p msg e') sM)).map fun y => some y.1) :
    outDist (adaptiveProtoComp mode P κ C) S Z (f + 1) ts e a sP =
      (UC.Machine.closeEval (M.runFrom (pushToPullEnvStep Z d e next) sM)).map
        fun y => some y.1 := by
  refine (outDist_env _ _ _ _ _ _ _ ho ht).trans
    (Eq.trans ?_ (closeEval_sample_bind_map _ _ _ _ _).symm)
  refine PMF.bind_congr_on_support _ _ _ fun ⟨o, e'⟩ hm => ?_
  have hstep := hZ hk hm
  cases o with
  | emit p msg => exact hnext p msg e' hstep.1 hstep.2
  | decide b =>
    exact (outDist_decided _ _ _ _ _ _ _ rfl).trans (PMF.pure_map (fun y => some y.1) (b, sM)).symm

private theorem outDist_env_eq
    (A : PushAdversary AIn AOut (UC.AdaptiveNetQ n In NetQ) (UC.AdaptiveNetR Out NetR View))
    (C₀ : ℕ → Finset (Fin n)) (t : ℕ → ℕ)
    {InvS : ℕ → (A κ).State → Prop} (hS : CascadeStep (A κ) (pushAdvCascadeSpec ..) (t κ) InvS)
    {InvZ : ℕ → Z.State → Prop}
    (hZ : ∀ {k s d o s'}, InvZ k s → (o, s') ∈ (Z.handle d s).eval.support →
      match o with | .emit _ _ => 1 ≤ k ∧ InvZ (k - 1) s' | .decide _ => True)
    (hback : ∀ x s, Z.handle (advOutcomeDelivery (back (out x))) s =
      Z.handle (advOutcomeDelivery x) s) :
    ∀ (k : ℕ) d e (s : HybridSimState (A κ).State) sP ts f, InvZ k e → ts.output = none →
      ts.token = .env d → ts.halted = haltedSet s.halted → InvS (t κ) s.sim →
      k * (2 * t κ + 4) + 1 ≤ f →
      outDist (adaptiveProtoComp mode P κ (C₀ κ)) (A κ) Z f ts e s.sim sP =
        (UC.Machine.closeEval ((UC.adaptiveExecMachine mode P (pushToPullAdv A C₀ t out) κ).runFrom
          (pushToPullEnvLoop Z back k d e) (s, sP))).map fun y => some y.1 := by
  intro k
  induction k with
  | zero =>
    intro d e s sP ts f hk ho ht hh hs hf
    obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
    exact outDist_envStep_eq mode P κ (C₀ κ) (A κ) Z _ hZ hk ho ht
      fun _ _ _ h => absurd h (by omega)
  | succ k ih =>
    intro d e s sP ts f hk ho ht hh hs hf
    obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 + 1 := ⟨f - 2, by grind⟩
    refine outDist_envStep_eq mode P κ (C₀ κ) (A κ) Z _ hZ hk ho ht fun p q e' _ he' => ?_
    cases p with
    | partyQuery =>
      have hp : PushRole.proto ∉ ts.halted := by
        rw [hh]
        cases s.halted <;> decide
      refine (outDist_proto (ts := ts.stepEnv _ (.emit .partyQuery q)) _ _ _ _ _ _ _ ho rfl
        hp).trans ((adaptiveProtoComp_party_bind mode P κ (C₀ κ) q sP _).trans ?_)
      refine Eq.trans ?_ (congrArg (PMF.map _) (closeEval_execMachine_party mode P κ
        (pushToPullAdv A C₀ t out) q _ s sP)).symm
      rw [PMF.map_bind]
      exact congrArg _ (funext fun y => ih _ e' s y.2 _ f he' ho rfl hh hs (by nlinarith))
    | advQuery =>
      refine Eq.trans ?_ (congrArg (PMF.map _) (closeEval_execMachine_adv mode P κ
        (pushToPullAdv A C₀ t out) q _ s sP)).symm
      rw [PMF.map_bind]
      refine outDist_adv_eq mode P κ (C₀ κ) (A κ) Z out hS (F := k * (2 * t κ + 4) + 1)
        (G := fun r s' sP' => (UC.Machine.closeEval ((UC.adaptiveExecMachine mode P
          (pushToPullAdv A C₀ t out) κ).runFrom (pushToPullEnvLoop Z back k
            (advOutcomeDelivery (back r)) e') (s', sP'))).map fun y => some y.1)
        (fun x s' sP' ts' f' ho' ht' hh' hs' hf' => ?_) (t κ + 1) ⟨.advQuery, q⟩ s sP _ _ ho rfl hh
        (fun _ => hs) (fun o' s' hm' => ?_) (by nlinarith)
      · refine (ih _ e' s' sP' ts' f' he' ho' ht' hh' hs' hf').trans ?_
        cases k <;> simp only [pushToPullEnvLoop, pushToPullEnvStep, hback]
      · have hc := hS hs hm'
        rcases o' with (_ | _) | _ | _ <;> simpa [pushAdvCascadeSpec] using hc

/-- **Every native push execution is a pull execution.** Let `A` be any native push adversary with
at most `t κ` reply rounds per cascade and `Z` any native push environment with at most `m κ`
emissions; both may yield, halt, or be probabilistic. At any fuel of at least
`pushExecFuel (m κ) (t κ)`, running them against the routed adaptive protocol `P` has exactly the
output law of `UC.adaptiveExec` on their pull views. The hypothesis `hback` says that `Z` cannot
tell an activation outcome `x` from its translation through the pull reply type `R`; it is trivial
for `R = Option AOut` with `out = back = id`. -/
theorem eval_run_execSystem_eq_adaptiveExec
    (A : PushAdversary AIn AOut (UC.AdaptiveNetQ n In NetQ) (UC.AdaptiveNetR Out NetR View))
    (Z : PushEnvironment (UC.AdaptivePartyQ n In) (AdaptivePartyR n Out) AIn AOut)
    (C₀ : ℕ → Finset (Fin n)) (m t : ℕ → ℕ) {fuel : ℕ} (z : List Bool)
    (hZ : (Z κ).EmitBounded (m κ))
    (hA : (A κ).CascadeBounded (pushAdvCascadeSpec ..) (t κ))
    (hback : ∀ x s, (Z κ).handle (advOutcomeDelivery (back (out x))) s =
      (Z κ).handle (advOutcomeDelivery x) s)
    (hf : pushExecFuel (m κ) (t κ) ≤ fuel) :
    (run (execSystem (adaptivePushProtocol mode P C₀ κ) (A κ) (Z κ)) z fuel).eval =
      (UC.adaptiveExec mode P (pushToPullAdv A C₀ t out) (pushToPullEnv Z m back) κ z).eval.map
        some := by
  obtain ⟨InvS, hSi, hSs⟩ := hA
  obtain ⟨InvZ, hZi, hZs⟩ := hZ
  let rs (s₀ : (P.machine κ).State) : UC.AdaptiveRouterState (P.machine κ).State View n :=
    { inner := P.applyInitialCorruptions κ (C₀ κ) s₀
      corrupted := C₀ κ
      trace := fun i => [P.view κ i (P.applyInitialCorruptions κ (C₀ κ) s₀)] }
  let G (e : (Z κ).State) (a : (A κ).State) (s₀ : (P.machine κ).State) : PMF (Option Bool) :=
    (UC.Machine.closeEval ((UC.adaptiveExecMachine mode P (pushToPullAdv A C₀ t out) κ).runFrom
      (pushToPullEnvLoop (Z κ) back (m κ) (.start z) e) (⟨a, false⟩, rs s₀))).map fun y => some y.1
  have hR : (UC.adaptiveExec mode P (pushToPullAdv A C₀ t out)
      (pushToPullEnv Z m back) κ z).eval.map some =
        (P.machine κ).init.eval.bind fun s₀ => (A κ).init.eval.bind fun a =>
          (Z κ).init.eval.bind fun e => G e a s₀ := by
    refine (congrArg (PMF.map some) (congrArg UC.Machine.closeEval
      (UC.sample_adaptiveExecMachine_init mode P (pushToPullAdv A C₀ t out) κ _))).trans ?_
    rw [UC.Machine.closeEval_bind, UC.Machine.closeEval_sample, PMF.map_bind]
    refine congrArg _ (funext fun s₀ => ?_)
    rw [UC.Machine.closeEval_bind, UC.Machine.closeEval_sample, PMF.map_bind]
    refine (congrArg (PMF.bind · _) (ProbComp.eval_map _ _)).trans
      ((PMF.bind_map _ _ _).trans (congrArg _ (funext fun a => ?_)))
    exact ((congrArg (PMF.map some) (UC.Machine.closeEval_map Prod.fst _)).trans
      (PMF.map_comp _ _ _)).trans (closeEval_sample_bind_map _ _ _ _ _)
  have hL : (run (execSystem (adaptivePushProtocol mode P C₀ κ) (A κ) (Z κ)) z fuel).eval =
      (Z κ).init.eval.bind fun e => (A κ).init.eval.bind fun a =>
        (P.machine κ).init.eval.bind fun s₀ => G e a s₀ := by
    simp only [eval_run, eval_initSystem_execSystem, pmf_norm]
    refine PMF.bind_congr_on_support _ _ _ fun e he => ?_
    refine PMF.bind_congr_on_support _ _ _ fun a ha => ?_
    simp only [adaptivePushProtocol, adaptiveProtoComp, adaptiveClosedProtoComp, UC.adaptiveRouter,
      ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]
    exact congrArg _ (funext fun s₀ => outDist_env_eq mode P κ (Z κ) out back A C₀ t hSs
      (fun {_ _ _ o _} h hm => by cases o <;> exact hZs h hm) hback
      (m κ) (.start z) e ⟨a, false⟩ (rs s₀) _ fuel (hZi e he) rfl rfl rfl (hSi a ha)
      (by simpa [pushExecFuel, reactiveGlobalFuel, Nat.add_assoc] using hf))
  rw [hL, hR]
  pmf_swap

/-- Boolean form of `eval_run_execSystem_eq_adaptiveExec` for `pushExec`. -/
theorem eval_pushExec_eq_adaptiveExec
    (A : PushAdversary AIn AOut (UC.AdaptiveNetQ n In NetQ) (UC.AdaptiveNetR Out NetR View))
    (Z : PushEnvironment (UC.AdaptivePartyQ n In) (AdaptivePartyR n Out) AIn AOut)
    (C₀ : ℕ → Finset (Fin n)) (m t : ℕ → ℕ) {fuel : ℕ} (z : List Bool)
    (hZ : (Z κ).EmitBounded (m κ))
    (hA : (A κ).CascadeBounded (pushAdvCascadeSpec ..) (t κ))
    (hback : ∀ x s, (Z κ).handle (advOutcomeDelivery (back (out x))) s =
      (Z κ).handle (advOutcomeDelivery x) s)
    (hf : pushExecFuel (m κ) (t κ) ≤ fuel) :
    (pushExec (adaptivePushProtocol mode P C₀) A Z κ z fuel).eval =
      (UC.adaptiveExec mode P (pushToPullAdv A C₀ t out) (pushToPullEnv Z m back) κ z).eval := by
  rw [pushExec, eval_exec, eval_run_execSystem_eq_adaptiveExec mode P κ out back A Z C₀ m t z hZ hA
    hback hf, PMF.map_comp]
  exact PMF.map_id _

end Agreement

/-! ### Call-bounded push views of pull participants -/

section PullToPush

variable {n : ℕ} {In Out NetQ NetR View AIn AOut R : Type}

/-- Push outcome of one advance of a pull adversary with replies in `Option AOut`: a reply `none`
becomes a yield. -/
@[expose] def pullAdvOutcome {St : Type} :
    UC.CompStep (UC.netSpec (UC.AdaptiveNetQ n In NetQ) (UC.AdaptiveNetR Out NetR View))
        (Option AOut × St) →
      PushOutcome (adaptiveAdvSig n In Out NetQ NetR View AIn AOut) ×
        AdaptiveAdvState n In Out NetQ NetR View (Option AOut) St
  | .done (some r, a) => (.emit .advReply r, .idle a)
  | .done (none, a) => (.yield, .idle a)
  | .wait q c => (.emit .netQuery q, .waiting c)

open Classical in
/-- The native push adversary running the pull adversary `B`. Unlike `adaptiveAdvComp`, it refuses
to run a stored continuation making more than `t κ` calls, so every activation is call-bounded from
every state; for a `t`-bounded `B` no reachable state is refused. -/
@[expose] noncomputable def pullToPushAdv
    (B : UC.AdaptiveAdversary n In Out NetQ NetR View AIn (Option AOut)) (t : ℕ → ℕ) :
    PushAdversary AIn AOut (UC.AdaptiveNetQ n In NetQ) (UC.AdaptiveNetR Out NetR View) := fun κ =>
  { State := AdaptiveAdvState n In Out NetQ NetR View (Option AOut) (B.machine κ).State
    init := .idle <$> (B.machine κ).init
    handle := fun inp s =>
      let run prog := if OracleComp.IsQueryBounded prog (t κ) then
        pullAdvOutcome <$> UC.advance prog else pure (.yield, s)
      match inp, s with
      | ⟨.advQuery, q⟩, .idle a => run (((B.machine κ).handle q).run a)
      | ⟨.netReply, r⟩, .waiting c => run (c r)
      | _, _ => pure (.yield, s) }

open Classical in
/-- The native push environment running the pull environment `Z`. It treats a bare resumption of a
pending adversary query as the reply `dflt`, and like `pullToPushAdv` refuses continuations making
more than `m κ` calls. -/
@[expose] noncomputable def pullToPushEnv (Z : UC.AdaptiveEnvironment n In Out AIn AOut)
    (dflt : AOut) (m : ℕ → ℕ) :
    PushEnvironment (UC.AdaptivePartyQ n In) (AdaptivePartyR n Out) AIn AOut := fun κ =>
  { State := Option (AdaptiveEnvCont n In Out AIn AOut)
    init := pure none
    handle := fun d s =>
      let run prog := if OracleComp.IsQueryBounded prog (m κ) then
        adaptiveEnvAction <$> UC.advance prog else pure (.decide false, s)
      match d, s with
      | .start z, none => run (Z κ z)
      | .deliver ⟨.partyReply, .party o⟩, some ⟨.inl (.party _ _), c⟩ => run (c o)
      | .deliver ⟨.partyReply, .status D⟩, some ⟨.inl .status, c⟩ => run (c D)
      | .deliver ⟨.advReply, r⟩, some ⟨.inr _, c⟩ => run (c r)
      | .resume, some ⟨.inr _, c⟩ => run (c dflt)
      | _, _ => pure (.decide false, s) }

/-- `pullToPushEnv` cannot tell a bare resumption from the reply `dflt`. -/
theorem pullToPushEnv_handle_getD (Z : UC.AdaptiveEnvironment n In Out AIn AOut) (dflt : AOut)
    (m : ℕ → ℕ) (κ : ℕ) (x : Option AOut) (s : (pullToPushEnv Z dflt m κ).State) :
    (pullToPushEnv Z dflt m κ).handle (advOutcomeDelivery (some (x.getD dflt))) s =
      (pullToPushEnv Z dflt m κ).handle (advOutcomeDelivery x) s := by
  rcases x with _ | _ <;> rcases s with _ | ⟨_ | _, _⟩ <;> rfl

/-- Fold a `UC.advance` sample-and-dispatch step over a query-bounded `ProbOracleComp` back into
`f <$> prog`. -/
theorem sample_advance_bind {ι α β σ : Type} {spec : ι → Type}
    {act : UC.CompStep spec α → σ} {F : σ → ProbOracleComp spec β} {f : α → β}
    {prog : ProbOracleComp spec α} {p : ProbComp σ} (hp : p = act <$> UC.advance prog) {m : ℕ}
    (h : OracleComp.IsQueryBounded prog m) (hdone : ∀ a, F (act (.done a)) = pure (f a))
    (hwait : ∀ q c, 1 ≤ m → (∀ r, OracleComp.IsQueryBounded (c r) (m - 1)) →
      F (act (.wait q c)) = ProbOracleComp.query q >>= fun r => f <$> c r) :
    (ProbOracleComp.sample p >>= F) = f <$> prog := by
  subst hp
  induction prog using OracleComp.induction generalizing m with
  | pure a => exact hdone a
  | query_bind u cont ih =>
    obtain ⟨hle, hc⟩ := OracleComp.IsCostBounded.liftBind_iff.mp h
    rcases u with k | q
    · rw [UC.advance_sample, map_bind, ProbOracleComp.sample_bind, bind_assoc,
        PFunctor.FreeM.bind_eq_bind, map_bind]
      exact bind_congr fun a => ih a (hc a) fun q c h1 hc' =>
        hwait q c hle fun r => (hc' r).mono (Nat.sub_le _ _)
    · exact (hwait q cont hle hc).trans (map_bind f _ cont).symm

private theorem pushToPullAdvLoop_pullToPush
    (B : UC.AdaptiveAdversary n In Out NetQ NetR View AIn (Option AOut)) (t : ℕ → ℕ) (κ : ℕ) :
    ∀ (j i : ℕ) inp st prog, (pullToPushAdv B t κ).handle inp st =
        pullAdvOutcome <$> UC.advance prog →
      OracleComp.IsQueryBounded prog i → i ≤ j → i ≤ t κ →
      pushToPullAdvLoop (pullToPushAdv B t κ) id j inp ⟨st, false⟩ =
        (fun y => (y.1, ⟨.idle y.2, false⟩)) <$> prog := by
  intro j
  induction j with
  | zero =>
    intro i inp st prog hh hp hi _
    rw [pushToPullAdvLoop, pushToPullAdvStep]
    exact (ite_eq_right Bool.false_ne_true).trans (sample_advance_bind hh hp
      (fun ⟨o, _⟩ => by cases o <;> rfl) fun _ _ h1 _ => absurd h1 (by omega))
  | succ j ih =>
    intro i inp st prog hh hp hi hit
    rw [pushToPullAdvLoop, pushToPullAdvStep]
    refine (ite_eq_right Bool.false_ne_true).trans (sample_advance_bind hh hp
      (fun ⟨o, _⟩ => by cases o <;> rfl) fun q c h1 hc => ?_)
    exact bind_congr fun r => ih (i - 1) ⟨.netReply, r⟩ (.waiting c) (c r)
      (ite_eq_left ((hc r).mono (by omega))) (hc r) (by omega) (by omega)

private theorem pushToPullEnvLoop_pullToPush (Z : UC.AdaptiveEnvironment n In Out AIn AOut)
    (dflt : AOut) (m : ℕ → ℕ) (κ : ℕ) :
    ∀ (j i : ℕ) d st prog, (pullToPushEnv Z dflt m κ).handle d st =
        adaptiveEnvAction <$> UC.advance prog →
      OracleComp.IsQueryBounded prog i → i ≤ j → i ≤ m κ →
      pushToPullEnvLoop (pullToPushEnv Z dflt m κ) some j d st = id <$> prog := by
  intro j
  induction j with
  | zero =>
    intro i d st prog hh hp hi _
    rw [pushToPullEnvLoop, pushToPullEnvStep]
    exact sample_advance_bind hh hp (fun _ => rfl) fun _ _ h1 _ => absurd h1 (by omega)
  | succ j ih =>
    intro i d st prog hh hp hi him
    rw [pushToPullEnvLoop, pushToPullEnvStep]
    refine sample_advance_bind hh hp (fun _ => rfl) fun q c h1 hc => ?_
    rcases q with pq | q
    · refine bind_congr fun r => ih (i - 1) (.deliver ⟨.partyReply, .ofSpec pq r⟩)
        (some ⟨.inl pq, c⟩) (c r) ?_ (hc r) (by omega) (by omega)
      cases pq <;> exact ite_eq_left ((hc r).mono (by omega))
    · exact bind_congr fun r => ih (i - 1) (.deliver ⟨.advReply, r⟩) (some ⟨.inr q, c⟩) (c r)
        (ite_eq_left ((hc r).mono (by omega))) (hc r) (by omega) (by omega)

/-- Running a call-bounded pull environment natively and reading it back changes nothing. -/
theorem pushToPullEnv_pullToPushEnv {Z : UC.AdaptiveEnvironment n In Out AIn AOut}
    (dflt : AOut) {m : ℕ → ℕ} (hZ : ∀ κ z, OracleComp.IsQueryBounded (Z κ z) (m κ)) :
    pushToPullEnv (pullToPushEnv Z dflt m) m some = Z := by
  funext κ z
  exact (pushToPullEnvLoop_pullToPush Z dflt m κ (m κ) (m κ) (.start z) none (Z κ z)
    (ite_eq_left (hZ κ z)) (hZ κ z) le_rfl le_rfl).trans (id_map _)

private theorem eval_adaptiveExec_map_state (mode : UC.CorruptionMode)
    (P : UC.AdaptiveProtocol n In Out NetQ NetR View)
    (A₁ A₂ : UC.AdaptiveAdversary n In Out NetQ NetR View AIn R) (κ : ℕ)
    (h0 : A₁.initial κ = A₂.initial κ) (f : (A₂.machine κ).State → (A₁.machine κ).State)
    (hinit : (A₁.machine κ).init.eval = (A₂.machine κ).init.eval.map f)
    (hstep : ∀ q s, ((A₁.machine κ).handle q).run (f s) =
      Prod.map id f <$> ((A₂.machine κ).handle q).run s)
    (Z : UC.AdaptiveEnvironment n In Out AIn R) (z : List Bool) :
    (UC.adaptiveExec mode P A₁ Z κ z).eval = (UC.adaptiveExec mode P A₂ Z κ z).eval := by
  rw [UC.adaptiveExec, UC.adaptiveExec, UC.adaptiveExecMachine, UC.adaptiveExecMachine, h0]
  refine UC.Machine.comp_right_eval_run_map_state (UC.liftAdaptiveAdversary (A₁.machine κ))
    (UC.liftAdaptiveAdversary (A₂.machine κ)) _ f hinit (fun q s => ?_) _
  rcases q with p | q
  · rfl
  · exact (congrArg (UC.Machine.liftRightProgram _) (hstep q s)).trans
      (UC.Machine.liftRightProgram_map _ _ _)

/-- Running a call-bounded pull adversary natively and reading it back preserves every pull
execution. -/
theorem eval_adaptiveExec_pushToPullAdv_pullToPushAdv (mode : UC.CorruptionMode)
    (P : UC.AdaptiveProtocol n In Out NetQ NetR View)
    (B : UC.AdaptiveAdversary n In Out NetQ NetR View AIn (Option AOut)) {t : ℕ → ℕ} {κ : ℕ}
    (hB : (B.machine κ).IsBounded (t κ)) {C₀ : ℕ → Finset (Fin n)} (h₀ : C₀ κ = B.initial κ)
    (Z : UC.AdaptiveEnvironment n In Out AIn (Option AOut)) (z : List Bool) :
    (UC.adaptiveExec mode P (pushToPullAdv (pullToPushAdv B t) C₀ t id) Z κ z).eval =
      (UC.adaptiveExec mode P B Z κ z).eval := by
  refine eval_adaptiveExec_map_state mode P (pushToPullAdv (pullToPushAdv B t) C₀ t id) B κ
    h₀ (fun s => ⟨AdaptiveAdvState.idle s, false⟩) ?_
    (fun q s => ?_) Z z
  · simp only [pushToPullAdv, pullToPushAdv, ProbComp.eval_map, PMF.map_comp]
    rfl
  · exact pushToPullAdvLoop_pullToPush B t κ (t κ + 1) (t κ) ⟨.advQuery, q⟩ (.idle s) _
      (ite_eq_left (hB.2 q s)) (hB.2 q s) (Nat.le_succ _) le_rfl

/-- The pull view of the native dummy adversary is the pull dummy adversary. -/
theorem eval_adaptiveExec_pushToPullAdv_dummy (mode : UC.CorruptionMode)
    (P : UC.AdaptiveProtocol n In Out NetQ NetR View) (C₀ : ℕ → Finset (Fin n)) (t : ℕ → ℕ)
    (dflt : UC.AdaptiveNetR Out NetR View)
    (Z : UC.AdaptiveEnvironment n In Out (UC.AdaptiveNetQ n In NetQ)
      (UC.AdaptiveNetR Out NetR View)) (κ : ℕ) (z : List Bool) :
    (UC.adaptiveExec mode P (pushToPullAdv (pushDummyAdversary _ _) C₀ t (·.getD dflt)) Z κ
      z).eval =
      (UC.adaptiveExec mode P (UC.adaptiveDummyAdversary C₀ NetQ NetR) Z κ z).eval := by
  refine eval_adaptiveExec_map_state mode P (pushToPullAdv _ _ _ _)
    (UC.adaptiveDummyAdversary C₀ NetQ NetR) κ rfl (fun _ => ⟨(), false⟩) ?_ (fun q s => ?_) Z z
  · exact (ProbComp.eval_pure _).trans
      (PMF.pure_map (fun _ => (⟨(), false⟩ : HybridSimState Unit)) PUnit.unit).symm
  · refine Eq.trans ?_ (map_bind (Prod.map id _) _ _).symm
    change (ProbOracleComp.query q >>= fun r => pushToPullAdvLoop
      (pushDummyAdversary _ _ κ) _ (t κ) ⟨.netReply, r⟩ ⟨(), false⟩) = _
    exact bind_congr fun r => by cases t κ <;> rfl

end PullToPush

/-! ### Call budgets of the two translations -/

section TranslationBudgets

variable {n : ℕ} {In Out NetQ NetR View AIn AOut R : Type}

/-- Pull call budget `p * (p + 3) + 1` of the pull view of a `p`-bounded native push adversary: a
cascade has at most `p + 2` activations of `p` samples each and `p + 1` network calls. -/
@[expose] noncomputable def pushPullAdvPoly (p : Polynomial ℕ) : Polynomial ℕ :=
  p * (p + 3) + 1

/-- Lift a `UC.SimPolyBound` stated against `pushPullAdvPoly pA` back to `pA`. -/
theorem simPolyBound_pushPullAdv {g pA pS : Polynomial ℕ}
    (h : UC.SimPolyBound g (pushPullAdvPoly pA) pS) :
    UC.SimPolyBound (g.comp (Polynomial.X + pushPullAdvPoly Polynomial.X)) pA pS := fun κ => by
  rw [Polynomial.eval_comp]
  refine (h κ).trans (g.eval_mono ?_)
  simp only [pushPullAdvPoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
    Polynomial.eval_one, Polynomial.eval_ofNat]
  nlinarith

private theorem isQueryBounded_pushToPullAdvLoop
    {S : PushComponent (adaptiveAdvSig n In Out NetQ NetR View AIn AOut)} (out : Option AOut → R)
    {b : ℕ} (hS : S.IsBounded b) : ∀ j inp s,
      OracleComp.IsQueryBounded (pushToPullAdvLoop S out j inp s) ((j + 1) * b + j) := by
  have hstep : ∀ inp s next c, (∀ q s', OracleComp.IsQueryBounded (next q s') c) →
      OracleComp.IsQueryBounded (pushToPullAdvStep S out inp s next) (b + c) := by
    intro inp s next c hnext
    rw [pushToPullAdvStep]
    split_ifs
    · exact .pure _ _
    · refine (UC.Machine.isQueryBounded_sample (hS.2 inp s.sim)).bind fun ⟨o, s'⟩ => ?_
      rcases o with (_ | _) | _ | _ <;> first | exact hnext _ _ | exact .pure _ _
  intro j
  induction j with
  | zero => exact fun inp s => (hstep inp s _ 0 fun _ _ => .pure _ _).mono (by omega)
  | succ j ih =>
    refine fun inp s => (hstep inp s _ (1 + ((j + 1) * b + j)) fun q s' => ?_).mono (by nlinarith)
    exact (OracleComp.IsCostBounded.query _).bind fun r => ih _ _

/-- The pull view of a `p`-bounded native push adversary is `pushPullAdvPoly p`-bounded. -/
theorem pushToPullAdv_polyBounded
    {S : PushAdversary AIn AOut (UC.AdaptiveNetQ n In NetQ) (UC.AdaptiveNetR Out NetR View)}
    {p : Polynomial ℕ} (hS : S.PolyBounded p) (C₀ : ℕ → Finset (Fin n)) (out : Option AOut → R) :
    (pushToPullAdv S C₀ p.eval out).PolyBounded (pushPullAdvPoly p) := by
  intro κ
  obtain ⟨⟨hinit, hstep⟩, _⟩ := hS κ
  have hb : (pushPullAdvPoly p).eval κ = (p.eval κ + 1 + 1) * p.eval κ + (p.eval κ + 1) := by
    simp only [pushPullAdvPoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_one,
      Polynomial.eval_ofNat]
    ring
  rw [hb]
  exact ⟨(OracleComp.isCostBounded_map_iff _ _ _).mpr (hinit.mono (by nlinarith)),
    fun q s => isQueryBounded_pushToPullAdvLoop out ⟨hinit, hstep⟩ _ _ s⟩

/-- The pull view of a `p`-bounded native push environment is `pushPullEnvPoly p`-bounded. -/
theorem pushToPullEnv_polyBounded
    {Z : PushEnvironment (UC.AdaptivePartyQ n In) (AdaptivePartyR n Out) AIn AOut}
    {p : Polynomial ℕ} (hZ : Z.PolyBounded p) (back : R → Option AOut) :
    (pushToPullEnv Z p.eval back).PolyBounded (pushPullEnvPoly p) := by
  intro κ z
  obtain ⟨⟨hinit, hstep⟩, _⟩ := hZ κ
  have hloop : ∀ k d s, OracleComp.IsQueryBounded (pushToPullEnvLoop (Z κ) back k d s)
      ((k + 1) * p.eval κ + k) := by
    intro k
    induction k with
    | zero =>
      refine fun d s => ((UC.Machine.isQueryBounded_sample (hstep d s)).bind (m := 0)
        fun ⟨o, _⟩ => ?_).mono (by omega)
      cases o <;> exact .pure _ _
    | succ k ih =>
      refine fun d s => ((UC.Machine.isQueryBounded_sample (hstep d s)).bind
        (m := 1 + ((k + 1) * p.eval κ + k)) fun ⟨o, _⟩ => ?_).mono (by nlinarith)
      rcases o with (_ | _) | _
      · exact (OracleComp.IsCostBounded.query _).bind fun _ => ih _ _
      · exact (OracleComp.IsCostBounded.query _).bind fun _ => ih _ _
      · exact .pure _ _
  refine ((UC.Machine.isQueryBounded_sample hinit).bind fun s => hloop _ _ s).mono ?_
  simp only [pushPullEnvPoly, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_ofNat]
  nlinarith

/-- A guarded `ProbComp` is `b`-bounded when its `then`-branch is `b`-bounded under the guard `c`
and its `else`-branch is unconditionally `b`-bounded. -/
theorem isQueryBounded_guard {α : Type} {c : Prop} [Decidable c] {p q : ProbComp α} {b : ℕ}
    (hp : c → p.IsQueryBounded b) (hq : q.IsQueryBounded b) :
    (if c then p else q).IsQueryBounded b := by
  split_ifs with h
  · exact hp h
  · exact hq

private def AdvContBounded {St : Type} (t k : ℕ)
    (s : AdaptiveAdvState n In Out NetQ NetR View (Option AOut) St) : Prop :=
  k ≤ t ∧ ∀ c, s = .waiting c → ∀ r, OracleComp.IsQueryBounded (c r) k

private theorem AdvContBounded.top {St : Type} {t k : ℕ}
    {s : AdaptiveAdvState n In Out NetQ NetR View (Option AOut) St} (h : AdvContBounded t k s) :
    AdvContBounded t t s :=
  ⟨le_rfl, fun c hc r => (h.2 c hc r).mono h.1⟩

/-- `pullToPushAdv` keeps the pull budget: a `p`-bounded pull adversary runs natively with at most
`p` samples per activation and `p` reply rounds per cascade. -/
theorem pullToPushAdv_polyBounded
    {B : UC.AdaptiveAdversary n In Out NetQ NetR View AIn (Option AOut)} {p : Polynomial ℕ}
    (hB : B.PolyBounded p) : (pullToPushAdv B p.eval).PolyBounded p := by
  classical
  intro κ
  have hrun : ∀ {i} {prog : ProbOracleComp (UC.netSpec (UC.AdaptiveNetQ n In NetQ)
      (UC.AdaptiveNetR Out NetR View)) (Option AOut × (B.machine κ).State)} {s o s'},
      OracleComp.IsQueryBounded prog i → i ≤ p.eval κ →
      (o, s') ∈ (if OracleComp.IsQueryBounded prog (p.eval κ) then
        pullAdvOutcome (AIn := AIn) <$> UC.advance prog else pure (.yield, s)).eval.support →
      match o with
      | .emit .netQuery _ => 1 ≤ i ∧ AdvContBounded (p.eval κ) (i - 1) s'
      | _ => AdvContBounded (p.eval κ) (p.eval κ) s' := by
    intro i prog s o s' hp hi hm
    rw [ite_eq_left (hp.mono hi)] at hm
    supp_cases hm with ⟨cs, hcs, heq⟩
    rcases cs with ⟨_ | _, _⟩ | ⟨_, _⟩ <;> cases heq
    · exact ⟨le_rfl, fun _ h => nomatch h⟩
    · exact ⟨le_rfl, fun _ h => nomatch h⟩
    · obtain ⟨h1, hc⟩ := UC.mem_support_advance_wait_isCostBounded hp hcs
      exact ⟨h1, by omega, fun _ h => AdaptiveAdvState.waiting.inj h ▸ hc⟩
  refine ⟨⟨(OracleComp.isCostBounded_map_iff _ _ _).mpr (hB κ).1, fun ⟨q, _⟩ s => ?_⟩,
    AdvContBounded (p.eval κ), fun s hs => ?_, fun {k s inp o s'} hs hm => ?_⟩
  · cases q <;> cases s <;> try exact .pure _ _
    all_goals
      refine isQueryBounded_guard (fun h => ?_) (.pure _ _)
      exact (OracleComp.isCostBounded_map_iff _ _ _).mpr (UC.isCostBounded_advance h)
  · supp_cases hs [pullToPushAdv] with ⟨_, _, rfl⟩
    exact ⟨le_rfl, fun _ h => nomatch h⟩
  · rcases inp with ⟨_ | _, m⟩ <;> rcases s with a | c
    · have h := hrun ((hB κ).2 m a) le_rfl hm
      rcases o with (_ | _) | _ | _ <;> first | exact h | exact h.2.top
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj ((PMF.mem_support_pure_iff _ _).mp hm)
      exact hs.top
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj ((PMF.mem_support_pure_iff _ _).mp hm)
      exact hs.top
    · have h := hrun (hs.2 c rfl m) hs.1 hm
      rcases o with (_ | _) | _ | _ <;> exact h

/-- `pullToPushEnv` keeps the pull budget: a `p`-bounded pull environment runs natively with at
most `p` samples per activation and `p` emissions. -/
theorem pullToPushEnv_polyBounded {Z : UC.AdaptiveEnvironment n In Out AIn AOut}
    {p : Polynomial ℕ} (hZ : Z.PolyBounded p) (dflt : AOut) :
    (pullToPushEnv Z dflt p.eval).PolyBounded p := by
  classical
  intro κ
  let Inv (k : ℕ) : Option (AdaptiveEnvCont n In Out AIn AOut) → Prop
    | none => k = p.eval κ
    | some ⟨_, c⟩ => ∀ r, OracleComp.IsQueryBounded (c r) k
  have hrun : ∀ {k} {prog : ProbOracleComp (UC.adaptiveExecSpec n In Out AIn AOut) Bool} {s o s'},
      OracleComp.IsQueryBounded prog k →
      (o, s') ∈ (if OracleComp.IsQueryBounded prog (p.eval κ) then
        adaptiveEnvAction <$> UC.advance prog else pure (.decide false, s)).eval.support →
      match o with | .emit _ _ => 1 ≤ k ∧ Inv (k - 1) s' | .decide _ => True := by
    intro k prog s o s' hp hm
    split_ifs at hm
    · supp_cases hm with ⟨cs, hcs, heq⟩
      rcases cs with _ | ⟨_ | _, _⟩ <;> cases heq
      · trivial
      · exact UC.mem_support_advance_wait_isCostBounded hp hcs
      · exact UC.mem_support_advance_wait_isCostBounded hp hcs
    · cases (PMF.mem_support_pure_iff _ _).mp hm
      trivial
  refine ⟨⟨.pure _ _, fun d s => ?_⟩, Inv, fun s hs => ?_, fun {k s d o s'} hs hm => ?_⟩
  · rcases d with z | ⟨_ | _, m⟩ | _ <;> rcases s with _ | ⟨(_ | _) | _, _⟩ <;> try cases m
    all_goals try exact .pure _ _
    all_goals
      refine isQueryBounded_guard (fun h => ?_) (.pure _ _)
      exact (OracleComp.isCostBounded_map_iff _ _ _).mpr (UC.isCostBounded_advance h)
  · cases (PMF.mem_support_pure_iff _ _).mp hs
    rfl
  · have hstop : (o, s') = (.decide false, s) →
        match o with | .emit _ _ => 1 ≤ k ∧ Inv (k - 1) s' | .decide _ => True := fun h => by
      cases h
      trivial
    rcases d with z | ⟨_ | _, m⟩ | _ <;> rcases s with _ | ⟨(_ | _) | _, _⟩ <;> try cases m
    all_goals first
      | cases o <;> exact hstop ((PMF.mem_support_pure_iff _ _).mp hm)
      | cases o <;> exact hrun (hs _) hm
      | obtain rfl : k = p.eval κ := hs
        cases o <;> exact hrun (hZ κ _) hm

end TranslationBudgets

end Cslib.Crypto.Protocols.UC.TypedPush
