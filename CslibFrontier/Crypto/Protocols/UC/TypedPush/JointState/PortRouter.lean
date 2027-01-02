/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.TypedPush.Compose
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.SuppCases

/-!
# Stateless Bidirectional Port Routers for `UC.TypedPush`

This module defines the stateless one-node bidirectional port-routing `SubContext`
(`portRouterSig`, `portRouterContext`) and its environment-closed `AmbientContext`
(`portRouterEnvCtx`) for `UC.TypedPush`, and proves its zero sampling-call budget, `initState`
unfolding, unconditional exact semantic round-trip cancellation for inverse routers (via a direct
factor-`5` `StepBurstSim` with no standalone burst-exit assumption on the wrapped subsystem),
3-step outer burst-exit certificate, and sufficient `3 * t` absorbed-environment sampling-call
budget.

Session-indexed multiplexing/demultiplexing instantiations (`pushJointMux`, `pushJointDemux`),
multi-session functionalities, and `SubBurstCoupling` lifts live in
`CslibFrontier/Crypto/Protocols/UC/TypedPush/JointState/Defs.lean` (which publicly imports this
module); execution equivalences, factor-`1` composition, and pull-to-push bridges live in
`CslibFrontier/Crypto/Protocols/UC/TypedPush/JointState.lean`.

All declarations are independent library-original infrastructure motivated by [CanettiRabin2003]
(§3) and [Canetti2020] (§3.1.2, single-token activation), in `UC.TypedPush`'s statistical,
unbounded-local-computation, call-bounded, finite-fuel, single-token push runtime (not PPT ITM JUC;
no Turing-machine, Word-RAM, PPT, import-token, or adaptive-corruption claims).

## Main definitions

* `Cslib.Crypto.Protocols.UC.TypedPush.portRouterSig`,
  `Cslib.Crypto.Protocols.UC.TypedPush.portRouterContext`,
  `Cslib.Crypto.Protocols.UC.TypedPush.portRouterEnvCtx`: stateless bidirectional port-routing
  `SubContext` and its environment-closed `AmbientContext`.

## Main results

* `Cslib.Crypto.Protocols.UC.TypedPush.eval_run_plugSystem_portRouter_roundtrip_eq`: exact semantic
  round-trip cancellation of inverse `portRouterContext` wrappers on any subsystem (via a direct
  factor-`5` `StepBurstSim`, with no standalone burst-exit assumption) whenever both plugged runs
  have zero timeout mass.
* `Cslib.Crypto.Protocols.UC.TypedPush.outerExitsWithin_portRouterEnvCtx`,
  `Cslib.Crypto.Protocols.UC.TypedPush.isBounded_absorbEnv_portRouterEnvCtx`: 3-step outer
  burst-exit certificate and sufficient `3 * t` absorbed-environment sampling-call budget for
  `portRouterEnvCtx`.

## Interface lemmas

* `Cslib.Crypto.Protocols.UC.TypedPush.isBounded_portRouterContext`,
  `Cslib.Crypto.Protocols.UC.TypedPush.eval_initState_portRouterContext`: zero sampling-call budget
  for the stateless router and `initState` unfolding for `portRouterContext`-wrapped subsystems.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], §3.1.2 (single-token activation).
* [R. Canetti and T. Rabin, *Universal Composition with Joint State*][CanettiRabin2003], CRYPTO
  2003, LNCS 2729, §3 (background motivation only).
-/

public section

namespace Cslib.Crypto.Protocols.UC.TypedPush

open Cslib.Probability

/-! ### Section 1: Stateless bidirectional port router -/

/-- Local port signature of a stateless bidirectional router mediating an outer boundary `extSig`
and an inner subsystem hole `intSig`. -/
@[expose] def portRouterSig (extSig intSig : PortSig) : PortSig :=
  { InPort := extSig.InPort ⊕ intSig.OutPort, inMsg := Sum.elim extSig.inMsg intSig.outMsg
    OutPort := intSig.InPort ⊕ extSig.OutPort, outMsg := Sum.elim intSig.inMsg extSig.outMsg }

/-- Stateless one-node `SubContext` translating incoming boundary tokens via `toInner` and outgoing
inner-hole emissions via `toOuter`. Adds one scheduler step on entry and one on emission. -/
@[expose] def portRouterContext {extSig intSig : PortSig}
    (toInner : PortInput extSig → PortInput intSig)
    (toOuter : PortInput intSig.dual → PortInput extSig.dual) :
    SubContext extSig (fun _ : Unit => portRouterSig extSig intSig) intSig where
  comp _ := PushComponent.stateless fun
    | ⟨.inl p, m⟩ => .emit (.inl (toInner ⟨p, m⟩).1) (toInner ⟨p, m⟩).2
    | ⟨.inr q, m⟩ => .emit (.inr (toOuter ⟨q, m⟩).1) (toOuter ⟨q, m⟩).2
  entry p := .toOuter () (.inl p)
  fromNode | (), .inl p => .toSub p | (), .inr q => .toEnv q
  fromSub q := .toNode () (.inr q)

/-- Close the outer boundary of `portRouterContext toInner toOuter` with `Z`, forming an
`AmbientContext` whose `plugSystem` with `sub` matches
`((portRouterContext toInner toOuter).plugSub sub).close Z`. -/
@[expose] def portRouterEnvCtx {extSig intSig : PortSig} (Z : EnvComponent extSig.dual)
    (toInner : PortInput extSig → PortInput intSig)
    (toOuter : PortInput intSig.dual → PortInput extSig.dual) :
    AmbientContext extSig.dual (fun _ : Unit => portRouterSig extSig intSig) intSig :=
  let r := portRouterContext toInner toOuter
  { env := Z, outComp := r.comp, fromEnv := r.entry, fromOuter := r.fromNode, fromSub := r.fromSub }

/-- The stateless router node of `portRouterContext` makes zero sampling calls. -/
theorem isBounded_portRouterContext {extSig intSig : PortSig}
    (toInner : PortInput extSig → PortInput intSig)
    (toOuter : PortInput intSig.dual → PortInput extSig.dual) (u : Unit) :
    ((portRouterContext toInner toOuter).comp u).IsBounded 0 :=
  PushComponent.isBounded_ofPure Unit () _

/-- Distributional unfolding of `((portRouterContext toInner toOuter).plugSub sub).initState`. -/
theorem eval_initState_portRouterContext {extSig intSig : PortSig}
    (toInner : PortInput extSig → PortInput intSig)
    (toOuter : PortInput intSig.dual → PortInput extSig.dual)
    {Sub : Type} [FinEnum Sub] {subSig : Sub → PortSig} (sub : SubSystem intSig subSig) :
    ((portRouterContext toInner toOuter).plugSub sub).initState.eval =
      sub.initState.eval.map fun sc =>
        ⟨Sum.rec (fun _ => ()) sc.node, sc.halted.map Function.Embedding.inr⟩ := by
  let ctx := portRouterEnvCtx (EnvComponent.stateless fun _ => .decide false) toInner toOuter
  have h := eval_initSystem_plugSystem ctx sub
  have hpi : piTypedEval (fun o : Unit => (ctx.outComp o).init) = PMF.pure (fun _ => ()) := by
    simp only [piTypedEval, ctx, portRouterEnvCtx, portRouterContext, PushComponent.stateless,
      PushComponent.ofPure, ProbComp.eval_pi_pure, PMF.pure_map]
  rw [eval_initSystem, hpi, show (plugSystem ctx sub).env.init.eval = PMF.pure () from
    ProbComp.eval_pure (), show ctx.env.init.eval = PMF.pure () from ProbComp.eval_pure ()] at h
  have hm := congrArg (PMF.map fun st : SystemState (plugSystem ctx sub) =>
    (⟨st.node, ∅⟩ : SubCompState (plugSystem ctx sub).comp))
    ((PMF.pure_bind _ _).symm.trans (h.trans ((PMF.pure_bind _ _).trans (PMF.pure_bind _ _))))
  rw [PMF.map_comp, PMF.map_comp] at hm
  have hL : ((portRouterContext toInner toOuter).plugSub sub).initState.eval =
      (ProbComp.eval (OracleComp.pi fun k =>
        ((plugSystem ctx sub).comp (FinEnum.equiv.symm k)).init)).map fun vec =>
        ⟨fun i => cast (congrArg (fun j => ((plugSystem ctx sub).comp j).State)
          (FinEnum.equiv.symm_apply_apply i)) (vec (FinEnum.equiv i)), ∅⟩ := by
    simp only [SubSystem.initState, ProbComp.eval_bind, ProbComp.eval_pure]
    rfl
  refine hL.trans (hm.trans ?_)
  simp only [← PMF.bind_pure_comp, Function.comp_def]
  refine PMF.bind_congr_on_support _ _ _ fun sc hsc => ?_
  supp_cases hsc [SubSystem.initState] with ⟨_, _, rfl⟩
  exact congrArg PMF.pure (congrArg₂ SubCompState.mk
    (funext fun | .inl () => rfl | .inr _ => rfl) (Finset.map_empty _).symm)

/-! ### Section 2: Unconditional round-trip cancellation for inverse port routers -/

section Roundtrip

variable {Out Sub : Type} {envSig s₁ s₂ : PortSig} {outSig : Out → PortSig}
  {subSig : Sub → PortSig} (ctx : AmbientContext envSig outSig s₁)
  (eIn : PortInput s₁ ≃ PortInput s₂) (eOut : PortInput s₁.dual ≃ PortInput s₂.dual)
  (sub : SubSystem s₁ subSig)

private abbrev rtSub := (portRouterContext eIn eOut.symm).plugSub
  ((portRouterContext eIn.symm eOut).plugSub sub)

private def rtEmb : Out ⊕ Sub ↪ Out ⊕ (Unit ⊕ (Unit ⊕ Sub)) :=
  ⟨fun | .inl o => .inl o | .inr s => .inr (.inr (.inr s)),
    by rintro (_ | _) (_ | _) h <;> cases h <;> rfl⟩

private def rtRouterEmb : Bool ↪ Out ⊕ (Unit ⊕ (Unit ⊕ Sub)) :=
  ⟨fun | true => .inr (.inl ()) | false => .inr (.inr (.inl ())),
    by rintro (_ | _) (_ | _) h <;> cases h <;> rfl⟩

private def rtTok : ActiveToken envSig (Sum.elim outSig subSig) →
    ActiveToken envSig (Sum.elim outSig (Sum.elim (fun _ : Unit => portRouterSig s₁ s₂)
      (Sum.elim (fun _ : Unit => portRouterSig s₂ s₁) subSig)))
  | .env d => .env d
  | .node (.inl o) inp => .node (.inl o) inp
  | .node (.inr s) inp => .node (.inr (.inr (.inr s))) inp

private def rtState (st : SystemState (plugSystem ctx sub)) :
    SystemState (plugSystem ctx (rtSub eIn eOut sub)) :=
  ⟨st.env, fun
    | .inl o => st.node (.inl o)
    | .inr (.inl ()) | .inr (.inr (.inl ())) => ()
    | .inr (.inr (.inr s)) => st.node (.inr s)⟩

private theorem rtState_ext {st₁ : SystemState (plugSystem ctx sub)}
    {st₂ : SystemState (plugSystem ctx (rtSub eIn eOut sub))}
    (he : st₂.env = st₁.env) (ho : ∀ o, st₂.node (.inl o) = st₁.node (.inl o))
    (hs : ∀ s, st₂.node (.inr (.inr (.inr s))) = st₁.node (.inr s)) :
    st₂ = rtState ctx eIn eOut sub st₁ := by
  cases st₂
  exact congrArg₂ (SystemState.mk (S := plugSystem ctx (rtSub eIn eOut sub))) he (funext fun
    | .inl o => ho o
    | .inr (.inl ()) | .inr (.inr (.inl ())) => rfl
    | .inr (.inr (.inr s)) => hs s)

private def rtRel (x₁ : SysCfg (plugSystem ctx sub))
    (x₂ : SysCfg (plugSystem ctx (rtSub eIn eOut sub))) : Prop :=
  x₁.1.output = x₂.1.output ∧ x₂.1.token = rtTok x₁.1.token ∧
    x₂.1.halted = x₁.1.halted.map rtEmb ∧ x₂.2 = rtState ctx eIn eOut sub x₁.2

variable [DecidableEq Out] [DecidableEq Sub]

private noncomputable def rtCont (k : ℕ) (y : SysCfg (plugSystem ctx (rtSub eIn eOut sub))) :
    PMF (SysCfg (plugSystem ctx (rtSub eIn eOut sub))) :=
  (runSubBurst (plugSystem ctx (rtSub eIn eOut sub)) rtRouterEmb k y.1 y.2).eval.map
    fun r => (r.sched, r.state)

private theorem rtCont_of_rel (k : ℕ) {x₁ x₂} (h : rtRel ctx eIn eOut sub x₁ x₂) :
    ∀ z ∈ (rtCont ctx eIn eOut sub k x₂).support, rtRel ctx eIn eOut sub x₁ z := by
  have hout : x₂.1.token.IsOutside (rtRouterEmb (Out := Out) (Sub := Sub)) := by
    rw [h.right.left]
    rcases x₁.1.token with _ | ⟨_ | _, _⟩
    · trivial
    · rintro (_ | _) h' <;> cases h'
    · rintro (_ | _) h' <;> cases h'
  simp only [rtCont, runSubBurst_of_isOutside _ _ k hout, ProbComp.eval_pure, PMF.pure_map,
    PMF.mem_support_pure_iff]
  exact fun _ hz => hz ▸ h

private theorem rtCont_step (k : ℕ) {ts st} {H : Finset (Out ⊕ Sub)} {b : Bool} {inp out}
    (ho : ts.output = none) (hh : ts.halted = H.map rtEmb)
    (ht : ts.token = .node (rtRouterEmb b) inp)
    (hact : ((plugSystem ctx (rtSub eIn eOut sub)).comp (rtRouterEmb b)).handle inp
      (st.node (rtRouterEmb b)) = pure (out, st.node (rtRouterEmb b))) :
    rtCont ctx eIn eOut sub (k + 1) (ts, st) = rtCont ctx eIn eOut sub k
      (ts.stepNode (plugSystem ctx (rtSub eIn eOut sub)).wiring (rtRouterEmb b) out, st) := by
  have hm : rtRouterEmb (Out := Out) (Sub := Sub) b ∈
      Finset.univ.image (rtRouterEmb (Out := Out) (Sub := Sub)) :=
    Finset.mem_image_of_mem _ (Finset.mem_univ b)
  have hnh : rtRouterEmb (Out := Out) (Sub := Sub) b ∉ ts.halted := by
    rw [hh, Finset.mem_map]
    rintro ⟨_ | _, _, h'⟩ <;> cases b <;> cases h'
  simp only [rtCont, runSubBurst, ho, ht, hm, ↓reduceIte,
    step_node_of_not_mem_halted _ ho ht hnh, hact, pure_bind, SystemState.updateNode,
    Function.update_eq_self, ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind, PMF.pure_map]
  exact PMF.bind_pure_comp _ _

private theorem rtCont_subDest (k : ℕ) {M : Type} {ts₁ ts₂ st₁}
    (d : WireDest s₁.dual subSig M) (msg : M)
    (ho₁ : ts₁.output = none) (ho₂ : ts₂.output = none)
    (hh : ts₂.halted = ts₁.halted.map rtEmb)
    (ht₁ : ts₁.token = ActiveToken.ofDest (plugSubDest ctx.fromSub d) msg)
    (ht₂ : ts₂.token = ActiveToken.ofDest (plugSubDest ctx.fromSub
      (plugSubDest (portRouterContext eIn eOut.symm).fromSub
        (plugSubDest (portRouterContext eIn.symm eOut).fromSub d))) msg) :
    ∀ z ∈ (rtCont ctx eIn eOut sub (k + 2) (ts₂, rtState ctx eIn eOut sub st₁)).support,
      rtRel ctx eIn eOut sub (ts₁, st₁) z := by
  rcases d with ⟨q, rfl⟩ | ⟨_, _, _⟩
  · let o₁ : PushOutcome (portRouterSig s₂ s₁) := .emit (.inr (eOut ⟨q, msg⟩).1) (eOut ⟨q, msg⟩).2
    let o₂ : PushOutcome (portRouterSig s₁ s₂) :=
      .emit (.inr (eOut.symm (eOut ⟨q, msg⟩)).1) (eOut.symm (eOut ⟨q, msg⟩)).2
    rw [rtCont_step ctx eIn eOut sub (k + 1) (b := false) (inp := ⟨.inr q, msg⟩) (out := o₁)
        ho₂ hh ht₂ rfl,
      rtCont_step ctx eIn eOut sub k (b := true)
        (ts := ts₂.stepNode (plugSystem ctx (rtSub eIn eOut sub)).wiring (rtRouterEmb false) o₁)
        (inp := ⟨.inr (eOut ⟨q, msg⟩).1, (eOut ⟨q, msg⟩).2⟩) (out := o₂) ho₂ hh rfl rfl]
    refine rtCont_of_rel ctx eIn eOut sub k ⟨ho₁.trans ho₂.symm, ?_, hh, rfl⟩
    refine (congrArg (fun x : PortInput s₁.dual =>
      ActiveToken.ofDest (plugSubDest ctx.fromSub (.toEnv x.1 rfl)) x.2)
      (eOut.symm_apply_apply ⟨q, msg⟩)).trans (Eq.trans ?_ (congrArg rtTok ht₁).symm)
    dsimp only [plugSubDest]
    cases ctx.fromSub q <;> rfl
  · exact rtCont_of_rel ctx eIn eOut sub (k + 2)
      ⟨ho₁.trans ho₂.symm, ht₂.trans (congrArg rtTok ht₁).symm, hh, rfl⟩

private theorem rtCont_ctxDest {M : Type} {ts₁ ts₂ st₁}
    (d : CtxDest envSig outSig s₁ M) (msg : M)
    (ho₁ : ts₁.output = none) (ho₂ : ts₂.output = none)
    (hh : ts₂.halted = ts₁.halted.map rtEmb)
    (ht₁ : ts₁.token = ActiveToken.ofDest (plugCtxDest ctx.fromSub sub.entry d) msg)
    (ht₂ : ts₂.token = ActiveToken.ofDest
      (plugCtxDest ctx.fromSub (rtSub eIn eOut sub).entry d) msg) :
    ∀ z ∈ (rtCont ctx eIn eOut sub 4 (ts₂, rtState ctx eIn eOut sub st₁)).support,
      rtRel ctx eIn eOut sub (ts₁, st₁) z := by
  rcases d with ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨p, rfl⟩
  · exact rtCont_of_rel ctx eIn eOut sub 4
      ⟨ho₁.trans ho₂.symm, ht₂.trans (congrArg rtTok ht₁).symm, hh, rfl⟩
  · exact rtCont_of_rel ctx eIn eOut sub 4
      ⟨ho₁.trans ho₂.symm, ht₂.trans (congrArg rtTok ht₁).symm, hh, rfl⟩
  · let o₁ : PushOutcome (portRouterSig s₁ s₂) := .emit (.inl (eIn ⟨p, msg⟩).1) (eIn ⟨p, msg⟩).2
    let o₂ : PushOutcome (portRouterSig s₂ s₁) :=
      .emit (.inl (eIn.symm (eIn ⟨p, msg⟩)).1) (eIn.symm (eIn ⟨p, msg⟩)).2
    rw [rtCont_step ctx eIn eOut sub 3 (b := true) (inp := ⟨.inl p, msg⟩) (out := o₁)
        ho₂ hh ht₂ rfl,
      rtCont_step ctx eIn eOut sub 2 (b := false)
        (ts := ts₂.stepNode (plugSystem ctx (rtSub eIn eOut sub)).wiring (rtRouterEmb true) o₁)
        (inp := ⟨.inl (eIn ⟨p, msg⟩).1, (eIn ⟨p, msg⟩).2⟩) (out := o₂) ho₂ hh rfl rfl]
    exact rtCont_subDest ctx eIn eOut sub 0 (sub.entry p) msg ho₁ ho₂ hh ht₁
      (congrArg (fun x : PortInput s₁ => ActiveToken.ofDest (plugSubDest ctx.fromSub
        (plugSubDest (portRouterContext eIn eOut.symm).fromSub
          (plugSubDest (portRouterContext eIn.symm eOut).fromSub (sub.entry x.1)))) x.2)
        (eIn.symm_apply_apply ⟨p, msg⟩))

private theorem rt_couple {α : Type} {x₁ : SysCfg (plugSystem ctx sub)}
    {x₂ : SysCfg (plugSystem ctx (rtSub eIn eOut sub))} {c : ProbComp α}
    {g₁ : α → SysCfg (plugSystem ctx sub)}
    {g₂ : α → SysCfg (plugSystem ctx (rtSub eIn eOut sub))}
    (h₁ : step (plugSystem ctx sub) x₁.1 x₁.2 = (c >>= fun a => pure (g₁ a)))
    (h₂ : step (plugSystem ctx (rtSub eIn eOut sub)) x₂.1 x₂.2 = (c >>= fun a => pure (g₂ a)))
    (hR : ∀ a, ∀ z ∈ (rtCont ctx eIn eOut sub 4 (g₂ a)).support,
      rtRel ctx eIn eOut sub (g₁ a) z) :
    ∃ μ : PMF (SysCfg (plugSystem ctx sub) × SysCfg (plugSystem ctx (rtSub eIn eOut sub))),
      (∀ y ∈ μ.support, rtRel ctx eIn eOut sub y.1 y.2) ∧
      μ.map Prod.fst = (step (plugSystem ctx sub) x₁.1 x₁.2).eval ∧
      RunsWithin (plugSystem ctx (rtSub eIn eOut sub)) 5 x₂ (μ.map Prod.snd) := by
  refine ⟨c.eval.bind fun a => (rtCont ctx eIn eOut sub 4 (g₂ a)).map (g₁ a, ·), fun y hy => ?_,
    ?_, by omega, rtCont ctx eIn eOut sub 4, ?_, fun y _ => runsAtMost_runSubBurst _ 4 y.1 y.2⟩
  · supp_cases hy with ⟨a, _, z, hz, rfl⟩
    exact hR a z hz
  · rw [h₁, ProbComp.eval_bind, PMF.map_bind]
    exact congrArg c.eval.bind (funext fun a =>
      (PMF.map_comp ..).trans ((PMF.map_const _ (g₁ a)).trans (ProbComp.eval_pure _).symm))
  · rw [h₂, ProbComp.eval_bind, PMF.map_bind, PMF.bind_bind]
    exact congrArg c.eval.bind (funext fun a => (PMF.map_comp ..).trans ((PMF.map_id _).trans
      ((PMF.pure_bind _ _).symm.trans (congrArg (fun μ : PMF _ =>
        μ.bind (rtCont ctx eIn eOut sub 4)) (ProbComp.eval_pure (g₂ a)).symm))))

private theorem rtState_update_inl (st₁ : SystemState (plugSystem ctx sub)) (o : Out)
    (s' : ((plugSystem ctx sub).comp (.inl o)).State) :
    (rtState ctx eIn eOut sub st₁).updateNode (.inl o) s' =
      rtState ctx eIn eOut sub (st₁.updateNode (.inl o) s') :=
  rtState_ext ctx eIn eOut sub rfl
    (fun o' => (Function.update_apply_of_injective (rtState ctx eIn eOut sub st₁).node
        Sum.inl_injective o s' o').trans
      (Function.update_apply_of_injective st₁.node Sum.inl_injective o s' o').symm)
    (fun _ => (SystemState.updateNode_node_ne (rtState ctx eIn eOut sub st₁)
        Sum.inr_ne_inl s').trans (SystemState.updateNode_node_ne st₁ Sum.inr_ne_inl s').symm)

private theorem rtState_update_inr (st₁ : SystemState (plugSystem ctx sub)) (s : Sub)
    (s' : ((plugSystem ctx sub).comp (.inr s)).State) :
    (rtState ctx eIn eOut sub st₁).updateNode (.inr (.inr (.inr s))) s' =
      rtState ctx eIn eOut sub (st₁.updateNode (.inr s) s') :=
  rtState_ext ctx eIn eOut sub rfl
    (fun _ => (SystemState.updateNode_node_ne (rtState ctx eIn eOut sub st₁)
        (i := .inr (.inr (.inr s))) Sum.inl_ne_inr s').trans
      (SystemState.updateNode_node_ne st₁ Sum.inl_ne_inr s').symm)
    (fun s'' => (Function.update_apply_of_injective (rtState ctx eIn eOut sub st₁).node
        (Sum.inr_injective.comp (Sum.inr_injective.comp Sum.inr_injective)) s s' s'').trans
      (Function.update_apply_of_injective st₁.node Sum.inr_injective s s' s'').symm)

private theorem rt_step_match : ∀ {x₁ x₂}, rtRel ctx eIn eOut sub x₁ x₂ → x₁.1.output = none →
    ∃ μ : PMF (SysCfg (plugSystem ctx sub) × SysCfg (plugSystem ctx (rtSub eIn eOut sub))),
      (∀ y ∈ μ.support, rtRel ctx eIn eOut sub y.1 y.2) ∧
      μ.map Prod.fst = (step (plugSystem ctx sub) x₁.1 x₁.2).eval ∧
      RunsWithin (plugSystem ctx (rtSub eIn eOut sub)) 5 x₂ (μ.map Prod.snd) := by
  rintro ⟨ts₁, st₁⟩ ⟨ts₂, _⟩ ⟨hout, htok, hh, rfl⟩ ho₁
  dsimp only at ho₁ hout htok hh ⊢
  let S₁ := plugSystem ctx sub
  let S₂ := plugSystem ctx (rtSub eIn eOut sub)
  let st₂ := rtState ctx eIn eOut sub st₁
  have ho₂ : ts₂.output = none := hout.symm.trans ho₁
  have hrel0 := fun {a b} => rtCont_of_rel ctx eIn eOut sub 4 (x₁ := a) (x₂ := b)
  have hhalt (i : Out ⊕ Sub) : insert (rtEmb i) ts₂.halted = (insert i ts₁.halted).map rtEmb :=
    (congrArg (insert (rtEmb i)) hh).trans (Finset.map_insert rtEmb i ts₁.halted).symm
  cases ht₁ : ts₁.token with
  | env d =>
    refine rt_couple ctx eIn eOut sub (x₁ := (ts₁, st₁)) (x₂ := (ts₂, st₂))
      (step_env S₁ ho₁ ht₁ st₁) (step_env S₂ ho₂ (htok.trans (congrArg rtTok ht₁)) st₂) ?_
    rintro ⟨⟨p, m⟩ | _, e'⟩
    · exact rtCont_ctxDest ctx eIn eOut sub (ts₁ := ts₁.stepEnv S₁.wiring (.emit p m))
        (ts₂ := ts₂.stepEnv S₂.wiring (.emit p m)) (st₁ := { st₁ with env := e' })
        (ctx.fromEnv p) m ho₁ ho₂ hh rfl rfl
    · exact hrel0 ⟨rfl, htok, hh, rfl⟩
  | node i inp =>
    have hmem : rtEmb i ∈ ts₂.halted ↔ i ∈ ts₁.halted := by rw [hh, Finset.mem_map' rtEmb]
    have ht₂ := htok.trans (congrArg rtTok ht₁)
    by_cases hi : i ∈ ts₁.halted
    · obtain ⟨inp₂, ht₂'⟩ : ∃ inp₂, ts₂.token = .node (rtEmb i) inp₂ := by
        cases i <;> exact ⟨inp, ht₂⟩
      exact rt_couple ctx eIn eOut sub (x₁ := (ts₁, st₁)) (x₂ := (ts₂, st₂)) (c := pure ())
        (g₁ := fun _ => ({ ts₁ with token := .env .resume }, st₁))
        (g₂ := fun _ => ({ ts₂ with token := .env .resume }, st₂))
        (by rw [pure_bind, step_node_of_mem_halted S₁ ho₁ ht₁ hi st₁])
        (by rw [pure_bind, step_node_of_mem_halted S₂ ho₂ ht₂' (hmem.mpr hi) st₂])
        fun _ => hrel0 ⟨hout, rfl, hh, rfl⟩
    · rcases i with o | s <;>
        refine rt_couple ctx eIn eOut sub (x₁ := (ts₁, st₁)) (x₂ := (ts₂, st₂))
          (step_node_of_not_mem_halted S₁ ho₁ ht₁ hi st₁)
          (step_node_of_not_mem_halted S₂ ho₂ ht₂ (mt hmem.mp hi) st₂) ?_ <;>
        rintro ⟨out, s'⟩ <;>
        simp only [st₂, rtState_update_inl, rtState_update_inr] <;>
        rcases out with ⟨p, m⟩ | _ | _
      · exact rtCont_ctxDest ctx eIn eOut sub (ts₁ := ts₁.stepNode S₁.wiring (.inl o) (.emit p m))
          (ts₂ := ts₂.stepNode S₂.wiring (.inl o) (.emit p m))
          (ctx.fromOuter o p) m ho₁ ho₂ hh rfl rfl
      · exact hrel0 ⟨hout, rfl, hh, rfl⟩
      · exact hrel0 ⟨hout, rfl, hhalt (.inl o), rfl⟩
      · exact rtCont_subDest ctx eIn eOut sub 2
          (ts₁ := ts₁.stepNode S₁.wiring (.inr s) (.emit p m))
          (ts₂ := ts₂.stepNode S₂.wiring (.inr (.inr (.inr s))) (.emit p m))
          (sub.wiring.fromSub s p) m ho₁ ho₂ hh rfl rfl
      · exact hrel0 ⟨hout, rfl, hh, rfl⟩
      · exact hrel0 ⟨hout, rfl, hhalt (.inr s), rfl⟩

end Roundtrip

/-- **Exact semantic round-trip cancellation for inverse port routers**: wrapping any subsystem
`sub` in `portRouterContext eIn.symm eOut` followed by `portRouterContext eIn eOut.symm` preserves
`run` identically whenever both plugged runs have zero timeout mass, with no standalone burst-exit
assumption on `sub` (proved via a direct factor-`5` `StepBurstSim`: each step of
`plugSystem ctx sub` is matched by `1`, `3`, or `5` steps of the double-wrapped system). -/
theorem eval_run_plugSystem_portRouter_roundtrip_eq {Out Sub : Type} [DecidableEq Out] [FinEnum Out]
    [DecidableEq Sub] [FinEnum Sub] {envSig s₁ s₂ : PortSig} {outSig : Out → PortSig}
    {subSig : Sub → PortSig} (ctx : AmbientContext envSig outSig s₁)
    (eIn : PortInput s₁ ≃ PortInput s₂) (eOut : PortInput s₁.dual ≃ PortInput s₂.dual)
    (sub : SubSystem s₁ subSig) {f₁ f₂ : ℕ} (aux : List Bool)
    (hnone₁ : (run (plugSystem ctx sub) aux f₁).eval none = 0)
    (hnone₂ : (run (plugSystem ctx ((portRouterContext eIn eOut.symm).plugSub
      ((portRouterContext eIn.symm eOut).plugSub sub))) aux f₂).eval none = 0) :
    (run (plugSystem ctx sub) aux f₁).eval =
      (run (plugSystem ctx ((portRouterContext eIn eOut.symm).plugSub
        ((portRouterContext eIn.symm eOut).plugSub sub))) aux f₂).eval := by
  let sbs : StepBurstSim (plugSystem ctx sub) (plugSystem ctx (rtSub eIn eOut sub)) 5 :=
    ⟨rtRel ctx eIn eOut sub, fun h => h.1, rt_step_match ctx eIn eOut sub⟩
  have hle := eval_run_burst_le sbs.toBurstSim aux
    ⟨(initSystem (plugSystem ctx sub)).eval.map fun st => (st, rtState ctx eIn eOut sub st),
      fun _ hq => by
        supp_cases hq with ⟨_, _, rfl⟩
        exact ⟨rfl, rfl, (Finset.map_empty _).symm, rfl⟩,
      (PMF.map_comp ..).trans (PMF.map_id _), by
        rw [PMF.map_comp, eval_initSystem_plugSystem, eval_initSystem_plugSystem]
        simp only [rtSub, eval_initState_portRouterContext, PMF.map_bind, PMF.map_comp,
          Function.comp_def]
        exact congrArg _ (funext fun _ => congrArg _ (funext fun _ =>
          congrArg (fun f => sub.initState.eval.map f) (funext fun _ =>
            (rtState_ext ctx eIn eOut sub rfl (fun _ => rfl) (fun _ => rfl)).symm)))⟩
  refine PMF.ext fun | none => hnone₁.trans hnone₂.symm | some b => le_antisymm ?_ ?_
  · rw [← eval_run_eq_of_none_eq_zero _ aux hnone₁ (le_max_left f₁ f₂),
      ← eval_run_eq_of_none_eq_zero _ aux hnone₂ (show f₂ ≤ max f₁ f₂ * 5 by omega)]
    exact hle.1 (max f₁ f₂) b
  · rw [← eval_run_eq_of_none_eq_zero _ aux hnone₁ (le_max_left f₁ f₂),
      ← eval_run_eq_of_none_eq_zero _ aux hnone₂ (le_max_right f₁ f₂)]
    exact hle.2 (max f₁ f₂) b

/-! ### Section 3: Outer burst-exit and absorbed-budget bounds for `portRouterEnvCtx` -/

/-- `portRouterEnvCtx Z toInner toOuter` exits every outer burst within `3` steps (at most one
router hop on return delivery, one `Z` activation, and one router hop on inner-hole entry),
preserving `() ∉ a.outHalted`. -/
theorem outerExitsWithin_portRouterEnvCtx {extSig intSig : PortSig}
    (Z : EnvComponent extSig.dual) (toInner : PortInput extSig → PortInput intSig)
    (toOuter : PortInput intSig.dual → PortInput extSig.dual) :
    (portRouterEnvCtx Z toInner toOuter).OuterExitsWithin (fun a => () ∉ a.outHalted) 3 := by
  let rCtx := portRouterEnvCtx Z toInner toOuter
  refine ⟨fun a ha => ?_, fun d a hna r hr => ?_⟩
  · supp_cases ha [AmbientContext.initAbsorbState] with ⟨_, _, _, _, rfl⟩
    exact Finset.notMem_empty _
  · have henv : ∀ (k : ℕ) (d₀ : EnvDelivery extSig.dual) (b : AbsorbState rCtx) {r'},
        () ∉ b.outHalted → r' ∈ (rCtx.runOuterBurst (k + 2) (.env d₀) b).eval.support →
        match r'.1 with
        | none => False | some (.decide _) => True | some (.emit _ _) => () ∉ r'.2.outHalted := by
      intro k d₀ b r' hnb hb
      rw [AmbientContext.runOuterBurst, ProbComp.eval_bind, PMF.mem_support_bind_iff] at hb
      rcases hb with ⟨⟨out, e'⟩, _, hc⟩
      cases out with
      | decide _ =>
        exact ((PMF.mem_support_pure_iff _ _).mp
          (by simpa only [ProbComp.eval_pure] using hc)).symm ▸ trivial
      | emit p msg =>
        change r' ∈ (rCtx.runOuterBurst (k + 1) (.node () ⟨.inl p, msg⟩)
          { b with env := e' }).eval.support at hc
        rw [AmbientContext.runOuterBurst, ite_eq_right hnb,
          show (rCtx.outComp ()).handle ⟨.inl p, msg⟩ (b.outNode ()) =
            pure (.emit (.inl (toInner ⟨p, msg⟩).1) (toInner ⟨p, msg⟩).2, ()) from rfl] at hc
        have hc := (congrArg (fun c : ProbComp _ => r' ∈ c.eval.support) (pure_bind _ _)).mp hc
        dsimp only at hc
        rw [show rCtx.fromOuter () (.inl (toInner ⟨p, msg⟩).1) = .toSub _ rfl from rfl,
          ProbComp.eval_pure, PMF.mem_support_pure_iff] at hc
        subst hc
        exact hnb
    rcases d with aux | ⟨q, m⟩ | _
    · exact henv 1 (.start aux) a hna hr
    · change r ∈ (rCtx.runOuterBurst 3 (.node () ⟨.inr q, m⟩) a).eval.support at hr
      rw [AmbientContext.runOuterBurst, ite_eq_right hna,
        show (rCtx.outComp ()).handle ⟨.inr q, m⟩ (a.outNode ()) =
          pure (.emit (.inr (toOuter ⟨q, m⟩).1) (toOuter ⟨q, m⟩).2, ()) from rfl] at hr
      have hr := (congrArg (fun c : ProbComp _ => r ∈ c.eval.support) (pure_bind _ _)).mp hr
      dsimp only at hr
      exact henv 0 (.deliver (toOuter ⟨q, m⟩)) _ hna hr
    · exact henv 1 .resume a hna hr

/-- Sampling-call budget preservation for absorbing `portRouterEnvCtx Z toInner toOuter` at burst
bound `3` (via `isBounded_absorbEnv`; sufficient, not minimal, since the router makes `0` sampling
calls while `EnvComponent.IsBounded` also quantifies over unreachable halted-router states). -/
theorem isBounded_absorbEnv_portRouterEnvCtx {extSig intSig : PortSig}
    (Z : EnvComponent extSig.dual) (toInner : PortInput extSig → PortInput intSig)
    (toOuter : PortInput intSig.dual → PortInput extSig.dual) {t : ℕ} (hZ : Z.IsBounded t) :
    ((portRouterEnvCtx Z toInner toOuter).absorbEnv 3).IsBounded (3 * t) := by
  have h := isBounded_absorbEnv (portRouterEnvCtx Z toInner toOuter) 3 hZ fun u =>
    ⟨(isBounded_portRouterContext toInner toOuter u).1.mono (Nat.zero_le t),
      fun inp s => ((isBounded_portRouterContext toInner toOuter u).2 inp s).mono (Nat.zero_le t)⟩
  have hle : max (t + FinEnum.card Unit * t) (3 * t) ≤ 3 * t := by
    rw [FinEnum.card_eq_fintypeCard, Fintype.card_unique]
    omega
  exact ⟨h.1.mono hle, fun d a => (h.2 d a).mono hle⟩

end Cslib.Crypto.Protocols.UC.TypedPush
