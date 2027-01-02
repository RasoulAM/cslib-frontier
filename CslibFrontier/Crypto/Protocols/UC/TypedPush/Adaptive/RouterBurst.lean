/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.TypedPush.Adaptive.Router
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Crypto.Protocols.UC.TypedPush.UCCompose
import CslibFrontier.Crypto.Protocols.UC.TypedPush.UCCompose.Budgets
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.SuppCases

/-!
# Burst-Coupling Congruence and `(1, 3)` Decomposition for `adaptiveRouterCtx`

This module proves standalone `SubBurstCoupling` congruence and contextual substitution for the
modular adaptive corruption router `adaptiveRouterCtx`
(`CslibFrontier/Crypto/Protocols/UC/TypedPush/Adaptive/Router.lean`), together with the exact
`(1, 3)` decomposition of any `UC.AdaptiveProtocol` into `adaptiveRouterCtx` plus an unrouted
`adaptiveInnerSub` (advancing `#8377`).

## Model and scope

All definitions and theorems are original library infrastructure (no cited theorem) in the
statistical, unbounded-local-computation, call-bounded, single-token push runtime and the snapshot
adaptive-corruption model of `UC.Adaptive` (no PPT/Word-RAM running-time bounds and no
[Canetti2020] §7.1.1 write-once storage enforcement; `adaptiveInnerComp` exposes the caller-supplied
`UC.AdaptiveProtocol.view` and snapshot trace).

## Main definitions

* `Cslib.Crypto.Protocols.UC.TypedPush.AdaptiveInnerState`, `adaptiveInnerComp`, `adaptiveInnerSub`:
  unrouted inner snapshot component wrapping a `UC.AdaptiveProtocol`.
* `Cslib.Crypto.Protocols.UC.TypedPush.subBurstCouplingAdaptiveRouterCtx`,
  `subBurstCouplingAdaptiveRouter`, `stepBurstSimPlugSystemAdaptiveRouter`: standalone burst
  couplings and factor-`3` `StepBurstSim` for modular adaptive routing.

## Main results

* `Cslib.Crypto.Protocols.UC.TypedPush.plugSystem_adaptiveRouter_indistinguishableWithin`:
  contextual substitution of coupled inner subsystems behind `adaptiveRouterCtx` at factor
  `max 1 b₂` when `inner₁.EntersNode`.
* `Cslib.Crypto.Protocols.UC.TypedPush.exists_init_coupling_plugSystem_adaptiveRouter`,
  `eval_run_plugSystem_adaptiveRouter_eq_adaptiveExec`: initial-state coupling and exact
  `UC.adaptiveExec` equivalence for the modularly routed plugged system at
  `3 * ucPullBridgeFuel bZ tA ≤ fuel`.
* `Cslib.Crypto.Protocols.UC.TypedPush.adaptiveRouter_runBurst_two_exit_none`: sharpness of burst
  budget `3` on every honest party query.

## Interface lemmas

`isBounded_adaptiveInnerComp`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], §3.1.2 (single-token activation,
  JACM pp. 28:23–28:24) and §7.1–§7.2 (adaptive corruption background, JACM pp. 28:69–28:74).
-/

public section

namespace Cslib.Crypto.Protocols.UC.TypedPush

open Cslib.Crypto
open Cslib.Probability
open scoped NNReal

/-! ### Standalone burst factorization and `SubBurstCoupling` congruence -/

section RouterBurst

variable {n : ℕ} {In Out NetQ NetR View : Type}

private def mkRouterSubState {Sub : Type} {subSig : Sub → PortSig}
    (mode : UC.CorruptionMode) (C₀ : Finset (Fin n))
    (inner : SubSystem (adaptiveInnerSig n In Out NetQ NetR View) subSig)
    (rs : AdaptiveRouterNodeState n) (sc : SubCompState inner.comp) :
    SubCompState ((adaptiveRouterCtx mode C₀).plugSub inner).comp where
  node
    | .inl () => rs
    | .inr s => sc.node s
  halted := sc.halted.map Function.Embedding.inr

private theorem mkRouterSubState_upd_inl {Sub : Type} [DecidableEq Sub] {subSig : Sub → PortSig}
    (mode : UC.CorruptionMode) (C₀ : Finset (Fin n))
    (inner : SubSystem (adaptiveInnerSig n In Out NetQ NetR View) subSig)
    (rs rs' : AdaptiveRouterNodeState n) (sc : SubCompState inner.comp) :
    Function.update (mkRouterSubState mode C₀ inner rs sc).node (.inl ()) rs' =
      (mkRouterSubState mode C₀ inner rs' sc).node := by
  funext x
  rcases x with ⟨⟩ | s
  · exact Function.update_self _ _ _
  · exact Function.update_of_ne Sum.inr_ne_inl _ _

private theorem mkRouterSubState_upd_inr {Sub : Type} [DecidableEq Sub] {subSig : Sub → PortSig}
    (mode : UC.CorruptionMode) (C₀ : Finset (Fin n))
    (inner : SubSystem (adaptiveInnerSig n In Out NetQ NetR View) subSig)
    (rs : AdaptiveRouterNodeState n) (sc : SubCompState inner.comp)
    (i : Sub) (s' : (inner.comp i).State) :
    Function.update (mkRouterSubState mode C₀ inner rs sc).node (.inr i) s' =
      (mkRouterSubState mode C₀ inner rs
        { sc with node := Function.update sc.node i s' }).node := by
  funext x
  rcases x with ⟨⟩ | j
  · exact Function.update_of_ne Sum.inl_ne_inr _ _
  · by_cases hji : j = i
    · subst hji
      refine (Function.update_self (Sum.inr j) s'
        (mkRouterSubState mode C₀ inner rs sc).node).trans ?_
      exact (Function.update_self j s' sc.node).symm
    · refine (Function.update_of_ne (fun h => hji (Sum.inr.inj h)) s'
        (mkRouterSubState mode C₀ inner rs sc).node).trans ?_
      exact (Function.update_of_ne hji s' sc.node).symm

private theorem inl_notMem_mkRouterSubState {Sub : Type} {subSig : Sub → PortSig}
    (mode : UC.CorruptionMode) (C₀ : Finset (Fin n))
    (inner : SubSystem (adaptiveInnerSig n In Out NetQ NetR View) subSig)
    (rs : AdaptiveRouterNodeState n) (sc : SubCompState inner.comp) :
    (Sum.inl () : Unit ⊕ Sub) ∉ (mkRouterSubState mode C₀ inner rs sc).halted := by
  simp [mkRouterSubState]

private theorem mkRouterSubState_with_inl {Sub : Type} [DecidableEq Sub] {subSig : Sub → PortSig}
    (mode : UC.CorruptionMode) (C₀ : Finset (Fin n))
    (inner : SubSystem (adaptiveInnerSig n In Out NetQ NetR View) subSig)
    (rs rs' : AdaptiveRouterNodeState n) (sc : SubCompState inner.comp) :
    ({ mkRouterSubState mode C₀ inner rs sc with
        node := Function.update (mkRouterSubState mode C₀ inner rs sc).node (.inl ()) rs' } :
      SubCompState ((adaptiveRouterCtx mode C₀).plugSub inner).comp) =
      mkRouterSubState mode C₀ inner rs' sc :=
  congrArg (fun f => SubCompState.mk f _) (mkRouterSubState_upd_inl mode C₀ inner rs rs' sc)

private theorem mkRouterSubState_with_inr {Sub : Type} [DecidableEq Sub] {subSig : Sub → PortSig}
    (mode : UC.CorruptionMode) (C₀ : Finset (Fin n))
    (inner : SubSystem (adaptiveInnerSig n In Out NetQ NetR View) subSig)
    (rs : AdaptiveRouterNodeState n) (sc : SubCompState inner.comp)
    (i : Sub) (s' : (inner.comp i).State) :
    ({ mkRouterSubState mode C₀ inner rs sc with
        node := Function.update (mkRouterSubState mode C₀ inner rs sc).node (.inr i) s' } :
      SubCompState ((adaptiveRouterCtx mode C₀).plugSub inner).comp) =
      mkRouterSubState mode C₀ inner rs { sc with node := Function.update sc.node i s' } :=
  congrArg (fun f => SubCompState.mk f _) (mkRouterSubState_upd_inr mode C₀ inner rs sc i s')

private theorem router_plugSub_fromSub_inr {Sub : Type} {subSig : Sub → PortSig}
    (mode : UC.CorruptionMode) (C₀ : Finset (Fin n))
    (inner : SubSystem (adaptiveInnerSig n In Out NetQ NetR View) subSig)
    (i : Sub) (p : (subSig i).OutPort) :
    ((adaptiveRouterCtx mode C₀).plugSub inner).wiring.fromSub (.inr i) p =
      plugSubDest (outSig := fun _ : Unit => adaptiveRouterSig n In Out NetQ NetR View)
        (fun q => WireDest.toNode () (AdaptiveRouterIn.inner q) rfl)
        (inner.wiring.fromSub i p) := rfl

private theorem router_plugSub_fromSub_inl {Sub : Type} {subSig : Sub → PortSig}
    (mode : UC.CorruptionMode) (C₀ : Finset (Fin n))
    (inner : SubSystem (adaptiveInnerSig n In Out NetQ NetR View) subSig) (q : AdaptiveInnerIn) :
    ((adaptiveRouterCtx mode C₀).plugSub inner).wiring.fromSub (.inl ()) (.inner q) =
      plugSubDest (outSig := fun _ : Unit => adaptiveRouterSig n In Out NetQ NetR View)
        (fun oq => WireDest.toNode () (AdaptiveRouterIn.inner oq) rfl) (inner.entry q) := rfl

private def routerReplyExit (rs : AdaptiveRouterNodeState n)
    (q : AdaptiveInnerOut) (msg : (adaptiveInnerSig n In Out NetQ NetR View).outMsg q) :
    SubBurstExit (adaptiveProtoSig n In Out NetQ NetR View) :=
  match q, msg, rs.pending with
  | .party, o, .envParty => .emit .partyReply (.party o)
  | .party, o, .advParty => .emit .netReply (.party o)
  | .net, r, .advNet => .emit .netReply (.net r)
  | .report, rep, .advCorrupt => .emit .netReply (.corrupt (some rep))
  | _, _, _ => .resume

private def finishRouterBurst {Sub : Type} {subSig : Sub → PortSig}
    (mode : UC.CorruptionMode) (C₀ : Finset (Fin n))
    (inner : SubSystem (adaptiveInnerSig n In Out NetQ NetR View) subSig)
    (rs : AdaptiveRouterNodeState n) (r : StandaloneBurstResult inner) :
    StandaloneBurstResult ((adaptiveRouterCtx mode C₀).plugSub inner) :=
  match r.exit with
  | some (.emit q msg) =>
    ⟨r.steps + 1, some (routerReplyExit rs q msg),
      mkRouterSubState mode C₀ inner { rs with pending := .idle } r.state⟩
  | _ => ⟨r.steps, some .resume, mkRouterSubState mode C₀ inner rs r.state⟩

private theorem runBurstFrom_router_innerReply {Sub : Type} [DecidableEq Sub]
    {subSig : Sub → PortSig} (mode : UC.CorruptionMode) (C₀ : Finset (Fin n))
    (inner : SubSystem (adaptiveInnerSig n In Out NetQ NetR View) subSig)
    (k : ℕ) (rs : AdaptiveRouterNodeState n) (sc : SubCompState inner.comp)
    (q : AdaptiveInnerOut) (msg : (adaptiveInnerSig n In Out NetQ NetR View).outMsg q) :
    ((adaptiveRouterCtx mode C₀).plugSub inner).runBurstFrom (k + 1)
        ⟨.inl (), ⟨.inner q, msg⟩⟩ (mkRouterSubState mode C₀ inner rs sc) =
      pure ⟨1, some (routerReplyExit rs q msg),
        mkRouterSubState mode C₀ inner { rs with pending := .idle } sc⟩ := by
  rw [SubSystem.runBurstFrom]
  simp only [inl_notMem_mkRouterSubState, ↓reduceIte]
  dsimp only [SubContext.plugSub, adaptiveRouterCtx, adaptiveRouterComp, PushComponent.ofPure,
    mkRouterSubState]
  refine (pure_bind ..).trans ?_
  cases q <;> cases hp : rs.pending <;>
    simp only [adaptiveRouterStep, routerReplyExit, hp, plugCtxDest] <;>
    exact congrArg (fun s => pure (StandaloneBurstResult.mk 1 _ s))
      (mkRouterSubState_with_inl mode C₀ inner rs _ sc)

private abbrev bumpBurst {Sub : Type} {bdry : PortSig} {sSig : Sub → PortSig}
    {sub : SubSystem bdry sSig} (m : ProbComp (StandaloneBurstResult sub)) :
    ProbComp (StandaloneBurstResult sub) :=
  m >>= fun res => pure ⟨res.steps + 1, res.exit, res.state⟩

private theorem runBurstFrom_plugSub_router_inner {Sub : Type} [DecidableEq Sub]
    {subSig : Sub → PortSig} (mode : UC.CorruptionMode) (C₀ : Finset (Fin n))
    (inner : SubSystem (adaptiveInnerSig n In Out NetQ NetR View) subSig)
    (k : ℕ) (tok : SubToken subSig) (rs : AdaptiveRouterNodeState n) (sc : SubCompState inner.comp)
    (hexit : ∀ r ∈ (inner.runBurstFrom k tok sc).eval.support, r.exit.isSome) :
    ((adaptiveRouterCtx mode C₀).plugSub inner).runBurstFrom (k + 1)
        ⟨.inr tok.node, tok.input⟩ (mkRouterSubState mode C₀ inner rs sc) =
      finishRouterBurst mode C₀ inner rs <$> inner.runBurstFrom k tok sc := by
  induction k generalizing tok sc with
  | zero => exact absurd (hexit ⟨0, none, sc⟩ (by simp [SubSystem.runBurstFrom])) (by simp)
  | succ k ih =>
    by_cases hh : tok.node ∈ sc.halted
    · have hh' : (Sum.inr tok.node : Unit ⊕ Sub) ∈ (mkRouterSubState mode C₀ inner rs sc).halted :=
        Finset.mem_map.mpr ⟨tok.node, hh, rfl⟩
      simp [SubSystem.runBurstFrom, hh, hh', finishRouterBurst]
    · have hh' : (Sum.inr tok.node : Unit ⊕ Sub) ∉ (mkRouterSubState mode C₀ inner rs sc).halted :=
        by simp [mkRouterSubState, hh]
      conv_lhs => rw [SubSystem.runBurstFrom]
      conv_rhs => rw [SubSystem.runBurstFrom]
      simp only [hh, hh', ↓reduceIte, map_bind]
      refine OracleComp.bind_congr_on_support fun ⟨out, s'⟩ hx => ?_
      have hsc := mkRouterSubState_with_inr mode C₀ inner rs sc tok.node s'
      dsimp only
      cases out with
      | yield => simp [hsc, finishRouterBurst]
      | halt =>
        simp only [map_pure, finishRouterBurst]
        refine congrArg (fun s => pure (StandaloneBurstResult.mk 1 (some .resume) s))
          (congrArg₂ SubCompState.mk (mkRouterSubState_upd_inr mode C₀ inner rs sc tok.node s') ?_)
        ext x
        rcases x with ⟨⟩ | j <;> simp [mkRouterSubState]
      | emit p msg =>
        dsimp only
        rw [router_plugSub_fromSub_inr mode C₀ inner tok.node p]
        cases hw : inner.wiring.fromSub tok.node p with
        | toEnv q hq =>
          simp only [plugSubDest, hsc, map_pure, finishRouterBurst]
          exact (congrArg bumpBurst (runBurstFrom_router_innerReply mode C₀ inner k rs _ q
            (cast hq.symm msg))).trans (pure_bind (m := ProbComp) _ _)
        | toNode dst q hq =>
          simp only [plugSubDest, hsc]
          have hsub : ∀ r ∈ (inner.runBurstFrom k ⟨dst, ⟨q, hq.symm ▸ msg⟩⟩
              { sc with node := Function.update sc.node tok.node s' }).eval.support,
              r.exit.isSome := fun r hr => hexit ⟨r.steps + 1, r.exit, r.state⟩ <| by
            simp only [SubSystem.runBurstFrom, hh, ↓reduceIte, ProbComp.eval_bind,
              PMF.mem_support_bind_iff]
            refine ⟨(.emit p msg, s'), (ProbComp.support_eval _).symm ▸ hx, ?_⟩
            simp only [hw, ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
              PMF.mem_support_pure_iff]
            exact ⟨r, hr, rfl⟩
          refine (congrArg bumpBurst (ih ⟨dst, ⟨q, hq.symm ▸ msg⟩⟩ _ hsub)).trans
            ((bind_map_left ..).trans ?_)
          rw [map_bind]
          refine bind_congr fun r => ?_
          rcases r with ⟨_, _ | _ | _, _⟩ <;> simp [finishRouterBurst]

private theorem runBurst_plugSub_router_forward {Sub : Type} [DecidableEq Sub]
    {subSig : Sub → PortSig} (mode : UC.CorruptionMode) (C₀ : Finset (Fin n))
    (inner : SubSystem (adaptiveInnerSig n In Out NetQ NetR View) subSig)
    (b : ℕ) (p : PushProtoIn) (msg : (adaptiveProtoSig n In Out NetQ NetR View).inMsg p)
    (rs rs' : AdaptiveRouterNodeState n) (sc : SubCompState inner.comp)
    (q : AdaptiveInnerIn) (qmsg : (adaptiveInnerSig n In Out NetQ NetR View).inMsg q)
    (hstep : adaptiveRouterStep (In := In) (Out := Out) (NetQ := NetQ) (NetR := NetR)
      (View := View) mode ⟨.outer p, msg⟩ rs = (.emit (.inner q) qmsg, rs'))
    (hexit : ∀ r ∈ (inner.runBurst b q qmsg sc).eval.support, r.exit.isSome) :
    ((adaptiveRouterCtx mode C₀).plugSub inner).runBurst (b + 2) p msg
        (mkRouterSubState mode C₀ inner rs sc) =
      (fun r =>
        let fr := finishRouterBurst mode C₀ inner rs' r
        ⟨fr.steps + 1, fr.exit, fr.state⟩) <$> inner.runBurst b q qmsg sc := by
  change ((adaptiveRouterCtx mode C₀).plugSub inner).runBurstFrom (b + 1 + 1)
    ⟨.inl (), ⟨.outer p, msg⟩⟩ (mkRouterSubState mode C₀ inner rs sc) = _
  rw [SubSystem.runBurstFrom]
  simp only [inl_notMem_mkRouterSubState, ↓reduceIte]
  change (pure (adaptiveRouterStep mode ⟨.outer p, msg⟩ rs) >>= _) = _
  rw [hstep]
  refine (pure_bind ..).trans ?_
  dsimp only
  rw [router_plugSub_fromSub_inl, mkRouterSubState_with_inl]
  unfold SubSystem.runBurst at hexit ⊢
  cases he : inner.entry q with
  | toEnv oq hoq =>
    simp only [plugSubDest, map_pure, finishRouterBurst]
    exact (congrArg bumpBurst (runBurstFrom_router_innerReply mode C₀ inner b rs' sc oq
      (cast hoq.symm qmsg))).trans (pure_bind (m := ProbComp) _ _)
  | toNode dst iq hiq =>
    simp only [he] at hexit
    simp only [plugSubDest]
    exact (congrArg bumpBurst (runBurstFrom_plugSub_router_inner mode C₀ inner b
      ⟨dst, ⟨iq, hiq.symm ▸ qmsg⟩⟩ rs' sc hexit)).trans
      ((bind_map_left ..).trans (bind_pure_comp ..))

private theorem runBurst_plugSub_router_direct {Sub : Type} [DecidableEq Sub]
    {subSig : Sub → PortSig} (mode : UC.CorruptionMode) (C₀ : Finset (Fin n))
    (inner : SubSystem (adaptiveInnerSig n In Out NetQ NetR View) subSig)
    (b : ℕ) (p : PushProtoIn) (msg : (adaptiveProtoSig n In Out NetQ NetR View).inMsg p)
    (rs rs' : AdaptiveRouterNodeState n) (sc : SubCompState inner.comp)
    (op : PushProtoOut) (omsg : (adaptiveProtoSig n In Out NetQ NetR View).outMsg op)
    (hstep : adaptiveRouterStep (In := In) (Out := Out) (NetQ := NetQ) (NetR := NetR)
      (View := View) mode ⟨.outer p, msg⟩ rs = (.emit (.outer op) omsg, rs')) :
    ((adaptiveRouterCtx mode C₀).plugSub inner).runBurst (b + 1) p msg
        (mkRouterSubState mode C₀ inner rs sc) =
      pure ⟨1, some (.emit op omsg), mkRouterSubState mode C₀ inner rs' sc⟩ := by
  change ((adaptiveRouterCtx mode C₀).plugSub inner).runBurstFrom (b + 1)
    ⟨.inl (), ⟨.outer p, msg⟩⟩ (mkRouterSubState mode C₀ inner rs sc) = _
  rw [SubSystem.runBurstFrom]
  simp only [inl_notMem_mkRouterSubState, ↓reduceIte]
  change (pure (adaptiveRouterStep mode ⟨.outer p, msg⟩ rs) >>= _) = _
  rw [hstep]
  refine (pure_bind ..).trans ?_
  exact congrArg pure (congrArg (StandaloneBurstResult.mk 1 (some (.emit op omsg)))
    (mkRouterSubState_with_inl mode C₀ inner rs rs' sc))

private theorem eq_mkRouterSubState {Sub : Type} {subSig : Sub → PortSig}
    (mode : UC.CorruptionMode) (C₀ : Finset (Fin n))
    (inner : SubSystem (adaptiveInnerSig n In Out NetQ NetR View) subSig)
    (sc : SubCompState ((adaptiveRouterCtx mode C₀).plugSub inner).comp)
    (hnh : Sum.inl () ∉ sc.halted) :
    sc = mkRouterSubState mode C₀ inner (sc.node (.inl ()))
      ⟨fun s => sc.node (.inr s), sc.halted.preimage Sum.inr Sum.inr_injective.injOn⟩ := by
  refine congrArg₂ SubCompState.mk (funext fun x => by rcases x with ⟨⟩ | s <;> rfl) ?_
  ext x
  rcases x with ⟨⟩ | s
  · simp [hnh]
  · simp

private theorem proj_mkRouterSubState {Sub : Type} {subSig : Sub → PortSig}
    (mode : UC.CorruptionMode) (C₀ : Finset (Fin n))
    (inner : SubSystem (adaptiveInnerSig n In Out NetQ NetR View) subSig)
    (rs : AdaptiveRouterNodeState n) (sc : SubCompState inner.comp) :
    (⟨fun s => (mkRouterSubState mode C₀ inner rs sc).node (.inr s),
      (mkRouterSubState mode C₀ inner rs sc).halted.preimage Sum.inr Sum.inr_injective.injOn⟩ :
      SubCompState inner.comp) = sc := by
  refine congrArg (SubCompState.mk sc.node) ?_
  ext x
  simp [mkRouterSubState]

private theorem adaptiveRouterStep_outer_cases (mode : UC.CorruptionMode)
    (p : PushProtoIn) (msg : (adaptiveProtoSig n In Out NetQ NetR View).inMsg p)
    (rs : AdaptiveRouterNodeState n) :
    (∃ op omsg rs', adaptiveRouterStep (In := In) (Out := Out) (NetQ := NetQ) (NetR := NetR)
        (View := View) mode ⟨.outer p, msg⟩ rs = (.emit (.outer op) omsg, rs')) ∨
      (∃ q qmsg rs', adaptiveRouterStep (In := In) (Out := Out) (NetQ := NetQ) (NetR := NetR)
        (View := View) mode ⟨.outer p, msg⟩ rs = (.emit (.inner q) qmsg, rs')) := by
  let c := rs.corrupted
  cases p with
  | partyQuery =>
    rcases msg with ⟨i, x⟩ | _
    · by_cases hi : i ∈ rs.corrupted
      · exact Or.inl ⟨.partyReply, .party none, ⟨c, .idle⟩, by simp [adaptiveRouterStep, hi, c]⟩
      · exact Or.inr ⟨.party, (i, x), ⟨c, .envParty⟩, by simp [adaptiveRouterStep, hi, c]⟩
    · exact Or.inl ⟨_, _, _, rfl⟩
  | netQuery =>
    rcases msg with ⟨i, x⟩ | i | q
    · by_cases hi : i ∈ rs.corrupted
      · exact Or.inr ⟨.party, (i, x), ⟨c, .advParty⟩, by simp [adaptiveRouterStep, hi, c]⟩
      · exact Or.inl ⟨.netReply, .party none, ⟨c, .idle⟩, by simp [adaptiveRouterStep, hi, c]⟩
    · by_cases hi : i ∈ rs.corrupted
      · exact Or.inr ⟨.report, i, ⟨c, .advCorrupt⟩, by simp [adaptiveRouterStep, hi, c]⟩
      · cases mode with
        | static =>
          exact Or.inl ⟨.netReply, .corrupt none, ⟨c, .idle⟩, by simp [adaptiveRouterStep, hi, c]⟩
        | adaptive =>
          exact Or.inr ⟨.corrupt, i, ⟨insert i c, .advCorrupt⟩,
            by simp [adaptiveRouterStep, hi, c]⟩
    · exact Or.inr ⟨_, _, _, rfl⟩

section RouterCtxCoupling

variable {Sub₁ Sub₂ : Type} [DecidableEq Sub₁] [DecidableEq Sub₂] [FinEnum Sub₁] [FinEnum Sub₂]
  {subSig₁ : Sub₁ → PortSig} {subSig₂ : Sub₂ → PortSig}
  (mode : UC.CorruptionMode) (C₀ : Finset (Fin n))
  {inner₁ : SubSystem (adaptiveInnerSig n In Out NetQ NetR View) subSig₁}
  {inner₂ : SubSystem (adaptiveInnerSig n In Out NetQ NetR View) subSig₂}
  {b₁ b₂ : ℕ} (c : SubBurstCoupling inner₁ inner₂ b₁ b₂)

private abbrev RouterCtxRel
    (sc₁ : SubCompState ((adaptiveRouterCtx mode C₀).plugSub inner₁).comp)
    (sc₂ : SubCompState ((adaptiveRouterCtx mode C₀).plugSub inner₂).comp) : Prop :=
  sc₁.node (.inl ()) = sc₂.node (.inl ()) ∧
    Sum.inl () ∉ sc₁.halted ∧ Sum.inl () ∉ sc₂.halted ∧
    c.Rel ⟨fun s => sc₁.node (.inr s), sc₁.halted.preimage Sum.inr Sum.inr_injective.injOn⟩
      ⟨fun s => sc₂.node (.inr s), sc₂.halted.preimage Sum.inr Sum.inr_injective.injOn⟩

private theorem routerCtxRel_mk (rs : AdaptiveRouterNodeState n)
    {t₁ : SubCompState inner₁.comp} {t₂ : SubCompState inner₂.comp} (h : c.Rel t₁ t₂) :
    RouterCtxRel mode C₀ c (mkRouterSubState mode C₀ inner₁ rs t₁)
      (mkRouterSubState mode C₀ inner₂ rs t₂) :=
  ⟨rfl, inl_notMem_mkRouterSubState mode C₀ inner₁ rs t₁,
    inl_notMem_mkRouterSubState mode C₀ inner₂ rs t₂,
    by simpa only [proj_mkRouterSubState] using h⟩

private theorem routerCtx_init_coupling :
    ∃ μ₀ : PMF (SubCompState ((adaptiveRouterCtx mode C₀).plugSub inner₁).comp ×
        SubCompState ((adaptiveRouterCtx mode C₀).plugSub inner₂).comp),
      (∀ q ∈ μ₀.support, RouterCtxRel mode C₀ c q.1 q.2) ∧
      μ₀.map Prod.fst = ((adaptiveRouterCtx mode C₀).plugSub inner₁).initState.eval ∧
      μ₀.map Prod.snd = ((adaptiveRouterCtx mode C₀).plugSub inner₂).initState.eval := by
  obtain ⟨μ₀, hR, hF, hS⟩ := c.init_coupling
  have hinitMap : ∀ {Sub : Type} [FinEnum Sub] {sSig : Sub → PortSig}
      (inn : SubSystem (adaptiveInnerSig n In Out NetQ NetR View) sSig),
      inn.initState.eval.map (mkRouterSubState mode C₀ inn ⟨C₀, .idle⟩) =
        ((adaptiveRouterCtx mode C₀).plugSub inn).initState.eval := fun inn => by
    rw [eval_initState_plugSub_unit]
    simp only [adaptiveRouterCtx, adaptiveRouterComp, PushComponent.ofPure, ProbComp.eval_pure,
      PMF.pure_bind, ← PMF.bind_pure_comp]
    refine PMF.bind_congr_on_support _ _ _ fun sc hsc => ?_
    supp_cases hsc [SubSystem.initState] with ⟨_, _, rfl⟩
    exact congrArg PMF.pure (congrArg (SubCompState.mk _) (Finset.map_empty _))
  refine ⟨μ₀.map fun p => (mkRouterSubState mode C₀ inner₁ ⟨C₀, .idle⟩ p.1,
      mkRouterSubState mode C₀ inner₂ ⟨C₀, .idle⟩ p.2), fun q hq => ?_, ?_, ?_⟩
  · supp_cases hq with ⟨⟨s₁, s₂⟩, hs, rfl⟩
    exact routerCtxRel_mk mode C₀ c _ (hR (s₁, s₂) hs)
  · rw [← hinitMap inner₁, ← hF, PMF.map_comp, PMF.map_comp]
    rfl
  · rw [← hinitMap inner₂, ← hS, PMF.map_comp, PMF.map_comp]
    rfl

private theorem routerCtx_burst_match
    {sc₁ : SubCompState ((adaptiveRouterCtx mode C₀).plugSub inner₁).comp}
    {sc₂ : SubCompState ((adaptiveRouterCtx mode C₀).plugSub inner₂).comp}
    (h : RouterCtxRel mode C₀ c sc₁ sc₂) (p : PushProtoIn)
    (msg : (adaptiveProtoSig n In Out NetQ NetR View).inMsg p) :
    ∃ μ : PMF (StandaloneBurstResult ((adaptiveRouterCtx mode C₀).plugSub inner₁) ×
        StandaloneBurstResult ((adaptiveRouterCtx mode C₀).plugSub inner₂)),
      (∀ r ∈ μ.support, r.1.exit.isSome ∧ r.1.exit = r.2.exit ∧
        RouterCtxRel mode C₀ c r.1.state r.2.state) ∧
      μ.map Prod.fst =
        (((adaptiveRouterCtx mode C₀).plugSub inner₁).runBurst (b₁ + 2) p msg sc₁).eval ∧
      μ.map Prod.snd =
        (((adaptiveRouterCtx mode C₀).plugSub inner₂).runBurst (b₂ + 2) p msg sc₂).eval := by
  rcases h with ⟨hrs, hnh₁, hnh₂, hrel⟩
  rw [eq_mkRouterSubState mode C₀ inner₁ sc₁ hnh₁, eq_mkRouterSubState mode C₀ inner₂ sc₂ hnh₂]
  set t₁ : SubCompState inner₁.comp :=
    ⟨fun s => sc₁.node (.inr s), sc₁.halted.preimage Sum.inr Sum.inr_injective.injOn⟩
  set t₂ : SubCompState inner₂.comp :=
    ⟨fun s => sc₂.node (.inr s), sc₂.halted.preimage Sum.inr Sum.inr_injective.injOn⟩
  set rs := sc₁.node (.inl ())
  rw [← hrs]
  rcases adaptiveRouterStep_outer_cases (In := In) (Out := Out) (NetQ := NetQ) (NetR := NetR)
    (View := View) mode p msg rs with ⟨op, omsg, rs', hst⟩ | ⟨q, qmsg, rs', hst⟩
  · rw [runBurst_plugSub_router_direct mode C₀ inner₁ (b₁ + 1) p msg rs rs' t₁ op omsg hst,
      runBurst_plugSub_router_direct mode C₀ inner₂ (b₂ + 1) p msg rs rs' t₂ op omsg hst]
    refine ⟨PMF.pure (⟨1, some (.emit op omsg), mkRouterSubState mode C₀ inner₁ rs' t₁⟩,
        ⟨1, some (.emit op omsg), mkRouterSubState mode C₀ inner₂ rs' t₂⟩),
      fun r hr => ?_, by simp, by simp⟩
    supp_cases hr
    exact ⟨rfl, rfl, routerCtxRel_mk mode C₀ c rs' hrel⟩
  · obtain ⟨μ, hR, hF, hS⟩ := c.burst_match hrel q qmsg
    have hex₁ : ∀ r ∈ (inner₁.runBurst b₁ q qmsg _).eval.support, r.exit.isSome := fun r hr => by
      rcases (PMF.mem_support_map_iff ..).mp (hF ▸ hr) with ⟨pr, hpr, rfl⟩
      exact (hR pr hpr).1
    have hex₂ : ∀ r ∈ (inner₂.runBurst b₂ q qmsg _).eval.support, r.exit.isSome := fun r hr => by
      rcases (PMF.mem_support_map_iff ..).mp (hS ▸ hr) with ⟨pr, hpr, rfl⟩
      obtain ⟨hSome, hEq, _⟩ := hR pr hpr
      exact hEq ▸ hSome
    let g₁ := fun r => let fr := finishRouterBurst mode C₀ inner₁ rs' r
      (⟨fr.steps + 1, fr.exit, fr.state⟩ : StandaloneBurstResult _)
    let g₂ := fun r => let fr := finishRouterBurst mode C₀ inner₂ rs' r
      (⟨fr.steps + 1, fr.exit, fr.state⟩ : StandaloneBurstResult _)
    rw [runBurst_plugSub_router_forward mode C₀ inner₁ b₁ p msg rs rs' _ q qmsg hst hex₁,
      runBurst_plugSub_router_forward mode C₀ inner₂ b₂ p msg rs rs' _ q qmsg hst hex₂]
    refine ⟨μ.map fun pr => (g₁ pr.1, g₂ pr.2), fun r hr => ?_, ?_, ?_⟩
    · supp_cases hr with ⟨⟨⟨_, e₁, u₁⟩, ⟨_, e₂, u₂⟩⟩, hpr, rfl⟩
      obtain ⟨_, hEq, hPost⟩ := hR _ hpr
      dsimp only at hEq hPost
      subst hEq
      rcases e₁ with _ | _ | _ <;>
        exact ⟨rfl, rfl, routerCtxRel_mk mode C₀ c _ hPost⟩
    · rw [ProbComp.eval_map, ← hF, PMF.map_comp, PMF.map_comp]
      rfl
    · rw [ProbComp.eval_map, ← hS, PMF.map_comp, PMF.map_comp]
      rfl

end RouterCtxCoupling

/-- **Congruence of `SubBurstCoupling` through `adaptiveRouterCtx`**: any standalone burst coupling
between inner subsystems `inner₁` (budget `b₁`) and `inner₂` (budget `b₂`) lifts through
`adaptiveRouterCtx mode C₀` to budgets `(b₁ + 2, b₂ + 2)` (even when inner subsystems yield, halt,
or have zero-hop pass-through entries). -/
@[expose] def subBurstCouplingAdaptiveRouterCtx {Sub₁ Sub₂ : Type}
    [DecidableEq Sub₁] [DecidableEq Sub₂] [FinEnum Sub₁] [FinEnum Sub₂]
    {subSig₁ : Sub₁ → PortSig} {subSig₂ : Sub₂ → PortSig}
    (mode : UC.CorruptionMode) (C₀ : Finset (Fin n))
    {inner₁ : SubSystem (adaptiveInnerSig n In Out NetQ NetR View) subSig₁}
    {inner₂ : SubSystem (adaptiveInnerSig n In Out NetQ NetR View) subSig₂}
    {b₁ b₂ : ℕ} (c : SubBurstCoupling inner₁ inner₂ b₁ b₂) :
    SubBurstCoupling ((adaptiveRouterCtx mode C₀).plugSub inner₁)
      ((adaptiveRouterCtx mode C₀).plugSub inner₂) (b₁ + 2) (b₂ + 2) where
  Rel sc₁ sc₂ :=
    sc₁.node (.inl ()) = sc₂.node (.inl ()) ∧
      Sum.inl () ∉ sc₁.halted ∧ Sum.inl () ∉ sc₂.halted ∧
      c.Rel ⟨fun s => sc₁.node (.inr s), sc₁.halted.preimage Sum.inr Sum.inr_injective.injOn⟩
        ⟨fun s => sc₂.node (.inr s), sc₂.halted.preimage Sum.inr Sum.inr_injective.injOn⟩
  init_coupling := by exact routerCtx_init_coupling mode C₀ c
  burst_match := by exact fun h p msg => routerCtx_burst_match mode C₀ c h p msg

/-- **Contextual substitution behind `adaptiveRouterCtx`**: replacing `inner₁` (with
`inner₁.EntersNode`) by a `SubBurstCoupling`-equivalent `inner₂` inside
`plugSystem ctx ((adaptiveRouterCtx mode C₀).plugSub ·)` preserves concrete
`Game.IndistinguishableWithin` at the tight fuel factor `max 1 b₂` (via
`eval_run_plugSystem_compose`). -/
theorem plugSystem_adaptiveRouter_indistinguishableWithin
    {OutNode Sub₁ Sub₂ : Type} [DecidableEq OutNode] [DecidableEq Sub₁] [DecidableEq Sub₂]
    [FinEnum OutNode] [FinEnum Sub₁] [FinEnum Sub₂] {Resource : Type*}
    {envSig : PortSig} {outSig : OutNode → PortSig}
    {subSig₁ : Sub₁ → PortSig} {subSig₂ : Sub₂ → PortSig}
    (ctx : AmbientContext envSig outSig (adaptiveProtoSig n In Out NetQ NetR View))
    (mode : UC.CorruptionMode) (C₀ : Finset (Fin n))
    {inner₁ : SubSystem (adaptiveInnerSig n In Out NetQ NetR View) subSig₁}
    {inner₂ : SubSystem (adaptiveInnerSig n In Out NetQ NetR View) subSig₂}
    {b₁ b₂ : ℕ} {Within : ℕ → Resource → List Bool → Prop} {tail : ℕ → Resource → ℝ≥0}
    (c : SubBurstCoupling inner₁ inner₂ b₁ b₂) (hEnter : inner₁.EntersNode)
    (hTail : Game.SuccWithin
      (typedPushTimeoutGame (plugSystem ctx ((adaptiveRouterCtx mode C₀).plugSub inner₁)))
      Within tail) :
    Game.IndistinguishableWithin
      (typedPushGame (plugSystem ctx ((adaptiveRouterCtx mode C₀).plugSub inner₁)))
      (fun aux m => typedPushGame (plugSystem ctx ((adaptiveRouterCtx mode C₀).plugSub inner₂))
        aux (max 1 b₂ * m))
      Within tail := by
  let mid := adaptiveRouterCtx (In := In) (Out := Out) (NetQ := NetQ) (NetR := NetR)
    (View := View) mode C₀
  have hTail' : Game.SuccWithin
      (typedPushTimeoutGame (plugSystem (ctx.compose mid) inner₁)) Within tail := by
    intro m r aux hw
    have h := hTail m r aux hw
    simpa only [Game.succProbability, eval_typedPushTimeoutGame_true,
      eval_run_plugSystem_compose] using h
  have hInd := typedPush_plugSystem_indistinguishableWithin_of_entersNode
    (ctx.compose mid) c hEnter hTail'
  intro m r aux hw
  simpa only [typedPushGame, eval_exec_plugSystem_compose] using hInd m r aux hw

/-! ### Exact `(1, 3)` decomposition of `UC.AdaptiveProtocol` -/

/-- Private state of `adaptiveInnerComp`: the inner protocol state and per-party oldest-first
snapshot trace (without the `corrupted` set, which is owned by `adaptiveRouterComp`). -/
structure AdaptiveInnerState (S View : Type) (n : ℕ) : Type where
  /-- Inner protocol machine state. -/
  inner : S
  /-- Per-party oldest-first snapshot history recorded at `init` and after each inner activation. -/
  trace : Fin n → List View

/-- Unrouted inner `PushComponent` wrapping a `UC.AdaptiveProtocol` at `(κ, C₀)`. Initial
corruptions `C₀` are applied at `init`; `.corrupt i` applies `P.onCorrupt κ i` and returns the
resulting `UC.CorruptionReport` without appending to `trace`; `.report i` returns the current
`UC.CorruptionReport` without calling `P.onCorrupt`. -/
@[expose] def adaptiveInnerComp (P : UC.AdaptiveProtocol n In Out NetQ NetR View)
    (κ : ℕ) (C₀ : Finset (Fin n)) :
    PushComponent (adaptiveInnerSig n In Out NetQ NetR View) where
  State := AdaptiveInnerState (P.machine κ).State View n
  init := do
    let s₀ ← (P.machine κ).init
    let s₁ := P.applyInitialCorruptions κ C₀ s₀
    return ⟨s₁, fun i => [P.view κ i s₁]⟩
  handle inp s := match inp with
    | ⟨.party, (i, x)⟩ => do
      let y ← Machine.closeProgram (((P.machine κ).handle (.inl (i, x))).run s.inner)
      return (.emit .party y.1, ⟨y.2, fun j => s.trace j ++ [P.view κ j y.2]⟩)
    | ⟨.net, q⟩ => do
      let y ← Machine.closeProgram (((P.machine κ).handle (.inr q)).run s.inner)
      return (.emit .net y.1, ⟨y.2, fun j => s.trace j ++ [P.view κ j y.2]⟩)
    | ⟨.corrupt, i⟩ =>
      let s' := P.onCorrupt κ i s.inner
      pure (.emit .report
        { current := P.view κ i s'
          history := if P.memory = .nonErasing then some (s.trace i) else none },
        ⟨s', s.trace⟩)
    | ⟨.report, i⟩ =>
      pure (.emit .report
        { current := P.view κ i s.inner
          history := if P.memory = .nonErasing then some (s.trace i) else none }, s)

/-- Singleton `SubSystem` wrapping `adaptiveInnerComp P κ C₀`. -/
abbrev adaptiveInnerSub (P : UC.AdaptiveProtocol n In Out NetQ NetR View)
    (κ : ℕ) (C₀ : Finset (Fin n)) :
    SubSystem (adaptiveInnerSig n In Out NetQ NetR View)
      (fun _ : Unit => adaptiveInnerSig n In Out NetQ NetR View) :=
  singletonSub (adaptiveInnerComp P κ C₀)

/-- `adaptiveInnerComp` preserves `(P.machine κ)`'s sampling-call budget with zero overhead. -/
theorem isBounded_adaptiveInnerComp {P : UC.AdaptiveProtocol n In Out NetQ NetR View}
    {κ tP : ℕ} {C₀ : Finset (Fin n)} (hP : (P.machine κ).IsBounded tP) :
    (adaptiveInnerComp P κ C₀).IsBounded tP := by
  refine ⟨(hP.1.bind fun _ => .pure _ 0).mono (by simp), fun ⟨p, msg⟩ s => ?_⟩
  cases p with
  | party =>
    rcases msg with ⟨i, x⟩
    simp only [adaptiveInnerComp, bind_pure_comp, OracleComp.isCostBounded_map_iff]
    exact Machine.isQueryBounded_closeProgram (hP.2 (.inl (i, x)) s.inner)
  | net =>
    simp only [adaptiveInnerComp, bind_pure_comp, OracleComp.isCostBounded_map_iff]
    exact Machine.isQueryBounded_closeProgram (hP.2 (.inr msg) s.inner)
  | corrupt | report => exact .pure _ tP

private theorem runBurst_adaptiveInnerSub_exit
    (P : UC.AdaptiveProtocol n In Out NetQ NetR View) (κ : ℕ) (C₀ : Finset (Fin n))
    (q : AdaptiveInnerIn) (msg : (adaptiveInnerSig n In Out NetQ NetR View).inMsg q)
    (si : AdaptiveInnerState (P.machine κ).State View n) :
    ∀ r ∈ ((adaptiveInnerSub P κ C₀).runBurst 1 q msg ⟨fun _ => si, ∅⟩).eval.support,
      r.exit.isSome := by
  intro r hr
  cases q with
  | party =>
    rcases msg with ⟨i, x⟩
    supp_cases hr [SubSystem.runBurst, adaptiveInnerSub, singletonSub, SubSystem.runBurstFrom,
      adaptiveInnerComp, Finset.notMem_empty, ↓reduceIte, bind_assoc, pure_bind] with ⟨_, _, rfl⟩
    rfl
  | net =>
    supp_cases hr [SubSystem.runBurst, adaptiveInnerSub, singletonSub, SubSystem.runBurstFrom,
      adaptiveInnerComp, Finset.notMem_empty, ↓reduceIte, bind_assoc, pure_bind] with ⟨_, _, rfl⟩
    rfl
  | corrupt | report =>
    supp_cases hr [SubSystem.runBurst, adaptiveInnerSub, singletonSub, SubSystem.runBurstFrom,
      adaptiveInnerComp, Finset.notMem_empty, ↓reduceIte, pure_bind]
    rfl

private theorem couple_of_map {α β γ : Type} (p : PMF α) (f : α → β) (g : α → γ)
    {d₁ : PMF β} {d₂ : PMF γ} {R : β × γ → Prop}
    (hf : p.map f = d₁) (hg : p.map g = d₂) (hR : ∀ a, R (f a, g a)) :
    ∃ μ : PMF (β × γ), (∀ x ∈ μ.support, R x) ∧
      μ.map Prod.fst = d₁ ∧ μ.map Prod.snd = d₂ :=
  ⟨p.map fun a => (f a, g a), fun _ hx => by
      supp_cases hx with ⟨a, _, rfl⟩
      exact hR a,
    (PMF.map_comp ..).trans hf, (PMF.map_comp ..).trans hg⟩

private def mkInnerPair (mode : UC.CorruptionMode)
    (P : UC.AdaptiveProtocol n In Out NetQ NetR View) (κ : ℕ) (C₀ : Finset (Fin n))
    (s : UC.AdaptiveRouterState (P.machine κ).State View n) (pend : AdaptiveRouterPending) :
    SubCompState ((adaptiveRouterCtx mode C₀).plugSub (adaptiveInnerSub P κ C₀)).comp :=
  mkRouterSubState mode C₀ (adaptiveInnerSub P κ C₀) ⟨s.corrupted, pend⟩
    ⟨fun _ => ⟨s.inner, s.trace⟩, ∅⟩

section RouterDecompProof

variable (mode : UC.CorruptionMode) (P : UC.AdaptiveProtocol n In Out NetQ NetR View)
  (κ : ℕ) (C₀ : Finset (Fin n))

private abbrev RouterDecompRel
    (sc₁ : SubCompState (adaptiveProtoSub mode P κ C₀).comp)
    (sc₂ : SubCompState ((adaptiveRouterCtx mode C₀).plugSub (adaptiveInnerSub P κ C₀)).comp) :
    Prop :=
  sc₁.halted = ∅ ∧ sc₂.halted = ∅ ∧
    (sc₂.node (.inl ())).corrupted = (sc₁.node ()).corrupted ∧
    (sc₂.node (.inr ())).inner = (sc₁.node ()).inner ∧
    (sc₂.node (.inr ())).trace = (sc₁.node ()).trace

private abbrev RouterDecompCoupled
    (d₁ : PMF (StandaloneBurstResult (adaptiveProtoSub mode P κ C₀)))
    (d₂ : PMF (StandaloneBurstResult
      ((adaptiveRouterCtx mode C₀).plugSub (adaptiveInnerSub P κ C₀)))) : Prop :=
  ∃ μ : PMF (StandaloneBurstResult (adaptiveProtoSub mode P κ C₀) ×
      StandaloneBurstResult ((adaptiveRouterCtx mode C₀).plugSub (adaptiveInnerSub P κ C₀))),
    (∀ r ∈ μ.support, r.1.exit.isSome ∧ r.1.exit = r.2.exit ∧
      RouterDecompRel mode P κ C₀ r.1.state r.2.state) ∧
    μ.map Prod.fst = d₁ ∧ μ.map Prod.snd = d₂

private theorem couple_router_step {α : Type} (d : PMF α) (k₂ : ℕ)
    (ex : α → SubBurstExit (adaptiveProtoSig n In Out NetQ NetR View))
    (st : α → UC.AdaptiveRouterState (P.machine κ).State View n)
    {d₁ : PMF (StandaloneBurstResult (adaptiveProtoSub mode P κ C₀))}
    {d₂ : PMF (StandaloneBurstResult
      ((adaptiveRouterCtx mode C₀).plugSub (adaptiveInnerSub P κ C₀)))}
    (h₁ : d.map (fun a => ⟨1, some (ex a), ⟨fun _ => st a, ∅⟩⟩) = d₁)
    (h₂ : d.map (fun a => ⟨k₂, some (ex a), mkInnerPair mode P κ C₀ (st a) .idle⟩) = d₂) :
    RouterDecompCoupled mode P κ C₀ d₁ d₂ :=
  couple_of_map d _ _ h₁ h₂ fun _ =>
    ⟨rfl, rfl, rfl, by simp [mkInnerPair, mkRouterSubState], rfl, rfl, rfl⟩

private theorem couple_router_direct
    (p : PushProtoIn) (msg : (adaptiveProtoSig n In Out NetQ NetR View).inMsg p)
    (s : UC.AdaptiveRouterState (P.machine κ).State View n) (pend : AdaptiveRouterPending)
    (op : PushProtoOut) (omsg : (adaptiveProtoSig n In Out NetQ NetR View).outMsg op)
    (hst : adaptiveRouterStep (In := In) (Out := Out) (NetQ := NetQ) (NetR := NetR)
      (View := View) mode ⟨.outer p, msg⟩ ⟨s.corrupted, pend⟩ =
      (.emit (.outer op) omsg, ⟨s.corrupted, .idle⟩))
    {d₁ : PMF (StandaloneBurstResult (adaptiveProtoSub mode P κ C₀))}
    (h₁ : (PMF.pure ()).map (fun _ => ⟨1, some (.emit op omsg), ⟨fun _ => s, ∅⟩⟩) = d₁) :
    RouterDecompCoupled mode P κ C₀ d₁
      (((adaptiveRouterCtx mode C₀).plugSub (adaptiveInnerSub P κ C₀)).runBurst 3 p msg
        (mkInnerPair mode P κ C₀ s pend)).eval := by
  rw [show ((adaptiveRouterCtx mode C₀).plugSub (adaptiveInnerSub P κ C₀)).runBurst 3 p msg
      (mkInnerPair mode P κ C₀ s pend) = _ from
    runBurst_plugSub_router_direct mode C₀ (adaptiveInnerSub P κ C₀) 2 p msg
      ⟨s.corrupted, pend⟩ ⟨s.corrupted, .idle⟩ _ op omsg hst]
  exact couple_router_step mode P κ C₀ (PMF.pure ()) 1 (fun _ => .emit op omsg) (fun _ => s)
    h₁ (by simp [mkInnerPair])

private theorem couple_router_fwd {α : Type}
    (p : PushProtoIn) (msg : (adaptiveProtoSig n In Out NetQ NetR View).inMsg p)
    (s : UC.AdaptiveRouterState (P.machine κ).State View n) (pend : AdaptiveRouterPending)
    (q : AdaptiveInnerIn) (qmsg : (adaptiveInnerSig n In Out NetQ NetR View).inMsg q)
    (rs' : AdaptiveRouterNodeState n)
    (hst : adaptiveRouterStep (In := In) (Out := Out) (NetQ := NetQ) (NetR := NetR)
      (View := View) mode ⟨.outer p, msg⟩ ⟨s.corrupted, pend⟩ = (.emit (.inner q) qmsg, rs'))
    (m : ProbComp α) (oq : AdaptiveInnerOut)
    (mkO : α → (adaptiveInnerSig n In Out NetQ NetR View).outMsg oq)
    (mkS : α → AdaptiveInnerState (P.machine κ).State View n)
    (hH : (adaptiveInnerComp P κ C₀).handle ⟨q, qmsg⟩ ⟨s.inner, s.trace⟩ =
      m >>= fun a => pure (.emit oq (mkO a), mkS a))
    {d₁ : PMF (StandaloneBurstResult (adaptiveProtoSub mode P κ C₀))}
    (h₁ : m.eval.map (fun a => ⟨1, some (routerReplyExit rs' oq (mkO a)),
      ⟨fun _ => ⟨(mkS a).inner, rs'.corrupted, (mkS a).trace⟩, ∅⟩⟩) = d₁) :
    RouterDecompCoupled mode P κ C₀ d₁
      (((adaptiveRouterCtx mode C₀).plugSub (adaptiveInnerSub P κ C₀)).runBurst 3 p msg
        (mkInnerPair mode P κ C₀ s pend)).eval := by
  have hfwd := runBurst_plugSub_router_forward mode C₀ (adaptiveInnerSub P κ C₀) 1 p msg
    ⟨s.corrupted, pend⟩ rs' ⟨fun _ => ⟨s.inner, s.trace⟩, ∅⟩ q qmsg hst
    (runBurst_adaptiveInnerSub_exit P κ C₀ q qmsg _)
  refine couple_router_step mode P κ C₀ m.eval 3
    (fun a => routerReplyExit rs' oq (mkO a))
    (fun a => ⟨(mkS a).inner, rs'.corrupted, (mkS a).trace⟩) h₁ ?_
  have hb := runBurst_singletonSub_emit (adaptiveInnerComp P κ C₀) q qmsg
    (fun _ => ⟨s.inner, s.trace⟩) m oq mkO mkS hH
  refine Eq.trans ?_ (congrArg ProbComp.eval hfwd).symm
  dsimp only [adaptiveInnerSub]
  rw [hb, Functor.map_map, ProbComp.eval_map]
  rfl

private theorem runBurst_adaptiveProtoSub_eq
    (p : PushProtoIn) (msg : (adaptiveProtoSig n In Out NetQ NetR View).inMsg p)
    (n₁ : (u : Unit) → ((adaptiveProtoSub mode P κ C₀).comp u).State) :
    (adaptiveProtoSub mode P κ C₀).runBurst 1 p msg ⟨n₁, ∅⟩ =
      match p, msg with
      | .partyQuery, pq =>
        (fun y => ⟨1, some (.emit .partyReply (AdaptivePartyR.ofSpec pq y.1)),
          ⟨fun _ => y.2, ∅⟩⟩) <$>
          Machine.closeProgram (((UC.adaptiveRouter mode P κ C₀).handle (.inl pq)).run (n₁ ()))
      | .netQuery, nq =>
        (fun y => ⟨1, some (.emit .netReply y.1), ⟨fun _ => y.2, ∅⟩⟩) <$>
          Machine.closeProgram
            (((UC.adaptiveRouter mode P κ C₀).handle (.inr nq)).run (n₁ ())) := by
  cases p with
  | partyQuery =>
    exact runBurst_singletonSub_emit (adaptiveProtoComp mode P κ C₀) .partyQuery msg n₁ _
      .partyReply (fun y => AdaptivePartyR.ofSpec msg y.1) Prod.snd rfl
  | netQuery =>
    exact runBurst_singletonSub_emit (adaptiveProtoComp mode P κ C₀) .netQuery msg n₁ _
      .netReply Prod.fst Prod.snd rfl

private theorem routerDecomp_init_coupling :
    ∃ μ₀ : PMF (SubCompState (adaptiveProtoSub mode P κ C₀).comp ×
        SubCompState ((adaptiveRouterCtx mode C₀).plugSub (adaptiveInnerSub P κ C₀)).comp),
      (∀ q ∈ μ₀.support, RouterDecompRel mode P κ C₀ q.1 q.2) ∧
      μ₀.map Prod.fst = (adaptiveProtoSub mode P κ C₀).initState.eval ∧
      μ₀.map Prod.snd =
        ((adaptiveRouterCtx mode C₀).plugSub (adaptiveInnerSub P κ C₀)).initState.eval := by
  let mkS := fun s₀ : (P.machine κ).State =>
    let s₁ := P.applyInitialCorruptions κ C₀ s₀
    (⟨s₁, C₀, fun i => [P.view κ i s₁]⟩ : UC.AdaptiveRouterState _ View n)
  refine couple_of_map (P.machine κ).init.eval
    (fun s₀ => (⟨fun _ => mkS s₀, ∅⟩ : SubCompState (adaptiveProtoSub mode P κ C₀).comp))
    (fun s₀ => mkInnerPair mode P κ C₀ (mkS s₀) .idle) ?_ ?_
    (fun _ => ⟨rfl, by simp [mkInnerPair, mkRouterSubState], rfl, rfl, rfl⟩)
  · dsimp only [adaptiveProtoSub]
    rw [eval_initState_singletonSub]
    simp [mkS, adaptiveProtoComp, adaptiveClosedProtoComp, UC.adaptiveRouter, pmf_norm,
      Function.comp_def]
  · rw [eval_initState_plugSub_unit]
    dsimp only [adaptiveInnerSub]
    rw [eval_initState_singletonSub]
    simp only [mkS, mkInnerPair, adaptiveRouterCtx, adaptiveRouterComp, PushComponent.ofPure,
      adaptiveInnerComp, mkRouterSubState, Finset.map_empty, pmf_norm]
    rfl

private theorem routerDecomp_burst_match
    {sc₁ : SubCompState (adaptiveProtoSub mode P κ C₀).comp}
    {sc₂ : SubCompState ((adaptiveRouterCtx mode C₀).plugSub (adaptiveInnerSub P κ C₀)).comp}
    (h : RouterDecompRel mode P κ C₀ sc₁ sc₂) (p : PushProtoIn)
    (msg : (adaptiveProtoSig n In Out NetQ NetR View).inMsg p) :
    RouterDecompCoupled mode P κ C₀
      ((adaptiveProtoSub mode P κ C₀).runBurst 1 p msg sc₁).eval
      (((adaptiveRouterCtx mode C₀).plugSub (adaptiveInnerSub P κ C₀)).runBurst 3 p msg
        sc₂).eval := by
  rcases sc₁ with ⟨n₁, h₁⟩
  rcases h with ⟨hh₁, hh₂, hC, hIn, hTr⟩
  dsimp only at hh₁ hh₂ hC hIn hTr
  subst hh₁
  have hsc₂ : sc₂ = mkInnerPair mode P κ C₀ (n₁ ()) (sc₂.node (.inl ())).pending := by
    refine congrArg₂ SubCompState.mk (funext fun x => ?_) (by simp [hh₂])
    rcases x with ⟨⟩ | ⟨⟩
    · exact congrArg (fun c => AdaptiveRouterNodeState.mk c _) hC
    · exact congrArg₂ AdaptiveInnerState.mk hIn hTr
  rw [hsc₂, runBurst_adaptiveProtoSub_eq]
  set s := n₁ ()
  set pend := (sc₂.node (.inl ())).pending
  cases p with
  | partyQuery =>
    rcases msg with ⟨i, x⟩ | _
    · by_cases hi : i ∈ s.corrupted
      · exact couple_router_direct mode P κ C₀ _ _ s pend .partyReply (.party none)
          (by simp [adaptiveRouterStep, hi])
          (by simp [UC.adaptiveRouter, StateT.run, AdaptivePartyR.ofSpec, hi])
      · exact couple_router_fwd mode P κ C₀ _ _ s pend .party (i, x) ⟨s.corrupted, .envParty⟩
          (by simp [adaptiveRouterStep, hi]) _ .party Prod.fst _ rfl
          (by simp [UC.adaptiveRouter, UC.AdaptiveProtocol.recordSnapshot, routerReplyExit,
            StateT.run, AdaptivePartyR.ofSpec, hi, pmf_norm])
    · exact couple_router_direct mode P κ C₀ _ _ s pend .partyReply (.status s.corrupted) rfl
        (by simp [UC.adaptiveRouter, StateT.run, AdaptivePartyR.ofSpec])
  | netQuery =>
    rcases msg with ⟨i, x⟩ | i | q
    · by_cases hi : i ∈ s.corrupted
      · exact couple_router_fwd mode P κ C₀ _ _ s pend .party (i, x) ⟨s.corrupted, .advParty⟩
          (by simp [adaptiveRouterStep, hi]) _ .party Prod.fst _ rfl
          (by simp [UC.adaptiveRouter, UC.AdaptiveProtocol.recordSnapshot, routerReplyExit,
            StateT.run, hi, pmf_norm])
      · exact couple_router_direct mode P κ C₀ _ _ s pend .netReply (.party none)
          (by simp [adaptiveRouterStep, hi]) (by simp [UC.adaptiveRouter, StateT.run, hi])
    · by_cases hi : i ∈ s.corrupted
      · exact couple_router_fwd mode P κ C₀ _ _ s pend .report i ⟨s.corrupted, .advCorrupt⟩
          (by simp [adaptiveRouterStep, hi]) (pure ()) .report
          (fun _ => P.corruptionReport κ i s) (fun _ => ⟨s.inner, s.trace⟩)
          (by simp [adaptiveInnerComp, UC.AdaptiveProtocol.corruptionReport])
          (by cases mode <;> simp only [UC.adaptiveRouter, routerReplyExit, StateT.run, hi,
            ↓reduceIte, Machine.closeProgram_pure, map_pure, ProbComp.eval_pure, PMF.pure_map] <;>
            rfl)
      · cases mode with
        | static =>
          exact couple_router_direct .static P κ C₀ _ _ s pend .netReply (.corrupt none)
            (by simp [adaptiveRouterStep, hi]) (by simp [UC.adaptiveRouter, StateT.run, hi])
        | adaptive =>
          let s' : UC.AdaptiveRouterState (P.machine κ).State View n :=
            ⟨P.onCorrupt κ i s.inner, insert i s.corrupted, s.trace⟩
          exact couple_router_fwd .adaptive P κ C₀ _ _ s pend .corrupt i
            ⟨insert i s.corrupted, .advCorrupt⟩ (by simp [adaptiveRouterStep, hi])
            (pure ()) .report (fun _ => P.corruptionReport κ i s')
            (fun _ => ⟨s'.inner, s'.trace⟩)
            (by simp [s', adaptiveInnerComp, UC.AdaptiveProtocol.corruptionReport])
            (by simp [s', UC.adaptiveRouter, routerReplyExit, StateT.run, hi])
    · exact couple_router_fwd mode P κ C₀ _ _ s pend .net q ⟨s.corrupted, .advNet⟩ rfl
        _ .net Prod.fst _ rfl
        (by simp [UC.adaptiveRouter, UC.AdaptiveProtocol.recordSnapshot, routerReplyExit,
          StateT.run, pmf_norm])

end RouterDecompProof

/-- **Exact `(1, 3)` modular router decomposition**: couples the monolithic
`adaptiveProtoSub mode P κ C₀` (1 step per burst) with the two-node
`(adaptiveRouterCtx mode C₀).plugSub (adaptiveInnerSub P κ C₀)` (at most 3 steps per burst). -/
@[expose] def subBurstCouplingAdaptiveRouter
    (mode : UC.CorruptionMode) (P : UC.AdaptiveProtocol n In Out NetQ NetR View)
    (κ : ℕ) (C₀ : Finset (Fin n)) :
    SubBurstCoupling (adaptiveProtoSub mode P κ C₀)
      ((adaptiveRouterCtx mode C₀).plugSub (adaptiveInnerSub P κ C₀)) 1 3 where
  Rel sc₁ sc₂ :=
    sc₁.halted = ∅ ∧ sc₂.halted = ∅ ∧
      (sc₂.node (.inl ())).corrupted = (sc₁.node ()).corrupted ∧
      (sc₂.node (.inr ())).inner = (sc₁.node ()).inner ∧
      (sc₂.node (.inr ())).trace = (sc₁.node ()).trace
  init_coupling := by exact routerDecomp_init_coupling mode P κ C₀
  burst_match := by exact fun h p msg => routerDecomp_burst_match mode P κ C₀ h p msg

/-- **Factor-`3` `StepBurstSim` for modular adaptive routing**: in any `AmbientContext ctx`,
plugging the monolithic `adaptiveProtoSub mode P κ C₀` simulates plugging the two-node
`(adaptiveRouterCtx mode C₀).plugSub (adaptiveInnerSub P κ C₀)` with burst factor `3`. -/
@[expose] def stepBurstSimPlugSystemAdaptiveRouter {OutNode : Type} [DecidableEq OutNode]
    {envSig : PortSig} {outSig : OutNode → PortSig}
    (ctx : AmbientContext envSig outSig (adaptiveProtoSig n In Out NetQ NetR View))
    (mode : UC.CorruptionMode) (P : UC.AdaptiveProtocol n In Out NetQ NetR View)
    (κ : ℕ) (C₀ : Finset (Fin n)) :
    StepBurstSim (plugSystem ctx (adaptiveProtoSub mode P κ C₀))
      (plugSystem ctx ((adaptiveRouterCtx mode C₀).plugSub (adaptiveInnerSub P κ C₀))) 3 :=
  stepBurstSimPlugSystemOfOne ctx (subBurstCouplingAdaptiveRouter mode P κ C₀)
    (singletonSub_entersNode _) (adaptiveRouterCtx_plugSub_entersNode mode C₀ _)

/-- Coupled initial-state witness for `stepBurstSimPlugSystemAdaptiveRouter`. -/
theorem exists_init_coupling_plugSystem_adaptiveRouter {OutNode : Type}
    [DecidableEq OutNode] [FinEnum OutNode]
    {envSig : PortSig} {outSig : OutNode → PortSig}
    (ctx : AmbientContext envSig outSig (adaptiveProtoSig n In Out NetQ NetR View))
    (mode : UC.CorruptionMode) (P : UC.AdaptiveProtocol n In Out NetQ NetR View)
    (κ : ℕ) (C₀ : Finset (Fin n)) (aux : List Bool) :
    ∃ μ₀ : PMF (SystemState (plugSystem ctx (adaptiveProtoSub mode P κ C₀)) ×
        SystemState (plugSystem ctx
          ((adaptiveRouterCtx mode C₀).plugSub (adaptiveInnerSub P κ C₀)))),
      (∀ st ∈ μ₀.support, (stepBurstSimPlugSystemAdaptiveRouter ctx mode P κ C₀).Rel
        (SchedulerState.initial aux, st.1) (SchedulerState.initial aux, st.2)) ∧
      μ₀.map Prod.fst = (initSystem (plugSystem ctx (adaptiveProtoSub mode P κ C₀))).eval ∧
      μ₀.map Prod.snd = (initSystem (plugSystem ctx
        ((adaptiveRouterCtx mode C₀).plugSub (adaptiveInnerSub P κ C₀)))).eval :=
  exists_init_coupling_plugSystem_of_one ctx (subBurstCouplingAdaptiveRouter mode P κ C₀)
    (singletonSub_entersNode _) (adaptiveRouterCtx_plugSub_entersNode mode C₀ _) aux

/-- **Exact `UC.adaptiveExec` equivalence for the modularly routed plugged system**: once
`3 * ucPullBridgeFuel bZ tA ≤ fuel`, running the separated router-and-inner subsystem inside
`protoHoleCtx` yields the exact same `Option Bool` distribution as
`(UC.adaptiveExec mode P A Z κ z).eval.map some`. -/
theorem eval_run_plugSystem_adaptiveRouter_eq_adaptiveExec {AdvQ AdvR : Type}
    (mode : UC.CorruptionMode) (P : UC.AdaptiveProtocol n In Out NetQ NetR View)
    (A : UC.AdaptiveAdversary n In Out NetQ NetR View AdvQ AdvR)
    (Z : UC.AdaptiveEnvironment n In Out AdvQ AdvR)
    (κ : ℕ) (z : List Bool) {bZ tA fuel : ℕ}
    (hZ : ProbOracleComp.IsQueryBounded (Z κ z) bZ)
    (hA : ∀ q s, ProbOracleComp.IsQueryBounded (((A.machine κ).handle q).run s) tA)
    (hfuel : 3 * ucPullBridgeFuel bZ tA ≤ fuel) :
    (run (plugSystem (protoHoleCtx (adaptiveAdvComp A κ) (adaptiveEnvComp Z κ))
        ((adaptiveRouterCtx mode (A.initial κ)).plugSub (adaptiveInnerSub P κ (A.initial κ))))
      z fuel).eval = (UC.adaptiveExec mode P A Z κ z).eval.map some := by
  let ctx := protoHoleCtx (adaptiveAdvComp A κ) (adaptiveEnvComp Z κ)
  have h1 : (run (plugSystem ctx (adaptiveProtoSub mode P κ (A.initial κ))) z
      (ucPullBridgeFuel bZ tA)).eval = (UC.adaptiveExec mode P A Z κ z).eval.map some := by
    rw [← eval_run_execSystem_eq_plug_proto]
    exact eval_run_adaptiveTypedPushSystem mode P A Z κ z hZ hA le_rfl
  have hnone : (run (plugSystem ctx (adaptiveProtoSub mode P κ (A.initial κ))) z
      (ucPullBridgeFuel bZ tA)).eval none = 0 := by
    rw [h1, PMF.map_apply]
    simp
  exact (eval_run_eq_of_burstSim_none_eq_zero
    (stepBurstSimPlugSystemAdaptiveRouter ctx mode P κ (A.initial κ)).toBurstSim z
    (exists_init_coupling_plugSystem_adaptiveRouter ctx mode P κ (A.initial κ) z)
    hnone hfuel).trans h1

/-- **Sharpness of burst budget `3` in `subBurstCouplingAdaptiveRouter`**: on any honest-party
query `i ∉ (sc.node (.inl ())).corrupted` from an unhalted state, the two-node routed subsystem
fails to exit (`r.exit = none`) on every supported path at burst budget `2`. -/
theorem adaptiveRouter_runBurst_two_exit_none
    (mode : UC.CorruptionMode) (P : UC.AdaptiveProtocol n In Out NetQ NetR View)
    (κ : ℕ) (C₀ : Finset (Fin n))
    (sc : SubCompState ((adaptiveRouterCtx mode C₀).plugSub (adaptiveInnerSub P κ C₀)).comp)
    (hh : sc.halted = ∅) {i : Fin n} (hi : i ∉ (sc.node (.inl ())).corrupted) (x : In)
    {r : StandaloneBurstResult ((adaptiveRouterCtx mode C₀).plugSub (adaptiveInnerSub P κ C₀))}
    (hr : r ∈ (((adaptiveRouterCtx mode C₀).plugSub (adaptiveInnerSub P κ C₀)).runBurst
      2 .partyQuery (.party i x) sc).eval.support) :
    r.exit = none := by
  let sub := (adaptiveRouterCtx mode C₀).plugSub (adaptiveInnerSub P κ C₀)
  let rs' : AdaptiveRouterNodeState n := ⟨(sc.node (.inl ())).corrupted, .envParty⟩
  let sc₁ : SubCompState sub.comp := ⟨Function.update sc.node (.inl ()) rs', ∅⟩
  have h1 : sub.runBurst 2 .partyQuery (.party i x) sc =
      (sub.runBurstFrom 1 ⟨.inr (), ⟨.party, (i, x)⟩⟩ sc₁) >>= fun res =>
        pure ⟨res.steps + 1, res.exit, res.state⟩ := by
    have hst : adaptiveRouterStep (In := In) (Out := Out) (NetQ := NetQ) (NetR := NetR)
        (View := View) mode ⟨.outer .partyQuery, .party i x⟩ (sc.node (.inl ())) =
        (.emit (.inner .party) (i, x), rs') := by
      simp only [adaptiveRouterStep, hi, ↓reduceIte, rs']
    change sub.runBurstFrom (1 + 1) ⟨.inl (), ⟨.outer .partyQuery, .party i x⟩⟩ sc = _
    rw [SubSystem.runBurstFrom]
    simp only [hh, Finset.notMem_empty, ↓reduceIte]
    change (pure (adaptiveRouterStep mode ⟨.outer .partyQuery, .party i x⟩
      (sc.node (.inl ()))) >>= _) = _
    rw [hst]
    exact pure_bind (m := ProbComp) _ _
  let mk₂ : Option Out × (P.machine κ).State → SubCompState sub.comp := fun y =>
    ⟨Function.update sc₁.node (.inr ())
      ⟨y.2, fun j => (sc₁.node (.inr ())).trace j ++ [P.view κ j y.2]⟩, ∅⟩
  have h2 : sub.runBurstFrom 1 ⟨.inr (), ⟨.party, (i, x)⟩⟩ sc₁ =
      Machine.closeProgram (((P.machine κ).handle (.inl (i, x))).run (sc₁.node (.inr ())).inner) >>=
        fun y => pure ⟨1, none, mk₂ y⟩ := by
    rw [SubSystem.runBurstFrom]
    simp only [sc₁, Finset.notMem_empty, ↓reduceIte]
    refine (bind_assoc ..).trans (bind_congr fun y => (pure_bind ..).trans ?_)
    dsimp only [sub, SubContext.plugSub, adaptiveRouterCtx, adaptiveInnerSub, singletonSub,
      plugSubDest]
    rw [SubSystem.runBurstFrom, pure_bind]
    rfl
  change r ∈ (sub.runBurst 2 .partyQuery (.party i x) sc).eval.support at hr
  rw [h1, h2, bind_assoc] at hr
  simp only [pure_bind] at hr
  supp_cases hr with ⟨_, _, rfl⟩
  rfl

end RouterBurst

/-! ### Closed non-vacuity and boundary witnesses -/

private def unitAdaptProto : UC.AdaptiveProtocol 1 Unit Unit Unit Unit Unit where
  machine _ := { State := Unit, init := pure (), handle := fun
    | .inl _, _ => pure (none, ()) | .inr _, _ => pure ((), ()) }
  view _ _ _ := ()
  onCorrupt _ _ s := s
  memory := .erasing

/-- Witness 1: `adaptiveRouterCtx` fails to exit at budget `2` and exits at budget `3` on an honest
party query. -/
private example :
    let sub := (adaptiveRouterCtx .adaptive (∅ : Finset (Fin 1))).plugSub
      (adaptiveInnerSub unitAdaptProto 0 ∅)
    let sc := mkRouterSubState .adaptive (∅ : Finset (Fin 1)) (adaptiveInnerSub unitAdaptProto 0 ∅)
      ⟨∅, .idle⟩ ⟨fun _ => ⟨(), fun _ => [()]⟩, ∅⟩
    (∀ r ∈ (sub.runBurst 2 .partyQuery (.party 0 ()) sc).eval.support, r.exit = none) ∧
      ∀ r ∈ (sub.runBurst 3 .partyQuery (.party 0 ()) sc).eval.support,
        r.exit = some (.emit .partyReply (.party none)) := by
  intro sub sc
  refine ⟨fun r hr => adaptiveRouter_runBurst_two_exit_none .adaptive unitAdaptProto 0 ∅ sc rfl
      (by simp [sc, mkRouterSubState]) () hr, fun r hr => ?_⟩
  rw [show sub.runBurst 3 .partyQuery (.party 0 ()) sc = _ from
    runBurst_plugSub_router_forward .adaptive ∅ (adaptiveInnerSub unitAdaptProto 0 ∅) 1
      .partyQuery (.party 0 ()) ⟨∅, .idle⟩ ⟨∅, .envParty⟩ _ .party (0, ()) rfl
      (runBurst_adaptiveInnerSub_exit unitAdaptProto 0 ∅ _ _ _)] at hr
  have hb := runBurst_singletonSub_emit (adaptiveInnerComp unitAdaptProto 0 ∅) .party (0, ())
    (fun _ => ⟨(), fun _ => [()]⟩) (pure (none, ())) .party Prod.fst
    (fun _ => ⟨(), fun _ => [(), ()]⟩) (by simp [adaptiveInnerComp, unitAdaptProto, StateT.run])
  dsimp only [adaptiveInnerSub] at hr
  rw [hb, Functor.map_map, map_pure, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hr
  exact congrArg StandaloneBurstResult.exit hr

/-- Witness 2: at fuel `3 * ucPullBridgeFuel 1 1 = 15`, the modularly routed system accepts a fresh
corruption in `.adaptive` mode (`some true`) and rejects it in `.static` mode (`some false`). -/
private example :
    let A : UC.AdaptiveAdversary 1 Unit Unit Unit Unit Unit Unit Bool :=
      { initial := fun _ => ∅, machine := fun _ =>
          { State := Unit, init := pure (), handle := fun _ _ => do
              let r ← ProbOracleComp.query (UC.AdaptiveNetQ.corrupt 0)
              pure (match r with | .corrupt (some _) => true | _ => false, ()) } }
    let Z : UC.AdaptiveEnvironment 1 Unit Unit Unit Bool :=
      fun _ _ => ProbOracleComp.query (Sum.inr ())
    let runM (m : UC.CorruptionMode) := (run (plugSystem
      (protoHoleCtx (adaptiveAdvComp A 0) (adaptiveEnvComp Z 0))
      ((adaptiveRouterCtx m ∅).plugSub (adaptiveInnerSub unitAdaptProto 0 ∅))) [] 15).eval
    runM .adaptive = PMF.pure (some true) ∧ runM .static = PMF.pure (some false) := by
  intro A Z runM
  have hA : ∀ q s, ProbOracleComp.IsQueryBounded (((A.machine 0).handle q).run s) 1 := fun _ _ =>
    ((ProbOracleComp.IsQueryBounded.query _).bind fun _ => .pure _ 0).mono (by simp)
  constructor <;> dsimp only [runM] <;>
    rw [eval_run_plugSystem_adaptiveRouter_eq_adaptiveExec _ unitAdaptProto A Z 0 []
      (ProbOracleComp.IsQueryBounded.query _) hA (by decide)] <;>
    uc_norm [UC.adaptiveExec, UC.adaptiveExecMachine, UC.liftAdaptiveAdversary, Machine.run,
      Machine.link, Machine.comp, Machine.liftRight, UC.adaptiveRouter,
      UC.AdaptiveProtocol.applyInitialCorruptions, unitAdaptProto, A, Z, StateT.run,
      Finset.notMem_empty, ↓reduceIte]

end Cslib.Crypto.Protocols.UC.TypedPush
