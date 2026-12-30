/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.JointState
public import CslibFrontier.Crypto.Protocols.UC.TypedPush.JointState.PortRouter
public import CslibFrontier.Crypto.Protocols.UC.TypedPush.SubBurstSim
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators
import CslibFrontier.Languages.Probabilistic.Oracle.Vector
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.SuppCases

/-!
# Push-Semantics Multi-Session Definitions, Routers, and Burst Couplings

This module provides the core definitions, sampling-call budgets, per-session isolation,
multiplexing/demultiplexing `SubContext` router instantiations, and `SubBurstCoupling` /
`StepBurstSim` witnesses for push-semantics joint-state multiplexing in `UC.TypedPush`.
The generic stateless bidirectional router `portRouterContext`, its unconditional round-trip
cancellation, and its 3-step outer burst-exit and absorbed-budget bounds live in (and are publicly
re-exported from) `CslibFrontier/Crypto/Protocols/UC/TypedPush/JointState/PortRouter.lean`.
Execution equivalences, factor-`1` composition, pull-to-push bridges, and inline witnesses live in
`CslibFrontier/Crypto/Protocols/UC/TypedPush/JointState.lean`.

All declarations are independent library-original infrastructure motivated by [CanettiRabin2003]
(§3) and [Canetti2020] (§3.1.2, single-token activation), in `UC.TypedPush`'s statistical,
unbounded-local-computation, call-bounded, finite-fuel, single-token push runtime (not PPT ITM JUC;
no Turing-machine, Word-RAM, PPT, import-token, or adaptive-corruption claims). Because each
`PushComponent` activation emits on at most one port, `pushMultiSession` tags outgoing emissions
with `SessionMsg` and sends no automatic simultaneous `ssid` notification to the adversary;
per-session `PushOutcome.halt` is recorded in `PushSessionState.halted` and returns
`PushOutcome.yield` so sibling sub-sessions stay live.

## Main definitions

* `Cslib.Crypto.Protocols.UC.TypedPush.SessionPort`,
  `Cslib.Crypto.Protocols.UC.TypedPush.SessionMsg`: named session-indexed port labels and
  session-tagged wire payloads.
* `Cslib.Crypto.Protocols.UC.TypedPush.multiPortSig`,
  `Cslib.Crypto.Protocols.UC.TypedPush.jointPortSig`,
  `Cslib.Crypto.Protocols.UC.TypedPush.muxInputEquiv`,
  `Cslib.Crypto.Protocols.UC.TypedPush.muxOutputEquiv`: per-session port signature, shared tagged
  port signature, and exact input and output routing bijections.
* `Cslib.Crypto.Protocols.UC.TypedPush.PushSessionState`,
  `Cslib.Crypto.Protocols.UC.TypedPush.pushMultiSession`,
  `Cslib.Crypto.Protocols.UC.TypedPush.pushMultiSessionEager`: per-session state with halted set,
  lazy first-touch push-semantics `F̂`, and eager finite-index push-semantics `F̂`.
* `Cslib.Crypto.Protocols.UC.TypedPush.singleSubSystem`,
  `Cslib.Crypto.Protocols.UC.TypedPush.parSessionSubSystem`: single-node subsystem wrapper and
  independent `I`-node parallel-session subsystem.
* `Cslib.Crypto.Protocols.UC.TypedPush.pushJointMux`,
  `Cslib.Crypto.Protocols.UC.TypedPush.pushJointDemux`: multiplexing and demultiplexing
  instantiations of `portRouterContext`.
* `Cslib.Crypto.Protocols.UC.TypedPush.ucMultiSessionInputEquiv`,
  `Cslib.Crypto.Protocols.UC.TypedPush.ucUntagJointProto`: bijective input translation and
  output-tag-dropping adapter matching `UC.IdealFunctionality.multiSession`'s pull interface.
* `Cslib.Crypto.Protocols.UC.TypedPush.SubBurstCoupling.portRouter`,
  `Cslib.Crypto.Protocols.UC.TypedPush.SubBurstCoupling.pushMultiSession`,
  `Cslib.Crypto.Protocols.UC.TypedPush.subBurstCouplingParToMux`,
  `Cslib.Crypto.Protocols.UC.TypedPush.subBurstCouplingEagerToDemux`,
  `Cslib.Crypto.Protocols.UC.TypedPush.stepBurstSimParToMux`,
  `Cslib.Crypto.Protocols.UC.TypedPush.stepBurstSimEagerToDemux`,
  `Cslib.Crypto.Protocols.UC.TypedPush.stepBurstSimParOfJointCoupling`: standalone burst couplings
  and step-backed `StepBurstSim` constructors across `portRouterContext`, `pushMultiSession`,
  `pushJointMux`, and `pushJointDemux`.

## Main results

* `Cslib.Crypto.Protocols.UC.TypedPush.isBounded_pushMultiSession`,
  `Cslib.Crypto.Protocols.UC.TypedPush.isBounded_pushMultiSessionEager`,
  `Cslib.Crypto.Protocols.UC.TypedPush.support_pushMultiSession_handle_isolation`: sampling-call
  budgets (`2 * t` independent of `I` for lazy, `FinEnum.card I * t` for eager) and per-session
  tag, state, and halt isolation.

## Interface lemmas

* `Cslib.Crypto.Protocols.UC.TypedPush.eval_initState_singleSubSystem`: `initState` unfolding for
  `singleSubSystem`.
* `Cslib.Crypto.Protocols.UC.TypedPush.exists_init_coupling_parToMux`,
  `Cslib.Crypto.Protocols.UC.TypedPush.exists_init_coupling_eagerToDemux`,
  `Cslib.Crypto.Protocols.UC.TypedPush.exists_init_coupling_parOfJointCoupling`: initial-state
  couplings matching the three `StepBurstSim` constructors.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], §3.1.2 (single-token activation).
* [R. Canetti and T. Rabin, *Universal Composition with Joint State*][CanettiRabin2003], CRYPTO
  2003, LNCS 2729, §3 (background motivation only).
-/

public section

namespace Cslib.Crypto.Protocols.UC.TypedPush

open Cslib.Probability

/-! ### Section 1: Session-indexed and session-tagged port signatures -/

/-- Static local port label indexed by a sub-session identifier `ssid : I` and an underlying port
`port : P`. -/
structure SessionPort (I P : Type) : Type where
  /-- Sub-session identifier selecting one session's local port. -/
  ssid : I
  /-- Underlying single-session local port label. -/
  port : P
  deriving DecidableEq, Repr

/-- Wire payload tagged with a sub-session identifier `ssid : I` on a shared joint-state port. -/
structure SessionMsg (I M : Type) : Type where
  /-- Sub-session identifier carried by the message. -/
  ssid : I
  /-- Underlying single-session message payload. -/
  payload : M
  deriving DecidableEq, Repr

/-- Per-session port signature replicating every input and output port of `sig` once per `ssid : I`
with untagged payloads. Satisfies `(multiPortSig I sig).dual = multiPortSig I sig.dual`
definitionally. -/
@[expose] def multiPortSig (I : Type) (sig : PortSig) : PortSig :=
  { InPort := SessionPort I sig.InPort, inMsg := fun p => sig.inMsg p.port
    OutPort := SessionPort I sig.OutPort, outMsg := fun q => sig.outMsg q.port }

/-- Shared single-instance port signature keeping the port names of `sig` while tagging every input
and output payload with `SessionMsg I`. Satisfies
`(jointPortSig I sig).dual = jointPortSig I sig.dual` definitionally. -/
@[expose] def jointPortSig (I : Type) (sig : PortSig) : PortSig :=
  { InPort := sig.InPort, inMsg := fun p => SessionMsg I (sig.inMsg p)
    OutPort := sig.OutPort, outMsg := fun q => SessionMsg I (sig.outMsg q) }

/-- Exact bijection between per-session-port inputs (`multiPortSig I sig`) and session-tagged
shared-port inputs (`jointPortSig I sig`). -/
@[expose] def muxInputEquiv (I : Type) (sig : PortSig) :
    PortInput (multiPortSig I sig) ≃ PortInput (jointPortSig I sig) where
  toFun | ⟨⟨ssid, p⟩, m⟩ => ⟨p, ⟨ssid, m⟩⟩
  invFun | ⟨p, ⟨ssid, m⟩⟩ => ⟨⟨ssid, p⟩, m⟩
  left_inv | ⟨⟨_, _⟩, _⟩ => rfl
  right_inv | ⟨_, ⟨_, _⟩⟩ => rfl

/-- Exact bijection on typed output emissions between `(multiPortSig I sig).dual` and
`(jointPortSig I sig).dual`, defined directly as `muxInputEquiv I sig.dual`. -/
@[expose] def muxOutputEquiv (I : Type) (sig : PortSig) :
    PortInput (multiPortSig I sig).dual ≃ PortInput (jointPortSig I sig).dual :=
  muxInputEquiv I sig.dual

/-! ### Section 2: Push-semantics multi-session functionalities and routers -/

/-- Per-session state table paired with the finite set of halted sub-sessions (`S := Option F.State`
for lazy `pushMultiSession`, `S := F.State` for eager `pushMultiSessionEager`). -/
structure PushSessionState (I S : Type) : Type where
  /-- Per-session private state table. -/
  sessions : I → S
  /-- Sub-sessions that have returned `PushOutcome.halt`. -/
  halted : Finset I

/-- Lazy first-touch push-semantics multi-session extension `F̂` of `F` over any `[DecidableEq I]`.
Reuses `UC.lazySessionStep` to initialize copy `ssid` via `F.init` on its first activation, tags
every outgoing emission with `ssid`, and isolates per-session `PushOutcome.halt` inside `halted`
(returning `PushOutcome.yield` so sibling sub-sessions remain live). Unlike [CanettiRabin2003], §3,
each activation emits on at most one port and sends no automatic `ssid` notification to the
adversary. -/
@[expose] def pushMultiSession (I : Type) [DecidableEq I] {sig : PortSig}
    (F : PushComponent sig) : PushComponent (jointPortSig I sig) where
  State := PushSessionState I (Option F.State)
  init := pure ⟨fun _ => none, ∅⟩
  handle := fun ⟨p, msg⟩ s =>
    if msg.ssid ∈ s.halted then pure (.yield, s) else do
      let (out, sessions') ← UC.lazySessionStep F.init (F.handle ⟨p, msg.payload⟩)
        msg.ssid s.sessions id
      return match out with
        | .emit q m => (.emit q ⟨msg.ssid, m⟩, ⟨sessions', s.halted⟩)
        | .yield => (.yield, ⟨sessions', s.halted⟩)
        | .halt => (.yield, ⟨sessions', insert msg.ssid s.halted⟩)

/-- Eager finite-index push-semantics multi-session extension of `F` over `[FinEnum I]`: samples
every sub-session's initial state independently in `init` and otherwise matches `pushMultiSession`.
Serves as the state-relational bridge target for `SubBurstCoupling` and `StepBurstSim`. -/
@[expose] def pushMultiSessionEager (I : Type) [DecidableEq I] [FinEnum I] {sig : PortSig}
    (F : PushComponent sig) : PushComponent (jointPortSig I sig) where
  State := PushSessionState I F.State
  init := do
    let vec ← OracleComp.pi fun _ : Fin (FinEnum.card I) => F.init
    return ⟨fun sid => vec (FinEnum.equiv sid), ∅⟩
  handle := fun ⟨p, msg⟩ s =>
    if msg.ssid ∈ s.halted then pure (.yield, s) else do
      let (out, st') ← F.handle ⟨p, msg.payload⟩ (s.sessions msg.ssid)
      let sessions' := Function.update s.sessions msg.ssid st'
      return match out with
        | .emit q m => (.emit q ⟨msg.ssid, m⟩, ⟨sessions', s.halted⟩)
        | .yield => (.yield, ⟨sessions', s.halted⟩)
        | .halt => (.yield, ⟨sessions', insert msg.ssid s.halted⟩)

/-- Lazy `pushMultiSession` preserves `F`'s sampling-call budget with factor `2` (at most `t` for
first-touch `F.init` plus `t` for `F.handle`), independent of `I`. -/
theorem isBounded_pushMultiSession (I : Type) [DecidableEq I] {sig : PortSig}
    {F : PushComponent sig} {t : ℕ} (hF : F.IsBounded t) :
    (pushMultiSession I F).IsBounded (2 * t) := by
  refine ⟨.pure _ (2 * t), fun ⟨p, msg⟩ s => ?_⟩
  dsimp only [pushMultiSession]
  split_ifs
  · exact .pure _ (2 * t)
  · exact (UC.lazySessionStep_isQueryBounded hF.1 (fun st => hF.2 ⟨p, msg.payload⟩ st)
      msg.ssid s.sessions id).bind_pure

/-- Eager `pushMultiSessionEager` has sampling-call budget `FinEnum.card I * t` whenever `F` has
budget `t` (including when `I` is empty, where no activation input exists). -/
theorem isBounded_pushMultiSessionEager (I : Type) [DecidableEq I] [FinEnum I] {sig : PortSig}
    {F : PushComponent sig} {t : ℕ} (hF : F.IsBounded t) :
    (pushMultiSessionEager I F).IsBounded (FinEnum.card I * t) := by
  refine ⟨(OracleComp.isCostBounded_pi fun _ => hF.1).bind_pure, fun ⟨p, msg⟩ s => ?_⟩
  have hpos : 0 < FinEnum.card I := Nat.lt_of_le_of_lt (Nat.zero_le _) (FinEnum.equiv msg.ssid).isLt
  dsimp only [pushMultiSessionEager]
  split_ifs
  · exact .pure _ _
  · exact (hF.2 ⟨p, msg.payload⟩ (s.sessions msg.ssid)).bind_pure.mono
      (Nat.le_mul_of_pos_left t hpos)

/-- Single-activation isolation for `pushMultiSession`: the shared component never emits outer
`PushOutcome.halt`, every emitted payload preserves `msg.ssid`, every distinct session
`sid ≠ msg.ssid` keeps its state and halted status unchanged, and `halted` only grows. -/
theorem support_pushMultiSession_handle_isolation {I : Type} [DecidableEq I] {sig : PortSig}
    (F : PushComponent sig) (p : sig.InPort) (msg : SessionMsg I (sig.inMsg p))
    (s : PushSessionState I (Option F.State))
    {out : PushOutcome (jointPortSig I sig)} {s' : PushSessionState I (Option F.State)}
    (hmem : (out, s') ∈ ((pushMultiSession I F).handle ⟨p, msg⟩ s).eval.support) :
    out ≠ .halt ∧
      (∀ q m, out = .emit q m → m.ssid = msg.ssid) ∧
      (∀ sid, sid ≠ msg.ssid →
        s'.sessions sid = s.sessions sid ∧ (sid ∈ s'.halted ↔ sid ∈ s.halted)) ∧
      s.halted ⊆ s'.halted := by
  by_cases hh : msg.ssid ∈ s.halted
  · simp only [pushMultiSession, hh, ↓reduceIte, ProbComp.eval_pure] at hmem
    rcases Prod.mk.inj ((PMF.mem_support_pure_iff _ _).mp hmem) with ⟨rfl, rfl⟩
    exact ⟨by simp, fun _ _ h => (by cases h),
      fun _ _ => ⟨rfl, Iff.rfl⟩, Finset.Subset.refl _⟩
  · simp only [pushMultiSession, hh, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure] at hmem
    rcases (PMF.mem_support_bind_iff _ _ _).mp hmem with ⟨⟨o, sess'⟩, hstep, hres⟩
    have hres := (PMF.mem_support_pure_iff _ _).mp hres
    have hupd : ∃ st', sess' = Function.update s.sessions msg.ssid (some st') := by
      cases hs : s.sessions msg.ssid <;>
        simp only [UC.lazySessionStep, hs, id_eq, ProbComp.eval_bind, ProbComp.eval_pure,
          PMF.mem_support_bind_iff, PMF.mem_support_pure_iff, Prod.mk.injEq] at hstep <;>
        rcases hstep with ⟨_, _, ⟨_, st'⟩, _, _, h2⟩ <;> exact ⟨st', h2⟩
    rcases hupd with ⟨st', rfl⟩
    cases o <;> rcases Prod.mk.inj hres with ⟨rfl, rfl⟩
    · refine ⟨by simp, fun _ _ h => ?_,
        fun sid hne => ⟨Function.update_of_ne hne _ _, Iff.rfl⟩, Finset.Subset.refl _⟩
      cases h
      rfl
    · exact ⟨by simp, fun _ _ h => (by cases h),
        fun sid hne => ⟨Function.update_of_ne hne _ _, Iff.rfl⟩, Finset.Subset.refl _⟩
    · exact ⟨by simp, fun _ _ h => (by cases h), fun sid hne =>
        ⟨Function.update_of_ne hne _ _, by simp [Finset.mem_insert, hne]⟩,
        Finset.subset_insert _ _⟩

/-- Wrap a single `PushComponent sig` as a one-node `SubSystem` indexed by `Unit`. -/
@[expose] def singleSubSystem {sig : PortSig} (C : PushComponent sig) :
    SubSystem sig (fun _ : Unit => sig) :=
  { comp := fun _ => C, entry := fun p => .toNode () p, wiring := ⟨fun _ q => .toEnv q⟩ }

/-- Distributional unfolding of `(singleSubSystem C).initState`. -/
theorem eval_initState_singleSubSystem {sig : PortSig} (C : PushComponent sig) :
    (singleSubSystem C).initState.eval = C.init.eval.map fun s => ⟨fun _ => s, ∅⟩ := by
  simp only [SubSystem.initState, singleSubSystem, ProbComp.eval_bind, ProbComp.eval_pure]
  change (ProbComp.eval (OracleComp.pi fun _ : Fin 1 => C.init)).bind _ = _
  simp only [OracleComp.pi_succ, OracleComp.pi_zero, map_pure, ProbComp.eval_bind,
    ProbComp.eval_pure, ← PMF.bind_pure_comp, Function.comp_def]
  refine (PMF.bind_bind ..).trans (congrArg C.init.eval.bind (funext fun s =>
    (PMF.pure_bind ..).trans (congrArg PMF.pure ?_)))
  refine congrArg (fun n => (⟨n, ∅⟩ : SubCompState (singleSubSystem C).comp)) (funext fun ⟨⟩ => ?_)
  exact congrArg (Fin.cons (α := fun _ : Fin 1 => C.State) s fun i => i.elim0)
    (Fin.eq_zero (FinEnum.equiv ()))

private theorem eval_runBurst_singleSubSystem {sig : PortSig} (C : PushComponent sig)
    (p : sig.InPort) (m : sig.inMsg p) (sc : SubCompState (singleSubSystem C).comp) :
    ((singleSubSystem C).runBurst 1 p m sc).eval =
      if () ∈ sc.halted then PMF.pure ⟨1, some .resume, sc⟩
      else (C.handle ⟨p, m⟩ (sc.node ())).eval.map fun x => match x.1 with
        | .yield => ⟨1, some .resume, ⟨fun _ => x.2, ∅⟩⟩
        | .halt => ⟨1, some .resume, ⟨fun _ => x.2, {()}⟩⟩
        | .emit q msg => ⟨1, some (.emit q msg), ⟨fun _ => x.2, ∅⟩⟩ := by
  change ((singleSubSystem C).runBurstFrom 1 ⟨(), ⟨p, m⟩⟩ sc).eval = _
  by_cases hh : () ∈ sc.halted
  · rw [SubSystem.runBurstFrom, ite_eq_left hh, ite_eq_left hh, ProbComp.eval_pure]
  · have he : sc.halted = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun ⟨⟩ => hh
    rw [SubSystem.runBurstFrom, ite_eq_right hh, ite_eq_right hh, ProbComp.eval_bind,
      ← PMF.bind_pure_comp]
    refine congrArg (C.handle ⟨p, m⟩ (sc.node ())).eval.bind (funext fun ⟨out, s'⟩ => ?_)
    have hu : Function.update sc.node () s' = fun _ => s' :=
      funext fun ⟨⟩ => Function.update_self () s' sc.node
    let mk := fun ex st => PMF.pure (StandaloneBurstResult.mk (sub := singleSubSystem C) 1 ex st)
    cases out <;> dsimp only [Function.comp_apply] <;> refine (ProbComp.eval_pure _).trans ?_
    · exact congrArg (mk (some (.emit _ _))) (congrArg₂ SubCompState.mk hu he)
    · exact congrArg (mk (some .resume)) (congrArg₂ SubCompState.mk hu he)
    · exact congrArg (mk (some .resume)) (congrArg₂ SubCompState.mk hu (by simp [he]))

/-- Independent `I`-node parallel-session `SubSystem` running one separate copy of `F` per
`ssid : I`, each with its own eagerly initialized state and scheduler `halted` flag. -/
@[expose] def parSessionSubSystem (I : Type) {sig : PortSig} (F : PushComponent sig) :
    SubSystem (multiPortSig I sig) (fun _ : I => sig) :=
  { comp := fun _ => F, entry := fun p => .toNode p.ssid p.port
    wiring := ⟨fun sid q => .toEnv ⟨sid, q⟩⟩ }

/-- Push-semantics joint-state multiplexer wrapping a shared `jointPortSig I sig` subsystem so it
exposes `I` separate per-session ports (`multiPortSig I sig`). -/
@[expose] def pushJointMux (I : Type) (sig : PortSig) :
    SubContext (multiPortSig I sig)
      (fun _ : Unit => portRouterSig (multiPortSig I sig) (jointPortSig I sig))
      (jointPortSig I sig) :=
  portRouterContext (muxInputEquiv I sig) (muxOutputEquiv I sig).symm

/-- Push-semantics joint-state demultiplexer wrapping a per-session `multiPortSig I sig` subsystem
so it exposes a single session-tagged `jointPortSig I sig` interface. -/
@[expose] def pushJointDemux (I : Type) (sig : PortSig) :
    SubContext (jointPortSig I sig)
      (fun _ : Unit => portRouterSig (jointPortSig I sig) (multiPortSig I sig))
      (multiPortSig I sig) :=
  portRouterContext (muxInputEquiv I sig).symm (muxOutputEquiv I sig)

/-- Exact bijection between the corruption-routed input ports of pull-model
`UC.IdealFunctionality.multiSession I F` and
`jointPortSig I (ucProtoSig n SubIn SubOut BackQ BackR)`. -/
@[expose] def ucMultiSessionInputEquiv (I : Type) (n : ℕ) (SubIn SubOut BackQ BackR : Type) :
    PortInput (ucProtoSig n (UC.SubSessionInput I SubIn) SubOut
      (UC.SubSessionBackdoor I BackQ) BackR) ≃
    PortInput (jointPortSig I (ucProtoSig n SubIn SubOut BackQ BackR)) where
  toFun
    | ⟨.partyQuery, (i, ⟨ssid, x⟩)⟩ => ⟨.partyQuery, ⟨ssid, (i, x)⟩⟩
    | ⟨.netQuery, .inl (i, ⟨ssid, x⟩)⟩ => ⟨.netQuery, ⟨ssid, .inl (i, x)⟩⟩
    | ⟨.netQuery, .inr ⟨ssid, bq⟩⟩ => ⟨.netQuery, ⟨ssid, .inr bq⟩⟩
  invFun
    | ⟨.partyQuery, ⟨ssid, (i, x)⟩⟩ => ⟨.partyQuery, (i, ⟨ssid, x⟩)⟩
    | ⟨.netQuery, ⟨ssid, .inl (i, x)⟩⟩ => ⟨.netQuery, .inl (i, ⟨ssid, x⟩)⟩
    | ⟨.netQuery, ⟨ssid, .inr bq⟩⟩ => ⟨.netQuery, .inr ⟨ssid, bq⟩⟩
  left_inv | ⟨.partyQuery, (_, ⟨_, _⟩)⟩ | ⟨.netQuery, .inl (_, ⟨_, _⟩)⟩
    | ⟨.netQuery, .inr ⟨_, _⟩⟩ => rfl
  right_inv | ⟨.partyQuery, ⟨_, (_, _)⟩⟩ | ⟨.netQuery, ⟨_, .inl (_, _)⟩⟩
    | ⟨.netQuery, ⟨_, .inr _⟩⟩ => rfl

/-- Zero-hop adapter translating inputs along `ucMultiSessionInputEquiv` and dropping the outgoing
`SessionMsg.ssid` tag to match the untagged reply interface of pull-model
`UC.IdealFunctionality.multiSession`. -/
@[expose] def ucUntagJointProto {I : Type} {n : ℕ} {SubIn SubOut BackQ BackR : Type}
    (P : PushComponent (jointPortSig I (ucProtoSig n SubIn SubOut BackQ BackR))) :
    PushComponent (ucProtoSig n (UC.SubSessionInput I SubIn) SubOut
      (UC.SubSessionBackdoor I BackQ) BackR) where
  State := P.State
  init := P.init
  handle inp s := do
    let (out, s') ← P.handle (ucMultiSessionInputEquiv I n SubIn SubOut BackQ BackR inp) s
    return (match out with
      | .emit .partyReply m => .emit .partyReply m.payload
      | .emit .netReply m => .emit .netReply m.payload | .yield => .yield | .halt => .halt, s')

/-! ### Section 3: Port-router burst semantics, `SubBurstCoupling`, and `StepBurstSim` -/

section RouterBursts

section GenericRouter

variable {extSig intSig : PortSig}
  (toInner : PortInput extSig → PortInput intSig)
  (toOuter : PortInput intSig.dual → PortInput extSig.dual)
  {Sub : Type} {subSig : Sub → PortSig}

private def liftRouterState {sub : SubSystem intSig subSig} (sc : SubCompState sub.comp) :
    SubCompState ((portRouterContext toInner toOuter).plugSub sub).comp :=
  ⟨Sum.rec (fun _ => ()) sc.node, sc.halted.map Function.Embedding.inr⟩

private def mapRouterExit : SubBurstExit intSig → SubBurstExit extSig
  | .resume => .resume
  | .emit q m => .emit (toOuter ⟨q, m⟩).1 (toOuter ⟨q, m⟩).2

private def liftRouterResult {sub : SubSystem intSig subSig} (extra : ℕ)
    (r : StandaloneBurstResult sub) :
    StandaloneBurstResult ((portRouterContext toInner toOuter).plugSub sub) where
  steps := match r.exit with | some (.emit _ _) => r.steps + 1 + extra | _ => r.steps + extra
  exit := r.exit.map (mapRouterExit toOuter)
  state := liftRouterState toInner toOuter r.state

private theorem eval_runBurstFrom_portRouter_return [DecidableEq Sub]
    (sub : SubSystem intSig subSig) (k : ℕ) (q : intSig.OutPort) (m : intSig.outMsg q)
    (sc : SubCompState sub.comp) :
    (do
      let res ← ((portRouterContext toInner toOuter).plugSub sub).runBurstFrom (k + 1)
        ⟨.inl (), ⟨.inr q, m⟩⟩ (liftRouterState toInner toOuter sc)
      pure ⟨res.steps + 1, res.exit, res.state⟩ :
        ProbComp (StandaloneBurstResult ((portRouterContext toInner toOuter).plugSub sub))).eval =
      PMF.pure ⟨2, some (mapRouterExit toOuter (.emit q m)),
        liftRouterState toInner toOuter sc⟩ := by
  let R := (portRouterContext toInner toOuter).plugSub sub
  have hn : Sum.inl () ∉ (liftRouterState toInner toOuter sc).halted := by simp [liftRouterState]
  have hh : (R.comp (.inl ())).handle ⟨.inr q, m⟩
      ((liftRouterState toInner toOuter sc).node (.inl ())) =
      pure (.emit (.inr (toOuter ⟨q, m⟩).1) (toOuter ⟨q, m⟩).2, ()) := rfl
  have hr : R.runBurstFrom (k + 1) ⟨.inl (), ⟨.inr q, m⟩⟩ (liftRouterState toInner toOuter sc) =
      pure ⟨1, some (mapRouterExit toOuter (.emit q m)), liftRouterState toInner toOuter sc⟩ := by
    rw [SubSystem.runBurstFrom, ite_eq_right hn, hh]
    refine (pure_bind _ _).trans ?_
    dsimp only
    rw [show R.wiring.fromSub (.inl ()) (.inr (toOuter ⟨q, m⟩).1) =
      .toEnv (toOuter ⟨q, m⟩).1 rfl from rfl]
    exact congrArg (fun n => (pure (StandaloneBurstResult.mk (sub := R) 1
      (some (mapRouterExit toOuter (.emit q m))) ⟨n, _⟩) : ProbComp _))
      (Function.update_eq_self (Sum.inl ()) (liftRouterState toInner toOuter sc).node)
  exact (congrArg ProbComp.eval ((congrArg (fun c : ProbComp _ => c >>= _) hr).trans
    (pure_bind _ _))).trans (ProbComp.eval_pure _)

private theorem eval_runBurstFrom_portRouter [DecidableEq Sub] (sub : SubSystem intSig subSig)
    (k : ℕ) (tok : SubToken subSig) (sc : SubCompState sub.comp)
    (hexit : ∀ r ∈ (sub.runBurstFrom k tok sc).eval.support, r.exit.isSome) :
    (((portRouterContext toInner toOuter).plugSub sub).runBurstFrom (k + 1)
        ⟨.inr tok.node, tok.input⟩ (liftRouterState toInner toOuter sc)).eval =
      (sub.runBurstFrom k tok sc).eval.map (liftRouterResult toInner toOuter 0) := by
  let R := (portRouterContext toInner toOuter).plugSub sub
  induction k generalizing tok sc with
  | zero => exact (Bool.false_ne_true (hexit ⟨0, none, sc⟩ (by simp [SubSystem.runBurstFrom]))).elim
  | succ k ih =>
    have hmem : Sum.inr tok.node ∈ (liftRouterState toInner toOuter sc).halted ↔
        tok.node ∈ sc.halted := by simp [liftRouterState]
    by_cases hh : tok.node ∈ sc.halted
    · simp only [SubSystem.runBurstFrom, hmem, hh, ↓reduceIte, ProbComp.eval_pure, PMF.pure_map,
        liftRouterResult, Option.map_some, mapRouterExit, Nat.add_zero]
    · rw [SubSystem.runBurstFrom, ite_eq_right (mt hmem.mp hh), SubSystem.runBurstFrom,
        ite_eq_right hh, ProbComp.eval_bind, ProbComp.eval_bind, PMF.map_bind]
      refine PMF.bind_congr_on_support _ _ _ fun ⟨out, s'⟩ hhand => ?_
      let sc' : SubCompState sub.comp := { sc with node := Function.update sc.node tok.node s' }
      have hnode : Function.update (liftRouterState toInner toOuter sc).node (.inr tok.node) s' =
          (liftRouterState toInner toOuter sc').node := funext fun
        | .inl () => (rfl : (_ : Unit) = ())
        | .inr j => Function.update_apply_of_injective
            (liftRouterState toInner toOuter sc).node Sum.inr_injective tok.node s' j
      have hupd : (⟨_, (liftRouterState toInner toOuter sc).halted⟩ : SubCompState R.comp) =
          liftRouterState toInner toOuter sc' := congrArg (fun n => SubCompState.mk n _) hnode
      let mkR := fun st => PMF.pure (StandaloneBurstResult.mk (sub := R) 1 (some .resume) st)
      dsimp only
      cases out with
      | yield =>
        rw [ProbComp.eval_pure, ProbComp.eval_pure, PMF.pure_map]
        exact congrArg mkR hupd
      | halt =>
        rw [ProbComp.eval_pure, ProbComp.eval_pure, PMF.pure_map]
        exact congrArg mkR (congrArg₂ SubCompState.mk hnode
          (Finset.map_insert Function.Embedding.inr tok.node sc.halted).symm)
      | emit p msg =>
        dsimp only
        cases hw : sub.wiring.fromSub tok.node p with
        | toEnv q hq =>
          rw [show R.wiring.fromSub (.inr tok.node) p = .toNode (.inl ()) (.inr q) hq by
            simp only [R, SubContext.plugSub, portRouterContext, plugSubDest, hw]]
          dsimp only
          rw [hupd, ProbComp.eval_pure, PMF.pure_map]
          exact eval_runBurstFrom_portRouter_return toInner toOuter sub k q (cast hq.symm msg) sc'
        | toNode dst q hq =>
          have hsub : ∀ r ∈ (sub.runBurstFrom k ⟨dst, ⟨q, hq.symm ▸ msg⟩⟩ sc').eval.support,
              r.exit.isSome := fun r hr => hexit ⟨r.steps + 1, r.exit, r.state⟩ (by
            rw [SubSystem.runBurstFrom, ite_eq_right hh, ProbComp.eval_bind,
              PMF.mem_support_bind_iff]
            exact ⟨(.emit p msg, s'), hhand, by
              simpa only [hw, ProbComp.eval_bind, PMF.mem_support_bind_iff] using ⟨r, hr, by simp⟩⟩)
          rw [show R.wiring.fromSub (.inr tok.node) p = .toNode (.inr dst) q hq by
            simp only [R, SubContext.plugSub, plugSubDest, hw]]
          dsimp only
          rw [hupd, ProbComp.eval_bind, ProbComp.eval_bind, PMF.map_bind]
          exact (congrArg (fun μ : PMF _ => μ.bind _)
            (ih ⟨dst, ⟨q, hq.symm ▸ msg⟩⟩ sc' hsub)).trans ((PMF.bind_map ..).trans
            (congrArg _ (funext fun ⟨_, ex, _⟩ => by
              rcases ex with _ | _ | _ <;> simp [liftRouterResult, Nat.add_assoc])))

private theorem eval_runBurst_portRouter [DecidableEq Sub] (sub : SubSystem intSig subSig)
    (b : ℕ) (p : extSig.InPort) (m : extSig.inMsg p) (sc : SubCompState sub.comp)
    (hexit : ∀ r ∈ (sub.runBurst b (toInner ⟨p, m⟩).1 (toInner ⟨p, m⟩).2 sc).eval.support,
      r.exit.isSome) :
    (((portRouterContext toInner toOuter).plugSub sub).runBurst (b + 2) p m
        (liftRouterState toInner toOuter sc)).eval =
      (sub.runBurst b (toInner ⟨p, m⟩).1 (toInner ⟨p, m⟩).2 sc).eval.map
        (liftRouterResult toInner toOuter 1) := by
  let R := (portRouterContext toInner toOuter).plugSub sub
  let ls := liftRouterState toInner toOuter sc
  change (R.runBurstFrom (b + 1 + 1) ⟨.inl (), ⟨.inl p, m⟩⟩ ls).eval = _
  rw [SubSystem.runBurstFrom, ite_eq_right (by simp [ls, liftRouterState]),
    show (R.comp (.inl ())).handle ⟨.inl p, m⟩ (ls.node (.inl ())) =
      pure (.emit (.inl (toInner ⟨p, m⟩).1) (toInner ⟨p, m⟩).2, ()) from rfl]
  refine (congrArg ProbComp.eval (pure_bind _ _)).trans ?_
  dsimp only
  rw [show Function.update ls.node (.inl ()) () = ls.node from Function.update_eq_self _ _]
  rcases hti : toInner ⟨p, m⟩ with ⟨p₁, m₁⟩
  rw [hti] at hexit
  dsimp only [SubSystem.runBurst] at hexit ⊢
  cases he : sub.entry p₁ with
  | toEnv q hq =>
    rw [show R.wiring.fromSub (.inl ()) (.inl p₁) = .toNode (.inl ()) (.inr q) hq from
      congrArg (plugSubDest (portRouterContext toInner toOuter).fromSub) he]
    dsimp only
    rw [ProbComp.eval_pure, PMF.pure_map]
    exact eval_runBurstFrom_portRouter_return toInner toOuter sub b q (cast hq.symm m₁) sc
  | toNode dst q hq =>
    rw [he] at hexit
    rw [show R.wiring.fromSub (.inl ()) (.inl p₁) = .toNode (.inr dst) q hq from
      congrArg (plugSubDest (portRouterContext toInner toOuter).fromSub) he]
    dsimp only
    rw [ProbComp.eval_bind, ← PMF.bind_pure_comp]
    refine (congrArg (fun μ : PMF _ => μ.bind _)
      (eval_runBurstFrom_portRouter toInner toOuter sub b ⟨dst, ⟨q, hq.symm ▸ m₁⟩⟩ sc hexit)).trans
      ((PMF.bind_map ..).trans (congrArg _ (funext fun r => by
        rcases r with ⟨_, _ | _ | _, _⟩ <;> exact ProbComp.eval_pure _)))

private theorem eval_initState_portRouter [FinEnum Sub] (sub : SubSystem intSig subSig) :
    ((portRouterContext toInner toOuter).plugSub sub).initState.eval =
      sub.initState.eval.map (liftRouterState toInner toOuter) :=
  eval_initState_portRouterContext toInner toOuter sub

end GenericRouter

private theorem runBurst_leaf_exit_isSome {Sub : Type} [DecidableEq Sub]
    {bdrySig : PortSig} {subSig : Sub → PortSig} (sub : SubSystem bdrySig subSig)
    (hLeaf : ∀ i q, ∃ r hr, sub.wiring.fromSub i q = .toEnv r hr)
    (p : bdrySig.InPort) (m : bdrySig.inMsg p) (sc : SubCompState sub.comp) :
    ∀ r ∈ (sub.runBurst 1 p m sc).eval.support, r.exit.isSome := fun r hr => by
  dsimp only [SubSystem.runBurst] at hr
  cases he : sub.entry p with
  | toEnv _ _ => exact ((PMF.mem_support_pure_iff _ _).mp (by simpa [he] using hr)) ▸ rfl
  | toNode dst q hq =>
    simp only [he, SubSystem.runBurstFrom] at hr
    by_cases hh : dst ∈ sc.halted
    · exact ((PMF.mem_support_pure_iff _ _).mp (by simpa [hh] using hr)) ▸ rfl
    · simp only [hh, ↓reduceIte, ProbComp.eval_bind, PMF.mem_support_bind_iff] at hr
      rcases hr with ⟨⟨out, _⟩, _, hres⟩
      cases out with
      | yield | halt => exact ((PMF.mem_support_pure_iff _ _).mp (by simpa using hres)) ▸ rfl
      | emit op _ =>
        obtain ⟨_, _, hw⟩ := hLeaf dst op
        exact ((PMF.mem_support_pure_iff _ _).mp (by simpa [hw] using hres)) ▸ rfl

/-- Lift any `SubBurstCoupling` across a stateless `portRouterContext` (including `pushJointMux`
and `pushJointDemux`), adding `2` steps (one entry hop and one exit hop) to each burst budget. -/
def SubBurstCoupling.portRouter {Sub₁ Sub₂ : Type} [DecidableEq Sub₁] [DecidableEq Sub₂]
    [FinEnum Sub₁] [FinEnum Sub₂] {extSig intSig : PortSig}
    {subSig₁ : Sub₁ → PortSig} {subSig₂ : Sub₂ → PortSig}
    {sub₁ : SubSystem intSig subSig₁} {sub₂ : SubSystem intSig subSig₂} {b₁ b₂ : ℕ}
    (c : SubBurstCoupling sub₁ sub₂ b₁ b₂) (toInner : PortInput extSig → PortInput intSig)
    (toOuter : PortInput intSig.dual → PortInput extSig.dual) :
    SubBurstCoupling ((portRouterContext toInner toOuter).plugSub sub₁)
      ((portRouterContext toInner toOuter).plugSub sub₂) (b₁ + 2) (b₂ + 2) where
  Rel sc₁ sc₂ := ∃ u₁ u₂, sc₁ = liftRouterState toInner toOuter u₁ ∧
    sc₂ = liftRouterState toInner toOuter u₂ ∧ c.Rel u₁ u₂
  init_coupling := by
    obtain ⟨μ₀, hR, hF, hS⟩ := c.init_coupling
    refine ⟨μ₀.map (Prod.map (liftRouterState toInner toOuter) (liftRouterState toInner toOuter)),
      fun q hq => ?_,
      by simp only [eval_initState_portRouter, ← hF, PMF.map_comp, Function.comp_def, Prod.map_fst],
      by simp only [eval_initState_portRouter, ← hS, PMF.map_comp, Function.comp_def, Prod.map_snd]⟩
    supp_cases hq with ⟨⟨u₁, u₂⟩, hu, rfl⟩
    exact ⟨u₁, u₂, rfl, rfl, hR (u₁, u₂) hu⟩
  burst_match := by
    rintro _ _ ⟨u₁, u₂, rfl, rfl, hrel⟩ p m
    obtain ⟨μ, hR, hF, hS⟩ := c.burst_match hrel (toInner ⟨p, m⟩).1 (toInner ⟨p, m⟩).2
    have hex₁ : ∀ r ∈ (sub₁.runBurst b₁ _ _ u₁).eval.support, r.exit.isSome := fun r hr => by
      rcases (PMF.mem_support_map_iff _ _ _).mp (hF.symm ▸ hr) with ⟨q, hq, rfl⟩
      exact (hR q hq).1
    have hex₂ : ∀ r ∈ (sub₂.runBurst b₂ _ _ u₂).eval.support, r.exit.isSome := fun r hr => by
      rcases (PMF.mem_support_map_iff _ _ _).mp (hS.symm ▸ hr) with ⟨q, hq, rfl⟩
      exact (hR q hq).right.left ▸ (hR q hq).1
    refine ⟨μ.map (Prod.map (liftRouterResult toInner toOuter 1)
        (liftRouterResult toInner toOuter 1)), fun r hr => ?_,
      by simp only [eval_runBurst_portRouter _ _ _ _ _ _ _ hex₁, ← hF, PMF.map_comp,
          Function.comp_def, Prod.map_fst],
      by simp only [eval_runBurst_portRouter _ _ _ _ _ _ _ hex₂, ← hS, PMF.map_comp,
          Function.comp_def, Prod.map_snd]⟩
    supp_cases hr with ⟨⟨r₁, r₂⟩, hq, rfl⟩
    obtain ⟨hSome, hEq, hPost⟩ := hR (r₁, r₂) hq
    exact ⟨by simpa [liftRouterResult] using hSome,
      congrArg (Option.map (mapRouterExit toOuter)) hEq, r₁.state, r₂.state, rfl, rfl, hPost⟩

section ParEager

variable {I : Type} [DecidableEq I] [FinEnum I] {sig : PortSig}

private def parToEagerState {F : PushComponent sig}
    (sc : SubCompState (parSessionSubSystem I F).comp) :
    SubCompState (singleSubSystem (pushMultiSessionEager I F)).comp :=
  ⟨fun _ => ⟨sc.node, sc.halted⟩, ∅⟩

private def parToEagerResult {F : PushComponent sig}
    (r : StandaloneBurstResult (parSessionSubSystem I F)) :
    StandaloneBurstResult (singleSubSystem (pushMultiSessionEager I F)) :=
  ⟨r.steps, r.exit.map (mapRouterExit (muxOutputEquiv I sig)), parToEagerState r.state⟩

private theorem eval_runBurst_par_eq_eager (F : PushComponent sig) (sid : I) (p : sig.InPort)
    (m : sig.inMsg p) (sc : SubCompState (parSessionSubSystem I F).comp) :
    ((singleSubSystem (pushMultiSessionEager I F)).runBurst 1 p ⟨sid, m⟩
        (parToEagerState sc)).eval =
      ((parSessionSubSystem I F).runBurst 1 ⟨sid, p⟩ m sc).eval.map parToEagerResult := by
  refine (eval_runBurst_singleSubSystem (pushMultiSessionEager I F) p ⟨sid, m⟩
    (parToEagerState sc)).trans ((ite_eq_right (Finset.notMem_empty _)).trans ?_)
  change _ = ((parSessionSubSystem I F).runBurstFrom 1 ⟨sid, ⟨p, m⟩⟩ sc).eval.map parToEagerResult
  by_cases hh : sid ∈ sc.halted
  · rw [SubSystem.runBurstFrom, ite_eq_left hh, ProbComp.eval_pure, PMF.pure_map]
    exact (congrArg (PMF.map _) (show ((pushMultiSessionEager I F).handle ⟨p, ⟨sid, m⟩⟩
      ((parToEagerState sc).node ())).eval = PMF.pure (.yield, ⟨sc.node, sc.halted⟩) by
        simp [pushMultiSessionEager, parToEagerState, hh])).trans (PMF.pure_map _ _)
  · rw [SubSystem.runBurstFrom, ite_eq_right hh, ProbComp.eval_bind, PMF.map_bind]
    have hL : ((pushMultiSessionEager I F).handle ⟨p, ⟨sid, m⟩⟩
        ((parToEagerState sc).node ())).eval = (F.handle ⟨p, m⟩ (sc.node sid)).eval.bind fun x =>
          PMF.pure (match x.1 with
            | .emit q msg => (.emit q ⟨sid, msg⟩, ⟨Function.update sc.node sid x.2, sc.halted⟩)
            | .yield => (.yield, ⟨Function.update sc.node sid x.2, sc.halted⟩)
            | .halt => (.yield, ⟨Function.update sc.node sid x.2, insert sid sc.halted⟩)) := by
      simp only [pushMultiSessionEager, parToEagerState, hh, ↓reduceIte, ProbComp.eval_bind,
        ProbComp.eval_pure]
    refine (congrArg (PMF.map _) hL).trans ((PMF.map_bind ..).trans
      (congrArg (F.handle ⟨p, m⟩ (sc.node sid)).eval.bind (funext fun ⟨out, _⟩ => ?_)))
    cases out <;> dsimp only <;> refine (PMF.pure_map _ _).trans (Eq.trans ?_ ((congrArg (PMF.map
      (parToEagerResult (I := I) (F := F))) (ProbComp.eval_pure _)).trans
      (PMF.pure_map (parToEagerResult (I := I) (F := F)) _)).symm) <;> rfl

private theorem eval_initState_eager_eq_par (F : PushComponent sig) :
    (singleSubSystem (pushMultiSessionEager I F)).initState.eval =
      (parSessionSubSystem I F).initState.eval.map parToEagerState := by
  rw [eval_initState_singleSubSystem, SubSystem.initState, ProbComp.eval_bind, PMF.map_bind]
  have hi : (pushMultiSessionEager I F).init.eval =
      (ProbComp.eval (OracleComp.pi fun _ : Fin (FinEnum.card I) => F.init)).bind fun vec =>
        PMF.pure ⟨fun sid => vec (FinEnum.equiv sid), ∅⟩ := by
    simp only [pushMultiSessionEager, ProbComp.eval_bind, ProbComp.eval_pure]
  rw [hi, PMF.map_bind]
  refine congrArg _ (funext fun vec => ?_)
  let sc : SubCompState (parSessionSubSystem I F).comp := ⟨fun i => vec (FinEnum.equiv i), ∅⟩
  exact (PMF.pure_map _ _).trans ((congrArg (PMF.map (parToEagerState (I := I) (F := F)))
    (ProbComp.eval_pure sc)).trans (PMF.pure_map (parToEagerState (I := I) (F := F)) sc)).symm

end ParEager

/-- Standalone `(1, 3)` burst coupling between `I` independent copies `parSessionSubSystem I F` and
the multiplexed eager multi-session functionality
`(pushJointMux I sig).plugSub (singleSubSystem (pushMultiSessionEager I F))`. -/
def subBurstCouplingParToMux (I : Type) [DecidableEq I] [FinEnum I] {sig : PortSig}
    (F : PushComponent sig) :
    SubBurstCoupling (parSessionSubSystem I F)
      ((pushJointMux I sig).plugSub (singleSubSystem (pushMultiSessionEager I F))) 1 3 where
  Rel sc₁ sc₂ := sc₂ = liftRouterState (muxInputEquiv I sig) (muxOutputEquiv I sig).symm
    (parToEagerState sc₁)
  init_coupling := ⟨(parSessionSubSystem I F).initState.eval.map fun sc => (sc,
      liftRouterState (muxInputEquiv I sig) (muxOutputEquiv I sig).symm (parToEagerState sc)),
    fun _ hq => by
      supp_cases hq with ⟨_, _, rfl⟩
      rfl,
    (PMF.map_comp ..).trans (PMF.map_id _),
    by simp only [pushJointMux, eval_initState_portRouter, eval_initState_eager_eq_par,
        PMF.map_comp, Function.comp_def]⟩
  burst_match := by
    rintro sc₁ _ rfl ⟨sid, p⟩ m
    let g := fun r : StandaloneBurstResult (parSessionSubSystem I F) =>
      liftRouterResult (muxInputEquiv I sig) (muxOutputEquiv I sig).symm 1 (parToEagerResult r)
    have hex := runBurst_leaf_exit_isSome (parSessionSubSystem I F)
      (fun i q => ⟨⟨i, q⟩, rfl, rfl⟩) ⟨sid, p⟩ m sc₁
    refine ⟨((parSessionSubSystem I F).runBurst 1 ⟨sid, p⟩ m sc₁).eval.map fun r => (r, g r),
      fun q hq => ?_, (PMF.map_comp ..).trans (PMF.map_id _), ?_⟩
    · supp_cases hq with ⟨r, hr, rfl⟩
      obtain ⟨ex, hEx⟩ := Option.isSome_iff_exists.mp (hex r hr)
      refine ⟨hex r hr, ?_, rfl⟩
      rcases ex with ⟨⟨sid', q'⟩, m'⟩ | _ <;>
        simp only [g, liftRouterResult, parToEagerResult, hEx, Option.map_some] <;> rfl
    · have hR := eval_runBurst_portRouter (muxInputEquiv I sig) (muxOutputEquiv I sig).symm
        (singleSubSystem (pushMultiSessionEager I F)) 1 ⟨sid, p⟩ m (parToEagerState sc₁)
        (runBurst_leaf_exit_isSome (singleSubSystem (pushMultiSessionEager I F))
          (fun _ q => ⟨q, rfl, rfl⟩) p ⟨sid, m⟩ _)
      exact (PMF.map_comp ..).trans (((PMF.map_comp ..).symm.trans
        (congrArg (PMF.map (liftRouterResult (muxInputEquiv I sig) (muxOutputEquiv I sig).symm 1))
          (eval_runBurst_par_eq_eager F sid p m sc₁).symm)).trans hR.symm)

/-- Reverse standalone `(1, 3)` burst coupling between eager `pushMultiSessionEager I F` and the
demultiplexed parallel-session subsystem
`(pushJointDemux I sig).plugSub (parSessionSubSystem I F)`. -/
def subBurstCouplingEagerToDemux (I : Type) [DecidableEq I] [FinEnum I] {sig : PortSig}
    (F : PushComponent sig) :
    SubBurstCoupling (singleSubSystem (pushMultiSessionEager I F))
      ((pushJointDemux I sig).plugSub (parSessionSubSystem I F)) 1 3 where
  Rel sc₁ sc₂ := ∃ u, sc₁ = parToEagerState u ∧
    sc₂ = liftRouterState (muxInputEquiv I sig).symm (muxOutputEquiv I sig) u
  init_coupling := ⟨(parSessionSubSystem I F).initState.eval.map fun u => (parToEagerState u,
      liftRouterState (muxInputEquiv I sig).symm (muxOutputEquiv I sig) u),
    fun _ hq => by
      supp_cases hq with ⟨u, _, rfl⟩
      exact ⟨u, rfl, rfl⟩,
    (PMF.map_comp ..).trans (eval_initState_eager_eq_par F).symm,
    (PMF.map_comp ..).trans (eval_initState_portRouter ..).symm⟩
  burst_match := by
    rintro _ _ ⟨u, rfl, rfl⟩ p ⟨sid, m⟩
    have hex := runBurst_leaf_exit_isSome (parSessionSubSystem I F)
      (fun i q => ⟨⟨i, q⟩, rfl, rfl⟩) ⟨sid, p⟩ m u
    refine ⟨((parSessionSubSystem I F).runBurst 1 ⟨sid, p⟩ m u).eval.map fun r =>
        (parToEagerResult r,
          liftRouterResult (muxInputEquiv I sig).symm (muxOutputEquiv I sig) 1 r),
      fun q hq => ?_, ?_, ?_⟩
    · supp_cases hq with ⟨r, hr, rfl⟩
      exact ⟨by simpa [parToEagerResult] using hex r hr, rfl, r.state, rfl, rfl⟩
    · exact (PMF.map_comp ..).trans (eval_runBurst_par_eq_eager F sid p m u).symm
    · exact (PMF.map_comp ..).trans (eval_runBurst_portRouter (muxInputEquiv I sig).symm
        (muxOutputEquiv I sig) (parSessionSubSystem I F) 1 p ⟨sid, m⟩ u hex).symm

section SlotCongr

variable {I : Type} [DecidableEq I] {sig : PortSig} {F : PushComponent sig}

private def mkSlot (st : F.State) (h : Bool) : SubCompState (singleSubSystem F).comp :=
  ⟨fun _ => st, if h then {()} else ∅⟩

private def putSlot (i : I) (s : PushSessionState I (Option F.State))
    (r : StandaloneBurstResult (singleSubSystem F)) :
    StandaloneBurstResult (singleSubSystem (pushMultiSession I F)) :=
  ⟨1, r.exit.map fun | .resume => .resume | .emit q m => .emit q ⟨i, m⟩,
    ⟨fun _ => ⟨Function.update s.sessions i (some (r.state.node ())),
      if () ∈ r.state.halted then insert i s.halted else s.halted.erase i⟩, ∅⟩⟩

private theorem eval_runBurst_pushMultiSession_eq (i : I) (p : sig.InPort) (m : sig.inMsg p)
    (s : PushSessionState I (Option F.State)) (hn : s.sessions i = none → i ∉ s.halted) :
    ((singleSubSystem (pushMultiSession I F)).runBurst 1 p ⟨i, m⟩ ⟨fun _ => s, ∅⟩).eval =
      ((s.sessions i).elim F.init.eval PMF.pure).bind fun st => ((singleSubSystem F).runBurst 1 p m
        (mkSlot st (decide (i ∈ s.halted)))).eval.map (putSlot i s) := by
  refine (eval_runBurst_singleSubSystem (pushMultiSession I F) p ⟨i, m⟩ _).trans
    ((ite_eq_right (Finset.notMem_empty _)).trans ?_)
  by_cases hh : i ∈ s.halted
  · obtain ⟨st, hs⟩ := Option.ne_none_iff_exists'.mp fun h => hn h hh
    rw [hs, Option.elim_some, PMF.pure_bind, eval_runBurst_singleSubSystem,
      ite_eq_left (by simp [mkSlot, hh]), PMF.pure_map]
    have hu := (hs ▸ Function.update_eq_self i s.sessions :
      Function.update s.sessions i (some st) = s.sessions)
    exact (congrArg (PMF.map _) (show ((pushMultiSession I F).handle ⟨p, ⟨i, m⟩⟩ s).eval =
      PMF.pure (.yield, s) by simp [pushMultiSession, hh])).trans ((PMF.pure_map _ _).trans
      (by simp [putSlot, mkSlot, hh, hu, Finset.insert_eq_of_mem hh]))
  · let u := fun x => Function.update s.sessions i (some x)
    have hL : ((pushMultiSession I F).handle ⟨p, ⟨i, m⟩⟩ s).eval =
        ((s.sessions i).elim F.init.eval PMF.pure).bind fun st =>
          (F.handle ⟨p, m⟩ st).eval.bind fun x => PMF.pure (match x.1 with
      | .emit q v => (.emit q ⟨i, v⟩, ⟨u x.2, s.halted⟩)
      | .yield => (.yield, ⟨u x.2, s.halted⟩) | .halt => (.yield, ⟨u x.2, insert i s.halted⟩)) := by
      cases hs : s.sessions i <;> simp only [pushMultiSession, hh, ↓reduceIte, UC.lazySessionStep,
        hs, id_eq, StateT.run, Option.elim_none, Option.elim_some, u, pmf_norm]
    refine (congrArg _ hL).trans ((PMF.map_bind ..).trans (congrArg _ (funext fun _ => ?_)))
    rw [eval_runBurst_singleSubSystem, ite_eq_right (by simp [mkSlot, hh]),
      PMF.map_bind, PMF.map_comp, ← PMF.bind_pure_comp]
    exact congrArg _ (funext fun ⟨o, _⟩ => by cases o <;> simp [putSlot, u, hh])

/-- Lift a single-session `(1, 1)` `SubBurstCoupling` between `F₁` and `F₂` across lazy
`pushMultiSession I` for any `[DecidableEq I]` (including infinite `I`). -/
def SubBurstCoupling.pushMultiSession (I : Type) [DecidableEq I] {F₁ F₂ : PushComponent sig}
    (c : SubBurstCoupling (singleSubSystem F₁) (singleSubSystem F₂) 1 1) :
    SubBurstCoupling (singleSubSystem (TypedPush.pushMultiSession I F₁))
      (singleSubSystem (TypedPush.pushMultiSession I F₂)) 1 1 where
  Rel sc₁ sc₂ := sc₁.halted = ∅ ∧ sc₂.halted = ∅ ∧ ∀ i, match sc₁.node (), sc₂.node () with
    | s₁, s₂ => (s₁.sessions i = none ∧ s₂.sessions i = none ∧ i ∉ s₁.halted ∧ i ∉ s₂.halted) ∨
      ∃ a₁ a₂, s₁.sessions i = some a₁ ∧ s₂.sessions i = some a₂ ∧
        c.Rel (mkSlot a₁ (decide (i ∈ s₁.halted))) (mkSlot a₂ (decide (i ∈ s₂.halted)))
  init_coupling := ⟨PMF.pure (⟨fun _ => ⟨fun _ => none, ∅⟩, ∅⟩, ⟨fun _ => ⟨fun _ => none, ∅⟩, ∅⟩),
    fun _ h => (PMF.mem_support_pure_iff _ _).mp h ▸ ⟨rfl, rfl, fun _ => .inl ⟨rfl, rfl, by simp⟩⟩,
    by simp [eval_initState_singleSubSystem, TypedPush.pushMultiSession],
    by simp [eval_initState_singleSubSystem, TypedPush.pushMultiSession]⟩
  burst_match := by
    rintro ⟨n₁, _⟩ ⟨n₂, _⟩ ⟨rfl, rfl, hAll⟩ p ⟨i, m⟩
    obtain ⟨s₁, rfl⟩ : ∃ s, n₁ = fun _ => s := ⟨n₁ (), funext fun ⟨⟩ => rfl⟩
    obtain ⟨s₂, rfl⟩ : ∃ s, n₂ = fun _ => s := ⟨n₂ (), funext fun ⟨⟩ => rfl⟩
    dsimp only at hAll
    let sd (G : PushComponent sig) (s : PushSessionState I (Option G.State)) :=
      ((s.sessions i).elim G.init.eval PMF.pure).map (mkSlot · (decide (i ∈ s.halted)))
    obtain ⟨μ₀, hR₀, hF₀, hS₀, hn₁, hn₂⟩ : ∃ μ₀ : PMF (_ × _), (∀ u ∈ μ₀.support, c.Rel u.1 u.2) ∧
        μ₀.map Prod.fst = sd F₁ s₁ ∧ μ₀.map Prod.snd = sd F₂ s₂ ∧
        (s₁.sessions i = none → i ∉ s₁.halted) ∧ (s₂.sessions i = none → i ∉ s₂.halted) := by
      rcases hAll i with ⟨h1, h2, k1, k2⟩ | ⟨a₁, a₂, h1, h2, hr⟩
      · obtain ⟨μ₀, hR, hF, hS⟩ := c.init_coupling
        exact ⟨μ₀, hR, by simpa [sd, h1, k1, mkSlot, eval_initState_singleSubSystem] using hF,
          by simpa [sd, h2, k2, mkSlot, eval_initState_singleSubSystem] using hS,
          fun _ => k1, fun _ => k2⟩
      · exact ⟨PMF.pure (mkSlot a₁ _, mkSlot a₂ _), fun _ h =>
          (PMF.mem_support_pure_iff _ _).mp h ▸ hr,
          by simp [sd, h1], by simp [sd, h2], by simp [h1], by simp [h2]⟩
    let bm u hu := c.burst_match (hR₀ u hu) p m
    let K u := @dite _ (u ∈ μ₀.support) (Classical.propDecidable _)
      (fun hu => (bm u hu).choose) (fun _ => PMF.pure (⟨1, none, u.1⟩, ⟨1, none, u.2⟩))
    have hM : ∀ {G : PushComponent sig} (s : PushSessionState I (Option G.State)) pU pR,
        (s.sessions i = none → i ∉ s.halted) → μ₀.map pU = sd G s →
        (∀ u ∈ μ₀.support, (K u).map pR = ((singleSubSystem G).runBurst 1 p m (pU u)).eval) →
        (μ₀.bind K).map (putSlot i s ∘ pR) = ((singleSubSystem
          (TypedPush.pushMultiSession I G)).runBurst 1 p ⟨i, m⟩ ⟨fun _ => s, ∅⟩).eval :=
      fun {G} s pU pR hn hU hK =>
        let g u := ((singleSubSystem G).runBurst 1 p m u).eval.map (putSlot i s)
        (PMF.map_bind ..).trans ((PMF.bind_congr_on_support μ₀ _ (g ∘ pU) fun u hu =>
          (PMF.map_comp ..).symm.trans (congrArg (PMF.map _) (hK u hu))).trans
          ((PMF.bind_map μ₀ pU g).symm.trans ((congrArg (fun μ : PMF _ => μ.bind g) hU).trans
          ((PMF.bind_map ..).trans (eval_runBurst_pushMultiSession_eq (F := G) i p m s hn).symm))))
    refine ⟨(μ₀.bind K).map (Prod.map (putSlot i s₁) (putSlot i s₂)), fun q hq => ?_,
      (PMF.map_comp ..).trans (hM s₁ Prod.fst Prod.fst hn₁ hF₀ fun u hu => by
        simpa only [K, hu, ↓reduceDIte] using (bm u hu).choose_spec.right.left),
      (PMF.map_comp ..).trans (hM s₂ Prod.snd Prod.snd hn₂ hS₀ fun u hu => by
        simpa only [K, hu, ↓reduceDIte] using (bm u hu).choose_spec.right.right)⟩
    supp_cases hq with ⟨⟨r₁, r₂⟩, ⟨u, hu, hKu⟩, rfl⟩
    obtain ⟨hEx, hEq, hP⟩ :=
      (bm u hu).choose_spec.1 (r₁, r₂) (by simpa only [K, hu, ↓reduceDIte] using hKu)
    refine ⟨by simpa [putSlot] using hEx, congrArg (Option.map _) hEq, rfl, rfl, fun j => ?_⟩
    by_cases hj : j = i
    · subst j
      have hS {G : PushComponent sig} (s : PushSessionState I (Option G.State))
          (r : StandaloneBurstResult (singleSubSystem G)) : mkSlot (r.state.node ())
            (decide (i ∈ ((putSlot i s r).state.node ()).halted)) = r.state :=
        congrArg₂ SubCompState.mk (funext fun ⟨⟩ => rfl) (Finset.ext fun ⟨⟩ => by
          by_cases h : () ∈ r.state.halted <;> simp [putSlot, h])
      exact .inr ⟨r₁.state.node (), r₂.state.node (), by simp [putSlot], by simp [putSlot],
        (congrArg₂ c.Rel (hS s₁ r₁) (hS s₂ r₂)).mpr hP⟩
    · by_cases h1 : () ∈ r₁.state.halted <;> by_cases h2 : () ∈ r₂.state.halted <;>
        simpa [putSlot, hj, h1, h2] using hAll j

end SlotCongr

section StepSims

variable {Out I : Type} [DecidableEq Out] [DecidableEq I] [FinEnum I]
variable {envSig sig : PortSig} {outSig : Out → PortSig}

/-- Direct factor-`3` `StepBurstSim` from `parSessionSubSystem I F` to multiplexed eager
`pushMultiSessionEager I F` in any `AmbientContext ctx`. -/
def stepBurstSimParToMux (ctx : AmbientContext envSig outSig (multiPortSig I sig))
    (F : PushComponent sig) : StepBurstSim (plugSystem ctx (parSessionSubSystem I F))
      (plugSystem ctx ((pushJointMux I sig).plugSub
        (singleSubSystem (pushMultiSessionEager I F)))) 3 :=
  stepBurstSimPlugSystemOfOne ctx (subBurstCouplingParToMux I F)
    (fun p => ⟨p.ssid, p.port, rfl, rfl⟩) (fun p => ⟨.inl (), .inl p, rfl, rfl⟩)

/-- Initial-state coupling witness for `stepBurstSimParToMux`. -/
theorem exists_init_coupling_parToMux [FinEnum Out]
    (ctx : AmbientContext envSig outSig (multiPortSig I sig)) (F : PushComponent sig)
    (aux : List Bool) :
    ∃ μ₀ : PMF (SystemState (plugSystem ctx (parSessionSubSystem I F)) × SystemState (plugSystem ctx
        ((pushJointMux I sig).plugSub (singleSubSystem (pushMultiSessionEager I F))))),
      (∀ st ∈ μ₀.support, (stepBurstSimParToMux ctx F).Rel
        (SchedulerState.initial aux, st.1) (SchedulerState.initial aux, st.2)) ∧
      μ₀.map Prod.fst = (initSystem (plugSystem ctx (parSessionSubSystem I F))).eval ∧
      μ₀.map Prod.snd = (initSystem (plugSystem ctx ((pushJointMux I sig).plugSub
        (singleSubSystem (pushMultiSessionEager I F))))).eval :=
  exists_init_coupling_plugSystem_of_one ctx (subBurstCouplingParToMux I F)
    (fun p => ⟨p.ssid, p.port, rfl, rfl⟩) (fun p => ⟨.inl (), .inl p, rfl, rfl⟩) aux

/-- Direct factor-`3` `StepBurstSim` from eager `pushMultiSessionEager I F` to demultiplexed
`parSessionSubSystem I F` in any `AmbientContext ctx`. -/
def stepBurstSimEagerToDemux (ctx : AmbientContext envSig outSig (jointPortSig I sig))
    (F : PushComponent sig) :
    StepBurstSim (plugSystem ctx (singleSubSystem (pushMultiSessionEager I F)))
      (plugSystem ctx ((pushJointDemux I sig).plugSub (parSessionSubSystem I F))) 3 :=
  stepBurstSimPlugSystemOfOne ctx (subBurstCouplingEagerToDemux I F)
    (fun p => ⟨(), p, rfl, rfl⟩) (fun p => ⟨.inl (), .inl p, rfl, rfl⟩)

/-- Initial-state coupling witness for `stepBurstSimEagerToDemux`. -/
theorem exists_init_coupling_eagerToDemux [FinEnum Out]
    (ctx : AmbientContext envSig outSig (jointPortSig I sig)) (F : PushComponent sig)
    (aux : List Bool) :
    ∃ μ₀ : PMF (SystemState (plugSystem ctx (singleSubSystem (pushMultiSessionEager I F))) ×
        SystemState (plugSystem ctx ((pushJointDemux I sig).plugSub (parSessionSubSystem I F)))),
      (∀ st ∈ μ₀.support, (stepBurstSimEagerToDemux ctx F).Rel
        (SchedulerState.initial aux, st.1) (SchedulerState.initial aux, st.2)) ∧
      μ₀.map Prod.fst =
        (initSystem (plugSystem ctx (singleSubSystem (pushMultiSessionEager I F)))).eval ∧
      μ₀.map Prod.snd = (initSystem (plugSystem ctx ((pushJointDemux I sig).plugSub
        (parSessionSubSystem I F)))).eval :=
  exists_init_coupling_plugSystem_of_one ctx (subBurstCouplingEagerToDemux I F)
    (fun p => ⟨(), p, rfl, rfl⟩) (fun p => ⟨.inl (), .inl p, rfl, rfl⟩) aux

/-- Lift a standalone `(1, b)` burst coupling from `pushMultiSessionEager I F` to `πHat` into a
`StepBurstSim` from `parSessionSubSystem I F` to `(pushJointMux I sig).plugSub πHat` (`b + 2`). -/
def stepBurstSimParOfJointCoupling {Sub : Type} [DecidableEq Sub] [FinEnum Sub]
    {subSig : Sub → PortSig} (ctx : AmbientContext envSig outSig (multiPortSig I sig))
    {F : PushComponent sig} {πHat : SubSystem (jointPortSig I sig) subSig} {b : ℕ}
    (c : SubBurstCoupling (singleSubSystem (pushMultiSessionEager I F)) πHat 1 b) :
    StepBurstSim (plugSystem ctx (parSessionSubSystem I F))
      (plugSystem ctx ((pushJointMux I sig).plugSub πHat)) (b + 2) :=
  (stepBurstSimPlugSystemOfOne ctx ((subBurstCouplingParToMux I F).trans
      (c.portRouter (muxInputEquiv I sig) (muxOutputEquiv I sig).symm))
    (fun p => ⟨p.ssid, p.port, rfl, rfl⟩) (fun p => ⟨.inl (), .inl p, rfl, rfl⟩)).mono (by omega)

/-- Initial-state coupling witness for `stepBurstSimParOfJointCoupling`. -/
theorem exists_init_coupling_parOfJointCoupling [FinEnum Out] {Sub : Type} [DecidableEq Sub]
    [FinEnum Sub] {subSig : Sub → PortSig}
    (ctx : AmbientContext envSig outSig (multiPortSig I sig)) {F : PushComponent sig}
    {πHat : SubSystem (jointPortSig I sig) subSig} {b : ℕ}
    (c : SubBurstCoupling (singleSubSystem (pushMultiSessionEager I F)) πHat 1 b)
    (aux : List Bool) :
    ∃ μ₀ : PMF (SystemState (plugSystem ctx (parSessionSubSystem I F)) ×
        SystemState (plugSystem ctx ((pushJointMux I sig).plugSub πHat))),
      (∀ st ∈ μ₀.support, (stepBurstSimParOfJointCoupling ctx c).Rel
        (SchedulerState.initial aux, st.1) (SchedulerState.initial aux, st.2)) ∧
      μ₀.map Prod.fst = (initSystem (plugSystem ctx (parSessionSubSystem I F))).eval ∧
      μ₀.map Prod.snd = (initSystem (plugSystem ctx ((pushJointMux I sig).plugSub πHat))).eval :=
  exists_init_coupling_plugSystem_of_one ctx ((subBurstCouplingParToMux I F).trans
      (c.portRouter (muxInputEquiv I sig) (muxOutputEquiv I sig).symm))
    (fun p => ⟨p.ssid, p.port, rfl, rfl⟩) (fun p => ⟨.inl (), .inl p, rfl, rfl⟩) aux

end StepSims

end RouterBursts

end Cslib.Crypto.Protocols.UC.TypedPush
