/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.TypedPush.Adaptive.PullBridge
public import CslibFrontier.Crypto.Protocols.UC.TypedPush.UCCompose.Defs
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Probability.PMF.Option.Compare
import CslibFrontier.Tactic.SuppCases

/-!
# Modular Adaptive Corruption Router and Evolution for `UC.TypedPush`

This module defines the singleton adaptive-protocol subsystem (`adaptiveProtoSub`) and the
standalone, deterministic, zero-sampling-call adaptive corruption router `SubContext`
(`adaptiveRouterCtx`) over
`CslibFrontier/Crypto/Protocols/UC/TypedPush/Compose.lean` (advancing `#8377`).

The router wraps *any* inner `SubSystem` exposing `adaptiveInnerSig` (`.party`, `.net`, `.corrupt`,
`.report` inputs; `.party`, `.net`, `.report` outputs). It owns `corrupted : Finset (Fin n)` and a
one-slot `AdaptiveRouterPending` return tag, drops environment calls to corrupted parties and
adversary calls to honest parties without activating the inner subsystem, answers `.status` in one
step, rejects new corruptions in `.static` mode, and forwards each newly corrupted party
`i ∉ corrupted` on `.inner .corrupt` at most once in `.adaptive` mode (using `.inner .report` for
already-corrupted parties). Standalone burst-coupling congruence and the exact `(1, 3)`
decomposition of `UC.AdaptiveProtocol` live in
`CslibFrontier/Crypto/Protocols/UC/TypedPush/Adaptive/RouterBurst.lean`.

## Model and scope

All definitions and theorems are original library infrastructure (no cited theorem) in the
statistical, unbounded-local-computation, call-bounded, single-token push runtime and the snapshot
adaptive-corruption model of `UC.Adaptive` (no PPT/Word-RAM running-time bounds and no
[Canetti2020] §7.1.1 write-once storage enforcement). The evolution theorems hold for *arbitrary*
native `AmbientContext`s and *arbitrary* native (possibly multi-node, probabilistic, yielding, or
halting) inner subsystems.

## Main definitions

* `Cslib.Crypto.Protocols.UC.TypedPush.adaptiveProtoSub`: singleton adaptive-protocol subsystem.
* `Cslib.Crypto.Protocols.UC.TypedPush.AdaptiveInnerIn`, `AdaptiveInnerOut`, `adaptiveInnerSig`:
  unrouted corruptible inner-subsystem boundary signature.
* `Cslib.Crypto.Protocols.UC.TypedPush.AdaptiveRouterPending`, `AdaptiveRouterNodeState`,
  `AdaptiveRouterIn`, `AdaptiveRouterOut`, `adaptiveRouterSig`, `adaptiveRouterStep`,
  `adaptiveRouterComp`, `adaptiveRouterCtx`, `adaptiveRouterFreshCorruptions`: pure adaptive
  corruption router component, `SubContext`, and wire-log extractor for fresh corruptions.

## Main results

* `Cslib.Crypto.Protocols.UC.TypedPush.eval_initState_plugSub_unit`: initialization factorization
  for `Unit`-node `SubContext.plugSub`.
* `Cslib.Crypto.Protocols.UC.TypedPush.support_runFrom_plugSystem_adaptiveRouter_mono`,
  `support_runFull_plugSystem_adaptiveRouter_corrupted`: monotonicity, one-shot `List.Nodup`
  fresh-corruption provenance, exact `corrupted` characterization, and `.static`-mode freeze in
  arbitrary `plugSystem` networks.

## Interface lemmas

`adaptiveRouterCtx_plugSub_entersNode`, `isBounded_adaptiveRouterComp`,
`runBurst_singletonSub_emit`, `eval_run_eq_of_burstSim_none_eq_zero`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], §3.1.2 (single-token activation,
  JACM pp. 28:23–28:24) and §7.1–§7.2 (adaptive corruption background, JACM pp. 28:69–28:74).
-/

public section

namespace Cslib.Crypto.Protocols.UC.TypedPush

open Cslib.Probability

/-! ### Singleton subsystem and shared `plugSystem` helpers -/

/-- One-step standalone burst of `singletonSub C` when `C.handle` emits on a fixed port `op`
after sampling from `m`. -/
theorem runBurst_singletonSub_emit {sig : PortSig} {α : Type} (C : PushComponent sig)
    (p : sig.InPort) (msg : sig.inMsg p)
    (n₁ : (u : Unit) → ((singletonSub C).comp u).State)
    (m : ProbComp α) (op : sig.OutPort) (mk : α → sig.outMsg op) (st : α → C.State)
    (hh : C.handle ⟨p, msg⟩ (n₁ ()) = m >>= fun y => pure (.emit op (mk y), st y)) :
    (singletonSub C).runBurst 1 p msg ⟨n₁, ∅⟩ =
      (fun y => ⟨1, some (.emit op (mk y)), ⟨fun _ => st y, ∅⟩⟩) <$> m := by
  change (singletonSub C).runBurstFrom 1 ⟨(), ⟨p, msg⟩⟩ ⟨n₁, ∅⟩ = _
  rw [SubSystem.runBurstFrom]
  simp only [Finset.notMem_empty, ↓reduceIte]
  change (C.handle ⟨p, msg⟩ (n₁ ()) >>= _) = _
  rw [hh, ← bind_pure_comp]
  refine (bind_assoc ..).trans (bind_congr fun y => (pure_bind ..).trans ?_)
  exact congrArg pure (congrArg (StandaloneBurstResult.mk 1 _)
    (congrArg (fun f => SubCompState.mk (sub := (singletonSub C).comp) f ∅)
      (funext fun (u : Unit) => match u with | () => Function.update_self () (st y) n₁)))

/-- Singleton `SubSystem` wrapping `adaptiveProtoComp mode P κ C₀`. -/
abbrev adaptiveProtoSub {n : ℕ} {In Out NetQ NetR View : Type}
    (mode : UC.CorruptionMode) (P : UC.AdaptiveProtocol n In Out NetQ NetR View)
    (κ : ℕ) (C₀ : Finset (Fin n)) :
    SubSystem (adaptiveProtoSig n In Out NetQ NetR View)
      (fun _ : Unit => adaptiveProtoSig n In Out NetQ NetR View) :=
  singletonSub (adaptiveProtoComp mode P κ C₀)

private theorem piTypedEval_unit {β : Unit → Type} (c : ∀ u, ProbComp (β u)) :
    piTypedEval c = (c ()).eval.map fun s => fun | () => s := by
  rw [piTypedEval]
  change (ProbComp.eval (OracleComp.pi fun k : Fin 1 => c (FinEnum.equiv.symm k))).map _ = _
  rw [OracleComp.pi_succ, OracleComp.pi_zero]
  simp only [pmf_norm]
  exact (PMF.map_bind ..).trans (congrArg (c ()).eval.bind (funext fun _ =>
    (PMF.pure_map ..).trans (congrArg PMF.pure (funext fun ⟨⟩ => rfl))))

/-- Factor `(mid.plugSub inner).initState.eval` for any `Unit`-indexed `SubContext mid` and any
`SubSystem inner` by reusing `eval_initSystem_plugSystem`. -/
theorem eval_initState_plugSub_unit {Sub : Type} [FinEnum Sub]
    {midSig bdrySig rSig : PortSig} {subSig : Sub → PortSig}
    (mid : SubContext midSig (fun _ : Unit => rSig) bdrySig)
    (inner : SubSystem bdrySig subSig) :
    (mid.plugSub inner).initState.eval =
      (mid.comp ()).init.eval.bind fun sr =>
        inner.initState.eval.map fun sc =>
          ⟨fun | .inl () => sr | .inr s => sc.node s, ∅⟩ := by
  let dctx : AmbientContext midSig.dual (fun _ : Unit => rSig) bdrySig :=
    { env := EnvComponent.stateless fun _ => .decide false
      outComp := mid.comp
      fromEnv := mid.entry
      fromOuter := mid.fromNode
      fromSub := mid.fromSub }
  have hL : (initSystem (plugSystem dctx inner)).eval.map (fun st =>
      (⟨st.node, ∅⟩ : SubCompState (mid.plugSub inner).comp)) =
      (mid.plugSub inner).initState.eval := by
    rw [eval_initSystem]
    simp only [dctx, plugSystem, EnvComponent.stateless, EnvComponent.ofPure, SubSystem.initState,
      pmf_norm, Function.comp_def]
    rfl
  rw [← hL, eval_initSystem_plugSystem dctx inner]
  simp only [dctx, EnvComponent.stateless, EnvComponent.ofPure, piTypedEval_unit,
    pmf_norm, Function.comp_def]
  refine congrArg (mid.comp ()).init.eval.bind (funext fun sr =>
    congrArg (fun f : SubCompState inner.comp → SubCompState (mid.plugSub inner).comp =>
      inner.initState.eval.map f) (funext fun sc =>
        congrArg (SubCompState.mk · ∅) (funext fun | .inl () => rfl | .inr _ => rfl)))

/-- Exact `Option Bool` equality from a `BurstSim S₁ S₂ k` once `S₁` terminates with zero timeout
at fuel `f₁` and `k * f₁ ≤ f₂`. -/
theorem eval_run_eq_of_burstSim_none_eq_zero {Node₁ Node₂ : Type}
    [DecidableEq Node₁] [FinEnum Node₁] [DecidableEq Node₂] [FinEnum Node₂]
    {eSig₁ eSig₂ : PortSig} {nSig₁ : Node₁ → PortSig} {nSig₂ : Node₂ → PortSig}
    {S₁ : TypedSystem eSig₁ nSig₁} {S₂ : TypedSystem eSig₂ nSig₂}
    {k f₁ f₂ : ℕ} (bs : BurstSim S₁ S₂ k) (aux : List Bool)
    (hInit : ∃ μ₀ : PMF (SystemState S₁ × SystemState S₂),
      (∀ st ∈ μ₀.support, bs.Rel (SchedulerState.initial aux, st.1)
        (SchedulerState.initial aux, st.2)) ∧
      μ₀.map Prod.fst = (initSystem S₁).eval ∧ μ₀.map Prod.snd = (initSystem S₂).eval)
    (hnone : (run S₁ aux f₁).eval none = 0) (hfuel : k * f₁ ≤ f₂) :
    (run S₂ aux f₂).eval = (run S₁ aux f₁).eval := by
  have hle := eval_run_burst_le bs aux hInit
  have hk : 1 ≤ k := by
    by_contra hk0
    have hk' : k = 0 := by omega
    obtain ⟨o, ho⟩ := ((run S₁ aux f₁).eval).support_nonempty
    refine ho ?_
    cases o with
    | none => exact hnone
    | some b =>
      have h0 := hle.1 f₁ b
      rw [hk', Nat.mul_zero, eval_run_zero, PMF.pure_apply_of_ne _ _ (by simp)] at h0
      exact le_antisymm h0 zero_le
  have hf12 : f₁ ≤ f₂ := (Nat.le_mul_of_pos_left f₁ hk).trans hfuel
  refine PMF.ext_of_apply_some fun b => le_antisymm ?_ ?_
  · exact (hle.2 f₂ b).trans
      (congrArg (· (some b)) (eval_run_eq_of_none_eq_zero S₁ aux hnone hf12)).le
  · exact (hle.1 f₁ b).trans (eval_run_some_mono S₂ aux (Nat.mul_comm f₁ k ▸ hfuel) b)

/-! ### Standalone adaptive corruption router (`adaptiveRouterComp`, `adaptiveRouterCtx`) -/

/-- Input port labels of an unrouted corruptible inner subsystem behind `adaptiveRouterCtx`. -/
inductive AdaptiveInnerIn : Type
  /-- Activate party `i` with input `x` (already gated by the router). -/
  | party
  /-- Deliver a protocol network query. -/
  | net
  /-- Freshly corrupt party `i` (apply `onCorrupt` and return its `CorruptionReport`). -/
  | corrupt
  /-- Read the `CorruptionReport` of an already-corrupted party `i` without re-running
  `onCorrupt`. -/
  | report
  deriving DecidableEq, Repr

/-- Output port labels of an unrouted corruptible inner subsystem behind `adaptiveRouterCtx`. -/
inductive AdaptiveInnerOut : Type
  /-- Reply to a `.party` activation. -/
  | party
  /-- Reply to a `.net` query. -/
  | net
  /-- Corruption report replying to `.corrupt` or `.report`. -/
  | report
  deriving DecidableEq, Repr

/-- Boundary port signature of an unrouted corruptible inner subsystem. -/
abbrev adaptiveInnerSig (n : ℕ) (In Out NetQ NetR View : Type) : PortSig where
  InPort := AdaptiveInnerIn
  inMsg
    | .party => Fin n × In
    | .net => NetQ
    | .corrupt => Fin n
    | .report => Fin n
  OutPort := AdaptiveInnerOut
  outMsg
    | .party => Option Out
    | .net => NetR
    | .report => UC.CorruptionReport View

/-- One-slot return tag tracking which outer caller is awaiting the inner subsystem's reply. -/
inductive AdaptiveRouterPending : Type
  /-- No inner activation is in flight. -/
  | idle
  /-- Awaiting an inner `.party` reply for the environment. -/
  | envParty
  /-- Awaiting an inner `.party` reply for the adversary. -/
  | advParty
  /-- Awaiting an inner `.net` reply for the adversary. -/
  | advNet
  /-- Awaiting an inner `.report` reply for the adversary. -/
  | advCorrupt
  deriving DecidableEq, Repr

/-- Local state of the standalone `adaptiveRouterComp`: the monotonically growing set of corrupted
parties and the pending inner-call return tag. -/
structure AdaptiveRouterNodeState (n : ℕ) : Type where
  /-- Currently corrupted parties. -/
  corrupted : Finset (Fin n)
  /-- Return-routing tag for an in-flight inner call. -/
  pending : AdaptiveRouterPending
  deriving DecidableEq

/-- Input port labels of `adaptiveRouterComp`: outer boundary inputs and inner subsystem replies. -/
inductive AdaptiveRouterIn : Type
  /-- Input arriving from the outer `adaptiveProtoSig` boundary. -/
  | outer (port : PushProtoIn)
  /-- Reply arriving from the inner `adaptiveInnerSig` subsystem. -/
  | inner (port : AdaptiveInnerOut)
  deriving DecidableEq, Repr

/-- Output port labels of `adaptiveRouterComp`: outer boundary replies and inner subsystem calls. -/
inductive AdaptiveRouterOut : Type
  /-- Output leaving to the outer `adaptiveProtoSig` boundary. -/
  | outer (port : PushProtoOut)
  /-- Call forwarded into the inner `adaptiveInnerSig` subsystem. -/
  | inner (port : AdaptiveInnerIn)
  deriving DecidableEq, Repr

/-- Local port signature of `adaptiveRouterComp`. -/
abbrev adaptiveRouterSig (n : ℕ) (In Out NetQ NetR View : Type) : PortSig where
  InPort := AdaptiveRouterIn
  inMsg
    | .outer p => (adaptiveProtoSig n In Out NetQ NetR View).inMsg p
    | .inner q => (adaptiveInnerSig n In Out NetQ NetR View).outMsg q
  OutPort := AdaptiveRouterOut
  outMsg
    | .outer p => (adaptiveProtoSig n In Out NetQ NetR View).outMsg p
    | .inner q => (adaptiveInnerSig n In Out NetQ NetR View).inMsg q

/-- Pure transition function of `adaptiveRouterComp`. On outer `.netQuery (.corrupt i)` with
`i ∉ s.corrupted`, `.static` mode returns `.corrupt none` immediately while `.adaptive` mode
inserts `i` into `s.corrupted` before forwarding `.inner .corrupt i`. Unmatched inner replies yield
and reset `pending` to `.idle`. -/
@[expose] def adaptiveRouterStep {n : ℕ} {In Out NetQ NetR View : Type}
    (mode : UC.CorruptionMode)
    (inp : PortInput (adaptiveRouterSig n In Out NetQ NetR View))
    (s : AdaptiveRouterNodeState n) :
    PushOutcome (adaptiveRouterSig n In Out NetQ NetR View) × AdaptiveRouterNodeState n :=
  match inp with
  | ⟨.outer .partyQuery, .status⟩ =>
    (.emit (.outer .partyReply) (.status s.corrupted), { s with pending := .idle })
  | ⟨.outer .partyQuery, .party i x⟩ =>
    if i ∈ s.corrupted then
      (.emit (.outer .partyReply) (.party none), { s with pending := .idle })
    else
      (.emit (.inner .party) (i, x), { s with pending := .envParty })
  | ⟨.outer .netQuery, .party i x⟩ =>
    if i ∈ s.corrupted then
      (.emit (.inner .party) (i, x), { s with pending := .advParty })
    else
      (.emit (.outer .netReply) (.party none), { s with pending := .idle })
  | ⟨.outer .netQuery, .net q⟩ =>
    (.emit (.inner .net) q, { s with pending := .advNet })
  | ⟨.outer .netQuery, .corrupt i⟩ =>
    if i ∈ s.corrupted then
      (.emit (.inner .report) i, { s with pending := .advCorrupt })
    else
      match mode with
      | .static => (.emit (.outer .netReply) (.corrupt none), { s with pending := .idle })
      | .adaptive =>
        (.emit (.inner .corrupt) i, { corrupted := insert i s.corrupted, pending := .advCorrupt })
  | ⟨.inner .party, o⟩ =>
    match s.pending with
    | .envParty => (.emit (.outer .partyReply) (.party o), { s with pending := .idle })
    | .advParty => (.emit (.outer .netReply) (.party o), { s with pending := .idle })
    | _ => (.yield, { s with pending := .idle })
  | ⟨.inner .net, r⟩ =>
    match s.pending with
    | .advNet => (.emit (.outer .netReply) (.net r), { s with pending := .idle })
    | _ => (.yield, { s with pending := .idle })
  | ⟨.inner .report, rep⟩ =>
    match s.pending with
    | .advCorrupt => (.emit (.outer .netReply) (.corrupt (some rep)), { s with pending := .idle })
    | _ => (.yield, { s with pending := .idle })

/-- Deterministic standalone adaptive corruption router component initialized with `C₀`. -/
@[expose] def adaptiveRouterComp {n : ℕ} {In Out NetQ NetR View : Type}
    (mode : UC.CorruptionMode) (C₀ : Finset (Fin n)) :
    PushComponent (adaptiveRouterSig n In Out NetQ NetR View) :=
  PushComponent.ofPure (AdaptiveRouterNodeState n) ⟨C₀, .idle⟩ (adaptiveRouterStep mode)

/-- `adaptiveRouterComp` makes zero sampling calls on initialization and every activation. -/
theorem isBounded_adaptiveRouterComp {n : ℕ} {In Out NetQ NetR View : Type}
    (mode : UC.CorruptionMode) (C₀ : Finset (Fin n)) :
    (adaptiveRouterComp (In := In) (Out := Out) (NetQ := NetQ) (NetR := NetR) (View := View)
      mode C₀).IsBounded 0 :=
  PushComponent.isBounded_ofPure _ _ _

/-- Modular `SubContext` interposing `adaptiveRouterComp mode C₀` around any inner `SubSystem` of
boundary `adaptiveInnerSig n In Out NetQ NetR View`. -/
@[expose] def adaptiveRouterCtx {n : ℕ} {In Out NetQ NetR View : Type}
    (mode : UC.CorruptionMode) (C₀ : Finset (Fin n)) :
    SubContext (adaptiveProtoSig n In Out NetQ NetR View)
      (fun _ : Unit => adaptiveRouterSig n In Out NetQ NetR View)
      (adaptiveInnerSig n In Out NetQ NetR View) where
  comp _ := adaptiveRouterComp mode C₀
  entry p := .toOuter () (.outer p)
  fromNode
    | (), .outer p => .toEnv p
    | (), .inner q => .toSub q
  fromSub q := .toNode () (.inner q)

/-- Every boundary entry of `(adaptiveRouterCtx mode C₀).plugSub inner` lands directly on the
router node `.inl ()`. -/
theorem adaptiveRouterCtx_plugSub_entersNode {Sub : Type} {n : ℕ} {In Out NetQ NetR View : Type}
    {subSig : Sub → PortSig} (mode : UC.CorruptionMode) (C₀ : Finset (Fin n))
    (inner : SubSystem (adaptiveInnerSig n In Out NetQ NetR View) subSig) :
    ((adaptiveRouterCtx mode C₀).plugSub inner).EntersNode :=
  fun p => ⟨.inl (), .outer p, rfl, rfl⟩

/-! ### Corruption-set evolution over arbitrary `plugSystem` networks -/

section RouterEvolution

variable {OutNode Sub : Type} {n : ℕ} {In Out NetQ NetR View : Type}
  {envSig : PortSig} {outSig : OutNode → PortSig} {subSig : Sub → PortSig}

/-- Extract the chronological list of fresh `.inner .corrupt` party indices emitted by the router
node `.inr (.inl ())` in `plugSystem ctx ((adaptiveRouterCtx mode C₀).plugSub inner)`. -/
@[expose] def adaptiveRouterFreshCorruptions
    (log : List (TraceEntry envSig
      (Sum.elim outSig (Sum.elim (fun _ : Unit => adaptiveRouterSig n In Out NetQ NetR View)
        subSig)))) : List (Fin n) :=
  log.filterMap fun
    | .fromNode (.inr (.inl ())) (.inner .corrupt) i => some i
    | _ => none

private theorem adaptiveRouterStep_corrupt_spec (mode : UC.CorruptionMode)
    (inp : PortInput (adaptiveRouterSig n In Out NetQ NetR View))
    (s : AdaptiveRouterNodeState n) :
    let res := adaptiveRouterStep mode inp s
    (res.2.corrupted = s.corrupted ∧ ∀ i, res.1 ≠ .emit (.inner .corrupt) i) ∨
      (∃ i, mode = .adaptive ∧ i ∉ s.corrupted ∧ res.2.corrupted = insert i s.corrupted ∧
        res.1 = .emit (.inner .corrupt) i) := by
  rcases inp with ⟨p, msg⟩
  cases p with
  | outer op =>
    cases op with
    | partyQuery =>
      cases msg with
      | status => exact Or.inl ⟨rfl, fun _ h => by cases h⟩
      | party i x =>
        dsimp only [adaptiveRouterStep]
        split_ifs <;> exact Or.inl ⟨rfl, fun _ h => by cases h⟩
    | netQuery =>
      cases msg with
      | party i x =>
        dsimp only [adaptiveRouterStep]
        split_ifs <;> exact Or.inl ⟨rfl, fun _ h => by cases h⟩
      | net q => exact Or.inl ⟨rfl, fun _ h => by cases h⟩
      | corrupt i =>
        dsimp only [adaptiveRouterStep]
        by_cases hi : i ∈ s.corrupted
        · simp only [hi, ↓reduceIte]
          exact Or.inl ⟨trivial, fun _ h => by cases h⟩
        · simp only [hi, ↓reduceIte]
          cases mode with
          | static => exact Or.inl ⟨rfl, fun _ h => by cases h⟩
          | adaptive => exact Or.inr ⟨i, rfl, hi, rfl, rfl⟩
  | inner iq =>
    cases iq <;> cases hp : s.pending <;>
      exact Or.inl ⟨by simp [adaptiveRouterStep, hp], fun _ h => by
        simp [adaptiveRouterStep, hp] at h⟩

private theorem freshCorruptions_stepNode_router [DecidableEq OutNode] [DecidableEq Sub]
    (W : Wiring envSig (Sum.elim outSig
      (Sum.elim (fun _ : Unit => adaptiveRouterSig n In Out NetQ NetR View) subSig)))
    (ts : SchedulerState envSig (Sum.elim outSig
      (Sum.elim (fun _ : Unit => adaptiveRouterSig n In Out NetQ NetR View) subSig)))
    (out : PushOutcome (adaptiveRouterSig n In Out NetQ NetR View))
    (hne : ∀ i, out ≠ .emit (.inner .corrupt) i) :
    adaptiveRouterFreshCorruptions (ts.stepNode W (.inr (.inl ())) out).wireLog =
      adaptiveRouterFreshCorruptions ts.wireLog := by
  cases out with
  | yield | halt => rfl
  | emit p msg =>
    simp only [SchedulerState.stepNode, adaptiveRouterFreshCorruptions,
      List.filterMap_append, List.filterMap_cons, List.filterMap_nil]
    cases p with
    | outer _ => simp
    | inner q =>
      cases q with
      | corrupt => exact (hne msg rfl).elim
      | party | net | report => simp

private theorem support_step_plugSystem_adaptiveRouter [DecidableEq OutNode] [DecidableEq Sub]
    (ctx : AmbientContext envSig outSig (adaptiveProtoSig n In Out NetQ NetR View))
    (mode : UC.CorruptionMode) (C₀ : Finset (Fin n))
    (inner : SubSystem (adaptiveInnerSig n In Out NetQ NetR View) subSig)
    {ts ts' : SchedulerState envSig (Sum.elim outSig
      (Sum.elim (fun _ : Unit => adaptiveRouterSig n In Out NetQ NetR View) subSig))}
    {st st' : SystemState (plugSystem ctx ((adaptiveRouterCtx mode C₀).plugSub inner))}
    (hmem : (ts', st') ∈
      (step (plugSystem ctx ((adaptiveRouterCtx mode C₀).plugSub inner)) ts st).eval.support) :
    ((st'.node (.inr (.inl ()))).corrupted = (st.node (.inr (.inl ()))).corrupted ∧
      adaptiveRouterFreshCorruptions ts'.wireLog = adaptiveRouterFreshCorruptions ts.wireLog) ∨
    (∃ i, mode = .adaptive ∧ i ∉ (st.node (.inr (.inl ()))).corrupted ∧
      (st'.node (.inr (.inl ()))).corrupted = insert i (st.node (.inr (.inl ()))).corrupted ∧
      adaptiveRouterFreshCorruptions ts'.wireLog =
        adaptiveRouterFreshCorruptions ts.wireLog ++ [i]) := by
  cases ho : ts.output with
  | some _ =>
    supp_cases hmem [step, ho]
    exact Or.inl ⟨rfl, rfl⟩
  | none =>
    cases ht : ts.token with
    | env d =>
      supp_cases hmem [step, ho, ht] with ⟨⟨out, _⟩, _, rfl, rfl⟩
      refine Or.inl ⟨rfl, ?_⟩
      cases out <;> simp [adaptiveRouterFreshCorruptions]
    | node u inp =>
      by_cases hh : u ∈ ts.halted
      · supp_cases hmem [step, ho, ht, hh, ↓reduceIte]
        exact Or.inl ⟨rfl, rfl⟩
      · supp_cases hmem [step, ho, ht, hh, ↓reduceIte] with ⟨⟨out, s'⟩, hs, rfl, rfl⟩
        rcases u with o | (u₀ | s)
        · refine Or.inl ⟨by rw [SystemState.updateNode_node_ne st (by simp)], ?_⟩
          cases out <;> simp [SchedulerState.stepNode, adaptiveRouterFreshCorruptions]
        · cases u₀
          have hseq : (out, s') = adaptiveRouterStep mode inp (st.node (.inr (.inl ()))) :=
            (PMF.mem_support_pure_iff _ _).mp (by
              change (out, s') ∈ (ProbComp.eval
                (pure (adaptiveRouterStep mode inp (st.node (.inr (.inl ())))))).support at hs
              rw [ProbComp.eval_pure] at hs
              exact hs)
          have hout_eq : out = (adaptiveRouterStep mode inp (st.node (.inr (.inl ())))).1 :=
            congrArg Prod.fst hseq
          have hs'_eq : (s' : AdaptiveRouterNodeState n) =
              (adaptiveRouterStep mode inp (st.node (.inr (.inl ())))).2 :=
            congrArg Prod.snd hseq
          simp only [SystemState.updateNode_node_self]
          rcases adaptiveRouterStep_corrupt_spec mode inp (st.node (.inr (.inl ()))) with
            ⟨hC, hne⟩ | ⟨i, hm, hi, hC, hout⟩
          · exact Or.inl ⟨(congrArg AdaptiveRouterNodeState.corrupted hs'_eq).trans hC,
              freshCorruptions_stepNode_router _ ts out fun j h => hne j (hout_eq.symm.trans h)⟩
          · refine Or.inr ⟨i, hm, hi,
              (congrArg AdaptiveRouterNodeState.corrupted hs'_eq).trans hC, ?_⟩
            exact (congrArg (fun o => adaptiveRouterFreshCorruptions
              (ts.stepNode (plugSystem ctx ((adaptiveRouterCtx mode C₀).plugSub inner)).wiring
                (.inr (.inl ())) o).wireLog) (hout_eq.trans hout)).trans
              (by simp [SchedulerState.stepNode, adaptiveRouterFreshCorruptions])
        · refine Or.inl ⟨by rw [SystemState.updateNode_node_ne st (by simp)], ?_⟩
          cases out <;> simp [SchedulerState.stepNode, adaptiveRouterFreshCorruptions]

/-- **Monotonicity of the modular router's corruption set**: in any `plugSystem` embedding of
`(adaptiveRouterCtx mode C₀).plugSub inner`, `corrupted` never shrinks across `runFrom`. -/
theorem support_runFrom_plugSystem_adaptiveRouter_mono [DecidableEq OutNode] [DecidableEq Sub]
    (ctx : AmbientContext envSig outSig (adaptiveProtoSig n In Out NetQ NetR View))
    (mode : UC.CorruptionMode) (C₀ : Finset (Fin n))
    (inner : SubSystem (adaptiveInnerSig n In Out NetQ NetR View) subSig) (fuel : ℕ)
    {ts ts' : SchedulerState envSig (Sum.elim outSig
      (Sum.elim (fun _ : Unit => adaptiveRouterSig n In Out NetQ NetR View) subSig))}
    {st st' : SystemState (plugSystem ctx ((adaptiveRouterCtx mode C₀).plugSub inner))}
    (hmem : (ts', st') ∈
      (runFrom (plugSystem ctx ((adaptiveRouterCtx mode C₀).plugSub inner))
        fuel ts st).eval.support) :
    (st.node (.inr (.inl ()))).corrupted ⊆ (st'.node (.inr (.inl ()))).corrupted := by
  induction fuel generalizing ts st with
  | zero =>
    supp_cases hmem [runFrom_zero]
    exact Finset.Subset.refl _
  | succ fuel ih =>
    rw [runFrom_succ] at hmem
    supp_cases hmem with ⟨⟨ts₁, st₁⟩, h₁, h₂⟩
    have hsub : (st.node (.inr (.inl ()))).corrupted ⊆ (st₁.node (.inr (.inl ()))).corrupted := by
      rcases support_step_plugSystem_adaptiveRouter ctx mode C₀ inner h₁ with
        ⟨hC, _⟩ | ⟨i, _, _, hC, _⟩
      · exact hC.symm.subset
      · exact hC ▸ Finset.subset_insert i _
    exact hsub.trans (ih h₂)

/-- **Exact reachable corruption-set characterization and one-shot fresh corruption**: for
*arbitrary* native `AmbientContext ctx` and *arbitrary* native inner `SubSystem inner`, in every
reachable state of `runFull (plugSystem ctx ((adaptiveRouterCtx mode C₀).plugSub inner)) aux fuel`,
the list `fc := adaptiveRouterFreshCorruptions ts.wireLog` of fresh `.corrupt` calls forwarded to
`inner` is duplicate-free, disjoint from `C₀`, empty in `.static` mode, and satisfies
`i ∈ corrupted ↔ i ∈ C₀ ∨ i ∈ fc`. -/
theorem support_runFull_plugSystem_adaptiveRouter_corrupted
    [DecidableEq OutNode] [DecidableEq Sub] [FinEnum OutNode] [FinEnum Sub]
    (ctx : AmbientContext envSig outSig (adaptiveProtoSig n In Out NetQ NetR View))
    (mode : UC.CorruptionMode) (C₀ : Finset (Fin n))
    (inner : SubSystem (adaptiveInnerSig n In Out NetQ NetR View) subSig)
    (aux : List Bool) (fuel : ℕ)
    {ts : SchedulerState envSig (Sum.elim outSig
      (Sum.elim (fun _ : Unit => adaptiveRouterSig n In Out NetQ NetR View) subSig))}
    {st : SystemState (plugSystem ctx ((adaptiveRouterCtx mode C₀).plugSub inner))}
    (hmem : (ts, st) ∈
      (runFull (plugSystem ctx ((adaptiveRouterCtx mode C₀).plugSub inner))
        aux fuel).eval.support) :
    let fc := adaptiveRouterFreshCorruptions ts.wireLog
    fc.Nodup ∧
      (∀ i ∈ fc, i ∉ C₀) ∧
      (∀ i, i ∈ (st.node (.inr (.inl ()))).corrupted ↔ i ∈ C₀ ∨ i ∈ fc) ∧
      (mode = .static → fc = []) := by
  let S := plugSystem ctx ((adaptiveRouterCtx mode C₀).plugSub inner)
  have hinv : ∀ (f : ℕ) {t₀ t₁} {s₀ s₁ : SystemState S},
      (adaptiveRouterFreshCorruptions t₀.wireLog).Nodup →
      (∀ i ∈ adaptiveRouterFreshCorruptions t₀.wireLog, i ∉ C₀) →
      (∀ i, i ∈ (s₀.node (.inr (.inl ()))).corrupted ↔
        i ∈ C₀ ∨ i ∈ adaptiveRouterFreshCorruptions t₀.wireLog) →
      (mode = .static → adaptiveRouterFreshCorruptions t₀.wireLog = []) →
      (t₁, s₁) ∈ (runFrom S f t₀ s₀).eval.support →
      (adaptiveRouterFreshCorruptions t₁.wireLog).Nodup ∧
        (∀ i ∈ adaptiveRouterFreshCorruptions t₁.wireLog, i ∉ C₀) ∧
        (∀ i, i ∈ (s₁.node (.inr (.inl ()))).corrupted ↔
          i ∈ C₀ ∨ i ∈ adaptiveRouterFreshCorruptions t₁.wireLog) ∧
        (mode = .static → adaptiveRouterFreshCorruptions t₁.wireLog = []) := by
    intro f
    induction f with
    | zero =>
      intro t₀ t₁ s₀ s₁ hnd hdisj hiff hst hr
      supp_cases hr [runFrom_zero]
      exact ⟨hnd, hdisj, hiff, hst⟩
    | succ f ih =>
      intro t₀ t₁ s₀ s₁ hnd hdisj hiff hst hr
      rw [runFrom_succ] at hr
      supp_cases hr with ⟨⟨tm, sm⟩, h₁, h₂⟩
      rcases support_step_plugSystem_adaptiveRouter ctx mode C₀ inner h₁ with
        ⟨hC, hfc⟩ | ⟨i, hm, hi, hC, hfc⟩
      · exact ih (hfc ▸ hnd) (hfc ▸ hdisj) (fun j => by rw [hC, hfc, hiff j]) (hfc ▸ hst) h₂
      · have hni : i ∉ C₀ ∧ i ∉ adaptiveRouterFreshCorruptions t₀.wireLog :=
          not_or.mp (mt (hiff i).mpr hi)
        refine ih ?_ ?_ ?_ (fun hs => by cases hs.symm.trans hm) h₂
        · rw [hfc, List.nodup_append]
          exact ⟨hnd, List.nodup_singleton i, fun a ha b hb h =>
            hni.2 (List.mem_singleton.mp hb ▸ h ▸ ha)⟩
        · intro j hj
          rw [hfc, List.mem_append, List.mem_singleton] at hj
          exact hj.elim (hdisj j) fun h => h ▸ hni.1
        · intro j
          rw [hC, hfc, Finset.mem_insert, List.mem_append, List.mem_singleton, hiff j]
          tauto
  rw [eval_runFull, eval_initSystem_plugSystem, eval_initState_plugSub_unit] at hmem
  supp_cases hmem with ⟨_, ⟨_, _, _, _, _, ⟨sr, hsr, _, _, rfl⟩, rfl⟩, hrun⟩
  supp_cases hsr [adaptiveRouterCtx, adaptiveRouterComp, PushComponent.ofPure]
  exact hinv fuel (t₀ := SchedulerState.initial aux) List.nodup_nil (fun _ h => by cases h)
    (fun _ => by simp [adaptiveRouterFreshCorruptions, SchedulerState.initial]) (fun _ => rfl) hrun

end RouterEvolution

end Cslib.Crypto.Protocols.UC.TypedPush
