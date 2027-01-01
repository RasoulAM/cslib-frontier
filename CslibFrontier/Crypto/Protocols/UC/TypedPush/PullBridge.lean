/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Computational
public import CslibFrontier.Crypto.Protocols.UC.Emulation
public import CslibFrontier.Crypto.Protocols.UC.PullAdvance
public import CslibFrontier.Crypto.Protocols.UC.TypedPush.Link
public import CslibFrontier.Crypto.Protocols.UC.TypedPush.ThreeRole
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Languages.Probabilistic.QueryCount.Scale
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Tactic.UniformRelabel

/-!
# Statically Typed Pull-to-Push Bridge for `UC.exec`

This module defines a statically typed local-port push embedding (`ucTypedPushSystem`) of
monolithic call-bounded `UC.exec` executions (`CslibFrontier/Crypto/Protocols/UC/Execution.lean`)
on top of the generic three-role typed push vocabulary
(`CslibFrontier/Crypto/Protocols/UC/TypedPush/ThreeRole.lean`) and execution engine
(`CslibFrontier/Crypto/Protocols/UC/TypedPush/Link.lean`). By construction,
`ucTypedPushSystem π A C Z κ` is definitionally equal (`rfl`) to
`execSystem (ucProtoComp π κ C) (ucAdvComp A κ C) (ucEnvComp Z κ)` over `PushRole`. The module
proves exact Boolean output-distribution equality (`eval_exec_ucTypedPushSystem`) once `fuel` is at
least a sufficient query-bound threshold, and lifts call-bounded `UC.Emulates` /
`UC.EmulatesWithin` as well as `UC.Computational.Close` (when supplied with per-run query bounds
on `Z` and per-activation external-query bounds on `A` and `S`) into typed-push
indistinguishability for embedded pull-model components.

```
+-----------------------------------------------------------------------------+
|  Three-Role TypedPush Embedding of UC.exec (`ucWiring`)                     |
+-----------------------------------------------------------------------------+
|                                                                             |
|  +---------------+   .partyQuery : Fin n × In    +----------------------+   |
|  |  ucEnvComp Z  | ----------------------------> | ucProtoComp π        |   |
|  |  (decider)    | <---------------------------- | (corruptRouter C π)  |   |
|  +---------------+   .partyReply : Option Out    +----------------------+   |
|         |    ^                                           ^    |             |
|         |    |                                           |    |             |
|  .advQuery  .advReply                           .netQuery    .netReply      |
|  : AdvQ      : AdvR                             : RoutedNetQ  : RoutedNetR  |
|         v    |                                           |    v             |
|  +---------------+ --------------------------------------+                  |
|  |  ucAdvComp A  | <------------------------------------------+             |
|  +---------------+                                                          |
+-----------------------------------------------------------------------------+
```

## Contrast with the retired untyped `UC.Push` bridge

This module replaces the legacy untyped 3-node `UC.Push` bridge (since retired), which
embedded `UC.exec` into an untyped 3-node system using a shared global message type, raw `Fin 3`
addressing, a runtime control predicate, and per-handler sender/tape checks with bounce-to-`Z`
fallback. Here `ucTypedPushSystem` keeps the same underlying `UC.Protocol` / `UC.ExecAdversary` /
`UC.Environment` pull-model semantics while moving the 3-role wiring onto `UC.TypedPush`:

* **Two `PushComponent` roles + distinguished `EnvComponent`**: `PushRole` has only `.adv` and
  `.proto`, while `Z` occupies `TypedSystem.env` (the sole decider).
* **No shared global message type, no raw `Fin 3` targets, no runtime control predicate, and no
  refused-write bounce in the wiring**: each component communicates strictly through its own
  `PortSig` (`ucEnvSig`, `ucAdvSig`, `ucProtoSig`), every edge in `ucWiring` is type-checked
  (`h := by rfl`), and port-capability isolation (`support_pushWiring_proto_netQuery_from_adv`,
  `support_pushWiring_proto_partyQuery_from_env` in `ThreeRole.lean`) holds purely from
  `pushWiring` and `TypedPush` reachability without handler-level sender/tape checks.
* **Wrapper fallbacks and `corruptRouter` checks remain**: `ucAdvComp` and `ucEnvComp` still carry
  off-protocol fallback branches (`ucAdvComp` yields on unmatched `(input, state)`, handing
  `.env .resume` back to `Z`, and `ucEnvComp` decides `false` on unmatched deliveries), which are
  unreachable in `UC.exec` runs within sufficient fuel but reachable if mixed with arbitrary native
  components. Likewise, `.netQuery` carries `UC.RoutedNetQ`, so stopping an adversary from driving
  an honest party via `.inl (i, x)` still relies on the runtime `i ∈ C` check inside
  `UC.corruptRouter`, not on `ucWiring` alone.

## Scope

This module embeds monolithic static-corruption `UC.exec` using call-bounded scheduler fuel
(subroutine-hiding subsystem composition and native PPT scheduler bounds are handled separately).
The security lifts (`typedPush_of_emulatesWithin`, `typedPush_of_emulates`, and
`typedPush_of_close`) quantify strictly over embedded pull-model wrappers (`ucAdvComp`,
`ucEnvComp`); they say nothing about arbitrary native `PushComponent` adversaries (for example one
that yields instead of replying) or arbitrary native `EnvComponent` environments. Moreover,
`typedPush_of_close` requires explicit external-query bounds on `Z`, `A`, and `S`, since
strict-PPT eligibility alone does not supply query bounds.

## Main definitions

* `Cslib.Crypto.Protocols.UC.TypedPush.ucEnvSig`, `ucAdvSig`, `ucProtoSig`, `ucNodeSig`,
  `ucWiring`: specializations of `pushEnvSig`, `pushAdvSig`, `pushProtoSig`, `pushNodeSig`, and
  `pushWiring` (over `PushRole`) to the monolithic `UC.exec` interface.
* `Cslib.Crypto.Protocols.UC.TypedPush.ucEnvComp`, `ucAdvComp`, `ucProtoComp`,
  `ucTypedPushSystem`: typed push components and full 3-role embedding (`execSystem` instance) of
  `(π, A, C, Z, κ)`.
* `Cslib.Crypto.Protocols.UC.TypedPush.ucSysState`, `UCSched`: system state of `ucTypedPushSystem`
  assembled from its three component states, and its scheduler-state type.
* `Cslib.Crypto.Protocols.UC.TypedPush.HasMinDummyStepsFor`, `HasMinDummySteps`: pathwise lower
  bound on pre-decision scheduler steps under `UC.dummyAdversary` (`0` per private sample, `2` per
  party query, `4` per adversary query), on paths deciding a bit selected by `P` or on all paths.

## Main results

* `Cslib.Crypto.Protocols.UC.TypedPush.ucTypedPushSystem_adv_congr`: pointwise equality of
  pull-model adversaries at `(κ, C)` induces equality of their `ucTypedPushSystem`s.
* `Cslib.Crypto.Protocols.UC.TypedPush.eval_init_ucTypedPushSystem`,
  `eval_run_ucTypedPush_pure_init`: finite-role initialization characterization for
  `ucTypedPushSystem`, showing the environment starts in `none` and the adversary starts `.idle`,
  and direct unfolding of `run` when both initializers are pure.
* `Cslib.Crypto.Protocols.UC.TypedPush.runFrom_env_ucSysState`, `runFrom_adv_ucSysState`,
  `runFrom_proto_ucSysState`, `eval_run_ucTypedPushSystem_eq_pure_of_init`: exact single-step
  rewriting of `runFrom` on concrete component states, and reduction of a constant run output to
  its initial states (for exact step counts below the query-bound threshold).
* `Cslib.Crypto.Protocols.UC.TypedPush.eval_run_ucTypedPushSystem_of_cost`,
  `eval_run_ucTypedPushSystem`, `eval_exec_ucTypedPushSystem`,
  `eval_exec_ucTypedPushSystem_of_polyBounded`, `isPPT_typedPush_of_eq`: exact output-distribution
  equality with `UC.exec` (and strict-PPT output-law transport) once `fuel` meets the weighted
  per-query step-cost bound or uniform query-bound threshold.
* `Cslib.Crypto.Protocols.UC.TypedPush.eval_run_ucTypedPushSystem_some_le`,
  `eval_exec_ucTypedPushSystem_eq_pure_false_of_pull_false`: unconditional sub-distribution upper
  bound against `UC.exec` at every `fuel` (with no query bounds on `Z` or `A`) and its
  `PMF.pure false` transfer for `exec`.
* `Cslib.Crypto.Protocols.UC.TypedPush.eval_run_ucTypedPushSystem_dummy_some_eq_zero`,
  `eval_run_ucTypedPushSystem_dummy_eq_none`, `eval_run_ucTypedPushSystem_dummy_eq_none_of_true`:
  zero mass on every bit selected by `P`, and exact timeout (`PMF.pure none`), for any protocol
  under `UC.dummyAdversary` when `fuel` does not exceed a `HasMinDummyStepsFor` lower bound.
* `Cslib.Crypto.Protocols.UC.TypedPush.typedPush_of_emulatesWithin`, `typedPush_of_emulates`,
  `typedPush_of_close_two_fuel`, `typedPush_of_close`, `typedPush_of_witness`: lifting call-bounded
  `UC.EmulatesWithin`, `UC.Emulates` (hence `UC.Realizes`), query-bounded `UC.Computational.Close`
  (with separate or common fuel schedules), and execution-capped `UC.Computational.Witness` (with
  strict-PPT output-law certificates) into embedded typed-push indistinguishability.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], §3.1.2 (single-token activation)
  and §4 (static-corruption UC execution).
-/

public section

namespace Cslib.Crypto.Protocols.UC.TypedPush

open Cslib.Probability
open scoped ENNReal NNReal

/-! ### UC-specialized port signatures and static wiring -/

/-- Environment local port signature matching `UC.execSpec n In Out AdvQ AdvR`. -/
abbrev ucEnvSig (n : ℕ) (In Out AdvQ AdvR : Type) : PortSig :=
  pushEnvSig (Fin n × In) (Option Out) AdvQ AdvR

/-- Adversary local port signature mediating `(AdvQ, AdvR)` and `UC.RoutedNetQ` /
`UC.RoutedNetR`. -/
abbrev ucAdvSig (n : ℕ) (In Out NetQ NetR AdvQ AdvR : Type) : PortSig :=
  pushAdvSig AdvQ AdvR (UC.RoutedNetQ n In NetQ) (UC.RoutedNetR Out NetR)

/-- Corruption-routed protocol local port signature matching `UC.protocolSpec` after
`UC.corruptRouter`. -/
abbrev ucProtoSig (n : ℕ) (In Out NetQ NetR : Type) : PortSig :=
  pushProtoSig (Fin n × In) (Option Out) (UC.RoutedNetQ n In NetQ) (UC.RoutedNetR Out NetR)

/-- Family of local port signatures indexed by `PushRole`. -/
abbrev ucNodeSig (n : ℕ) (In Out NetQ NetR AdvQ AdvR : Type) : PushRole → PortSig :=
  pushNodeSig (Fin n × In) (Option Out) AdvQ AdvR (UC.RoutedNetQ n In NetQ) (UC.RoutedNetR Out NetR)

/-- Static well-typed wiring connecting `Z` (`env`), `A` (`.adv`), and `corruptRouter C π`
(`.proto`) over the six directed UC ports with zero runtime control functions or address tags. -/
abbrev ucWiring (n : ℕ) (In Out NetQ NetR AdvQ AdvR : Type) :
    Wiring (ucEnvSig n In Out AdvQ AdvR) (ucNodeSig n In Out NetQ NetR AdvQ AdvR) :=
  pushWiring (Fin n × In) (Option Out) AdvQ AdvR (UC.RoutedNetQ n In NetQ) (UC.RoutedNetR Out NetR)

/-! ### Component embeddings and `ucTypedPushSystem` -/

/-- Saved environment continuation awaiting a reply on `.partyReply` or `.advReply`. -/
abbrev UCEnvCont (n : ℕ) (In Out AdvQ AdvR : Type) : Type :=
  (q : (Fin n × In) ⊕ AdvQ) ×
    (UC.execSpec n In Out AdvQ AdvR q → ProbOracleComp (UC.execSpec n In Out AdvQ AdvR) Bool)

/-- State of the typed-push adversary wrapper `ucAdvComp`: either idle holding `sA : StateA`, or
awaiting a `.netReply` with its saved network-oracle continuation. -/
inductive UCAdvState (n : ℕ) (In Out NetQ NetR AdvR StateA : Type) : Type
  /-- Ready to accept a new `.advQuery` with adversary state `sA`. -/
  | idle (sA : StateA)
  /-- Suspended waiting for `.netReply` to resume `cont`. -/
  | waiting
      (cont : UC.RoutedNetR Out NetR →
        ProbOracleComp (UC.netSpec (UC.RoutedNetQ n In NetQ) (UC.RoutedNetR Out NetR))
          (AdvR × StateA))

/-- Convert a `UC.CompStep` of `Z` into an `EnvOutcome` and optional next continuation. -/
@[expose] def ucEnvAction {n : ℕ} {In Out AdvQ AdvR : Type} :
    UC.CompStep (UC.execSpec n In Out AdvQ AdvR) Bool →
      EnvOutcome (ucEnvSig n In Out AdvQ AdvR) × Option (UCEnvCont n In Out AdvQ AdvR)
  | .done b => (.decide b, none)
  | .wait (.inl (i, x)) cont => (.emit .partyQuery (i, x), some ⟨.inl (i, x), cont⟩)
  | .wait (.inr q) cont => (.emit .advQuery q, some ⟨.inr q, cont⟩)

/-- Convert a `UC.CompStep` of `A` into a `PushOutcome` and next `UCAdvState`. -/
@[expose] def ucAdvAction {n : ℕ} {In Out NetQ NetR AdvQ AdvR StateA : Type} :
    UC.CompStep (UC.netSpec (UC.RoutedNetQ n In NetQ) (UC.RoutedNetR Out NetR))
        (AdvR × StateA) →
      PushOutcome (ucAdvSig n In Out NetQ NetR AdvQ AdvR) ×
        UCAdvState n In Out NetQ NetR AdvR StateA
  | .done (r, sA') => (.emit .advReply r, .idle sA')
  | .wait rq cont => (.emit .netQuery rq, .waiting cont)

/-- Typed-push `EnvComponent` wrapping a pull-based `UC.Environment`. -/
@[expose] def ucEnvComp {n : ℕ} {In Out AdvQ AdvR : Type}
    (Z : UC.Environment n In Out AdvQ AdvR) (κ : ℕ) :
    EnvComponent (ucEnvSig n In Out AdvQ AdvR) where
  State := Option (UCEnvCont n In Out AdvQ AdvR)
  init := pure none
  handle d state := match d, state with
    | .start z, _ => ucEnvAction <$> UC.advance (Z κ z)
    | .deliver ⟨.partyReply, o⟩, some ⟨.inl _, cont⟩ => ucEnvAction <$> UC.advance (cont o)
    | .deliver ⟨.advReply, r⟩, some ⟨.inr _, cont⟩ => ucEnvAction <$> UC.advance (cont r)
    | _, _ => pure (.decide false, state)

/-- Typed-push `PushComponent` wrapping a pull-based `UC.ExecAdversary`. -/
@[expose] def ucAdvComp {n : ℕ} {In Out NetQ NetR AdvQ AdvR : Type}
    (A : UC.ExecAdversary n In Out NetQ NetR AdvQ AdvR) (κ : ℕ) (C : Finset (Fin n)) :
    PushComponent (ucAdvSig n In Out NetQ NetR AdvQ AdvR) where
  State := UCAdvState n In Out NetQ NetR AdvR (A κ C).State
  init := UCAdvState.idle <$> (A κ C).init
  handle input state := match input, state with
    | ⟨.advQuery, q⟩, .idle sA => ucAdvAction <$> UC.advance (((A κ C).handle q).run sA)
    | ⟨.netReply, rr⟩, .waiting cont => ucAdvAction <$> UC.advance (cont rr)
    | _, _ => pure (.yield, state)

/-- Typed-push `PushComponent` wrapping `UC.corruptRouter C (π κ C)`. -/
@[expose] def ucProtoComp {n : ℕ} {In Out NetQ NetR : Type}
    (π : UC.Protocol n In Out NetQ NetR) (κ : ℕ) (C : Finset (Fin n)) :
    PushComponent (ucProtoSig n In Out NetQ NetR) where
  State := (π κ C).State
  init := (π κ C).init
  handle input sP := match input with
    | ⟨.partyQuery, (i, x)⟩ => do
      let y ← Machine.closeProgram (((UC.corruptRouter C (π κ C)).handle (.inl (i, x))).run sP)
      return (.emit .partyReply y.1, y.2)
    | ⟨.netQuery, rq⟩ => do
      let y ← Machine.closeProgram (((UC.corruptRouter C (π κ C)).handle (.inr rq)).run sP)
      return (.emit .netReply y.1, y.2)

/-- Complete statically typed 3-role push system embedding `UC.exec π A C Z κ`. By construction,
this is definitionally equal (`rfl`) to
`execSystem (ucProtoComp π κ C) (ucAdvComp A κ C) (ucEnvComp Z κ)`. -/
@[expose] def ucTypedPushSystem {n : ℕ} {In Out NetQ NetR AdvQ AdvR : Type}
    (π : UC.Protocol n In Out NetQ NetR) (A : UC.ExecAdversary n In Out NetQ NetR AdvQ AdvR)
    (C : Finset (Fin n)) (Z : UC.Environment n In Out AdvQ AdvR) (κ : ℕ) :
    TypedSystem (ucEnvSig n In Out AdvQ AdvR) (ucNodeSig n In Out NetQ NetR AdvQ AdvR) :=
  execSystem (ucProtoComp π κ C) (ucAdvComp A κ C) (ucEnvComp Z κ)

/-- Pointwise equality of two pull-model adversaries at `(κ, C)` induces equality of their embedded
`ucTypedPushSystem`s. -/
theorem ucTypedPushSystem_adv_congr {n : ℕ} {In Out NetQ NetR AdvQ AdvR : Type}
    (π : UC.Protocol n In Out NetQ NetR) (A₁ A₂ : UC.ExecAdversary n In Out NetQ NetR AdvQ AdvR)
    (C : Finset (Fin n)) (Z : UC.Environment n In Out AdvQ AdvR) (κ : ℕ)
    (h : A₁ κ C = A₂ κ C) :
    ucTypedPushSystem π A₁ C Z κ = ucTypedPushSystem π A₂ C Z κ := by
  have hmk (A : UC.ExecAdversary n In Out NetQ NetR AdvQ AdvR) :
      ucAdvComp A κ C = ucAdvComp (fun _ _ => A κ C) κ C :=
    congrArg (PushComponent.mk _ _) (funext fun ⟨p, _⟩ => funext fun st => by
      cases p <;> cases st <;> rfl)
  exact congrArg (fun c => execSystem _ c _)
    ((hmk A₁).trans ((congrArg (fun M => ucAdvComp (fun _ _ => M) κ C) h).trans (hmk A₂).symm))

/-! ### Pull-to-push distribution equivalence -/

section BridgeProof

variable {n : ℕ} {In Out NetQ NetR AdvQ AdvR : Type}
  (π : UC.Protocol n In Out NetQ NetR) (A : UC.ExecAdversary n In Out NetQ NetR AdvQ AdvR)
  (C : Finset (Fin n)) (Z : UC.Environment n In Out AdvQ AdvR) (κ : ℕ)

/-- System state of `ucTypedPushSystem π A C Z κ` with environment state `sE`, adversary state `sA`,
and protocol state `sP`. -/
abbrev ucSysState
    (sE : Option (UCEnvCont n In Out AdvQ AdvR))
    (sA : UCAdvState n In Out NetQ NetR AdvR (A κ C).State)
    (sP : (π κ C).State) : SystemState (ucTypedPushSystem π A C Z κ) where
  env := sE
  node i := PushRole.casesOn i sA sP

/-- The `.adv` component of `ucSysState` is `sA`. -/
theorem ucSysState_node_adv
    (sE : Option (UCEnvCont n In Out AdvQ AdvR))
    (sA : UCAdvState n In Out NetQ NetR AdvR (A κ C).State) (sP : (π κ C).State) :
    (ucSysState π A C Z κ sE sA sP).node .adv = sA := rfl

/-- The `.proto` component of `ucSysState` is `sP`. -/
theorem ucSysState_node_proto
    (sE : Option (UCEnvCont n In Out AdvQ AdvR))
    (sA : UCAdvState n In Out NetQ NetR AdvR (A κ C).State) (sP : (π κ C).State) :
    (ucSysState π A C Z κ sE sA sP).node .proto = sP := rfl

/-- Updating the `.adv` component of `ucSysState` replaces `sA`. -/
theorem ucSysState_updateAdv
    (sE : Option (UCEnvCont n In Out AdvQ AdvR))
    (sA sA' : UCAdvState n In Out NetQ NetR AdvR (A κ C).State) (sP : (π κ C).State) :
    (ucSysState π A C Z κ sE sA sP).updateNode .adv sA' =
      ucSysState π A C Z κ sE sA' sP :=
  congrArg (SystemState.mk (S := ucTypedPushSystem π A C Z κ) sE)
    (funext fun | .adv => rfl | .proto => rfl)

/-- Updating the `.proto` component of `ucSysState` replaces `sP`. -/
theorem ucSysState_updateProto
    (sE : Option (UCEnvCont n In Out AdvQ AdvR))
    (sA : UCAdvState n In Out NetQ NetR AdvR (A κ C).State)
    (sP sP' : (π κ C).State) :
    (ucSysState π A C Z κ sE sA sP).updateNode .proto sP' =
      ucSysState π A C Z κ sE sA sP' :=
  congrArg (SystemState.mk (S := ucTypedPushSystem π A C Z κ) sE)
    (funext fun | .adv => rfl | .proto => rfl)

private theorem ucProtoComp_handle_party (i : Fin n) (x : In) (sP : (π κ C).State) :
    ((ucTypedPushSystem π A C Z κ).comp .proto).handle ⟨.partyQuery, (i, x)⟩ sP =
      (fun y => (PushOutcome.emit PushProtoOut.partyReply y.1, y.2)) <$>
        Machine.closeProgram (((UC.corruptRouter C (π κ C)).handle (.inl (i, x))).run sP) := by
  simp only [ucTypedPushSystem, execSystem, ucProtoComp, bind_pure_comp]
  rfl

/-- A `.netQuery` activation of `ucProtoComp` runs `corruptRouter C (π κ C)` on the routed query
and emits its reply on `.netReply`. -/
theorem ucProtoComp_handle_net (rq : UC.RoutedNetQ n In NetQ) (sP : (π κ C).State) :
    (ucProtoComp π κ C).handle ⟨.netQuery, rq⟩ sP =
      (fun y => (PushOutcome.emit PushProtoOut.netReply y.1, y.2)) <$>
        Machine.closeProgram (((UC.corruptRouter C (π κ C)).handle (.inr rq)).run sP) := by
  simp only [ucProtoComp, bind_pure_comp]
  rfl

/-- `ucProtoComp_handle_net` on a native network query `.inr q`: `π κ C` answers it directly. -/
theorem ucProtoComp_handle_net_inr (q : NetQ) (sP : (π κ C).State) :
    (ucProtoComp π κ C).handle ⟨.netQuery, .inr q⟩ sP =
      (fun y => (PushOutcome.emit PushProtoOut.netReply (Sum.inr y.1), y.2)) <$>
        Machine.closeProgram (((π κ C).handle (.inr q)).run sP) := by
  simp only [ucProtoComp, UC.corruptRouter_handle_inr_inr]
  change (Machine.closeProgram
    (((π κ C).handle (.inr q)).run sP >>= fun y => pure (Sum.inr y.1, y.2)) >>=
    fun y : UC.RoutedNetR Out NetR × (π κ C).State =>
      pure (PushOutcome.emit (sig := ucProtoSig n In Out NetQ NetR) .netReply y.1, y.2)) = _
  simp only [Machine.closeProgram_bind, Machine.closeProgram_pure, bind_assoc, pure_bind,
    map_eq_bind_pure_comp, Function.comp_def]

private theorem ucAdvComp_handle_advQuery (q : AdvQ) (sA : (A κ C).State) :
    ((ucTypedPushSystem π A C Z κ).comp .adv).handle ⟨.advQuery, q⟩ (.idle sA) =
      ucAdvAction <$> UC.advance (((A κ C).handle q).run sA) := rfl

/-- Scheduler-state type of `ucTypedPushSystem`. -/
abbrev UCSched (n : ℕ) (In Out NetQ NetR AdvQ AdvR : Type) : Type :=
  SchedulerState (ucEnvSig n In Out AdvQ AdvR) (ucNodeSig n In Out NetQ NetR AdvQ AdvR)

/-- Advance one environment pull computation inside `ucTypedPushSystem` for `f` remaining
steps. -/
@[expose] noncomputable def runEnvStep (f : ℕ) (ts : UCSched n In Out NetQ NetR AdvQ AdvR)
    (st : SystemState (ucTypedPushSystem π A C Z κ))
    (prog : ProbOracleComp (UC.execSpec n In Out AdvQ AdvR) Bool) : ProbComp (Option Bool) :=
  (fun x => x.1.output) <$>
    ((ucEnvAction <$> UC.advance prog) >>= fun x =>
      runFrom (ucTypedPushSystem π A C Z κ) f
        (ts.stepEnv (ucWiring n In Out NetQ NetR AdvQ AdvR) x.1) { st with env := x.2 })

/-- Advance one adversary pull computation inside `ucTypedPushSystem` for `f` remaining
steps. -/
@[expose] noncomputable def runAdvStep (f : ℕ) (ts : UCSched n In Out NetQ NetR AdvQ AdvR)
    (st : SystemState (ucTypedPushSystem π A C Z κ))
    (sub : ProbOracleComp (UC.netSpec (UC.RoutedNetQ n In NetQ) (UC.RoutedNetR Out NetR))
      (AdvR × (A κ C).State)) : ProbComp (Option Bool) :=
  (fun x => x.1.output) <$>
    ((ucAdvAction <$> UC.advance sub) >>= fun x =>
      runFrom (ucTypedPushSystem π A C Z κ) f
        (ts.stepNode (ucWiring n In Out NetQ NetR AdvQ AdvR) .adv x.1) (st.updateNode .adv x.2))

/-- Private sampling in `runEnvStep` factors directly out as `ProbComp.unifFin`. -/
theorem runEnvStep_sample (f : ℕ) (ts : UCSched n In Out NetQ NetR AdvQ AdvR)
    (st : SystemState (ucTypedPushSystem π A C Z κ)) (k : ℕ)
    (cont : Fin (k + 1) → ProbOracleComp (UC.execSpec n In Out AdvQ AdvR) Bool) :
    runEnvStep π A C Z κ f ts st (PFunctor.FreeM.bind (OracleComp.query (Sum.inl k)) cont) =
      ProbComp.unifFin k >>= fun a => runEnvStep π A C Z κ f ts st (cont a) := by
  simp only [runEnvStep, map_bind]
  rfl

/-- Private sampling in `runAdvStep` factors directly out as `ProbComp.unifFin`. -/
theorem runAdvStep_sample (f : ℕ) (ts : UCSched n In Out NetQ NetR AdvQ AdvR)
    (st : SystemState (ucTypedPushSystem π A C Z κ)) (k : ℕ)
    (cont : Fin (k + 1) →
      ProbOracleComp (UC.netSpec (UC.RoutedNetQ n In NetQ) (UC.RoutedNetR Out NetR))
        (AdvR × (A κ C).State)) :
    runAdvStep π A C Z κ f ts st (PFunctor.FreeM.bind (OracleComp.query (Sum.inl k)) cont) =
      ProbComp.unifFin k >>= fun a => runAdvStep π A C Z κ f ts st (cont a) := by
  simp only [runAdvStep, map_bind]
  rfl

/-- Returning `(r, sA')` in `runAdvStep` consumes `1` step and delivers `.advReply r` to `env`. -/
theorem runAdvStep_pure_succ (f : ℕ) {ts : UCSched n In Out NetQ NetR AdvQ AdvR}
    (ho : ts.output = none) (q : AdvQ)
    (cont : AdvR → ProbOracleComp (UC.execSpec n In Out AdvQ AdvR) Bool)
    (s₁ : UCAdvState n In Out NetQ NetR AdvR (A κ C).State) (sP : (π κ C).State)
    (r : AdvR) (sA' : (A κ C).State) :
    runAdvStep π A C Z κ (f + 1) ts (ucSysState π A C Z κ (some ⟨.inr q, cont⟩) s₁ sP)
        (pure (r, sA')) =
      runEnvStep π A C Z κ f
        (ts.stepNode (ucWiring n In Out NetQ NetR AdvQ AdvR) .adv (.emit .advReply r))
        (ucSysState π A C Z κ (some ⟨.inr q, cont⟩) (.idle sA') sP) (cont r) := by
  uc_norm [runAdvStep, UC.advance_pure, ucAdvAction, ucSysState_updateAdv]
  rw [runFrom_succ_env (ucTypedPushSystem π A C Z κ) f
    (ts := ts.stepNode (ucWiring n In Out NetQ NetR AdvQ AdvR) .adv (.emit .advReply r))
    (d := .deliver ⟨.advReply, r⟩) ho rfl]
  rfl

/-- Issuing a network query in `runAdvStep` consumes `2` steps (protocol reply and resume). -/
theorem runAdvStep_net_succ (f : ℕ) {ts : UCSched n In Out NetQ NetR AdvQ AdvR}
    (ho : ts.output = none) (hh : ts.halted = ∅)
    (sE : Option (UCEnvCont n In Out AdvQ AdvR))
    (s₁ : UCAdvState n In Out NetQ NetR AdvR (A κ C).State) (sP : (π κ C).State)
    (rq : UC.RoutedNetQ n In NetQ)
    (kA : UC.RoutedNetR Out NetR →
      ProbOracleComp (UC.netSpec (UC.RoutedNetQ n In NetQ) (UC.RoutedNetR Out NetR))
        (AdvR × (A κ C).State)) :
    runAdvStep π A C Z κ (f + 1) ts (ucSysState π A C Z κ sE s₁ sP)
        (PFunctor.FreeM.bind (OracleComp.query (Sum.inr rq)) kA) =
      Machine.closeProgram (((UC.corruptRouter C (π κ C)).handle (.inr rq)).run sP) >>= fun y =>
        match f with
        | 0 => pure none
        | f' + 1 => runAdvStep π A C Z κ f'
            ((ts.stepNode (ucWiring n In Out NetQ NetR AdvQ AdvR) .adv
              (.emit .netQuery rq)).stepNode (ucTypedPushSystem π A C Z κ).wiring
              .proto (.emit .netReply y.1))
            (ucSysState π A C Z κ sE (.waiting kA) y.2) (kA y.1) := by
  rw [runAdvStep, UC.advance_query]
  simp only [map_pure, pure_bind, ucAdvAction, ucSysState_updateAdv]
  rw [runFrom_succ_node (ucTypedPushSystem π A C Z κ) f
    (ts := ts.stepNode (ucWiring n In Out NetQ NetR AdvQ AdvR) .adv (.emit .netQuery rq))
    (i := .proto) (input := ⟨.netQuery, rq⟩) ho rfl (by simp [hh]),
    ucSysState_node_proto,
    show ((ucTypedPushSystem π A C Z κ).comp .proto).handle ⟨.netQuery, rq⟩ sP = _ from
      ucProtoComp_handle_net π C κ rq sP]
  refine (congrArg (Functor.map (SchedulerState.output ∘ Prod.fst)) (bind_map_left ..)).trans ?_
  rw [map_bind]
  refine bind_congr fun y => ?_
  rw [ucSysState_updateProto π A C Z κ _ _ sP y.2]
  rcases f with _ | f'
  · simp [runFrom_zero, ho]
  · rw [runFrom_succ_node (ucTypedPushSystem π A C Z κ) f'
      (ts := (ts.stepNode (ucWiring n In Out NetQ NetR AdvQ AdvR) .adv
        (.emit .netQuery rq)).stepNode (ucTypedPushSystem π A C Z κ).wiring
        .proto (.emit .netReply y.1))
      (i := .adv) (input := ⟨.netReply, y.1⟩) ho rfl (by simp [hh])]
    rfl

/-- Issuing a party query in `runEnvStep` consumes `2` steps (protocol reply and resume). -/
theorem runEnvStep_party_succ (f : ℕ) {ts : UCSched n In Out NetQ NetR AdvQ AdvR}
    (ho : ts.output = none) (hh : ts.halted = ∅)
    (sE : Option (UCEnvCont n In Out AdvQ AdvR)) (sA : (A κ C).State) (sP : (π κ C).State)
    (i : Fin n) (x : In)
    (cont : Option Out → ProbOracleComp (UC.execSpec n In Out AdvQ AdvR) Bool) :
    runEnvStep π A C Z κ (f + 1) ts (ucSysState π A C Z κ sE (.idle sA) sP)
        (PFunctor.FreeM.bind (OracleComp.query (Sum.inr (Sum.inl (i, x)))) cont) =
      Machine.closeProgram (((UC.corruptRouter C (π κ C)).handle (.inl (i, x))).run sP) >>=
        fun y => match f with
          | 0 => pure none
          | f' + 1 => runEnvStep π A C Z κ f'
              ((ts.stepEnv (ucWiring n In Out NetQ NetR AdvQ AdvR)
                (.emit .partyQuery (i, x))).stepNode
                (ucTypedPushSystem π A C Z κ).wiring .proto (.emit .partyReply y.1))
              (ucSysState π A C Z κ (some ⟨.inl (i, x), cont⟩) (.idle sA) y.2) (cont y.1) := by
  rw [runEnvStep, UC.advance_query]
  uc_norm [ucEnvAction]
  rw [runFrom_succ_node (ucTypedPushSystem π A C Z κ) f
    (ts := ts.stepEnv (ucWiring n In Out NetQ NetR AdvQ AdvR) (.emit .partyQuery (i, x)))
    (i := .proto) (input := ⟨.partyQuery, (i, x)⟩) ho rfl (by simp [hh]),
    ucSysState_node_proto, ucProtoComp_handle_party]
  refine (congrArg (Functor.map (SchedulerState.output ∘ Prod.fst)) (bind_map_left ..)).trans ?_
  rw [map_bind]
  refine bind_congr fun y => ?_
  rw [ucSysState_updateProto π A C Z κ _ _ sP y.2]
  rcases f with _ | f'
  · simp [runFrom_zero, ho]
  · rw [runFrom_succ_env (ucTypedPushSystem π A C Z κ) f'
      (ts := (ts.stepEnv (ucWiring n In Out NetQ NetR AdvQ AdvR)
        (.emit .partyQuery (i, x))).stepNode (ucTypedPushSystem π A C Z κ).wiring
        .proto (.emit .partyReply y.1))
      (d := .deliver ⟨.partyReply, y.1⟩) ho rfl]
    rfl

/-- Issuing an adversary query in `runEnvStep` consumes `1` step and enters `runAdvStep`. -/
theorem runEnvStep_adv_succ (f : ℕ) {ts : UCSched n In Out NetQ NetR AdvQ AdvR}
    (ho : ts.output = none) (hh : ts.halted = ∅)
    (sE : Option (UCEnvCont n In Out AdvQ AdvR)) (sA : (A κ C).State) (sP : (π κ C).State)
    (q : AdvQ) (cont : AdvR → ProbOracleComp (UC.execSpec n In Out AdvQ AdvR) Bool) :
    runEnvStep π A C Z κ (f + 1) ts (ucSysState π A C Z κ sE (.idle sA) sP)
        (PFunctor.FreeM.bind (OracleComp.query (Sum.inr (Sum.inr q))) cont) =
      runAdvStep π A C Z κ f
        (ts.stepEnv (ucWiring n In Out NetQ NetR AdvQ AdvR) (.emit .advQuery q))
        (ucSysState π A C Z κ (some ⟨.inr q, cont⟩) (.idle sA) sP)
        (((A κ C).handle q).run sA) := by
  rw [runEnvStep, UC.advance_query]
  uc_norm [ucEnvAction]
  rw [runFrom_succ_node (ucTypedPushSystem π A C Z κ) f
    (ts := ts.stepEnv (ucWiring n In Out NetQ NetR AdvQ AdvR) (.emit .advQuery q))
    (i := .adv) (input := ⟨.advQuery, q⟩) ho rfl (by simp [hh]),
    ucSysState_node_adv, ucAdvComp_handle_advQuery]
  rfl

private theorem runAdvStep_eq_closeProgram
    (sub : ProbOracleComp (UC.netSpec (UC.RoutedNetQ n In NetQ) (UC.RoutedNetR Out NetR))
      (AdvR × (A κ C).State))
    {bA rem : ℕ} (hsub : ProbOracleComp.IsQueryBounded sub bA)
    (cont : AdvR → ProbOracleComp (UC.execSpec n In Out AdvQ AdvR) Bool)
    (houter : ∀ (r : AdvR) (f : ℕ) (ts : UCSched n In Out NetQ NetR AdvQ AdvR)
      (sE : Option (UCEnvCont n In Out AdvQ AdvR)) (sA : (A κ C).State) (sP : (π κ C).State),
      ts.token = .env (.deliver ⟨.advReply, r⟩) → ts.output = none → ts.halted = ∅ →
      rem ≤ f →
      runEnvStep π A C Z κ f ts (ucSysState π A C Z κ sE (.idle sA) sP) (cont r) =
        (some ∘ Prod.fst) <$>
          Machine.closeProgram ((UC.execMachine π A κ C).runFrom (cont r) (sA, sP)))
    {q : AdvQ} {f : ℕ} {ts : UCSched n In Out NetQ NetR AdvQ AdvR}
    {s₁ : UCAdvState n In Out NetQ NetR AdvR (A κ C).State} {sP : (π κ C).State}
    (ho : ts.output = none) (hh : ts.halted = ∅)
    (hf : 2 * bA + 1 + rem ≤ f) :
    runAdvStep π A C Z κ f ts (ucSysState π A C Z κ (some ⟨.inr q, cont⟩) s₁ sP) sub =
      (some ∘ Prod.fst) <$>
        (Machine.closeProgram
            ((UC.corruptRouter C (π κ C)).runFrom (UC.liftNet sub) sP) >>=
          fun ((r, sA'), sP') =>
            Machine.closeProgram
              ((UC.execMachine π A κ C).runFrom (cont r) (sA', sP'))) := by
  induction sub using OracleComp.induction generalizing bA f ts s₁ sP with
  | pure res =>
    rcases res with ⟨r, sA'⟩
    obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
    rw [runAdvStep_pure_succ π A C Z κ f' ho]
    uc_norm [UC.liftNet]
    exact houter r f' _ (some ⟨.inr q, cont⟩) sA' sP rfl ho hh (by omega)
  | query_bind u kA ih =>
    rcases u with k | rq
    · have hkA := (OracleComp.IsCostBounded.liftBind_iff.mp hsub).2
      rw [runAdvStep_sample,
        show (UC.corruptRouter C (π κ C)).runFrom
            (UC.liftNet (PFunctor.FreeM.bind (OracleComp.query (Sum.inl k)) kA)) sP = _ from
          UC.liftRight_runFrom_sample (UC.partySpec n In Out) (UC.corruptRouter C (π κ C)) k kA sP,
        Machine.closeProgram_bind, Machine.closeProgram_sample, bind_assoc, map_bind]
      exact bind_congr fun a => ih a (hkA a) ho hh hf
    · obtain ⟨hle, hkA⟩ := OracleComp.IsCostBounded.liftBind_iff.mp hsub
      simp only [Sum.elim_inr] at hle hkA
      obtain ⟨b', rfl⟩ : ∃ b', bA = b' + 1 := ⟨bA - 1, by omega⟩
      obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 + 1 := ⟨f - 2, by omega⟩
      rw [runAdvStep_net_succ π A C Z κ (f' + 1) ho hh,
        show (UC.corruptRouter C (π κ C)).runFrom
            (UC.liftNet (PFunctor.FreeM.bind (OracleComp.query (Sum.inr rq)) kA)) sP = _ from
          UC.liftRight_runFrom_query (UC.partySpec n In Out) (UC.corruptRouter C (π κ C)) rq kA sP,
        Machine.closeProgram_bind, bind_assoc, map_bind]
      exact bind_congr fun y => ih y.1 (hkA y.1) ho (by simp [hh]) (by omega)

private theorem runEnvStep_eq_closeProgram
    (prog : ProbOracleComp (UC.execSpec n In Out AdvQ AdvR) Bool)
    {b tA : ℕ}
    (hprog : OracleComp.IsCostBounded
      (Sum.elim (fun _ => 0) (Sum.elim (fun _ => 2) (fun _ => 2 * (tA + 1)))) prog b)
    (hA : ∀ q s, ProbOracleComp.IsQueryBounded (((A κ C).handle q).run s) tA)
    {f : ℕ} {ts : UCSched n In Out NetQ NetR AdvQ AdvR}
    {sE : Option (UCEnvCont n In Out AdvQ AdvR)} {sA : (A κ C).State} {sP : (π κ C).State}
    (ho : ts.output = none) (hh : ts.halted = ∅) (hf : b ≤ f) :
    runEnvStep π A C Z κ f ts (ucSysState π A C Z κ sE (.idle sA) sP) prog =
      (some ∘ Prod.fst) <$>
        Machine.closeProgram ((UC.execMachine π A κ C).runFrom prog (sA, sP)) := by
  induction prog using OracleComp.induction generalizing b f ts sE sA sP with
  | pure b =>
    rw [runEnvStep, UC.advance_pure, map_pure, pure_bind]
    simp only [ucEnvAction]
    rw [runFrom_of_output_isSome (ucTypedPushSystem π A C Z κ) f (by simp)]
    rfl
  | query_bind u cont ih =>
    rcases u with k | q
    · have hcont := (OracleComp.IsCostBounded.liftBind_iff.mp hprog).2
      rw [runEnvStep_sample, ← Machine.closeProgram_map,
        show (UC.execMachine π A κ C).runFrom
            (PFunctor.FreeM.bind (OracleComp.query (Sum.inl k)) cont) (sA, sP) = _ from
          UC.machine_runFrom_sample (UC.execMachine π A κ C) k cont (sA, sP)]
      uc_norm
      exact bind_congr fun a => ih a (hcont a) ho hh hf
    · obtain ⟨hle, hcont⟩ := OracleComp.IsCostBounded.liftBind_iff.mp hprog
      rcases q with ⟨i, x⟩ | q
      · simp only [Sum.elim_inr, Sum.elim_inl] at hle hcont
        obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 + 1 := ⟨f - 2, by omega⟩
        rw [runEnvStep_party_succ π A C Z κ (f' + 1) ho hh, ← Machine.closeProgram_map,
          UC.execMachine_runFrom_party, map_bind, Machine.closeProgram_bind]
        refine bind_congr fun y => ?_
        rw [Machine.closeProgram_map]
        exact ih y.1 (hcont y.1) ho (by simp [hh]) (by omega)
      · simp only [Sum.elim_inr] at hle hcont
        obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
        rw [runEnvStep_adv_succ π A C Z κ f' ho hh, ← Machine.closeProgram_map,
          UC.execMachine_runFrom_adv_split, map_bind, Machine.closeProgram_bind]
        simp only [Machine.closeProgram_map]
        rw [← map_bind]
        exact runAdvStep_eq_closeProgram π A C Z κ (((A κ C).handle q).run sA) (hA q sA) cont
          (fun r f'' ts'' sE'' sA'' sP'' _ ho'' hh'' hf'' => ih r (hcont r) ho'' hh'' hf'')
          ho (by simp [hh]) (by omega)

private theorem runFrom_ucTypedPushSystem_eq_closeProgram
    (z : List Bool) {b tA fuel : ℕ}
    (hZ : OracleComp.IsCostBounded
      (Sum.elim (fun _ => 0) (Sum.elim (fun _ => 2) (fun _ => 2 * (tA + 1)))) (Z κ z) b)
    (hA : ∀ q s, ProbOracleComp.IsQueryBounded (((A κ C).handle q).run s) tA)
    (hfuel : b + 1 ≤ fuel)
    (sA : (A κ C).State) (sP : (π κ C).State) :
    (fun x => x.1.output) <$>
        runFrom (ucTypedPushSystem π A C Z κ) fuel (SchedulerState.initial z)
          (ucSysState π A C Z κ none (.idle sA) sP) =
      (some ∘ Prod.fst) <$>
        Machine.closeProgram ((UC.execMachine π A κ C).runFrom (Z κ z) (sA, sP)) := by
  obtain ⟨f', rfl⟩ : ∃ f', fuel = f' + 1 := ⟨fuel - 1, by omega⟩
  rw [runFrom_succ_env (ucTypedPushSystem π A C Z κ) f' (d := .start z) rfl rfl]
  have hf' : b ≤ f' := by omega
  exact runEnvStep_eq_closeProgram π A C Z κ (Z κ z)
    (ts := SchedulerState.initial z) (sE := none) (sA := sA) (sP := sP) hZ hA rfl rfl hf'

private theorem eval_runAdvStep_some_le
    (sub : ProbOracleComp (UC.netSpec (UC.RoutedNetQ n In NetQ) (UC.RoutedNetR Out NetR))
      (AdvR × (A κ C).State))
    (cont : AdvR → ProbOracleComp (UC.execSpec n In Out AdvQ AdvR) Bool) (b : Bool)
    (houter : ∀ r f (ts : UCSched n In Out NetQ NetR AdvQ AdvR) sE sA sP,
      ts.output = none → ts.halted = ∅ →
      (runEnvStep π A C Z κ f ts (ucSysState π A C Z κ sE (.idle sA) sP) (cont r)).eval (some b) ≤
        ((some ∘ Prod.fst) <$>
          Machine.closeProgram ((UC.execMachine π A κ C).runFrom (cont r) (sA, sP))).eval (some b))
    {q : AdvQ} {f : ℕ} {ts : UCSched n In Out NetQ NetR AdvQ AdvR}
    {s₁ : UCAdvState n In Out NetQ NetR AdvR (A κ C).State} {sP : (π κ C).State}
    (ho : ts.output = none) (hh : ts.halted = ∅) :
    (runAdvStep π A C Z κ f ts (ucSysState π A C Z κ (some ⟨.inr q, cont⟩) s₁ sP) sub).eval
        (some b) ≤
      ((some ∘ Prod.fst) <$>
        (Machine.closeProgram ((UC.corruptRouter C (π κ C)).runFrom (UC.liftNet sub) sP) >>=
          fun ((r, sA'), sP') =>
            Machine.closeProgram ((UC.execMachine π A κ C).runFrom (cont r) (sA', sP')))).eval
        (some b) := by
  induction sub using OracleComp.induction generalizing f ts s₁ sP with
  | pure res =>
    rcases res with ⟨r, sA'⟩
    rcases f with _ | f'
    · simp [runAdvStep, ucAdvAction, runFrom_zero, ho]
    · rw [runAdvStep_pure_succ π A C Z κ f' ho]
      uc_norm [UC.liftNet]
      rw [← ProbComp.eval_map]
      exact houter r f' _ _ sA' sP ho hh
  | query_bind u kA ih =>
    rcases u with k | rq
    · rw [runAdvStep_sample,
        show (UC.corruptRouter C (π κ C)).runFrom
            (UC.liftNet (PFunctor.FreeM.bind (OracleComp.query (Sum.inl k)) kA)) sP = _ from
          UC.liftRight_runFrom_sample (UC.partySpec n In Out) (UC.corruptRouter C (π κ C)) k kA sP,
        Machine.closeProgram_bind, Machine.closeProgram_sample, bind_assoc, map_bind,
        ProbComp.eval_bind, ProbComp.eval_bind]
      exact Probability.PMF.bind_apply_mono_on_support _ _ fun a _ => ih a ho hh
    · rcases f with _ | f'
      · rw [runAdvStep, UC.advance_query]
        simp [ucAdvAction, runFrom_zero, ho]
      · rw [runAdvStep_net_succ π A C Z κ f' ho hh,
          show (UC.corruptRouter C (π κ C)).runFrom
              (UC.liftNet (PFunctor.FreeM.bind (OracleComp.query (Sum.inr rq)) kA)) sP = _ from
            UC.liftRight_runFrom_query (UC.partySpec n In Out) (UC.corruptRouter C (π κ C))
              rq kA sP,
          Machine.closeProgram_bind, bind_assoc, map_bind, ProbComp.eval_bind, ProbComp.eval_bind]
        refine Probability.PMF.bind_apply_mono_on_support _ _ fun y _ => ?_
        rcases f' with _ | f''
        · simp
        · exact ih y.1 ho (by simp [hh])

private theorem eval_runEnvStep_some_le
    (prog : ProbOracleComp (UC.execSpec n In Out AdvQ AdvR) Bool) (b : Bool)
    {f : ℕ} {ts : UCSched n In Out NetQ NetR AdvQ AdvR}
    {sE : Option (UCEnvCont n In Out AdvQ AdvR)} {sA : (A κ C).State} {sP : (π κ C).State}
    (ho : ts.output = none) (hh : ts.halted = ∅) :
    (runEnvStep π A C Z κ f ts (ucSysState π A C Z κ sE (.idle sA) sP) prog).eval (some b) ≤
      ((some ∘ Prod.fst) <$>
        Machine.closeProgram ((UC.execMachine π A κ C).runFrom prog (sA, sP))).eval (some b) := by
  induction prog using OracleComp.induction generalizing f ts sE sA sP with
  | pure b' =>
    rw [runEnvStep, UC.advance_pure, map_pure, pure_bind]
    simp only [ucEnvAction]
    rw [runFrom_of_output_isSome (ucTypedPushSystem π A C Z κ) f (by simp)]
    exact le_rfl
  | query_bind u cont ih =>
    rcases u with k | q
    · rw [runEnvStep_sample, ← Machine.closeProgram_map,
        show (UC.execMachine π A κ C).runFrom
            (PFunctor.FreeM.bind (OracleComp.query (Sum.inl k)) cont) (sA, sP) = _ from
          UC.machine_runFrom_sample (UC.execMachine π A κ C) k cont (sA, sP)]
      uc_norm
      exact Probability.PMF.bind_apply_mono_on_support _ _ fun a _ => by
        simpa only [ProbComp.eval_map, Function.comp_def] using ih a ho hh
    · rcases f with _ | f'
      · rw [runEnvStep, UC.advance_query]
        rcases q with ⟨_, _⟩ | _ <;> simp [ucEnvAction, runFrom_zero, ho]
      · rcases q with ⟨i, x⟩ | q
        · rw [runEnvStep_party_succ π A C Z κ f' ho hh, ← Machine.closeProgram_map,
            UC.execMachine_runFrom_party, map_bind, Machine.closeProgram_bind,
            ProbComp.eval_bind, ProbComp.eval_bind]
          refine Probability.PMF.bind_apply_mono_on_support _ _ fun y _ => ?_
          rcases f' with _ | f''
          · simp
          · rw [Machine.closeProgram_map]
            exact ih y.1 ho (by simp [hh])
        · rw [runEnvStep_adv_succ π A C Z κ f' ho hh, ← Machine.closeProgram_map,
            UC.execMachine_runFrom_adv_split, map_bind, Machine.closeProgram_bind]
          simp only [Machine.closeProgram_map]
          rw [← map_bind]
          exact eval_runAdvStep_some_le π A C Z κ (((A κ C).handle q).run sA) cont b
            (fun r _ _ _ _ _ ho' hh' => ih r ho' hh') ho (by simp [hh])

/-- Finite-role initialization characterization for `ucTypedPushSystem`: initializing the system
samples `(A κ C).init` and `(π κ C).init` independently, leaving the environment state `none` and
the adversary state `.idle`. -/
theorem eval_init_ucTypedPushSystem :
    (initSystem (ucTypedPushSystem π A C Z κ)).eval =
      ((A κ C).init.eval).bind fun sA =>
        ((π κ C).init.eval).map fun sP =>
          SystemState.mk none (fun i => PushRole.casesOn i (UCAdvState.idle sA) sP) :=
  (eval_initSystem_execSystem (ucProtoComp π κ C) (ucAdvComp A κ C) (ucEnvComp Z κ)).trans (by
    simp only [ucEnvComp, ucAdvComp, ucProtoComp, ProbComp.eval_pure, ProbComp.eval_map,
      PMF.pure_bind, PMF.bind_map, Function.comp_def]
    rfl)

end BridgeProof

/-- When both `(A κ C).init` and `(π κ C).init` are pure distributions, `run` unfolds directly
to `runFrom` from the initial scheduler and three-role system states. -/
theorem eval_run_ucTypedPush_pure_init {n : ℕ} {In Out NetQ NetR AdvQ AdvR : Type}
    (π : UC.Protocol n In Out NetQ NetR) (A : UC.ExecAdversary n In Out NetQ NetR AdvQ AdvR)
    (C : Finset (Fin n)) (Z : UC.Environment n In Out AdvQ AdvR) (κ : ℕ) (z : List Bool)
    (fuel : ℕ) {sA : (A κ C).State} {sP : (π κ C).State}
    (hA : (A κ C).init.eval = PMF.pure sA) (hP : (π κ C).init.eval = PMF.pure sP) :
    (run (ucTypedPushSystem π A C Z κ) z fuel).eval = ((fun x => x.1.output) <$> runFrom
      (ucTypedPushSystem π A C Z κ) fuel (SchedulerState.initial z)
      (SystemState.mk none (fun i => PushRole.casesOn i (UCAdvState.idle sA) sP))).eval := by
  rw [eval_run, eval_init_ucTypedPushSystem, hA, hP]
  simp only [PMF.pure_bind, PMF.pure_map, ProbComp.eval_map]

/-! ### Exact single-step rewriting on concrete component states -/

section Stepping

variable {n : ℕ} {In Out NetQ NetR AdvQ AdvR : Type}
  {π : UC.Protocol n In Out NetQ NetR} {A : UC.ExecAdversary n In Out NetQ NetR AdvQ AdvR}
  {C : Finset (Fin n)} {Z : UC.Environment n In Out AdvQ AdvR} {κ : ℕ}
  {f : ℕ} {ts : UCSched n In Out NetQ NetR AdvQ AdvR}
  {sE : Option (UCEnvCont n In Out AdvQ AdvR)}
  {sA : UCAdvState n In Out NetQ NetR AdvR (A κ C).State} {sP : (π κ C).State}

/-- One deterministic environment activation of `ucTypedPushSystem` inside `runFrom`. -/
theorem runFrom_env_ucSysState {d : EnvDelivery (ucEnvSig n In Out AdvQ AdvR)}
    {sE' : Option (UCEnvCont n In Out AdvQ AdvR)}
    {out : EnvOutcome (ucEnvSig n In Out AdvQ AdvR)} (ho : ts.output = none)
    (ht : ts.token = .env d) (hh : (ucEnvComp Z κ).handle d sE = pure (out, sE')) :
    runFrom (ucTypedPushSystem π A C Z κ) (f + 1) ts (ucSysState π A C Z κ sE sA sP) =
      runFrom (ucTypedPushSystem π A C Z κ) f
        (ts.stepEnv (ucWiring n In Out NetQ NetR AdvQ AdvR) out)
        (ucSysState π A C Z κ sE' sA sP) :=
  runFrom_succ_env_of_pure (ucTypedPushSystem π A C Z κ) f ho ht hh

/-- One deterministic adversary activation of `ucTypedPushSystem` inside `runFrom`. -/
theorem runFrom_adv_ucSysState {input : PortInput (ucAdvSig n In Out NetQ NetR AdvQ AdvR)}
    {sA' : UCAdvState n In Out NetQ NetR AdvR (A κ C).State}
    {out : PushOutcome (ucAdvSig n In Out NetQ NetR AdvQ AdvR)} (ho : ts.output = none)
    (ht : ts.token = .node .adv input) (hn : PushRole.adv ∉ ts.halted)
    (hh : (ucAdvComp A κ C).handle input sA = pure (out, sA')) :
    runFrom (ucTypedPushSystem π A C Z κ) (f + 1) ts (ucSysState π A C Z κ sE sA sP) =
      runFrom (ucTypedPushSystem π A C Z κ) f
        (ts.stepNode (ucWiring n In Out NetQ NetR AdvQ AdvR) .adv out)
        (ucSysState π A C Z κ sE sA' sP) := by
  rw [← ucSysState_updateAdv π A C Z κ sE sA sA' sP]
  exact runFrom_succ_node_of_pure (ucTypedPushSystem π A C Z κ) f ho ht hn hh

/-- One deterministic protocol activation of `ucTypedPushSystem` inside `runFrom`. -/
theorem runFrom_proto_ucSysState {input : PortInput (ucProtoSig n In Out NetQ NetR)}
    {sP' : (π κ C).State} {out : PushOutcome (ucProtoSig n In Out NetQ NetR)}
    (ho : ts.output = none) (ht : ts.token = .node .proto input)
    (hn : PushRole.proto ∉ ts.halted)
    (hh : (ucProtoComp π κ C).handle input sP = pure (out, sP')) :
    runFrom (ucTypedPushSystem π A C Z κ) (f + 1) ts (ucSysState π A C Z κ sE sA sP) =
      runFrom (ucTypedPushSystem π A C Z κ) f
        (ts.stepNode (ucWiring n In Out NetQ NetR AdvQ AdvR) .proto out)
        (ucSysState π A C Z κ sE sA sP') := by
  rw [← ucSysState_updateProto π A C Z κ sE sA sP sP']
  exact runFrom_succ_node_of_pure (ucTypedPushSystem π A C Z κ) f ho ht hn hh

/-- If every initial adversary and protocol state leads to the constant output `b` after `fuel`
steps, then `run (ucTypedPushSystem π A C Z κ) z fuel` outputs `b` with probability `1`. -/
theorem eval_run_ucTypedPushSystem_eq_pure_of_init {fuel : ℕ} {z : List Bool} {b : Option Bool}
    (h : ∀ sA ∈ (A κ C).init.eval.support, ∀ sP ∈ (π κ C).init.eval.support,
      ((fun x => x.1.output) <$> runFrom (ucTypedPushSystem π A C Z κ) fuel
        (SchedulerState.initial z) (ucSysState π A C Z κ none (.idle sA) sP)).eval = PMF.pure b) :
    (run (ucTypedPushSystem π A C Z κ) z fuel).eval = PMF.pure b := by
  rw [eval_run, eval_init_ucTypedPushSystem, PMF.bind_bind]
  refine (PMF.bind_congr_on_support _ _ (fun _ => PMF.pure b) fun sA hsA => ?_).trans
    (by simp [PMF.bind_const])
  rw [PMF.bind_map]
  refine (PMF.bind_congr_on_support _ _ (fun _ => PMF.pure b) fun sP hsP => ?_).trans
    (by simp [PMF.bind_const])
  exact (ProbComp.eval_map _ _).symm.trans (h sA hsA sP hsP)

end Stepping

/-- **Weighted-cost pull-to-push output equivalence for `TypedPush.run`**: when every path of
`Z κ z` has weighted scheduler-step cost at most `b` (charging `0` per private sample, `2` per party
query, and `2 * (tA + 1)` per adversary query), each activation of `A κ C` makes at most `tA`
external queries, and `b + 1 ≤ fuel`, running `ucTypedPushSystem π A C Z κ` produces the exact same
output distribution as `UC.exec π A C Z κ z` (wrapped in `some`). -/
theorem eval_run_ucTypedPushSystem_of_cost {n : ℕ} {In Out NetQ NetR AdvQ AdvR : Type}
    (π : UC.Protocol n In Out NetQ NetR) (A : UC.ExecAdversary n In Out NetQ NetR AdvQ AdvR)
    (C : Finset (Fin n)) (Z : UC.Environment n In Out AdvQ AdvR)
    (κ : ℕ) (z : List Bool) {b tA fuel : ℕ}
    (hZ : OracleComp.IsCostBounded
      (Sum.elim (fun _ => 0) (Sum.elim (fun _ => 2) (fun _ => 2 * (tA + 1)))) (Z κ z) b)
    (hA : ∀ q s, ProbOracleComp.IsQueryBounded (((A κ C).handle q).run s) tA)
    (hfuel : b + 1 ≤ fuel) :
    (run (ucTypedPushSystem π A C Z κ) z fuel).eval = (UC.exec π A C Z κ z).eval.map some := by
  uc_norm [eval_run, eval_init_ucTypedPushSystem π A C Z κ, UC.eval_exec_eq_bind_closeProgram]
  refine congrArg ((A κ C).init.eval.bind) (funext fun sA => ?_)
  refine congrArg ((π κ C).init.eval.bind) (funext fun sP => ?_)
  have hrun := congrArg ProbComp.eval
    (runFrom_ucTypedPushSystem_eq_closeProgram π A C Z κ z hZ hA hfuel sA sP)
  simpa only [ProbComp.eval_map, PMF.map_comp, Function.comp_def] using hrun

/-- **Pull-to-push output equivalence for `TypedPush.run`**: when `Z κ z` makes at most `bZ`
external queries, each activation of `A κ C` makes at most `tA` external queries, and
`2 * bZ * (tA + 1) + 1 ≤ fuel`, running `ucTypedPushSystem π A C Z κ` produces the exact same
output distribution as `UC.exec π A C Z κ z` (wrapped in `some`). -/
theorem eval_run_ucTypedPushSystem {n : ℕ} {In Out NetQ NetR AdvQ AdvR : Type}
    (π : UC.Protocol n In Out NetQ NetR) (A : UC.ExecAdversary n In Out NetQ NetR AdvQ AdvR)
    (C : Finset (Fin n)) (Z : UC.Environment n In Out AdvQ AdvR)
    (κ : ℕ) (z : List Bool) {bZ tA fuel : ℕ}
    (hZ : ProbOracleComp.IsQueryBounded (Z κ z) bZ)
    (hA : ∀ q s, ProbOracleComp.IsQueryBounded (((A κ C).handle q).run s) tA)
    (hfuel : 2 * bZ * (tA + 1) + 1 ≤ fuel) :
    (run (ucTypedPushSystem π A C Z κ) z fuel).eval = (UC.exec π A C Z κ z).eval.map some := by
  have hcost := hZ.mul_of_le (c := 2 * (tA + 1))
    (cost' := Sum.elim (fun _ => 0) (Sum.elim (fun _ => 2) (fun _ => 2 * (tA + 1)))) fun
      | .inl _ => by simp
      | .inr (.inl _) => show 2 ≤ 1 * (2 * (tA + 1)) by omega
      | .inr (.inr _) => by simp
  refine eval_run_ucTypedPushSystem_of_cost π A C Z κ z hcost hA ?_
  rwa [← Nat.mul_assoc, Nat.mul_comm bZ 2]

/-- **Unconditional pull-to-push sub-distribution bound for `TypedPush.run`**: at every scheduler
budget `fuel : ℕ` and every decision bit `b : Bool`, with no query-bound assumptions on `Z` or `A`,
the probability that `ucTypedPushSystem π A C Z κ` decides `some b` is at most the probability that
`UC.exec π A C Z κ z` outputs `b` (early fuel exhaustion emits `none`). -/
theorem eval_run_ucTypedPushSystem_some_le {n : ℕ} {In Out NetQ NetR AdvQ AdvR : Type}
    (π : UC.Protocol n In Out NetQ NetR) (A : UC.ExecAdversary n In Out NetQ NetR AdvQ AdvR)
    (C : Finset (Fin n)) (Z : UC.Environment n In Out AdvQ AdvR)
    (κ : ℕ) (z : List Bool) (fuel : ℕ) (b : Bool) :
    (run (ucTypedPushSystem π A C Z κ) z fuel).eval (some b) ≤
      (UC.exec π A C Z κ z).eval b := by
  rcases fuel with _ | f
  · simp [eval_run_zero]
  rw [← Probability.PMF.map_apply_of_injective (UC.exec π A C Z κ z).eval
    (Option.some_injective Bool) b]
  uc_norm [eval_run, eval_init_ucTypedPushSystem π A C Z κ, UC.eval_exec_eq_bind_closeProgram]
  refine Probability.PMF.bind_apply_mono_on_support _ _ fun sA _ =>
    Probability.PMF.bind_apply_mono_on_support _ _ fun sP _ => ?_
  simp only [← ProbComp.eval_map]
  rw [runFrom_succ_env _ f (d := .start z) rfl rfl]
  exact eval_runEnvStep_some_le π A C Z κ (Z κ z) b (f := f)
    (ts := SchedulerState.initial z) (sE := none) (sA := sA) (sP := sP) rfl rfl

/-- **Unconditional `false`-output transfer for `TypedPush.exec`**: whenever `UC.exec π A C Z κ z`
outputs `false` with probability `1`, so does `exec (ucTypedPushSystem π A C Z κ) z fuel` at every
`fuel : ℕ`, with no query-bound assumptions on `Z` or `A` (since timeouts map to `false`). -/
theorem eval_exec_ucTypedPushSystem_eq_pure_false_of_pull_false {n : ℕ}
    {In Out NetQ NetR AdvQ AdvR : Type}
    (π : UC.Protocol n In Out NetQ NetR) (A : UC.ExecAdversary n In Out NetQ NetR AdvQ AdvR)
    (C : Finset (Fin n)) (Z : UC.Environment n In Out AdvQ AdvR)
    (κ : ℕ) (z : List Bool) (hfalse : (UC.exec π A C Z κ z).eval = PMF.pure false) (fuel : ℕ) :
    (exec (ucTypedPushSystem π A C Z κ) z fuel).eval = PMF.pure false := by
  rw [eval_exec, Probability.PMF.map_eq_pure_iff]
  rintro (_ | _ | _) hmem
  · rfl
  · rfl
  · exfalso
    have hle := eval_run_ucTypedPushSystem_some_le π A C Z κ z fuel true
    rw [hfalse, PMF.pure_apply, ite_eq_right (by decide)] at hle
    exact (PMF.mem_support_iff _ _).mp hmem (le_antisymm hle zero_le)

/-- Every execution path of `prog` deciding a bit `b` with `P b = true` consumes at least `k`
scheduler steps before its final deciding activation under `UC.dummyAdversary` (`0` per private
sample, `2` per party query, `4` per adversary query); paths deciding other bits are unconstrained.
Truncating subtraction `k - 2` and `k - 4` reflects that once a query covers the remaining `k`
steps, its continuation needs `0` further steps. -/
@[expose] def HasMinDummyStepsFor {n : ℕ} {In Out AdvQ AdvR : Type} (P : Bool → Bool) :
    ProbOracleComp (UC.execSpec n In Out AdvQ AdvR) Bool → ℕ → Prop
  | .pure b, k => bif P b then k = 0 else True
  | .liftBind (.inl _) cont, k => ∀ a, HasMinDummyStepsFor P (cont a) k
  | .liftBind (.inr (.inl _)) cont, k => ∀ o, HasMinDummyStepsFor P (cont o) (k - 2)
  | .liftBind (.inr (.inr _)) cont, k => ∀ r, HasMinDummyStepsFor P (cont r) (k - 4)

/-- Every execution path of `prog` consumes at least `k` scheduler steps before its final deciding
activation under `UC.dummyAdversary`: `HasMinDummyStepsFor` with both decision bits selected. On a
decision it unfolds to `k = 0`. -/
@[expose] def HasMinDummySteps {n : ℕ} {In Out AdvQ AdvR : Type}
    (prog : ProbOracleComp (UC.execSpec n In Out AdvQ AdvR) Bool) (k : ℕ) : Prop :=
  HasMinDummyStepsFor (fun _ => true) prog k

namespace HasMinDummyStepsFor

variable {n : ℕ} {In Out AdvQ AdvR : Type} {P : Bool → Bool} {k : ℕ}

/-- A decision satisfies the bound `0`. -/
theorem pure_zero (b : Bool) :
    HasMinDummyStepsFor P (pure b : ProbOracleComp (UC.execSpec n In Out AdvQ AdvR) Bool) 0 := by
  change bif P b then 0 = 0 else True
  cases P b <;> trivial

/-- A decision not selected by `P` satisfies every bound. -/
theorem pure_of_not {b : Bool} (hb : P b = false) :
    HasMinDummyStepsFor P (pure b : ProbOracleComp (UC.execSpec n In Out AdvQ AdvR) Bool) k := by
  change bif P b then k = 0 else True
  rw [hb]
  trivial

/-- A party query contributes `2` steps. -/
theorem query_party {q : Fin n × In}
    {cont : Option Out → ProbOracleComp (UC.execSpec n In Out AdvQ AdvR) Bool}
    (h : ∀ o, HasMinDummyStepsFor P (cont o) (k - 2)) :
    HasMinDummyStepsFor P
      (ProbOracleComp.query (spec := UC.execSpec n In Out AdvQ AdvR) (.inl q) >>= cont) k := h

/-- An adversary query contributes `4` steps. -/
theorem query_adv {q : AdvQ}
    {cont : AdvR → ProbOracleComp (UC.execSpec n In Out AdvQ AdvR) Bool}
    (h : ∀ r, HasMinDummyStepsFor P (cont r) (k - 4)) :
    HasMinDummyStepsFor P
      (ProbOracleComp.query (spec := UC.execSpec n In Out AdvQ AdvR) (.inr q) >>= cont) k := h

end HasMinDummyStepsFor

private theorem eval_runEnvStep_dummy_some_eq_zero {n : ℕ} {In Out NetQ NetR : Type}
    (π : UC.Protocol n In Out NetQ NetR) (C : Finset (Fin n))
    (Z : UC.Environment n In Out (UC.RoutedNetQ n In NetQ) (UC.RoutedNetR Out NetR)) (κ : ℕ)
    (prog : ProbOracleComp
      (UC.execSpec n In Out (UC.RoutedNetQ n In NetQ) (UC.RoutedNetR Out NetR)) Bool)
    {P : Bool → Bool} {b : Bool} (hb : P b = true) {k f : ℕ} (hprog : HasMinDummyStepsFor P prog k)
    (hf : f < k)
    {ts : UCSched n In Out NetQ NetR (UC.RoutedNetQ n In NetQ) (UC.RoutedNetR Out NetR)}
    {sE : Option (UCEnvCont n In Out (UC.RoutedNetQ n In NetQ) (UC.RoutedNetR Out NetR))}
    {sP : (π κ C).State} (ho : ts.output = none) (hh : ts.halted = ∅) :
    (runEnvStep π (UC.dummyAdversary n _ _) C Z κ f ts
      (ucSysState π (UC.dummyAdversary n _ _) C Z κ sE (.idle ()) sP) prog).eval
      (some b) = 0 := by
  let A := UC.dummyAdversary n (UC.RoutedNetQ n In NetQ) (UC.RoutedNetR Out NetR)
  let S := ucTypedPushSystem π A C Z κ
  let W := ucWiring n In Out NetQ NetR (UC.RoutedNetQ n In NetQ) (UC.RoutedNetR Out NetR)
  have hbind {α β γ : Type} (proj : γ → Option Bool) (g : α → β) (p : ProbComp α)
      (c : β → ProbComp γ) (hc : ∀ y, (proj <$> c (g y)).eval (some b) = 0) :
      (proj <$> ((g <$> p) >>= c)).eval (some b) = 0 := by
    simp only [bind_map_left, map_bind, ProbComp.eval_bind, PMF.bind_apply, hc, mul_zero, tsum_zero]
  induction prog using OracleComp.induction generalizing k f ts sE sP with
  | pure b' =>
    have hk : bif P b' then k = 0 else True := hprog
    have hne : b ≠ b' := by
      rintro rfl
      simp only [hb, Bool.cond_true] at hk
      omega
    rw [runEnvStep, UC.advance_pure, map_pure, pure_bind]
    simp [ucEnvAction, runFrom_of_output_isSome, hne]
  | query_bind u cont ih =>
    rcases u with m | q
    · rw [runEnvStep_sample, ProbComp.eval_bind, PMF.bind_apply]
      simp only [ih _ (hprog _) hf ho hh, mul_zero, tsum_zero]
    · rw [runEnvStep, UC.advance_query, map_pure, pure_bind]
      rcases f with _ | f
      · rcases q with ⟨_, _⟩ | _ <;> simp [ucEnvAction, runFrom_zero, ho]
      rcases q with ⟨i, x⟩ | q <;> simp only [ucEnvAction]
      · rw [runFrom_succ_node S f (ts := ts.stepEnv W (.emit .partyQuery (i, x))) (i := .proto)
          (input := ⟨.partyQuery, (i, x)⟩) ho rfl (by simp [hh]), ucSysState_node_proto,
          ucProtoComp_handle_party]
        refine hbind _ _ _ _ fun y => ?_
        rcases f with _ | f
        · simp [runFrom_zero, ho]
        rw [ucSysState_updateProto π A C Z κ _ _ sP y.2,
          runFrom_succ_env S f (ts := (ts.stepEnv W (.emit .partyQuery (i, x))).stepNode S.wiring
            .proto (.emit .partyReply y.1)) (d := .deliver ⟨.partyReply, y.1⟩) ho rfl]
        exact ih y.1 (hprog y.1) (by omega) ho (by simp [hh])
      · let ts₁ := ts.stepEnv W (.emit .advQuery q)
        rw [runFrom_succ_node_of_pure S f (ts := ts₁) (i := .adv) (input := ⟨.advQuery, q⟩)
          (st := ucSysState π A C Z κ (some ⟨.inr q, cont⟩) (.idle ()) sP)
          (out := .emit .netQuery q) (s' := .waiting fun r => pure (r, ())) ho rfl
          (by simp [ts₁, hh]) rfl, ucSysState_updateAdv]
        rcases f with _ | f
        · simp [runFrom_zero, ts₁, ho]
        let ts₂ := ts₁.stepNode S.wiring .adv (.emit .netQuery q)
        rw [runFrom_succ_node S f (ts := ts₂) (i := .proto) (input := ⟨.netQuery, q⟩) ho rfl
          (by simp [ts₂, ts₁, hh]), ucSysState_node_proto,
          show (S.comp .proto).handle ⟨.netQuery, q⟩ sP = _ from ucProtoComp_handle_net π C κ q sP]
        refine hbind _ _ _ _ fun y => ?_
        rcases f with _ | f
        · simp [runFrom_zero, ts₂, ts₁, ho]
        let ts₃ := ts₂.stepNode S.wiring .proto (.emit .netReply y.1)
        rw [ucSysState_updateProto π A C Z κ _ _ sP y.2, runFrom_succ_node_of_pure S f (ts := ts₃)
          (i := .adv) (input := ⟨.netReply, y.1⟩) (out := .emit .advReply y.1) (s' := .idle ())
          (st := ucSysState π A C Z κ (some ⟨.inr q, cont⟩) (.waiting fun r => pure (r, ())) y.2)
          ho rfl (by simp [ts₃, ts₂, ts₁, hh]) rfl]
        erw [ucSysState_updateAdv π A C Z κ]
        rcases f with _ | f
        · simp [runFrom_zero, ts₃, ts₂, ts₁, ho]
        rw [runFrom_succ_env S f (ts := ts₃.stepNode S.wiring .adv (.emit .advReply y.1))
          (d := .deliver ⟨.advReply, y.1⟩) ho rfl]
        exact ih y.1 (hprog y.1) (by omega) ho (by simp [ts₃, ts₂, ts₁, hh])

/-- **Exact-step decision lower bound under `UC.dummyAdversary`**: for any protocol `π` and static
corruption set `C`, if every execution path of `Z κ z` deciding a bit selected by `P` requires at
least `k` scheduler steps before its final deciding activation (`HasMinDummyStepsFor P (Z κ z) k`),
then every run of `ucTypedPushSystem π (UC.dummyAdversary n _ _) C Z κ` with `fuel ≤ k` decides each
such bit with probability `0`. -/
theorem eval_run_ucTypedPushSystem_dummy_some_eq_zero {n : ℕ} {In Out NetQ NetR : Type}
    (π : UC.Protocol n In Out NetQ NetR) (C : Finset (Fin n))
    (Z : UC.Environment n In Out (UC.RoutedNetQ n In NetQ) (UC.RoutedNetR Out NetR))
    (κ : ℕ) (z : List Bool) {P : Bool → Bool} {b : Bool} {k fuel : ℕ}
    (hZ : HasMinDummyStepsFor P (Z κ z) k) (hb : P b = true) (hfuel : fuel ≤ k) :
    (run (ucTypedPushSystem π (UC.dummyAdversary n _ _) C Z κ) z fuel).eval (some b) = 0 := by
  rcases fuel with _ | f
  · simp [eval_run_zero]
  uc_norm [eval_run, eval_init_ucTypedPushSystem π (UC.dummyAdversary n _ _) C Z κ]
  simp only [PMF.bind_apply]
  refine tsum_eq_zero_iff.mpr fun _sA => mul_eq_zero_of_right _ <|
    tsum_eq_zero_iff.mpr fun sP => mul_eq_zero_of_right _ ?_
  rw [← ProbComp.eval_map, runFrom_succ_env _ f (d := .start z) rfl rfl]
  exact eval_runEnvStep_dummy_some_eq_zero π C Z κ (Z κ z) hb hZ (by omega)
    (ts := SchedulerState.initial z) (sE := none) (sP := sP) rfl rfl

/-- **Exact-step timeout lower bound under `UC.dummyAdversary`**: for any protocol `π` and static
corruption set `C`, if every execution path of `Z κ z` requires at least `k` scheduler steps before
its final deciding activation (`HasMinDummySteps (Z κ z) k`), then every run of
`ucTypedPushSystem π (UC.dummyAdversary n _ _) C Z κ` with `fuel ≤ k` times out with probability
`1`. -/
theorem eval_run_ucTypedPushSystem_dummy_eq_none {n : ℕ} {In Out NetQ NetR : Type}
    (π : UC.Protocol n In Out NetQ NetR) (C : Finset (Fin n))
    (Z : UC.Environment n In Out (UC.RoutedNetQ n In NetQ) (UC.RoutedNetR Out NetR))
    (κ : ℕ) (z : List Bool) {k fuel : ℕ}
    (hZ : HasMinDummySteps (Z κ z) k) (hfuel : fuel ≤ k) :
    (run (ucTypedPushSystem π (UC.dummyAdversary n _ _) C Z κ) z fuel).eval = PMF.pure none :=
  eval_run_eq_pure_none_of_some_eq_zero _ z fun _ =>
    eval_run_ucTypedPushSystem_dummy_some_eq_zero π C Z κ z hZ rfl hfuel

/-- Exact-step timeout from accepting paths only: if `ucTypedPushSystem` under `UC.dummyAdversary`
accepts with probability `1` at some fuel `fuel₀`, and every *accepting* path of `Z κ z` requires at
least `k` scheduler steps before its final deciding activation, then every run with `fuel ≤ k` times
out with probability `1`. Unlike `eval_run_ucTypedPushSystem_dummy_eq_none`, paths of `Z κ z`
deciding `false` early are unconstrained. -/
theorem eval_run_ucTypedPushSystem_dummy_eq_none_of_true {n : ℕ} {In Out NetQ NetR : Type}
    (π : UC.Protocol n In Out NetQ NetR) (C : Finset (Fin n))
    (Z : UC.Environment n In Out (UC.RoutedNetQ n In NetQ) (UC.RoutedNetR Out NetR))
    (κ : ℕ) (z : List Bool) {k fuel₀ fuel : ℕ}
    (hZ : HasMinDummyStepsFor id (Z κ z) k)
    (hdone : (run (ucTypedPushSystem π (UC.dummyAdversary n _ _) C Z κ) z fuel₀).eval =
      PMF.pure (some true)) (hfuel : fuel ≤ k) :
    (run (ucTypedPushSystem π (UC.dummyAdversary n _ _) C Z κ) z fuel).eval = PMF.pure none := by
  refine eval_run_eq_pure_none_of_some_eq_zero _ z (Bool.forall_bool.mpr ⟨?_,
    eval_run_ucTypedPushSystem_dummy_some_eq_zero π C Z κ z hZ rfl hfuel⟩)
  refine le_antisymm ((eval_run_some_mono _ z (le_max_left fuel fuel₀) false).trans_eq ?_) zero_le
  rw [eval_run_eq_of_none_eq_zero _ z (by simp [hdone]) (le_max_right fuel fuel₀), hdone]
  simp

/-- **Pull-to-push output equivalence for `TypedPush.exec`**: under `2 * bZ * (tA + 1) + 1 ≤ fuel`,
`exec (ucTypedPushSystem π A C Z κ) z fuel` has the exact same Boolean output distribution as
`UC.exec π A C Z κ z`. -/
theorem eval_exec_ucTypedPushSystem {n : ℕ} {In Out NetQ NetR AdvQ AdvR : Type}
    (π : UC.Protocol n In Out NetQ NetR) (A : UC.ExecAdversary n In Out NetQ NetR AdvQ AdvR)
    (C : Finset (Fin n)) (Z : UC.Environment n In Out AdvQ AdvR)
    (κ : ℕ) (z : List Bool) {bZ tA fuel : ℕ}
    (hZ : ProbOracleComp.IsQueryBounded (Z κ z) bZ)
    (hA : ∀ q s, ProbOracleComp.IsQueryBounded (((A κ C).handle q).run s) tA)
    (hfuel : 2 * bZ * (tA + 1) + 1 ≤ fuel) :
    (exec (ucTypedPushSystem π A C Z κ) z fuel).eval = (UC.exec π A C Z κ z).eval := by
  rw [eval_exec, eval_run_ucTypedPushSystem π A C Z κ z hZ hA hfuel, PMF.map_comp]
  exact PMF.map_id _

/-- Specialization of `eval_exec_ucTypedPushSystem` to `UC.Environment.PolyBounded` and
`UC.Adversary.PolyBounded`. -/
theorem eval_exec_ucTypedPushSystem_of_polyBounded {n : ℕ} {In Out NetQ NetR AdvQ AdvR : Type}
    (π : UC.Protocol n In Out NetQ NetR) (A : UC.ExecAdversary n In Out NetQ NetR AdvQ AdvR)
    (C : Finset (Fin n)) (Z : UC.Environment n In Out AdvQ AdvR)
    {pZ pA : Polynomial ℕ} (hZ : Z.PolyBounded pZ) (hA : A.PolyBounded pA)
    (κ : ℕ) (z : List Bool) {fuel : ℕ} (hfuel : 2 * pZ.eval κ * (pA.eval κ + 1) + 1 ≤ fuel) :
    (exec (ucTypedPushSystem π A C Z κ) z fuel).eval = (UC.exec π A C Z κ z).eval :=
  eval_exec_ucTypedPushSystem π A C Z κ z
    ((hZ κ z).of_le fun q => by cases q <;> simp)
    (fun q s => ((hA κ C).2 q s).of_le fun q' => by cases q' <;> simp) hfuel

/-! ### Lifting `UC.Emulates` and `UC.Computational.Close` to embedded `UC.TypedPush` -/

/-- Lift concrete call-bounded emulation (`UC.EmulatesWithin`) into `ucTypedPushSystem`: for every
polynomial-call-bounded embedded pull adversary `ucAdvComp A`, a polynomial-call-bounded
embedded pull simulator `ucAdvComp S` achieves the same bound `ε pA pZ κ` on all sufficiently fueled
typed-push runs against any polynomial-call-bounded embedded pull environment `ucEnvComp Z`. -/
theorem typedPush_of_emulatesWithin {n : ℕ} {In Out NetQ₁ NetR₁ NetQ₂ NetR₂ : Type}
    {π : UC.Protocol n In Out NetQ₁ NetR₁} {φ : UC.Protocol n In Out NetQ₂ NetR₂}
    {g : Polynomial ℕ} {ε : Polynomial ℕ → Polynomial ℕ → ℕ → ℝ≥0}
    (h : UC.EmulatesWithin π φ g ε) {AdvQ AdvR : Type}
    (A : UC.ExecAdversary n In Out NetQ₁ NetR₁ AdvQ AdvR)
    {pA : Polynomial ℕ} (hA : A.PolyBounded pA) :
    ∃ (S : UC.ExecAdversary n In Out NetQ₂ NetR₂ AdvQ AdvR) (pS : Polynomial ℕ),
      S.PolyBounded pS ∧ UC.SimPolyBound g pA pS ∧
        ∀ (C : Finset (Fin n)) (Z : UC.Environment n In Out AdvQ AdvR) {pZ : Polynomial ℕ},
          Z.PolyBounded pZ → ∀ (κ : ℕ) (z : List Bool) {fuel : ℕ},
            2 * pZ.eval κ * (max (pA.eval κ) (pS.eval κ) + 1) + 1 ≤ fuel →
            Game.advantage
                (exec (ucTypedPushSystem π A C Z κ) z fuel).eval
                (exec (ucTypedPushSystem φ S C Z κ) z fuel).eval ≤ ε pA pZ κ := by
  obtain ⟨S, pS, hS, hSg, hadv⟩ := h AdvQ AdvR A pA hA
  refine ⟨S, pS, hS, hSg, fun C Z pZ hZ κ z fuel hfuel => ?_⟩
  rw [eval_exec_ucTypedPushSystem_of_polyBounded π A C Z hZ hA κ z
      (by nlinarith [le_max_left (pA.eval κ) (pS.eval κ)]),
    eval_exec_ucTypedPushSystem_of_polyBounded φ S C Z hZ hS κ z
      (by nlinarith [le_max_right (pA.eval κ) (pS.eval κ)])]
  exact hadv C Z pZ hZ κ z

/-- Lift negligible-error call-bounded emulation (`UC.Emulates`) into embedded `ucTypedPushSystem`
runs (over `ucAdvComp` and `ucEnvComp` only; arbitrary native push components are out of scope). -/
theorem typedPush_of_emulates {n : ℕ} {In Out NetQ₁ NetR₁ NetQ₂ NetR₂ : Type}
    {π : UC.Protocol n In Out NetQ₁ NetR₁} {φ : UC.Protocol n In Out NetQ₂ NetR₂}
    (h : UC.Emulates π φ) {AdvQ AdvR : Type}
    (A : UC.ExecAdversary n In Out NetQ₁ NetR₁ AdvQ AdvR)
    {pA : Polynomial ℕ} (hA : A.PolyBounded pA) :
    ∃ (S : UC.ExecAdversary n In Out NetQ₂ NetR₂ AdvQ AdvR) (pS : Polynomial ℕ),
      S.PolyBounded pS ∧
        ∀ pZ : Polynomial ℕ, ∃ ν : ℕ → ℝ≥0, Negligible ν ∧
          ∀ (C : Finset (Fin n)) (Z : UC.Environment n In Out AdvQ AdvR),
            Z.PolyBounded pZ → ∀ (κ : ℕ) (z : List Bool) {fuel : ℕ},
              2 * pZ.eval κ * (max (pA.eval κ) (pS.eval κ) + 1) + 1 ≤ fuel →
              Game.advantage
                  (exec (ucTypedPushSystem π A C Z κ) z fuel).eval
                  (exec (ucTypedPushSystem φ S C Z κ) z fuel).eval ≤ ν κ := by
  obtain ⟨S, pS, hS, hadv⟩ := h AdvQ AdvR A pA hA
  refine ⟨S, pS, hS, fun pZ => ?_⟩
  obtain ⟨ν, hν, hbound⟩ := hadv pZ
  refine ⟨ν, hν, fun C Z hZ κ z fuel hfuel => ?_⟩
  rw [eval_exec_ucTypedPushSystem_of_polyBounded π A C Z hZ hA κ z
      (by nlinarith [le_max_left (pA.eval κ) (pS.eval κ)]),
    eval_exec_ucTypedPushSystem_of_polyBounded φ S C Z hZ hS κ z
      (by nlinarith [le_max_right (pA.eval κ) (pS.eval κ)])]
  exact hbound C Z hZ κ z

/-- Lift `UC.Computational.Close` between pull executions into `UC.Computational.Close` between
embedded `ucTypedPushSystem` executions with separate real and ideal fuel schedules `fuel₁` and
`fuel₂`, conditional on explicit per-run query bounds on `Z`, per-activation external-query bounds
on `A` and `S`, and each fuel meeting its own query-bound threshold (embedded pull components only;
strict-PPT eligibility alone does not supply query bounds). -/
theorem typedPush_of_close_two_fuel {n : ℕ} {I O N₁ R₁ N₂ R₂ Q R : Type}
    {X : UC.Protocol n I O N₁ R₁} {F : UC.Protocol n I O N₂ R₂}
    {A : UC.ExecAdversary n I O N₁ R₁ Q R} {S : UC.ExecAdversary n I O N₂ R₂ Q R}
    {C : Finset (Fin n)} {Z : UC.Environment n I O Q R}
    (hclose : UC.Computational.Close (UC.exec X A C Z) (UC.exec F S C Z))
    {bZ : ℕ → List Bool → ℕ} {tA tS : ℕ → ℕ} {fuel₁ fuel₂ : ℕ → List Bool → ℕ}
    (hZ : ∀ κ z, ProbOracleComp.IsQueryBounded (Z κ z) (bZ κ z))
    (hA : ∀ κ q s, ProbOracleComp.IsQueryBounded (((A κ C).handle q).run s) (tA κ))
    (hS : ∀ κ q s, ProbOracleComp.IsQueryBounded (((S κ C).handle q).run s) (tS κ))
    (hfuelA : ∀ κ z, 2 * bZ κ z * (tA κ + 1) + 1 ≤ fuel₁ κ z)
    (hfuelS : ∀ κ z, 2 * bZ κ z * (tS κ + 1) + 1 ≤ fuel₂ κ z) :
    UC.Computational.Close
      (fun κ z => exec (ucTypedPushSystem X A C Z κ) z (fuel₁ κ z))
      (fun κ z => exec (ucTypedPushSystem F S C Z κ) z (fuel₂ κ z)) :=
  Game.Indistinguishable.trans
    (UC.Computational.Close.of_eval_eq fun κ z =>
      eval_exec_ucTypedPushSystem X A C Z κ z (hZ κ z) (hA κ) (hfuelA κ z))
    (Game.Indistinguishable.trans hclose
      (UC.Computational.Close.of_eval_eq fun κ z =>
        (eval_exec_ucTypedPushSystem F S C Z κ z (hZ κ z) (hS κ) (hfuelS κ z)).symm))

/-- Lift `UC.Computational.Close` between pull executions into `UC.Computational.Close` between
embedded `ucTypedPushSystem` executions, conditional on explicit per-run query bounds on `Z`,
per-activation external-query bounds on `A` and `S`, and `fuel` meeting both query-bound thresholds
(embedded pull components only; strict-PPT eligibility alone does not supply query bounds). -/
theorem typedPush_of_close {n : ℕ} {I O N₁ R₁ N₂ R₂ Q R : Type}
    {X : UC.Protocol n I O N₁ R₁} {F : UC.Protocol n I O N₂ R₂}
    {A : UC.ExecAdversary n I O N₁ R₁ Q R} {S : UC.ExecAdversary n I O N₂ R₂ Q R}
    {C : Finset (Fin n)} {Z : UC.Environment n I O Q R}
    (hclose : UC.Computational.Close (UC.exec X A C Z) (UC.exec F S C Z))
    {bZ : ℕ → List Bool → ℕ} {tA tS : ℕ → ℕ} {fuel : ℕ → List Bool → ℕ}
    (hZ : ∀ κ z, ProbOracleComp.IsQueryBounded (Z κ z) (bZ κ z))
    (hA : ∀ κ q s, ProbOracleComp.IsQueryBounded (((A κ C).handle q).run s) (tA κ))
    (hS : ∀ κ q s, ProbOracleComp.IsQueryBounded (((S κ C).handle q).run s) (tS κ))
    (hfuelA : ∀ κ z, 2 * bZ κ z * (tA κ + 1) + 1 ≤ fuel κ z)
    (hfuelS : ∀ κ z, 2 * bZ κ z * (tS κ + 1) + 1 ≤ fuel κ z) :
    UC.Computational.Close
      (fun κ z => exec (ucTypedPushSystem X A C Z κ) z (fuel κ z))
      (fun κ z => exec (ucTypedPushSystem F S C Z κ) z (fuel κ z)) :=
  typedPush_of_close_two_fuel hclose hZ hA hS hfuelA hfuelS

/-- Transport a strict-PPT output-law certificate (`IsPPT encBool`) from `UC.exec` to
`exec (ucTypedPushSystem ...)` once `fuel` meets `2 * bZ κ z * (tA κ + 1) + 1`. -/
theorem isPPT_typedPush_of_eq {n : ℕ} {In Out NetQ NetR AdvQ AdvR : Type}
    {π : UC.Protocol n In Out NetQ NetR} {A : UC.ExecAdversary n In Out NetQ NetR AdvQ AdvR}
    {C : Finset (Fin n)} {Z : UC.Environment n In Out AdvQ AdvR} {bZ fuel : ℕ → List Bool → ℕ}
    {tA : ℕ → ℕ} (hppt : IsPPT Turing.MultiTapeTM.encBool (UC.exec π A C Z))
    (hZ : ∀ κ z, ProbOracleComp.IsQueryBounded (Z κ z) (bZ κ z))
    (hA : ∀ κ q s, ProbOracleComp.IsQueryBounded (((A κ C).handle q).run s) (tA κ))
    (hfuel : ∀ κ z, 2 * bZ κ z * (tA κ + 1) + 1 ≤ fuel κ z) :
    IsPPT Turing.MultiTapeTM.encBool
      (fun κ z => exec (ucTypedPushSystem π A C Z κ) z (fuel κ z)) :=
  hppt.congr fun κ z =>
    (eval_exec_ucTypedPushSystem π A C Z κ z (hZ κ z) (hA κ) (hfuel κ z)).symm

/-- Lift a `UC.Computational.Witness` between `X` and `F` into embedded `ucTypedPushSystem` runs,
bundling carried target test admission, `UC.Computational.Close`, and strict-PPT output-law
certificates for both real and ideal executions (embedded pull components only; strict-PPT
eligibility alone does not supply query bounds). -/
theorem typedPush_of_witness {n : ℕ} {I O N₁ R₁ N₂ R₂ Q R : Type}
    {party : WordPort (Fin n × I) (Option O)} {net₁ : WordPort N₁ R₁} {net₂ : WordPort N₂ R₂}
    {control : WordPort Q R}
    {source : UC.Computational.Profile n I O N₁ R₁ Q R}
    {target : UC.Computational.Profile n I O N₂ R₂ Q R}
    {X : UC.Protocol n I O N₁ R₁} {F : UC.Protocol n I O N₂ R₂}
    {A : UC.ExecAdversary n I O N₁ R₁ Q R} {S : UC.ExecAdversary n I O N₂ R₂ Q R}
    (w : UC.Computational.Witness party control source target X F A S)
    (hparty : Turing.MultiTapeTM.ComputableInPolyTime (fun w => (party.queryDecoder.decode w).1)
      Turing.MultiTapeTM.encBits (Turing.MultiTapeTM.encFinite (Fin n)))
    (hX : X.IsPPT party net₁) (hF : F.IsPPT party net₂)
    (hA : A.IsPPT (WordPort.sum party net₁) control)
    (htnet : target.network = WordPort.sum party net₂)
    {C : Finset (Fin n)} {Z : UC.Environment n I O Q R}
    (hZadm : source.Tests party control A C Z)
    (hRcap : UC.Computational.ExecCap party net₁ control X A C Z)
    (hTcap : target.Tests party control S C Z →
      UC.Computational.ExecCap party net₂ control F S C Z)
    {bZ fuel : ℕ → List Bool → ℕ} {tA tS : ℕ → ℕ}
    (hZ : ∀ κ z, ProbOracleComp.IsQueryBounded (Z κ z) (bZ κ z))
    (hAext : ∀ κ q s, ProbOracleComp.IsQueryBounded (((A κ C).handle q).run s) (tA κ))
    (hSext : ∀ κ q s, ProbOracleComp.IsQueryBounded (((S κ C).handle q).run s) (tS κ))
    (hfuelA : ∀ κ z, 2 * bZ κ z * (tA κ + 1) + 1 ≤ fuel κ z)
    (hfuelS : ∀ κ z, 2 * bZ κ z * (tS κ + 1) + 1 ≤ fuel κ z) :
    target.Tests party control S C Z ∧
      UC.Computational.Close
        (fun κ z => exec (ucTypedPushSystem X A C Z κ) z (fuel κ z))
        (fun κ z => exec (ucTypedPushSystem F S C Z κ) z (fuel κ z)) ∧
      IsPPT Turing.MultiTapeTM.encBool
        (fun κ z => exec (ucTypedPushSystem X A C Z κ) z (fuel κ z)) ∧
      IsPPT Turing.MultiTapeTM.encBool
        (fun κ z => exec (ucTypedPushSystem F S C Z κ) z (fuel κ z)) := by
  have hRppt := isPPT_exec_of_reachable hparty hX hA hZadm.1 C hRcap.1 hRcap.2
  have hIppt := w.isPPT_ideal_exec htnet hTcap hparty hF hZadm
  exact ⟨w.carry C Z hZadm, typedPush_of_close (w.close C Z hZadm) hZ hAext hSext hfuelA hfuelS,
    isPPT_typedPush_of_eq hRppt hZ hAext hfuelA, isPPT_typedPush_of_eq hIppt hZ hSext hfuelS⟩

end Cslib.Crypto.Protocols.UC.TypedPush
