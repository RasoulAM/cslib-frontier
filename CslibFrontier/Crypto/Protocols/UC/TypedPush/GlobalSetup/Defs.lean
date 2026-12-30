/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.GlobalSetup
public import CslibFrontier.Crypto.Protocols.UC.TypedPush.SubBurstSim
import CslibFrontier.Crypto.Protocols.UC.GlobalSetup.Activation
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Tactic.SuppCases

/-!
# Shared Non-Programmable Global Setup for `UC.TypedPush` (Definitions and Wiring)

This module defines the statically typed, four-role push-semantics vocabulary for a shared live
global setup `G` over `Cslib.Crypto.Protocols.UC.TypedPush`, extending `ThreeRole.lean` with a
`.setup` role wired directly to `Z`, `P`, and `A` (`#6043`, `#8377`).

All declarations are original library infrastructure in the statistical,
unbounded-local-computation, call-bounded, single-token push runtime with static wiring (motivated
by [Canetti2020], §3.1.2, and [CanettiDPW2007], ePrint 2006/432, §2.2.2–§2.2.4; no equivalence to
PPT ITM GUC/EUC or UC, Word-RAM running time, import tokens, or dynamic SIDs is claimed).

## Model and scope

* **Direct non-interposed wiring:** `gPushWiring` gives `Z ↔ G` (`.env`), `P ↔ G` (`.proto`), and
  `A ↔ G` (`.adv`) distinct static wires; neither `A` nor `P` can forge or intercept `Z ↔ G`
  traffic, and `A` cannot spoof `P`'s `G` replies. Whether `A` can mutate `G` via `.adv` depends on
  `G`'s handler.
* **Modular decompositions:** `gSetupCtx` keeps `Z` and live `G` (direct 1-hop `Z ↔ G`) around a
  `gSessionBdrySig` hole (`gSessionSub P A`). Dually, `(gSharedSub G P A).close Z` is definitionally
  `gExecSystem G P A Z`. `SubBurstCoupling` lifts and single-slot composition live in
  `GlobalSetup.Compose`; the `UC.GlobalExec` bridge and separations live in `GlobalSetup`.
* **Pull-model wrappers:** `ucGSetupComp`, `ucGProtoComp`, `ucGAdvComp`, `ucGEnvComp`, and
  `ucGTypedPushSystem` embed `UC.GlobalExec` for arbitrary `{ιG : Type}` and `{GSpec : ιG → Type}`
  via `Sigma GSpec` replies. The latter three wrappers are `noncomputable` solely to compare reply
  tags via `Classical.propDecidable` without `DecidableEq ιG` (mathematical semantics, not
  executable algorithms). Off-protocol deliveries yield (or decide `false` for `ucGEnvComp`), and
  `ucGEnvComp` accepts `.start` only in `.fresh` so `emitBounded_ucGEnvComp` covers repeated
  `.start` deliveries.

## Main definitions

* `Cslib.Crypto.Protocols.UC.TypedPush.GPushRole`, `gPushRoleEquivFin3`,
  `GCaller`, `GPushEnvIn`, `GPushEnvOut`, `GPushAdvIn`, `GPushAdvOut`, `GPushProtoIn`,
  `GPushProtoOut`: four-role index, setup-caller tag, and local port enumerations.
* `Cslib.Crypto.Protocols.UC.TypedPush.gPushEnvSig`, `gPushAdvSig`, `gPushProtoSig`,
  `gPushSetupSig`, `gPushNodeSig`, `gPushWiring`, `gExecSystem`, `gDummyAdvComp`: four-role port
  signatures, static wiring, system builder, and stateless dummy adversary.
* `Cslib.Crypto.Protocols.UC.TypedPush.gPushProtoCascadeSpec`, `gPushAdvCascadeSpec`,
  `gReactiveBurstFuel`: reactive cascade classifications and four-role burst step bound.
* `Cslib.Crypto.Protocols.UC.TypedPush.GSessionIn`, `GSessionOut`, `gSessionBdrySig`,
  `gSessionNodeSig`, `gSetupCtx`, `gSessionSub`, `gSharedSub`: ambient-context and subsystem
  decompositions of `gExecSystem`.
* `Cslib.Crypto.Protocols.UC.TypedPush.ucGEnvSig`, `ucGAdvSig`, `ucGProtoSig`, `ucGSetupSig`,
  `ucGNodeSig`, `ucGWiring`, `UCGEnvState`, `UCGAdvState`, `UCGProtoState`, `ucGEnvAction`,
  `ucGAdvAction`, `ucGProtoPartyAction`, `ucGProtoNetAction`, `ucGSetupComp`, `ucGEnvComp`,
  `ucGAdvComp`, `ucGProtoComp`, `ucGTypedPushSystem`, `ucGPullBridgeFuel`: pull-model embeddings
  of `UC.GlobalSetup` participants and the sufficient bridge fuel threshold.

## Main results

* `Cslib.Crypto.Protocols.UC.TypedPush.support_gPushWiring_setup_query_origin`,
  `support_gPushWiring_env_globalReply_from_setup`,
  `support_gPushWiring_proto_globalReply_from_setup`: multi-step static wire-isolation laws for `G`.
* `Cslib.Crypto.Protocols.UC.TypedPush.eval_init_gExecSystem`: four-role initialization law.
* `Cslib.Crypto.Protocols.UC.TypedPush.support_runFull_output_isSome_gExecSystem`,
  `eval_run_none_eq_zero_gExecSystem`: reactive finite-fuel termination and zero timeout mass.
* `Cslib.Crypto.Protocols.UC.TypedPush.eval_run_gExecSystem_eq_plugSystem_gSetupCtx`,
  `outerExitsWithin_gSetupCtx`: plugging equivalence and outer-burst exit certificate.
* `Cslib.Crypto.Protocols.UC.TypedPush.isBounded_ucGSetupComp`, `cascadeBounded_ucGProtoComp`,
  `cascadeBounded_ucGAdvComp`, `emitBounded_ucGEnvComp`: sampling, cascade, and emission bounds
  for embedded pull-model components.

## Interface lemmas

`isBounded_gDummyAdvComp`, `cascadeBounded_gDummyAdvComp`, `gSessionSub_entersNode`,
`gSharedSub_entersNode`, `ucGPullBridgeFuel_zero_right`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], §3.1.2 (single-token activation)
  and §3.2 (import-bounded runtime motivation).
* [R. Canetti, Y. Dodis, R. Pass, S. Walfish, *Universally Composable Security with Global
  Setup*][CanettiDPW2007] (full version ePrint 2006/432, October 3, 2007), §2.2.2–§2.2.4
  (pp. 15–22): background motivation for shared non-programmable global setup.
-/

public section

namespace Cslib.Crypto.Protocols.UC.TypedPush

open Cslib.Probability

/-! ### Four-role global-setup port vocabulary, wiring, and isolation -/

/-- Non-environment roles in a typed-push global-setup execution (`EnvComponent` holds `Z`). -/
inductive GPushRole : Type where
  | setup | proto | adv
  deriving DecidableEq, Repr

/-- Equivalence `GPushRole ≃ Fin 3`, ordered `(setup, proto, adv)` matching `UC.gExecMachine`. -/
@[expose] def gPushRoleEquivFin3 : GPushRole ≃ Fin 3 where
  toFun | .setup => 0 | .proto => 1 | .adv => 2
  invFun | ⟨0, _⟩ => .setup | ⟨1, _⟩ => .proto | ⟨2, _⟩ => .adv
  left_inv r := by cases r <;> rfl
  right_inv i := by fin_cases i <;> rfl

instance : FinEnum GPushRole := { card := 3, equiv := gPushRoleEquivFin3, decEq := inferInstance }

private def gPushRoleEquivSum : GPushRole ≃ Unit ⊕ PushRole where
  toFun | .setup => .inl () | .adv => .inr .adv | .proto => .inr .proto
  invFun | .inl () => .setup | .inr .adv => .adv | .inr .proto => .proto
  left_inv r := by cases r <;> rfl
  right_inv x := by rcases x with ⟨⟩ | (_ | _) <;> rfl

/-- Caller-port tag distinguishing the three direct wires to the shared setup `G`. -/
inductive GCaller : Type where
  | env | proto | adv
  deriving DecidableEq, Repr

/-- Environment local input ports: protocol reply, adversary reply, and direct setup reply. -/
inductive GPushEnvIn : Type where
  | partyReply | advReply | globalReply
  deriving DecidableEq, Repr

/-- Environment local output ports: protocol query, adversary query, and direct setup query. -/
inductive GPushEnvOut : Type where
  | partyQuery | advQuery | globalQuery
  deriving DecidableEq, Repr

/-- Adversary/simulator local input ports: `Z` query, protocol network reply, and setup reply. -/
inductive GPushAdvIn : Type where
  | advQuery | netReply | globalReply
  deriving DecidableEq, Repr

/-- Adversary/simulator local output ports: `Z` reply, protocol network query, and setup query. -/
inductive GPushAdvOut : Type where
  | advReply | netQuery | globalQuery
  deriving DecidableEq, Repr

/-- Protocol local input ports: `Z` party query, adversary network query, and setup reply. -/
inductive GPushProtoIn : Type where
  | partyQuery | netQuery | globalReply
  deriving DecidableEq, Repr

/-- Protocol local output ports: `Z` party reply, adversary network reply, and setup query. -/
inductive GPushProtoOut : Type where
  | partyReply | netReply | globalQuery
  deriving DecidableEq, Repr

/-- Port signature of a global-setup environment facing `P`, `A`, and `G`. -/
abbrev gPushEnvSig (PIn POut AIn AOut GIn GOut : Type) : PortSig where
  InPort := GPushEnvIn
  inMsg | .partyReply => POut | .advReply => AOut | .globalReply => GOut
  OutPort := GPushEnvOut
  outMsg | .partyQuery => PIn | .advQuery => AIn | .globalQuery => GIn

/-- Port signature of a global-setup adversary/simulator facing `Z`, protocol network, and `G`. -/
abbrev gPushAdvSig (AIn AOut NIn NOut GIn GOut : Type) : PortSig where
  InPort := GPushAdvIn
  inMsg | .advQuery => AIn | .netReply => NOut | .globalReply => GOut
  OutPort := GPushAdvOut
  outMsg | .advReply => AOut | .netQuery => NIn | .globalQuery => GIn

/-- Port signature of a global-setup protocol facing `Z`, adversary network, and `G`. -/
abbrev gPushProtoSig (PIn POut NIn NOut GIn GOut : Type) : PortSig where
  InPort := GPushProtoIn
  inMsg | .partyQuery => PIn | .netQuery => NIn | .globalReply => GOut
  OutPort := GPushProtoOut
  outMsg | .partyReply => POut | .netReply => NOut | .globalQuery => GIn

/-- Port signature of a shared global setup serving `Z`, `P`, and `A` on `GCaller`-indexed ports. -/
abbrev gPushSetupSig (GIn GOut : Type) : PortSig := ⟨GCaller, fun _ => GIn, GCaller, fun _ => GOut⟩

/-- Non-environment node signature family for `gExecSystem`. -/
abbrev gPushNodeSig (PIn POut AIn AOut NIn NOut GIn GOut : Type) : GPushRole → PortSig
  | .setup => gPushSetupSig GIn GOut
  | .proto => gPushProtoSig PIn POut NIn NOut GIn GOut
  | .adv => gPushAdvSig AIn AOut NIn NOut GIn GOut

/-- Canonical four-role static wiring with direct `Z ↔ G`, `P ↔ G`, and `A ↔ G` wires. -/
@[expose] def gPushWiring (PIn POut AIn AOut NIn NOut GIn GOut : Type) :
    Wiring (gPushEnvSig PIn POut AIn AOut GIn GOut)
      (gPushNodeSig PIn POut AIn AOut NIn NOut GIn GOut) where
  fromEnv
    | .partyQuery => .toNode .proto .partyQuery | .advQuery => .toNode .adv .advQuery
    | .globalQuery => .toNode .setup .env
  fromNode
    | .setup, .env => .toEnv .globalReply | .setup, .proto => .toNode .proto .globalReply
    | .setup, .adv => .toNode .adv .globalReply | .proto, .partyReply => .toEnv .partyReply
    | .proto, .netReply => .toNode .adv .netReply | .proto, .globalQuery => .toNode .setup .proto
    | .adv, .advReply => .toEnv .advReply | .adv, .netQuery => .toNode .proto .netQuery
    | .adv, .globalQuery => .toNode .setup .adv

/-- Stateless native dummy adversary forwarding `advQuery ↔ netQuery` and `netReply ↔ advReply`,
yielding on unsolicited `globalReply`, and never querying `G`. -/
@[expose] def gDummyAdvComp (NIn NOut GIn GOut : Type) :
    PushComponent (gPushAdvSig NIn NOut NIn NOut GIn GOut) :=
  PushComponent.stateless fun
    | ⟨.advQuery, q⟩ => .emit .netQuery q
    | ⟨.netReply, r⟩ => .emit .advReply r
    | ⟨.globalReply, _⟩ => .yield

/-- `gDummyAdvComp` makes zero sampling calls. -/
theorem isBounded_gDummyAdvComp (NIn NOut GIn GOut : Type) :
    (gDummyAdvComp NIn NOut GIn GOut).IsBounded 0 :=
  PushComponent.isBounded_ofPure _ _ _

/-- Cascade specification for the protocol role in `gExecSystem`. -/
@[expose] def gPushProtoCascadeSpec (PIn POut NIn NOut GIn GOut : Type) :
    CascadeSpec (gPushProtoSig PIn POut NIn NOut GIn GOut) where
  isReplyIn | .globalReply => true | .partyQuery | .netQuery => false
  isCallOut | .globalQuery => true | .partyReply | .netReply => false

/-- Cascade specification for the adversary/simulator role in `gExecSystem`. -/
@[expose] def gPushAdvCascadeSpec (AIn AOut NIn NOut GIn GOut : Type) :
    CascadeSpec (gPushAdvSig AIn AOut NIn NOut GIn GOut) where
  isReplyIn | .advQuery => false | .netReply | .globalReply => true
  isCallOut | .advReply => false | .netQuery | .globalQuery => true

/-- `gDummyAdvComp` has cascade budget `0`: replies never trigger another downward sub-call. -/
theorem cascadeBounded_gDummyAdvComp (NIn NOut GIn GOut : Type) :
    (gDummyAdvComp NIn NOut GIn GOut).CascadeBounded
      (gPushAdvCascadeSpec NIn NOut NIn NOut GIn GOut) 0 := by
  dsimp only [PushComponent.CascadeBounded, gDummyAdvComp, PushComponent.stateless,
    PushComponent.ofPure]
  refine ⟨fun _ _ => True, fun _ _ => trivial, fun {_ _ inp _ _} _ hmem => ?_⟩
  rcases inp with ⟨_ | _ | _, _⟩ <;> supp_cases hmem <;> trivial

/-- Reactive burst step budget `(2 * tP + 4) * (tA + 1) + 1` for `gExecSystem`. -/
@[expose] def gReactiveBurstFuel (tA tP : ℕ) : ℕ := (2 * tP + 4) * (tA + 1) + 1

private theorem gPushWiring_origin {PIn POut AIn AOut NIn NOut GIn GOut : Type}
    (S : TypedSystem (gPushEnvSig PIn POut AIn AOut GIn GOut)
      (gPushNodeSig PIn POut AIn AOut NIn NOut GIn GOut))
    (hw : S.wiring = gPushWiring PIn POut AIn AOut NIn NOut GIn GOut)
    {aux : List Bool} {fuel : ℕ} {ts : SchedulerState _ _} {st : SystemState S}
    (e₀ : TraceEntry (gPushEnvSig PIn POut AIn AOut GIn GOut)
      (gPushNodeSig PIn POut AIn AOut NIn NOut GIn GOut))
    (hmem : (ts, st) ∈ (runFull S aux fuel).eval.support)
    (htok : ts.token = e₀.toToken (gPushWiring PIn POut AIn AOut NIn NOut GIn GOut)) :
    ts.wireLog.getLast? = some e₀ := by
  have hne : ts.token ≠ .env (.start aux) ∧ ts.token ≠ .env .resume := by
    rw [htok]
    rcases e₀ with ⟨_ | _ | _, _⟩ | ⟨_ | _ | _, p, _⟩ <;> (try cases p) <;>
      simp [TraceEntry.toToken, gPushWiring, ActiveToken.ofDest]
  obtain ⟨e, hlast, hetok, _⟩ := support_runFull_wiredTo_of_token S aux fuel hmem hne.1 hne.2
  rw [hw, htok] at hetok
  have heq : e = e₀ := by
    rcases e₀ with ⟨_ | _ | _, _⟩ | ⟨_ | _ | _, p₁, _⟩ <;> (try cases p₁) <;>
      rcases e with ⟨_ | _ | _, _⟩ | ⟨_ | _ | _, p₂, _⟩ <;> (try cases p₂) <;>
      cases hetok <;> rfl
  exact heq ▸ hlast

section WireIsolation

variable {PIn POut AIn AOut NIn NOut GIn GOut : Type}
  (S : TypedSystem (gPushEnvSig PIn POut AIn AOut GIn GOut)
    (gPushNodeSig PIn POut AIn AOut NIn NOut GIn GOut))
  (hw : S.wiring = gPushWiring PIn POut AIn AOut NIn NOut GIn GOut)
  (aux : List Bool) (fuel : ℕ)
  {ts : SchedulerState (gPushEnvSig PIn POut AIn AOut GIn GOut)
    (gPushNodeSig PIn POut AIn AOut NIn NOut GIn GOut)} {st : SystemState S}

include hw in
/-- **Multi-step setup-query provenance**: every query at `.setup` on port `c` came directly from
the matching participant (`Z`, `P`, or `A`). -/
theorem support_gPushWiring_setup_query_origin (c : GCaller) (gq : GIn)
    (hmem : (ts, st) ∈ (runFull S aux fuel).eval.support)
    (htok : ts.token = .node .setup ⟨c, gq⟩) :
    ts.wireLog.getLast? = some (match c with
      | .env => .fromEnv .globalQuery gq
      | .proto => .fromNode .proto .globalQuery gq
      | .adv => .fromNode .adv .globalQuery gq) := by
  cases c <;> exact gPushWiring_origin S hw _ hmem htok

include hw in
/-- **Multi-step `G → Z` reply isolation**: every `.globalReply` to `Z` came directly from `.setup`
on `.env`; neither `.adv` nor `.proto` can forge or intercept it. -/
theorem support_gPushWiring_env_globalReply_from_setup (gr : GOut)
    (hmem : (ts, st) ∈ (runFull S aux fuel).eval.support)
    (htok : ts.token = .env (.deliver ⟨.globalReply, gr⟩)) :
    ts.wireLog.getLast? = some (.fromNode .setup .env gr) :=
  gPushWiring_origin S hw _ hmem htok

include hw in
/-- **Multi-step `G → P` reply isolation**: every `.globalReply` to `.proto` came directly from
`.setup` on `.proto`; `.adv` cannot spoof setup replies to `.proto`. -/
theorem support_gPushWiring_proto_globalReply_from_setup (gr : GOut)
    (hmem : (ts, st) ∈ (runFull S aux fuel).eval.support)
    (htok : ts.token = .node .proto ⟨.globalReply, gr⟩) :
    ts.wireLog.getLast? = some (.fromNode .setup .proto gr) :=
  gPushWiring_origin S hw _ hmem htok

end WireIsolation

/-! ### Four-role system, reactive termination, and modular decompositions -/

/-- Boundary input ports of a `(P, A)` session subsystem facing `(Z, G)`. -/
inductive GSessionIn : Type where
  | partyQuery | advQuery | protoGlobalReply | advGlobalReply
  deriving DecidableEq, Repr

/-- Boundary output ports of a `(P, A)` session subsystem facing `(Z, G)`. -/
inductive GSessionOut : Type where
  | partyReply | advReply | protoGlobalQuery | advGlobalQuery
  deriving DecidableEq, Repr

/-- Boundary port signature separating a `(P, A)` session from the ambient `(Z, G)` context. -/
abbrev gSessionBdrySig (PIn POut AIn AOut GIn GOut : Type) : PortSig where
  InPort := GSessionIn
  inMsg | .partyQuery => PIn | .advQuery => AIn | .protoGlobalReply | .advGlobalReply => GOut
  OutPort := GSessionOut
  outMsg | .partyReply => POut | .advReply => AOut | .protoGlobalQuery | .advGlobalQuery => GIn

/-- Internal node signatures of `gSessionSub` indexed by `PushRole`. -/
abbrev gSessionNodeSig (PIn POut AIn AOut NIn NOut GIn GOut : Type) : PushRole → PortSig
  | .adv => gPushAdvSig AIn AOut NIn NOut GIn GOut
  | .proto => gPushProtoSig PIn POut NIn NOut GIn GOut

section FourRole

variable {PIn POut AIn AOut NIn NOut GIn GOut : Type}
  (G : PushComponent (gPushSetupSig GIn GOut))
  (P : PushComponent (gPushProtoSig PIn POut NIn NOut GIn GOut))
  (A : PushComponent (gPushAdvSig AIn AOut NIn NOut GIn GOut))
  (Z : EnvComponent (gPushEnvSig PIn POut AIn AOut GIn GOut))

/-- Standard four-role typed-push execution system with `G`, `P`, `A`, and `Z`. -/
@[expose] def gExecSystem :
    TypedSystem (gPushEnvSig PIn POut AIn AOut GIn GOut)
      (gPushNodeSig PIn POut AIn AOut NIn NOut GIn GOut) where
  env := Z
  comp | .setup => G | .proto => P | .adv => A
  wiring := gPushWiring PIn POut AIn AOut NIn NOut GIn GOut

/-- Distributional initialization of `gExecSystem G P A Z`. -/
theorem eval_init_gExecSystem :
    (initSystem (gExecSystem G P A Z)).eval =
      Z.init.eval.bind fun sE => G.init.eval.bind fun sG => P.init.eval.bind fun sP =>
        A.init.eval.map fun sA => SystemState.mk sE (fun i => GPushRole.casesOn i sG sP sA) := by
  rw [eval_initSystem]
  dsimp only [FinEnum.equiv, gExecSystem]
  simp only [gPushRoleEquivFin3, Equiv.coe_fn_symm_mk, Equiv.coe_fn_mk,
    OracleComp.pi_succ, OracleComp.pi_zero, pmf_norm]
  refine congrArg Z.init.eval.bind (funext fun _ => congrArg G.init.eval.bind (funext fun _ =>
    congrArg P.init.eval.bind (funext fun _ => congrArg A.init.eval.map (funext fun _ => ?_))))
  congr 1
  funext i
  cases i <;> rfl

/-- **Four-role reactive finite-fuel termination**: for any setup `G`, `tP`-cascade-bounded `P`,
`tA`-cascade-bounded `A`, and `m`-emission-bounded `Z`, every supported run of
`gExecSystem G P A Z` decides once `reactiveGlobalFuel m (gReactiveBurstFuel tA tP) ≤ fuel`. -/
theorem support_runFull_output_isSome_gExecSystem {m tA tP fuel : ℕ}
    (hZ : Z.EmitBounded m)
    (hA : A.CascadeBounded (gPushAdvCascadeSpec AIn AOut NIn NOut GIn GOut) tA)
    (hP : P.CascadeBounded (gPushProtoCascadeSpec PIn POut NIn NOut GIn GOut) tP)
    (hfuel : reactiveGlobalFuel m (gReactiveBurstFuel tA tP) ≤ fuel) (aux : List Bool)
    {ts' : SchedulerState (gPushEnvSig PIn POut AIn AOut GIn GOut)
      (gPushNodeSig PIn POut AIn AOut NIn NOut GIn GOut)}
    {st' : SystemState (gExecSystem G P A Z)}
    (hmem : (ts', st') ∈ (runFull (gExecSystem G P A Z) aux fuel).eval.support) :
    ts'.output.isSome := by
  let specs : (i : GPushRole) → CascadeSpec (gPushNodeSig PIn POut AIn AOut NIn NOut GIn GOut i)
    | .setup => leafCascadeSpec _
    | .proto => gPushProtoCascadeSpec PIn POut NIn NOut GIn GOut
    | .adv => gPushAdvCascadeSpec AIn AOut NIn NOut GIn GOut
  let rank : GPushRole → ℕ | .setup => 0 | .proto => 1 | .adv => 2
  let budget : GPushRole → ℕ | .setup => 0 | .proto => tP | .adv => tA
  have hW : SubReactiveWiring (gExecSystem G P A Z).wiring.toSubWiring specs rank := by
    rintro (_ | _ | _) (_ | _ | _) <;> simp [gExecSystem, gPushWiring, Wiring.toSubWiring,
      specs, rank, leafCascadeSpec, gPushProtoCascadeSpec, gPushAdvCascadeSpec]
  have hSum : ∀ f : GPushRole → ℕ, ∑ i, f i = f .setup + f .proto + f .adv := fun f => by
    rw [Fintype.sum_equiv gPushRoleEquivFin3 f (fun k => f (gPushRoleEquivFin3.symm k))
      (fun i => by simp only [Equiv.symm_apply_apply]), Fin.sum_univ_three]
    rfl
  have hBurst : reactiveBurstFuel rank budget 2 = gReactiveBurstFuel tA tP := by
    simp only [reactiveBurstFuel, rankBudget, hSum, rank, budget, gReactiveBurstFuel]
    norm_num
    ring
  refine support_runFull_output_isSome_of_reactive (gExecSystem G P A Z) specs rank budget m 2 fuel
    hZ (by rintro (_ | _ | _) <;> decide) (fun i => ?_) hW (hBurst ▸ hfuel) aux hmem
  cases i
  exacts [PushComponent.cascadeBounded_leaf G, hP, hA]

/-- **Zero timeout mass for reactive `gExecSystem`**. -/
theorem eval_run_none_eq_zero_gExecSystem {m tA tP fuel : ℕ}
    (hZ : Z.EmitBounded m)
    (hA : A.CascadeBounded (gPushAdvCascadeSpec AIn AOut NIn NOut GIn GOut) tA)
    (hP : P.CascadeBounded (gPushProtoCascadeSpec PIn POut NIn NOut GIn GOut) tP)
    (hfuel : reactiveGlobalFuel m (gReactiveBurstFuel tA tP) ≤ fuel) (aux : List Bool) :
    (run (gExecSystem G P A Z) aux fuel).eval none = 0 :=
  eval_run_none_eq_zero_of_support_output_isSome _ aux fuel fun _ _ hmem =>
    support_runFull_output_isSome_gExecSystem G P A Z hZ hA hP hfuel aux hmem

/-- Ambient context holding `Z` and the single live `G` with a direct 1-hop `Z ↔ G` wire, exposing
a `gSessionBdrySig` hole for `(P, A)` or any nested `SubContext`. -/
@[expose] def gSetupCtx :
    AmbientContext (gPushEnvSig PIn POut AIn AOut GIn GOut)
      (fun _ : Unit => gPushSetupSig GIn GOut)
      (gSessionBdrySig PIn POut AIn AOut GIn GOut) where
  env := Z
  outComp _ := G
  fromEnv
    | .partyQuery => .toSub .partyQuery | .advQuery => .toSub .advQuery
    | .globalQuery => .toOuter () .env
  fromOuter _
    | .env => .toEnv .globalReply | .proto => .toSub .protoGlobalReply
    | .adv => .toSub .advGlobalReply
  fromSub
    | .partyReply => .toEnv .partyReply | .advReply => .toEnv .advReply
    | .protoGlobalQuery => .toNode () .proto | .advGlobalQuery => .toNode () .adv

/-- Encapsulated `(P, A)` session subsystem over `PushRole` with boundary `gSessionBdrySig`. -/
@[expose] def gSessionSub :
    SubSystem (gSessionBdrySig PIn POut AIn AOut GIn GOut)
      (gSessionNodeSig PIn POut AIn AOut NIn NOut GIn GOut) where
  comp | .adv => A | .proto => P
  entry
    | .partyQuery => .toNode .proto .partyQuery | .advQuery => .toNode .adv .advQuery
    | .protoGlobalReply => .toNode .proto .globalReply
    | .advGlobalReply => .toNode .adv .globalReply
  wiring := { fromSub := fun
    | .adv, .advReply => .toEnv .advReply | .adv, .netQuery => .toNode .proto .netQuery
    | .adv, .globalQuery => .toEnv .advGlobalQuery | .proto, .partyReply => .toEnv .partyReply
    | .proto, .netReply => .toNode .adv .netReply
    | .proto, .globalQuery => .toEnv .protoGlobalQuery }

/-- Every boundary entry of `gSessionSub P A` enters an internal node. -/
theorem gSessionSub_entersNode : (gSessionSub P A).EntersNode := by
  rintro (_ | _ | _ | _) <;> exact ⟨_, _, rfl, rfl⟩

/-- Subsystem bundling `(G, P, A)` over `GPushRole` facing `Z` alone; `(gSharedSub G P A).close Z`
is definitionally `gExecSystem G P A Z`. -/
@[expose] def gSharedSub :
    SubSystem (gPushEnvSig PIn POut AIn AOut GIn GOut).dual
      (gPushNodeSig PIn POut AIn AOut NIn NOut GIn GOut) where
  comp | .setup => G | .proto => P | .adv => A
  entry := (gPushWiring PIn POut AIn AOut NIn NOut GIn GOut).fromEnv
  wiring := (gPushWiring PIn POut AIn AOut NIn NOut GIn GOut).toSubWiring

/-- Every boundary entry of `gSharedSub G P A` enters an internal node. -/
theorem gSharedSub_entersNode : (gSharedSub G P A).EntersNode := by
  rintro (_ | _ | _) <;> exact ⟨_, _, rfl, rfl⟩

/-- Exact `run` equivalence between `gExecSystem G P A Z` and
`plugSystem (gSetupCtx G Z) (gSessionSub P A)` at every fuel. -/
theorem eval_run_gExecSystem_eq_plugSystem_gSetupCtx (aux : List Bool) (fuel : ℕ) :
    (run (gExecSystem G P A Z) aux fuel).eval =
      (run (plugSystem (gSetupCtx G Z) (gSessionSub P A)) aux fuel).eval := by
  have hSig : (fun x => gPushNodeSig PIn POut AIn AOut NIn NOut GIn GOut
      (gPushRoleEquivSum.symm x)) =
      Sum.elim (fun _ : Unit => gPushSetupSig GIn GOut)
        (gSessionNodeSig PIn POut AIn AOut NIn NOut GIn GOut) :=
    funext fun x => by rcases x with ⟨⟩ | (_ | _) <;> rfl
  rw [← eval_run_reindexSystem gPushRoleEquivSum]
  refine congrArg ProbComp.eval (run_congr_sig hSig _ _ rfl
    (fun x => by rcases x with ⟨⟩ | (_ | _) <;> exact HEq.rfl)
    (fun q => by cases q <;> exact reindexDest_toNode_heq gPushRoleEquivSum hSig rfl HEq.rfl)
    (fun x p₁ p₂ hp => ?_) aux fuel)
  rcases x with ⟨⟩ | (_ | _) <;> cases eq_of_heq hp <;> cases p₁ <;>
    first
    | exact reindexDest_toEnv_heq gPushRoleEquivSum hSig
    | exact reindexDest_toNode_heq gPushRoleEquivSum hSig rfl HEq.rfl

/-- Outer burst-exit certificate for `gSetupCtx G Z`: for any setup `G` and `m`-emission-bounded
`Z`, every outer burst exits within `2 * m + 2` steps. -/
theorem outerExitsWithin_gSetupCtx {m : ℕ} (hZ : Z.EmitBounded m) :
    ∃ InvOut : AbsorbState (gSetupCtx G Z) → Prop,
      (gSetupCtx G Z).OuterExitsWithin InvOut (2 * m + 2) := by
  obtain ⟨InvE, hInitE, hStepE⟩ := hZ
  let InvOut : AbsorbState (gSetupCtx G Z) → Prop := fun ast => ∃ k ≤ m, InvE k ast.env
  let Post : Option (EnvOutcome (gSessionBdrySig PIn POut AIn AOut GIn GOut).dual) ×
      AbsorbState (gSetupCtx G Z) → Prop := fun r =>
    r.1.isSome ∧ ∀ p msg, r.1 = some (.emit p msg) → InvOut r.2
  have hNode : ∀ {k f r} {inp : PortInput (gPushSetupSig GIn GOut)}
      {ast : AbsorbState (gSetupCtx G Z)},
      r ∈ ((gSetupCtx G Z).runOuterBurst f (.node () inp) ast).eval.support →
      k ≤ m → InvE k ast.env → 2 * k + 2 ≤ f →
      (∀ {d ast' f' r'}, r' ∈ ((gSetupCtx G Z).runOuterBurst f' (.env d) ast').eval.support →
        InvE k ast'.env → 2 * k + 1 ≤ f' → Post r') → Post r := by
    intro k f r inp ast hr hk hI hf hEnv
    obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
    dsimp only [AmbientContext.runOuterBurst] at hr
    by_cases hh : () ∈ ast.outHalted
    · exact hEnv (by simpa only [hh, ↓reduceIte] using hr) hI (by omega)
    · simp only [hh, ↓reduceIte] at hr
      supp_cases hr with ⟨⟨out, s'⟩, _, hcont⟩
      rcases out with ⟨_ | _ | _, _⟩ | _ | _ <;> dsimp only [gSetupCtx] at hcont <;>
        first
        | exact hEnv hcont hI (by omega)
        | exact (PMF.mem_support_pure_iff _ _).mp hcont ▸ ⟨rfl, fun _ _ _ => ⟨k, hk, hI⟩⟩
  have hEnv : ∀ k, k ≤ m → ∀ {d} {ast : AbsorbState (gSetupCtx G Z)} {f r},
      r ∈ ((gSetupCtx G Z).runOuterBurst f (.env d) ast).eval.support →
      InvE k ast.env → 2 * k + 1 ≤ f → Post r := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro hk d ast f r hr hI hf
      obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
      supp_cases hr [AmbientContext.runOuterBurst] with ⟨⟨out, e'⟩, hhand, hcont⟩
      have hs := hStepE hI hhand
      rcases out with ⟨_ | _ | _, _⟩ | _ <;> dsimp only [gSetupCtx] at hcont
      · exact (PMF.mem_support_pure_iff _ _).mp hcont ▸ ⟨rfl, fun _ _ _ => ⟨k - 1, by omega, hs.2⟩⟩
      · exact (PMF.mem_support_pure_iff _ _).mp hcont ▸ ⟨rfl, fun _ _ _ => ⟨k - 1, by omega, hs.2⟩⟩
      · exact hNode hcont (by omega) hs.2 (by omega) (ih (k - 1) (by omega) (by omega))
      · exact (PMF.mem_support_pure_iff _ _).mp hcont ▸ ⟨rfl, fun _ _ h => nomatch h⟩
  refine ⟨InvOut, fun ast hast => ?_, fun d ast ⟨k, hk, hI⟩ r hr => ?_⟩
  · supp_cases hast [AmbientContext.initAbsorbState] with ⟨e₀, he₀, _, _, rfl⟩
    exact ⟨m, le_rfl, hInitE e₀ he₀⟩
  · have hp : Post r := by
      rcases d with _ | ⟨_ | _ | _ | _, _⟩ | _ <;>
        first
        | exact hEnv k hk hr hI (by omega)
        | exact hNode hr hk hI (by omega) (hEnv k hk)
    rcases r with ⟨_ | (_ | _), _⟩
    · exact nomatch hp.1
    · exact hp.2 _ _ rfl
    · trivial

end FourRole

/-! ### Pull-model `UC.GlobalSetup` embeddings and component bounds -/

/-- Environment port signature matching `UC.execSpec n In Out AdvQ AdvR ⊕ₒ GSpec`. -/
abbrev ucGEnvSig (n : ℕ) (In Out AdvQ AdvR : Type) {ιG : Type} (GSpec : ιG → Type) : PortSig :=
  gPushEnvSig (Fin n × In) (Option Out) AdvQ AdvR ιG (Sigma GSpec)

/-- Adversary port signature matching `UC.GlobalExecAdversary`. -/
abbrev ucGAdvSig (n : ℕ) (In Out NetQ NetR AdvQ AdvR : Type) {ιG : Type}
    (GSpec : ιG → Type) : PortSig :=
  gPushAdvSig AdvQ AdvR (UC.RoutedNetQ n In NetQ) (UC.RoutedNetR Out NetR) ιG (Sigma GSpec)

/-- Corruption-routed protocol port signature matching `UC.routeCorrupt C (π κ C)`. -/
abbrev ucGProtoSig (n : ℕ) (In Out NetQ NetR : Type) {ιG : Type} (GSpec : ιG → Type) : PortSig :=
  gPushProtoSig (Fin n × In) (Option Out) (UC.RoutedNetQ n In NetQ) (UC.RoutedNetR Out NetR)
    ιG (Sigma GSpec)

/-- Shared setup port signature matching `UC.GlobalSetup GSpec`. -/
abbrev ucGSetupSig {ιG : Type} (GSpec : ιG → Type) : PortSig := gPushSetupSig ιG (Sigma GSpec)

/-- Node signature family for `ucGTypedPushSystem`. -/
abbrev ucGNodeSig (n : ℕ) (In Out NetQ NetR AdvQ AdvR : Type) {ιG : Type}
    (GSpec : ιG → Type) : GPushRole → PortSig :=
  gPushNodeSig (Fin n × In) (Option Out) AdvQ AdvR
    (UC.RoutedNetQ n In NetQ) (UC.RoutedNetR Out NetR) ιG (Sigma GSpec)

/-- Static four-role wiring for `ucGTypedPushSystem`. -/
abbrev ucGWiring (n : ℕ) (In Out NetQ NetR AdvQ AdvR : Type) {ιG : Type} (GSpec : ιG → Type) :
    Wiring (ucGEnvSig n In Out AdvQ AdvR GSpec) (ucGNodeSig n In Out NetQ NetR AdvQ AdvR GSpec) :=
  gPushWiring (Fin n × In) (Option Out) AdvQ AdvR
    (UC.RoutedNetQ n In NetQ) (UC.RoutedNetR Out NetR) ιG (Sigma GSpec)

/-- State of `ucGEnvComp`: accepts `.start` only in `.fresh`, suspends in `.waiting`, and moves to
`.done` upon deciding or hitting an off-protocol fallback. -/
inductive UCGEnvState (n : ℕ) (In Out AdvQ AdvR : Type) {ιG : Type} (GSpec : ιG → Type) : Type where
  | fresh
  | waiting (q : ((Fin n × In) ⊕ AdvQ) ⊕ ιG)
      (cont : (UC.execSpec n In Out AdvQ AdvR ⊕ₒ GSpec) q →
        ProbOracleComp (UC.execSpec n In Out AdvQ AdvR ⊕ₒ GSpec) Bool)
  | done

/-- State of `ucGAdvComp`: idle, awaiting `.netReply`, or awaiting a tagged `.globalReply`. -/
inductive UCGAdvState (n : ℕ) (In Out NetQ NetR AdvR StateA : Type)
    {ιG : Type} (GSpec : ιG → Type) : Type where
  | idle (sA : StateA)
  | waitingNet (cont : UC.RoutedNetR Out NetR →
      ProbOracleComp
        (UC.netSpec (UC.RoutedNetQ n In NetQ) (UC.RoutedNetR Out NetR) ⊕ₒ GSpec) (AdvR × StateA))
  | waitingGlobal (g : ιG) (cont : GSpec g →
      ProbOracleComp
        (UC.netSpec (UC.RoutedNetQ n In NetQ) (UC.RoutedNetR Out NetR) ⊕ₒ GSpec) (AdvR × StateA))

/-- State of `ucGProtoComp`: idle, or suspended on a `GSpec` query. -/
inductive UCGProtoState (Out NetR StateP : Type) {ιG : Type} (GSpec : ιG → Type) : Type where
  | idle (sP : StateP)
  | waitingParty (g : ιG) (cont : GSpec g → ProbOracleComp GSpec (Option Out × StateP))
  | waitingNet (g : ιG)
      (cont : GSpec g → ProbOracleComp GSpec (UC.RoutedNetR Out NetR × StateP))

/-- Sufficient scheduler step budget `2 * bZ * (max tP (tA * (tP + 1)) + 1) + 1` for
`ucGTypedPushSystem`. -/
@[expose] def ucGPullBridgeFuel (bZ tA tP : ℕ) : ℕ := 2 * bZ * (max tP (tA * (tP + 1)) + 1) + 1

/-- At `tP = 0`, `ucGPullBridgeFuel` reduces identically to `ucPullBridgeFuel`. -/
@[simp, typed_push_simps]
theorem ucGPullBridgeFuel_zero_right (bZ tA : ℕ) :
    ucGPullBridgeFuel bZ tA 0 = ucPullBridgeFuel bZ tA := by
  simp [ucGPullBridgeFuel, ucPullBridgeFuel]

section PullEmbeddings

variable {n : ℕ} {In Out NetQ NetR AdvQ AdvR StateA StateP ιG : Type} {GSpec : ιG → Type}

/-- Convert a `UC.CompStep` of a `UC.GlobalEnvironment` into an `EnvOutcome` and next state. -/
@[expose] def ucGEnvAction :
    UC.CompStep (UC.execSpec n In Out AdvQ AdvR ⊕ₒ GSpec) Bool →
      EnvOutcome (ucGEnvSig n In Out AdvQ AdvR GSpec) × UCGEnvState n In Out AdvQ AdvR GSpec
  | .done b => (.decide b, .done)
  | .wait (.inl (.inl p)) cont => (.emit .partyQuery p, .waiting (.inl (.inl p)) cont)
  | .wait (.inl (.inr q)) cont => (.emit .advQuery q, .waiting (.inl (.inr q)) cont)
  | .wait (.inr g) cont => (.emit .globalQuery g, .waiting (.inr g) cont)

/-- Convert a `UC.CompStep` of a `UC.GlobalExecAdversary` into a `PushOutcome` and next state. -/
@[expose] def ucGAdvAction :
    UC.CompStep (UC.netSpec (UC.RoutedNetQ n In NetQ) (UC.RoutedNetR Out NetR) ⊕ₒ GSpec)
        (AdvR × StateA) →
      PushOutcome (ucGAdvSig n In Out NetQ NetR AdvQ AdvR GSpec) ×
        UCGAdvState n In Out NetQ NetR AdvR StateA GSpec
  | .done (r, sA') => (.emit .advReply r, .idle sA')
  | .wait (.inl rq) cont => (.emit .netQuery rq, .waitingNet cont)
  | .wait (.inr g) cont => (.emit .globalQuery g, .waitingGlobal g cont)

/-- Convert a party-activation `UC.CompStep` into a `PushOutcome` and next `UCGProtoState`. -/
@[expose] def ucGProtoPartyAction :
    UC.CompStep GSpec (Option Out × StateP) →
      PushOutcome (ucGProtoSig n In Out NetQ NetR GSpec) × UCGProtoState Out NetR StateP GSpec
  | .done (o, sP') => (.emit .partyReply o, .idle sP')
  | .wait g cont => (.emit .globalQuery g, .waitingParty g cont)

/-- Convert a network-activation `UC.CompStep` into a `PushOutcome` and next `UCGProtoState`. -/
@[expose] def ucGProtoNetAction :
    UC.CompStep GSpec (UC.RoutedNetR Out NetR × StateP) →
      PushOutcome (ucGProtoSig n In Out NetQ NetR GSpec) × UCGProtoState Out NetR StateP GSpec
  | .done (rr, sP') => (.emit .netReply rr, .idle sP')
  | .wait g cont => (.emit .globalQuery g, .waitingNet g cont)

/-- Caller-oblivious typed-push wrapper for `G κ : Machine OracleSpec.empty GSpec`: answers every
`⟨c, g⟩` query in one step on the same caller port `c` with `⟨g, r⟩`. -/
@[expose] def ucGSetupComp (G : UC.GlobalSetup GSpec) (κ : ℕ) :
    PushComponent (ucGSetupSig GSpec) where
  State := (G κ).State
  init := (G κ).init
  handle | ⟨c, g⟩, sG => do
    let y ← Machine.closeProgram (((G κ).handle g).run sG)
    return (.emit c ⟨g, y.1⟩, y.2)

/-- Typed-push `EnvComponent` wrapping a `UC.GlobalEnvironment`. `noncomputable` solely to compare
incoming `Sigma GSpec` reply tags via `Classical.propDecidable` without `DecidableEq ιG`. -/
@[expose] noncomputable def ucGEnvComp (Z : UC.GlobalEnvironment n In Out AdvQ AdvR GSpec) (κ : ℕ) :
    EnvComponent (ucGEnvSig n In Out AdvQ AdvR GSpec) where
  State := UCGEnvState n In Out AdvQ AdvR GSpec
  init := pure .fresh
  handle d state := match d, state with
    | .start z, .fresh => ucGEnvAction <$> UC.advance (Z κ z)
    | .deliver ⟨.partyReply, o⟩, .waiting (.inl (.inl _)) cont =>
      ucGEnvAction <$> UC.advance (cont o)
    | .deliver ⟨.advReply, r⟩, .waiting (.inl (.inr _)) cont =>
      ucGEnvAction <$> UC.advance (cont r)
    | .deliver ⟨.globalReply, ⟨g', r⟩⟩, .waiting (.inr g) cont =>
      @dite _ (g' = g) (Classical.propDecidable _)
        (fun h => ucGEnvAction <$> UC.advance (cont (h ▸ r)))
        (fun _ => pure (.decide false, .done))
    | _, _ => pure (.decide false, .done)

/-- Typed-push `PushComponent` wrapping a `UC.GlobalExecAdversary`. `noncomputable` solely to match
incoming `Sigma GSpec` reply tags without `DecidableEq ιG`. -/
@[expose] noncomputable def ucGAdvComp
    (A : UC.GlobalExecAdversary n In Out NetQ NetR AdvQ AdvR GSpec) (κ : ℕ) (C : Finset (Fin n)) :
    PushComponent (ucGAdvSig n In Out NetQ NetR AdvQ AdvR GSpec) where
  State := UCGAdvState n In Out NetQ NetR AdvR (A κ C).State GSpec
  init := UCGAdvState.idle <$> (A κ C).init
  handle input state := match input, state with
    | ⟨.advQuery, q⟩, .idle sA => ucGAdvAction <$> UC.advance (((A κ C).handle q).run sA)
    | ⟨.netReply, rr⟩, .waitingNet cont => ucGAdvAction <$> UC.advance (cont rr)
    | ⟨.globalReply, ⟨g', r⟩⟩, .waitingGlobal g cont =>
      @dite _ (g' = g) (Classical.propDecidable _)
        (fun h => ucGAdvAction <$> UC.advance (cont (h ▸ r)))
        (fun _ => pure (.yield, state))
    | _, _ => pure (.yield, state)

/-- Typed-push `PushComponent` wrapping `UC.routeCorrupt C (π κ C)`. `noncomputable` solely to
match incoming `Sigma GSpec` reply tags without `DecidableEq ιG`. -/
@[expose] noncomputable def ucGProtoComp
    (π : UC.GlobalProtocol n In Out NetQ NetR GSpec) (κ : ℕ) (C : Finset (Fin n)) :
    PushComponent (ucGProtoSig n In Out NetQ NetR GSpec) where
  State := UCGProtoState Out NetR (π κ C).State GSpec
  init := UCGProtoState.idle <$> (π κ C).init
  handle input state := match input, state with
    | ⟨.partyQuery, p⟩, .idle sP =>
      ucGProtoPartyAction <$> UC.advance (((UC.routeCorrupt C (π κ C)).handle (.inl p)).run sP)
    | ⟨.netQuery, rq⟩, .idle sP =>
      ucGProtoNetAction <$> UC.advance (((UC.routeCorrupt C (π κ C)).handle (.inr rq)).run sP)
    | ⟨.globalReply, ⟨g', r⟩⟩, .waitingParty g cont =>
      @dite _ (g' = g) (Classical.propDecidable _)
        (fun h => ucGProtoPartyAction <$> UC.advance (cont (h ▸ r)))
        (fun _ => pure (.yield, state))
    | ⟨.globalReply, ⟨g', r⟩⟩, .waitingNet g cont =>
      @dite _ (g' = g) (Classical.propDecidable _)
        (fun h => ucGProtoNetAction <$> UC.advance (cont (h ▸ r)))
        (fun _ => pure (.yield, state))
    | _, _ => pure (.yield, state)

/-- Complete four-role typed-push embedding of `UC.GlobalExec G π A C Z κ`. -/
@[expose] noncomputable def ucGTypedPushSystem (G : UC.GlobalSetup GSpec)
    (π : UC.GlobalProtocol n In Out NetQ NetR GSpec)
    (A : UC.GlobalExecAdversary n In Out NetQ NetR AdvQ AdvR GSpec)
    (C : Finset (Fin n)) (Z : UC.GlobalEnvironment n In Out AdvQ AdvR GSpec) (κ : ℕ) :
    TypedSystem (ucGEnvSig n In Out AdvQ AdvR GSpec)
      (ucGNodeSig n In Out NetQ NetR AdvQ AdvR GSpec) :=
  gExecSystem (ucGSetupComp G κ) (ucGProtoComp π κ C) (ucGAdvComp A κ C) (ucGEnvComp Z κ)

/-- `ucGSetupComp` preserves a `tG`-call-bounded setup's sampling budget with zero overhead. -/
theorem isBounded_ucGSetupComp {G : UC.GlobalSetup GSpec} {κ tG : ℕ} (hG : (G κ).IsBounded tG) :
    (ucGSetupComp G κ).IsBounded tG :=
  ⟨hG.1, fun ⟨_, g⟩ sG => by
    simp only [ucGSetupComp, bind_pure_comp, OracleComp.isCostBounded_map_iff]
    exact Machine.isQueryBounded_closeProgram (hG.2 g sG)⟩

private theorem mem_support_map_advance {ι : Type} {spec : ι → Type} {α β : Type}
    {prog : ProbOracleComp spec α} {k : ℕ} (hp : ProbOracleComp.IsQueryBounded prog k)
    {act : UC.CompStep spec α → β} {y : β} (hy : y ∈ (act <$> UC.advance prog).eval.support) :
    (∃ a, y = act (.done a)) ∨
      ∃ q cont, y = act (.wait q cont) ∧ 1 ≤ k ∧
        ∀ r, ProbOracleComp.IsQueryBounded (cont r) (k - 1) := by
  supp_cases hy with ⟨cs, hcs, rfl⟩
  cases cs with
  | done a => exact .inl ⟨a, rfl⟩
  | wait q cont =>
    have hw := UC.mem_support_advance_wait_isCostBounded hp hcs
    simp only [Sum.elim_inr] at hw
    exact .inr ⟨q, cont, rfl, hw⟩

private theorem mem_support_dite_eq {ι α : Type} {g' g : ι}
    {t : g' = g → ProbComp α} {e : ProbComp α} {x : α}
    (hx : x ∈ (@dite _ (g' = g) (Classical.propDecidable _) t (fun _ => e)).eval.support) :
    (∃ h : g' = g, x ∈ (t h).eval.support) ∨ x ∈ e.eval.support := by
  by_cases h : g' = g
  · exact Or.inl ⟨h, by rwa [dite_eq_left h] at hx⟩
  · exact Or.inr (by rwa [dite_eq_right h] at hx)

/-- **Cascade bound for `ucGProtoComp`**: at most `tP` external `GSpec` queries per activation of
`π κ C` gives `CascadeBounded` budget `tP - 1` (`0` covers `tP = 0`). -/
theorem cascadeBounded_ucGProtoComp (π : UC.GlobalProtocol n In Out NetQ NetR GSpec)
    (κ : ℕ) (C : Finset (Fin n)) {tP : ℕ}
    (hP : ∀ q s, ProbOracleComp.IsQueryBounded (((π κ C).handle q).run s) tP) :
    (ucGProtoComp π κ C).CascadeBounded
      (gPushProtoCascadeSpec (Fin n × In) (Option Out)
        (UC.RoutedNetQ n In NetQ) (UC.RoutedNetR Out NetR) ιG (Sigma GSpec)) (tP - 1) := by
  dsimp only [PushComponent.CascadeBounded, ucGProtoComp]
  let Inv : ℕ → UCGProtoState Out NetR (π κ C).State GSpec → Prop
    | k, .idle _ => k ≤ tP - 1
    | k, .waitingParty _ cont => k ≤ tP - 1 ∧ ∀ r, ProbOracleComp.IsQueryBounded (cont r) k
    | k, .waitingNet _ cont => k ≤ tP - 1 ∧ ∀ r, ProbOracleComp.IsQueryBounded (cont r) k
  refine ⟨Inv, fun _ hs₀ => ?_, fun {k s inp out s'} hI hmem => ?_⟩
  · supp_cases hs₀ with ⟨_, _, rfl⟩
    exact le_rfl
  · rcases inp with ⟨p, m⟩
    cases p <;> cases s <;> dsimp only [gPushProtoCascadeSpec] at hmem ⊢
    case partyQuery.idle sP =>
      rcases mem_support_map_advance (UC.isCostBounded_routeCorrupt C hP (.inl m) sP) hmem with
        ⟨⟨_, _⟩, h⟩ | ⟨_, _, h, _, hc⟩ <;> rcases Prod.mk.inj h with ⟨rfl, rfl⟩
      exacts [le_rfl, ⟨le_rfl, hc⟩]
    case netQuery.idle sP =>
      rcases mem_support_map_advance (UC.isCostBounded_routeCorrupt C hP (.inr m) sP) hmem with
        ⟨⟨_, _⟩, h⟩ | ⟨_, _, h, _, hc⟩ <;> rcases Prod.mk.inj h with ⟨rfl, rfl⟩
      exacts [le_rfl, ⟨le_rfl, hc⟩]
    case globalReply.waitingParty g cont | globalReply.waitingNet g cont =>
      rcases m with ⟨g', r⟩
      rcases mem_support_dite_eq hmem with ⟨hg, hm⟩ | hm
      · rcases mem_support_map_advance (hI.2 (hg ▸ r)) hm with
          ⟨⟨_, _⟩, h⟩ | ⟨_, _, h, h1, hc⟩ <;> rcases Prod.mk.inj h with ⟨rfl, rfl⟩
        exacts [le_rfl, ⟨h1, (Nat.sub_le k 1).trans hI.1, hc⟩]
      · supp_cases hm
        exact ⟨le_rfl, fun r => (hI.2 r).mono hI.1⟩
    all_goals
      supp_cases hmem
      first | exact le_rfl | exact ⟨le_rfl, fun r => (hI.2 r).mono hI.1⟩

/-- **Cascade bound for `ucGAdvComp`**: at most `tA` external queries per activation of `A κ C`
gives `CascadeBounded` budget `tA - 1` (`0` covers `tA = 0`). -/
theorem cascadeBounded_ucGAdvComp
    (A : UC.GlobalExecAdversary n In Out NetQ NetR AdvQ AdvR GSpec)
    (κ : ℕ) (C : Finset (Fin n)) {tA : ℕ}
    (hA : ∀ q s, ProbOracleComp.IsQueryBounded (((A κ C).handle q).run s) tA) :
    (ucGAdvComp A κ C).CascadeBounded
      (gPushAdvCascadeSpec AdvQ AdvR
        (UC.RoutedNetQ n In NetQ) (UC.RoutedNetR Out NetR) ιG (Sigma GSpec)) (tA - 1) := by
  dsimp only [PushComponent.CascadeBounded, ucGAdvComp]
  let Inv : ℕ → UCGAdvState n In Out NetQ NetR AdvR (A κ C).State GSpec → Prop
    | k, .idle _ => k ≤ tA - 1
    | k, .waitingNet cont => k ≤ tA - 1 ∧ ∀ r, ProbOracleComp.IsQueryBounded (cont r) k
    | k, .waitingGlobal _ cont => k ≤ tA - 1 ∧ ∀ r, ProbOracleComp.IsQueryBounded (cont r) k
  refine ⟨Inv, fun _ hs₀ => ?_, fun {k s inp out s'} hI hmem => ?_⟩
  · supp_cases hs₀ with ⟨_, _, rfl⟩
    exact le_rfl
  · rcases inp with ⟨p, m⟩
    cases p <;> cases s <;> dsimp only [gPushAdvCascadeSpec] at hmem ⊢
    case advQuery.idle sA =>
      rcases mem_support_map_advance (hA m sA) hmem with
        ⟨⟨_, _⟩, h⟩ | ⟨_ | _, _, h, _, hc⟩ <;> rcases Prod.mk.inj h with ⟨rfl, rfl⟩
      exacts [le_rfl, ⟨le_rfl, hc⟩, ⟨le_rfl, hc⟩]
    case netReply.waitingNet cont =>
      rcases mem_support_map_advance (hI.2 m) hmem with
        ⟨⟨_, _⟩, h⟩ | ⟨_ | _, _, h, h1, hc⟩ <;> rcases Prod.mk.inj h with ⟨rfl, rfl⟩
      exacts [le_rfl, ⟨h1, (Nat.sub_le k 1).trans hI.1, hc⟩, ⟨h1, (Nat.sub_le k 1).trans hI.1, hc⟩]
    case globalReply.waitingGlobal g cont =>
      rcases m with ⟨g', r⟩
      rcases mem_support_dite_eq hmem with ⟨hg, hm⟩ | hm
      · rcases mem_support_map_advance (hI.2 (hg ▸ r)) hm with
          ⟨⟨_, _⟩, h⟩ | ⟨_ | _, _, h, h1, hc⟩ <;> rcases Prod.mk.inj h with ⟨rfl, rfl⟩
        exacts [le_rfl, ⟨h1, (Nat.sub_le k 1).trans hI.1, hc⟩,
          ⟨h1, (Nat.sub_le k 1).trans hI.1, hc⟩]
      · supp_cases hm
        exact ⟨le_rfl, fun r => (hI.2 r).mono hI.1⟩
    all_goals
      supp_cases hmem
      first | exact le_rfl | exact ⟨le_rfl, fun r => (hI.2 r).mono hI.1⟩

/-- **Emission bound for `ucGEnvComp`**: covers repeated `.start` deliveries via `.fresh`. -/
theorem emitBounded_ucGEnvComp (Z : UC.GlobalEnvironment n In Out AdvQ AdvR GSpec)
    (κ : ℕ) {m : ℕ} (hZ : ∀ z, ProbOracleComp.IsQueryBounded (Z κ z) m) :
    (ucGEnvComp Z κ).EmitBounded m := by
  dsimp only [EnvComponent.EmitBounded, ucGEnvComp]
  let Inv : ℕ → UCGEnvState n In Out AdvQ AdvR GSpec → Prop
    | k, .fresh => k = m
    | k, .waiting _ cont => ∀ r, ProbOracleComp.IsQueryBounded (cont r) k
    | _, .done => True
  have hStep : ∀ {k prog p msg s'}, ProbOracleComp.IsQueryBounded prog k →
      (EnvOutcome.emit p msg, s') ∈ (ucGEnvAction <$> UC.advance prog).eval.support →
      1 ≤ k ∧ Inv (k - 1) s' := fun hp hm => by
    rcases mem_support_map_advance hp hm with ⟨_, h⟩ | ⟨(_ | _) | _, _, h, h1, hc⟩
    · exact nomatch (Prod.mk.inj h).1
    all_goals
      rcases Prod.mk.inj h with ⟨_, rfl⟩
      exact ⟨h1, hc⟩
  refine ⟨Inv, fun _ hs₀ => ?_, fun {k s d out s'} hI hmem => ?_⟩
  · supp_cases hs₀
    rfl
  · cases out with
    | decide _ => trivial
    | emit _ _ =>
      rcases d with z | ⟨p, msg⟩ | _
      · cases s with
        | fresh => exact hStep (hI.symm ▸ hZ z) hmem
        | waiting _ _ | done => supp_cases hmem
      · rcases s with _ | ⟨(_ | _) | g, cont⟩ | _ <;> cases p
        case waiting.inl.inl.partyReply | waiting.inl.inr.advReply => exact hStep (hI msg) hmem
        case waiting.inr.globalReply =>
          rcases msg with ⟨g', r⟩
          rcases mem_support_dite_eq hmem with ⟨hg, hm⟩ | hm
          · exact hStep (hI (hg ▸ r)) hm
          · supp_cases hm
        all_goals supp_cases hmem
      · supp_cases hmem

end PullEmbeddings

end Cslib.Crypto.Protocols.UC.TypedPush
