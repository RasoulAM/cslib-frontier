/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.TypedPush.Link
public import Mathlib.Data.FinEnum

/-!
# Generic Three-Role Local-Port Vocabulary for `UC.TypedPush`

This module introduces the canonical three-role UC execution vocabulary (`PushRole`, six local
port enumerations, generic port signatures `pushEnvSig`, `pushAdvSig`, `pushProtoSig`,
`pushNodeSig`, static wiring `pushWiring`, and system builder `execSystem`) over
`CslibFrontier/Crypto/Protocols/UC/TypedPush/Core.lean`, together with the generic multi-step
port-capability isolation laws on `pushWiring`.

Both the monolithic pull-to-push bridge (`PullBridge.lean`) and later subsystem-composition
developments instantiate `execSystem` directly on `PushRole`, avoiding duplicate three-role
types or type-incompatible wiring definitions.

## Main definitions

* `Cslib.Crypto.Protocols.UC.TypedPush.PushRole`, `pushRoleEquivFin2`: non-environment role index
  (`.adv` and `.proto`, with `FinEnum` enumeration).
* `Cslib.Crypto.Protocols.UC.TypedPush.PushEnvIn`, `PushEnvOut`, `PushAdvIn`, `PushAdvOut`,
  `PushProtoIn`, `PushProtoOut`: local input and output port labels for environment, adversary,
  and protocol.
* `Cslib.Crypto.Protocols.UC.TypedPush.pushEnvSig`, `pushAdvSig`, `pushProtoSig`, `pushNodeSig`:
  generic local port signatures parameterized by `(PIn, POut, AIn, AOut, NIn, NOut)`.
* `Cslib.Crypto.Protocols.UC.TypedPush.pushWiring`,
  `Cslib.Crypto.Protocols.UC.TypedPush.execSystem`: canonical static 3-role wiring and
  `TypedSystem` constructor.

## Main results

* `Cslib.Crypto.Protocols.UC.TypedPush.eval_initSystem_execSystem`: initialization distribution of
  `execSystem P A Z`.
* `Cslib.Crypto.Protocols.UC.TypedPush.support_pushWiring_proto_netQuery_from_adv`,
  `Cslib.Crypto.Protocols.UC.TypedPush.support_pushWiring_proto_partyQuery_from_env`: multi-step
  port-capability isolation showing `.proto`'s `.netQuery` tokens come only from `.adv` and
  `.partyQuery` tokens come only from the environment, pinpointing the exact last `wireLog` entry.
* `Cslib.Crypto.Protocols.UC.TypedPush.sysState_eq_of_roles`: extensionality for `SystemState` over
  `PushRole` from equality of the environment, `.adv`, and `.proto` states.
* `Cslib.Crypto.Protocols.UC.TypedPush.eval_run_execSystem_of_protoKernel`: exact `Option Bool`
  `run` equality for `execSystem` under a Markov-kernel simulation on the `.proto` component.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], §3.1.2 and §4.
-/

public section

namespace Cslib.Crypto.Protocols.UC.TypedPush

/-- The two non-environment roles in a typed 3-role UC execution (`EnvComponent` holds `Z`). -/
inductive PushRole : Type where
  /-- The adversary or simulator role `A` / `S`. -/
  | adv
  /-- The protocol or ideal functionality role `P` / `F`. -/
  | proto
  deriving DecidableEq, Repr

/-- Explicit equivalence between `PushRole` and `Fin 2`. -/
@[expose] def pushRoleEquivFin2 : PushRole ≃ Fin 2 where
  toFun
    | .adv => 0
    | .proto => 1
  invFun
    | ⟨0, _⟩ => .adv
    | ⟨1, _⟩ => .proto
  left_inv := fun r => by cases r <;> rfl
  right_inv := fun i => by fin_cases i <;> rfl

instance : FinEnum PushRole where
  card := 2
  equiv := pushRoleEquivFin2
  decEq := inferInstance

/-- Environment local input ports: answers from the protocol (`partyReply`) and messages from
the adversary (`advReply`). -/
inductive PushEnvIn : Type where
  | partyReply
  | advReply
  deriving DecidableEq, Repr

/-- Environment local output ports: queries to the protocol (`partyQuery`) and queries to the
adversary (`advQuery`). -/
inductive PushEnvOut : Type where
  | partyQuery
  | advQuery
  deriving DecidableEq, Repr

/-- Adversary/simulator local input ports: queries from `Z` (`advQuery`) and network messages
arriving from the protocol (`netReply`). -/
inductive PushAdvIn : Type where
  | advQuery
  | netReply
  deriving DecidableEq, Repr

/-- Adversary/simulator local output ports: replies to `Z` (`advReply`) and network messages
delivered to the protocol (`netQuery`). -/
inductive PushAdvOut : Type where
  | advReply
  | netQuery
  deriving DecidableEq, Repr

/-- Protocol local input ports: party inputs from `Z` (`partyQuery`) and network inputs from the
adversary (`netQuery`). -/
inductive PushProtoIn : Type where
  | partyQuery
  | netQuery
  deriving DecidableEq, Repr

/-- Protocol local output ports: party outputs to `Z` (`partyReply`) and network outputs to the
adversary (`netReply`). -/
inductive PushProtoOut : Type where
  | partyReply
  | netReply
  deriving DecidableEq, Repr

/-- Port signature of a UC environment interacting with protocol `(PIn, POut)` and adversary
`(AIn, AOut)`. -/
abbrev pushEnvSig (PIn POut AIn AOut : Type) : PortSig where
  InPort := PushEnvIn
  inMsg
    | .partyReply => POut
    | .advReply => AOut
  OutPort := PushEnvOut
  outMsg
    | .partyQuery => PIn
    | .advQuery => AIn

/-- Port signature of an adversary/simulator between `(AIn, AOut)` (facing `Z`) and `(NIn, NOut)`
(facing the protocol network). -/
abbrev pushAdvSig (AIn AOut NIn NOut : Type) : PortSig where
  InPort := PushAdvIn
  inMsg
    | .advQuery => AIn
    | .netReply => NOut
  OutPort := PushAdvOut
  outMsg
    | .advReply => AOut
    | .netQuery => NIn

/-- Port signature of a typed push protocol with party interface `(PIn, POut)` and network
interface `(NIn, NOut)`. -/
abbrev pushProtoSig (PIn POut NIn NOut : Type) : PortSig where
  InPort := PushProtoIn
  inMsg
    | .partyQuery => PIn
    | .netQuery => NIn
  OutPort := PushProtoOut
  outMsg
    | .partyReply => POut
    | .netReply => NOut

/-- Non-environment node signature for `execSystem P A Z`. -/
abbrev pushNodeSig (PIn POut AIn AOut NIn NOut : Type) : PushRole → PortSig
  | .adv => pushAdvSig AIn AOut NIn NOut
  | .proto => pushProtoSig PIn POut NIn NOut

/-- Canonical three-role static wiring connecting `Z` (`env`), `A` (`.adv`), and `P` (`.proto`)
with zero runtime control functions or refused-write bounces in the wiring. -/
@[expose] def pushWiring (PIn POut AIn AOut NIn NOut : Type) :
    Wiring (pushEnvSig PIn POut AIn AOut) (pushNodeSig PIn POut AIn AOut NIn NOut) where
  fromEnv
    | .partyQuery => .toNode .proto .partyQuery
    | .advQuery => .toNode .adv .advQuery
  fromNode
    | .adv, .advReply => .toEnv .advReply
    | .adv, .netQuery => .toNode .proto .netQuery
    | .proto, .partyReply => .toEnv .partyReply
    | .proto, .netReply => .toNode .adv .netReply

/-- Standard three-role typed-push UC execution experiment for protocol `P`, adversary `A`, and
environment `Z`. -/
@[expose] def execSystem {PIn POut AIn AOut NIn NOut : Type}
    (P : PushComponent (pushProtoSig PIn POut NIn NOut))
    (A : PushComponent (pushAdvSig AIn AOut NIn NOut))
    (Z : EnvComponent (pushEnvSig PIn POut AIn AOut)) :
    TypedSystem (pushEnvSig PIn POut AIn AOut) (pushNodeSig PIn POut AIn AOut NIn NOut) where
  env := Z
  comp
    | .adv => A
    | .proto => P
  wiring := pushWiring PIn POut AIn AOut NIn NOut

/-- Initialization distribution of a three-role `execSystem P A Z`. -/
theorem eval_initSystem_execSystem {PIn POut AIn AOut NIn NOut : Type}
    (P : PushComponent (pushProtoSig PIn POut NIn NOut))
    (A : PushComponent (pushAdvSig AIn AOut NIn NOut))
    (Z : EnvComponent (pushEnvSig PIn POut AIn AOut)) :
    (initSystem (execSystem P A Z)).eval =
      Z.init.eval.bind fun sE => A.init.eval.bind fun sA => P.init.eval.map fun sP =>
        SystemState.mk sE (fun i => PushRole.casesOn i sA sP) := by
  rw [eval_initSystem]
  dsimp only [FinEnum.equiv, execSystem]
  simp only [pushRoleEquivFin2, Equiv.coe_fn_symm_mk, Equiv.coe_fn_mk,
    OracleComp.pi_succ, OracleComp.pi_zero, ProbComp.eval_bind, ProbComp.eval_map,
    ProbComp.eval_pure, PMF.map_bind, PMF.pure_map, Fin.succ_zero_eq_one]
  refine congrArg Z.init.eval.bind (funext fun sE =>
    congrArg A.init.eval.bind (funext fun sA =>
      congrArg (PMF.map · P.init.eval) (funext fun sP => ?_)))
  congr 1
  funext i
  cases i <;> rfl

/-- **Multi-step network-port isolation**: for *any* environment and component implementations
wired by `pushWiring`, whenever `.proto` receives a `.netQuery` token during `runFull`, the most
recent emission in `wireLog` is `.fromNode .adv .netQuery nq`. -/
theorem support_pushWiring_proto_netQuery_from_adv {PIn POut AIn AOut NIn NOut : Type}
    (S : TypedSystem (pushEnvSig PIn POut AIn AOut) (pushNodeSig PIn POut AIn AOut NIn NOut))
    (hw : S.wiring = pushWiring PIn POut AIn AOut NIn NOut)
    (aux : List Bool) (fuel : ℕ) (nq : NIn)
    {ts : SchedulerState (pushEnvSig PIn POut AIn AOut)
      (pushNodeSig PIn POut AIn AOut NIn NOut)}
    {st : SystemState S} (hmem : (ts, st) ∈ (runFull S aux fuel).eval.support)
    (htok : ts.token = .node .proto ⟨.netQuery, nq⟩) :
    ts.wireLog.getLast? = some (.fromNode .adv .netQuery nq) := by
  obtain ⟨e, hlast, hetok, _⟩ :=
    support_runFull_wiredTo_of_token S aux fuel hmem (by simp [htok]) (by simp [htok])
  rw [hw, htok] at hetok
  rcases e with ⟨p, msg⟩ | ⟨src, p, msg⟩
  · cases p <;> cases hetok
  · cases src <;> cases p <;> cases hetok
    exact hlast

/-- **Multi-step party-port isolation**: for *any* environment and component implementations wired
by `pushWiring`, whenever `.proto` receives a `.partyQuery` token during `runFull`, the most
recent emission in `wireLog` is `.fromEnv .partyQuery pIn`. -/
theorem support_pushWiring_proto_partyQuery_from_env {PIn POut AIn AOut NIn NOut : Type}
    (S : TypedSystem (pushEnvSig PIn POut AIn AOut) (pushNodeSig PIn POut AIn AOut NIn NOut))
    (hw : S.wiring = pushWiring PIn POut AIn AOut NIn NOut)
    (aux : List Bool) (fuel : ℕ) (pIn : PIn)
    {ts : SchedulerState (pushEnvSig PIn POut AIn AOut)
      (pushNodeSig PIn POut AIn AOut NIn NOut)}
    {st : SystemState S} (hmem : (ts, st) ∈ (runFull S aux fuel).eval.support)
    (htok : ts.token = .node .proto ⟨.partyQuery, pIn⟩) :
    ts.wireLog.getLast? = some (.fromEnv .partyQuery pIn) := by
  obtain ⟨e, hlast, hetok, _⟩ :=
    support_runFull_wiredTo_of_token S aux fuel hmem (by simp [htok]) (by simp [htok])
  rw [hw, htok] at hetok
  rcases e with ⟨p, msg⟩ | ⟨src, p, msg⟩
  · cases p <;> cases hetok
    exact hlast
  · cases src <;> cases p <;> cases hetok

/-- Two `SystemState`s of a three-role (`PushRole`) `TypedSystem` agree whenever their environment,
`.adv`, and `.proto` states agree. -/
theorem sysState_eq_of_roles {envSig : PortSig} {nodeSig : PushRole → PortSig}
    {S : TypedSystem envSig nodeSig} {e₁ e₂ : S.env.State} {n₁ n₂ : ∀ i, (S.comp i).State}
    (he : e₁ = e₂) (ha : n₁ .adv = n₂ .adv) (hp : n₁ .proto = n₂ .proto) :
    SystemState.mk e₁ n₁ = SystemState.mk e₂ n₂ := by
  cases he
  congr 1
  funext i
  cases i
  · exact ha
  · exact hp

/-- Exact `Option Bool` `run` equality for `execSystem` when a Markov kernel `K` intertwines the
initialization and step distributions of the `.proto` component against arbitrary adversary `A`
and environment `Z`. -/
theorem eval_run_execSystem_of_protoKernel {PIn POut AIn AOut NIn NOut : Type}
    {P₁ P₂ : PushComponent (pushProtoSig PIn POut NIn NOut)}
    (A : PushComponent (pushAdvSig AIn AOut NIn NOut))
    (Z : EnvComponent (pushEnvSig PIn POut AIn AOut))
    (K : P₂.State → PMF P₁.State)
    (hInit : P₁.init.eval = P₂.init.eval.bind K)
    (hStep : ∀ inp s₂, (K s₂).bind (fun s₁ => (P₁.handle inp s₁).eval) =
      (P₂.handle inp s₂).eval.bind fun y => (K y.2).map fun s₁ => (y.1, s₁))
    (aux : List Bool) (fuel : ℕ) :
    (run (execSystem P₁ A Z) aux fuel).eval = (run (execSystem P₂ A Z) aux fuel).eval := by
  let S₁ := execSystem P₁ A Z
  let S₂ := execSystem P₂ A Z
  let mk (e : Z.State) (a : A.State) {P : PushComponent (pushProtoSig PIn POut NIn NOut)}
      (p : P.State) : SystemState (execSystem P A Z) :=
    ⟨e, fun i => PushRole.casesOn i a p⟩
  have hupdA {P : PushComponent (pushProtoSig PIn POut NIn NOut)} (e : Z.State) (a a' : A.State)
      (p : P.State) : (mk e a (P := P) p).updateNode .adv a' = mk e a' p :=
    sysState_eq_of_roles rfl rfl rfl
  have hupdP {P : PushComponent (pushProtoSig PIn POut NIn NOut)} (e : Z.State) (a : A.State)
      (p p' : P.State) : (mk e a (P := P) p).updateNode .proto p' = mk e a p' :=
    sysState_eq_of_roles rfl rfl rfl
  have hFrom : ∀ f ts e a (p₂ : P₂.State),
      (K p₂).bind (fun p₁ => ((fun x => x.1.output) <$> runFrom S₁ f ts (mk e a p₁)).eval) =
        ((fun x => x.1.output) <$> runFrom S₂ f ts (mk e a p₂)).eval := fun f => by
    induction f with
    | zero => exact fun _ _ _ _ => by simp [runFrom_zero]
    | succ f ih =>
      intro ts e a p₂
      cases ho : ts.output with
      | some b =>
        simp only [runFrom_of_output_isSome _ _ (Option.isSome_of_eq_some ho),
          map_pure, ProbComp.eval_pure, PMF.bind_const]
      | none =>
        cases ht : ts.token with
        | env d =>
          simp only [runFrom_succ_env _ f ho ht, map_bind, ProbComp.eval_bind]
          exact (PMF.bind_comm (K p₂) (Z.handle d e).eval _).trans
            (congrArg _ (funext fun ⟨_, e'⟩ => ih _ e' a p₂))
        | node r inp =>
          by_cases hh : r ∈ ts.halted
          · simpa only [runFrom_succ_node_of_mem_halted _ f ho ht hh] using ih _ e a p₂
          · let ev {P : PushComponent (pushProtoSig PIn POut NIn NOut)} (t st) :=
              ((fun x => x.1.output) <$> runFrom (execSystem P A Z) f t st).eval
            simp only [runFrom_succ_node _ f ho ht hh, map_bind, ProbComp.eval_bind]
            cases r with
            | adv =>
              have hr {P : PushComponent _} (p : P.State) (y : _ × A.State) :=
                congrArg (ev (ts.stepNode (execSystem P A Z).wiring .adv y.1)) (hupdA e a y.2 p)
              refine (congrArg (K p₂).bind (funext fun p₁ =>
                congrArg (A.handle inp a).eval.bind (funext (hr p₁)))).trans ?_
              exact (PMF.bind_comm (K p₂) (A.handle inp a).eval _).trans
                (congrArg _ (funext fun ⟨_, a'⟩ => (ih _ e a' p₂).trans (hr p₂ _).symm))
            | proto =>
              have hr {P : PushComponent _} (p : P.State) (y : _ × P.State) :=
                congrArg (ev (ts.stepNode (execSystem P A Z).wiring .proto y.1)) (hupdP e a p y.2)
              refine (congrArg (K p₂).bind (funext fun p₁ =>
                congrArg (P₁.handle inp p₁).eval.bind (funext (hr p₁)))).trans ?_
              refine (PMF.bind_bind (K p₂) (fun p₁ => (P₁.handle inp p₁).eval) _).symm.trans ?_
              rw [hStep inp p₂, PMF.bind_bind]
              exact congrArg _ (funext fun ⟨out, p₂'⟩ => (PMF.bind_map ..).trans
                ((ih (ts.stepNode S₂.wiring .proto out) e a p₂').trans
                  (hr p₂ (out, p₂')).symm))
  simp only [eval_run, eval_initSystem_execSystem, hInit, PMF.map_bind, PMF.bind_bind, PMF.bind_map,
    Function.comp_def]
  exact congrArg _ (funext fun e => congrArg _ (funext fun a => congrArg _ (funext fun p₂ => by
    simpa only [ProbComp.eval_map, mk, S₁, S₂] using
      hFrom fuel (SchedulerState.initial aux) e a p₂)))

end Cslib.Crypto.Protocols.UC.TypedPush
