/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.TypedPush.UCCompose.Defs
public import CslibFrontier.Crypto.Protocols.UC.TypedPush.UCCompose.Dummy
public import CslibFrontier.Crypto.Protocols.UC.TypedPush.UCCompose.PullLift
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Crypto.Protocols.UC.TypedPush.UCCompose.Budgets
import CslibFrontier.Tactic.SuppCases

/-!
# Push-Semantics UC Composition and Full Pull-to-Push Lifting for `UC.TypedPush`

This module is the top-level entrypoint for the protocol / adversary / simulator split and
single-subroutine UC composition layer of `Cslib.Crypto.Protocols.UC.TypedPush`. It re-exports
`CslibFrontier/Crypto/Protocols/UC/TypedPush/UCCompose/Defs.lean`,
`CslibFrontier/Crypto/Protocols/UC/TypedPush/UCCompose/Dummy.lean`, and
`CslibFrontier/Crypto/Protocols/UC/TypedPush/UCCompose/PullLift.lean`, and proves:

1. **Push-semantics UC composition theorem**: for any cascade-bounded `PushHybridProtocol ρ`
   calling a single subroutine, the uncollapsed `plugSystem` (`hybridPlugSystem`) agrees exactly
   with the collapsed `PushProtocol` (`composePush`) at sufficient fuel
   (`eval_exec_hybridPlugSystem_eq_composePush`). Absorbing `(ρ, pushNetRouterComp)` into
   `hybridAbsorbCtx` and invoking `advantage_plugSystem_le_of_absorbEnv` and
   `typedPush_plugSystem_indistinguishableWithin_of_sub` (then combining with the dummy-adversary
   lemma in `CslibFrontier/Crypto/Protocols/UC/TypedPush/UCCompose/Dummy.lean` to absorb arbitrary
   `A`) yields `hybridPlugSystem_indistinguishableWithin_of_sub`,
   `PushEmulatesDummyWithin.compose`, `PushEmulatesWithin.compose`, and `PushEmulates.compose`.
2. **Full native pull-to-push lifting**: combines
   `CslibFrontier/Crypto/Protocols/UC/TypedPush/UCCompose/PullLift.lean` with
   `CslibFrontier/Crypto/Protocols/UC/TypedPush/UCCompose/Dummy.lean` to lift call-bounded
   pull-model `UC.EmulatesWithin`, `UC.EmulatesDummy`, and `UC.Emulates` to
   `PushEmulatesWithin` and `PushEmulates` on `ucPushProtocol π C` vs. `ucPushProtocol φ C` for
   every fixed static corruption set `C`, quantifying over **all** native push adversaries
   (including ones that yield or halt) and **all** native push environments.
3. **Inline non-vacuity witness** (private example, not listed under Main results): positive
   non-vacuity of `PushEmulatesWithin.compose` and `PushEmulatesWithin.pushEmulates` with distinct
   network output types (`Bool` vs. `Unit`), a negating hybrid protocol, and an input-reading
   environment matching both `composePush` and `hybridPlugSystem`. Sharp fuel-insufficiency,
   leak-everything, and simulator-budget separation witnesses live inline in
   `CslibFrontier/Crypto/Protocols/UC/TypedPush/UCCompose/Dummy.lean`.

## Model boundary

All definitions and theorems are original library infrastructure (independent formulation; no
claimed correspondence to a cited theorem; closed historical issues `#8377`, `#6043`, and `#10521`
are background context only). Everything holds strictly in the **statistical,
unbounded-local-computation, call-bounded, single-token push runtime** with fixed static wiring and
a single subroutine instance. This is **not** Canetti's PPT ITM UC composition theorem
([Canetti2020], Theorem 3 or Theorem 22): local computation, state size, and message sizes of
adversaries, simulators, and environments are unbounded; there are no Word-RAM/TM runtime bounds,
cumulative import tokens, dynamic ITI spawning, or multi-session replacement. In the pull-to-push
lift, `ucPushProtocol π C` fixes a static corruption set `C` (and the concrete overhead and error
bounds do not depend on `C`); strict-PPT `UC.Computational.EmulatesOn` is not lifted here.

## Main definitions

All public definitions live in `CslibFrontier/Crypto/Protocols/UC/TypedPush/UCCompose/Defs.lean`
(re-exported via `public import`).

## Main results

* `Cslib.Crypto.Protocols.UC.TypedPush.eval_exec_hybridPlugSystem_eq_composePush`,
  `hybridPlugSystem_indistinguishableWithin_of_sub`,
  `PushEmulatesDummyWithin.compose`, `PushEmulatesWithin.compose`, `PushEmulates.compose`:
  uncollapsed-vs-collapsed equivalence and push-semantics single-subroutine UC composition.
* `Cslib.Crypto.Protocols.UC.TypedPush.eval_run_execSystem_eq_plug_proto`: `run` equality between
  `execSystem` and its protocol role plugged into `protoHoleCtx`.
* `Cslib.Crypto.Protocols.UC.TypedPush.pushEmulatesWithin_of_ucEmulatesWithin`,
  `pushEmulates_of_ucEmulatesDummy`, `pushEmulates_of_ucEmulates`: full native pull-to-push lifting
  from `UC.EmulatesWithin` / `UC.EmulatesDummy` / `UC.Emulates` to `PushEmulatesWithin` /
  `PushEmulates`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], §2.3, §3.1.2, §4.3, and §6.1
  (background motivation only; independent statistical call-bounded typed-push formulation).
-/

public section

namespace Cslib.Crypto.Protocols.UC.TypedPush

open Cslib.Crypto
open Cslib.Probability
open scoped ENNReal NNReal

/-! ### Section 1: Push-semantics UC composition theorem -/

section Composition

/-- Splitting the protocol out of `execSystem P A Z` as `singletonSub P` plugged into
`protoHoleCtx A Z` preserves the `run` distribution at every fuel. -/
theorem eval_run_execSystem_eq_plug_proto {PIn POut AIn AOut NIn NOut : Type}
    (P : PushComponent (pushProtoSig PIn POut NIn NOut))
    (A : PushComponent (pushAdvSig AIn AOut NIn NOut))
    (Z : EnvComponent (pushEnvSig PIn POut AIn AOut)) (aux : List Bool) (fuel : ℕ) :
    (run (execSystem P A Z) aux fuel).eval =
      (run (plugSystem (protoHoleCtx A Z) (singletonSub P)) aux fuel).eval := by
  let e : PushRole ≃ Unit ⊕ Unit :=
    ⟨fun | .adv => .inl () | .proto => .inr (), fun | .inl () => .adv | .inr () => .proto,
      fun r => by cases r <;> rfl, fun x => by rcases x with ⟨⟩ | ⟨⟩ <;> rfl⟩
  have hSig : (fun j => pushNodeSig PIn POut AIn AOut NIn NOut (e.symm j)) =
      Sum.elim (fun _ : Unit => pushAdvSig AIn AOut NIn NOut)
        (fun _ : Unit => pushProtoSig PIn POut NIn NOut) := by
    funext j
    rcases j with ⟨⟩ | ⟨⟩ <;> rfl
  refine eval_run_eq_of_reindex e _ _ hSig rfl (fun j => by rcases j with ⟨⟩ | ⟨⟩ <;> rfl)
    (fun q => by cases q <;> exact reindexDest_toNode_heq e hSig rfl HEq.rfl)
    (fun j p₁ p₂ hp => ?_) aux fuel
  rcases j with ⟨⟩ | ⟨⟩ <;> cases p₁ <;> cases p₂ <;> cases hp <;>
    first | exact reindexDest_toEnv_heq e hSig | exact reindexDest_toNode_heq e hSig rfl HEq.rfl

private abbrev simRouterBdrySig (NIn NOut SNIn₁ SNOut₁ SNIn₂ SNOut₂ : Type) : PortSig where
  InPort := PushNetRouterIn
  inMsg | .fromAdv => NIn ⊕ SNIn₁ | .fromOuter => NOut | .fromSub => SNOut₂
  OutPort := PushNetRouterOut
  outMsg | .toAdv => NOut ⊕ SNOut₁ | .toOuter => NIn | .toSub => SNIn₂

private abbrev hybridSimRouterNodeSig (NIn NOut SNIn₁ SNOut₁ SNIn₂ SNOut₂ : Type) :
    CompAdvRole → PortSig
  | .outer => pushAdvSig (NIn ⊕ SNIn₁) (NOut ⊕ SNOut₁) (NIn ⊕ SNIn₂) (NOut ⊕ SNOut₂)
  | .inner => pushNetRouterSig NIn NOut SNIn₂ SNOut₂

private abbrev splitSimRouterNodeSig (NIn NOut SNIn₁ SNOut₁ SNIn₂ SNOut₂ : Type) :
    CompAdvRole → PortSig
  | .outer => pushAdvSig SNIn₁ SNOut₁ SNIn₂ SNOut₂
  | .inner => pushNetRouterSig NIn NOut SNIn₁ SNOut₁

private def hybridSimRouterSub {NIn NOut SNIn₁ SNOut₁ SNIn₂ SNOut₂ : Type}
    (S : PushComponent (pushAdvSig SNIn₁ SNOut₁ SNIn₂ SNOut₂)) :
    SubSystem (simRouterBdrySig NIn NOut SNIn₁ SNOut₁ SNIn₂ SNOut₂)
      (hybridSimRouterNodeSig NIn NOut SNIn₁ SNOut₁ SNIn₂ SNOut₂) where
  comp | .outer => hybridPushSimComp S | .inner => pushNetRouterComp NIn NOut SNIn₂ SNOut₂
  entry
    | .fromAdv => .toNode .outer .advQuery
    | .fromOuter => .toNode .inner .fromOuter
    | .fromSub => .toNode .inner .fromSub
  wiring :=
    { fromSub := fun
        | .outer, .advReply => .toEnv .toAdv
        | .outer, .netQuery => .toNode .inner .fromAdv
        | .inner, .toAdv => .toNode .outer .netReply
        | .inner, .toOuter => .toEnv .toOuter
        | .inner, .toSub => .toEnv .toSub }

private def splitSimRouterSub {NIn NOut SNIn₁ SNOut₁ SNIn₂ SNOut₂ : Type}
    (S : PushComponent (pushAdvSig SNIn₁ SNOut₁ SNIn₂ SNOut₂)) :
    SubSystem (simRouterBdrySig NIn NOut SNIn₁ SNOut₁ SNIn₂ SNOut₂)
      (splitSimRouterNodeSig NIn NOut SNIn₁ SNOut₁ SNIn₂ SNOut₂) where
  comp | .outer => S | .inner => pushNetRouterComp NIn NOut SNIn₁ SNOut₁
  entry
    | .fromAdv => .toNode .inner .fromAdv
    | .fromOuter => .toNode .inner .fromOuter
    | .fromSub => .toNode .outer .netReply
  wiring :=
    { fromSub := fun
        | .outer, .advReply => .toNode .inner .fromSub
        | .outer, .netQuery => .toEnv .toSub
        | .inner, .toAdv => .toEnv .toAdv
        | .inner, .toOuter => .toEnv .toOuter
        | .inner, .toSub => .toNode .outer .advQuery }

private def SimRouterRel {NIn NOut SNIn₁ SNOut₁ SNIn₂ SNOut₂ : Type}
    (S : PushComponent (pushAdvSig SNIn₁ SNOut₁ SNIn₂ SNOut₂))
    (sc₁ : SubCompState (hybridSimRouterSub (NIn := NIn) (NOut := NOut) S).comp)
    (sc₂ : SubCompState (splitSimRouterSub (NIn := NIn) (NOut := NOut) S).comp) : Prop :=
  (sc₁.node .outer).sim = sc₂.node .outer ∧ sc₁.halted = ∅ ∧
    CompAdvRole.inner ∉ sc₂.halted ∧
    (CompAdvRole.outer ∈ sc₂.halted ↔ (sc₁.node .outer).halted = true)

private theorem eval_initState_compAdv_unit {bdrySig s₀ s₁ : PortSig}
    (sub : SubSystem bdrySig (fun | .outer => s₀ | .inner => s₁))
    (u : (sub.comp .inner).State) (h1 : (sub.comp .inner).init = pure u) :
    sub.initState.eval = (sub.comp .outer).init.eval.map fun s =>
      ⟨fun i => CompAdvRole.casesOn i s u, ∅⟩ := by
  dsimp only [SubSystem.initState, FinEnum.card, FinEnum.equiv]
  simp only [compAdvRoleEquivFin2, Equiv.coe_fn_symm_mk, Equiv.coe_fn_mk,
    OracleComp.pi_succ, OracleComp.pi_zero, pmf_norm]
  refine (congrArg _ (funext fun s => ?_)).trans (PMF.bind_pure_comp ..)
  have h1' : (sub.comp .inner).init.eval = PMF.pure u := by rw [h1, ProbComp.eval_pure]
  refine (congrArg (PMF.bind · _) h1').trans ((PMF.pure_bind _ _).trans ?_)
  dsimp only [Function.comp_apply]
  congr 2
  funext i
  cases i <;> rfl

private theorem simRouter_couple_pure {Sub₁ Sub₂ : Type} {bdrySig : PortSig}
    {sig₁ : Sub₁ → PortSig} {sig₂ : Sub₂ → PortSig}
    {sub₁ : SubSystem bdrySig sig₁} {sub₂ : SubSystem bdrySig sig₂}
    {Rel : SubCompState sub₁.comp → SubCompState sub₂.comp → Prop}
    {p₁ : ProbComp (StandaloneBurstResult sub₁)} {p₂ : ProbComp (StandaloneBurstResult sub₂)}
    (r₁ : StandaloneBurstResult sub₁) (r₂ : StandaloneBurstResult sub₂)
    (hp₁ : p₁ = pure r₁) (hp₂ : p₂ = pure r₂)
    (hSome : r₁.exit.isSome) (hEq : r₁.exit = r₂.exit) (hRel : Rel r₁.state r₂.state) :
    ∃ μ : PMF (StandaloneBurstResult sub₁ × StandaloneBurstResult sub₂),
      (∀ r ∈ μ.support, r.1.exit.isSome ∧ r.1.exit = r.2.exit ∧ Rel r.1.state r.2.state) ∧
      μ.map Prod.fst = p₁.eval ∧ μ.map Prod.snd = p₂.eval :=
  ⟨PMF.pure (r₁, r₂), fun _ h => (PMF.mem_support_pure_iff ..).mp h ▸ ⟨hSome, hEq, hRel⟩,
    by rw [hp₁, ProbComp.eval_pure, PMF.pure_map], by rw [hp₂, ProbComp.eval_pure, PMF.pure_map]⟩

private def simRouterMap₁ {NIn NOut SNIn₁ SNOut₁ SNIn₂ SNOut₂ : Type}
    (S : PushComponent (pushAdvSig SNIn₁ SNOut₁ SNIn₂ SNOut₂))
    (sc₁ : SubCompState (hybridSimRouterSub (NIn := NIn) (NOut := NOut) S).comp) (off : ℕ)
    (x : PushOutcome (pushAdvSig SNIn₁ SNOut₁ SNIn₂ SNOut₂) × S.State) :
    StandaloneBurstResult (hybridSimRouterSub (NIn := NIn) (NOut := NOut) S) :=
  let n₁ := Function.update sc₁.node .outer
    (liftHybridSimOutcome (NIn := NIn) (NOut := NOut) x).2
  match x.1 with
  | .emit .advReply r => ⟨1 + off, some (.emit .toAdv (.inr r)), ⟨n₁, ∅⟩⟩
  | .emit .netQuery q => ⟨2 + off, some (.emit .toSub q), ⟨Function.update n₁ .inner (), ∅⟩⟩
  | .yield | .halt => ⟨1 + off, some .resume, ⟨n₁, ∅⟩⟩

private def simRouterMap₂ {NIn NOut SNIn₁ SNOut₁ SNIn₂ SNOut₂ : Type}
    (S : PushComponent (pushAdvSig SNIn₁ SNOut₁ SNIn₂ SNOut₂))
    (sc₂ : SubCompState (splitSimRouterSub (NIn := NIn) (NOut := NOut) S).comp) (off : ℕ)
    (x : PushOutcome (pushAdvSig SNIn₁ SNOut₁ SNIn₂ SNOut₂) × S.State) :
    StandaloneBurstResult (splitSimRouterSub (NIn := NIn) (NOut := NOut) S) :=
  let n₂ := Function.update sc₂.node .outer x.2
  match x.1 with
  | .emit .advReply r =>
    ⟨2 + off, some (.emit .toAdv (.inr r)), ⟨Function.update n₂ .inner (), sc₂.halted⟩⟩
  | .emit .netQuery q => ⟨1 + off, some (.emit .toSub q), ⟨n₂, sc₂.halted⟩⟩
  | .yield => ⟨1 + off, some .resume, ⟨n₂, sc₂.halted⟩⟩
  | .halt => ⟨1 + off, some .resume, ⟨n₂, insert .outer sc₂.halted⟩⟩

private theorem simRouter_couple_live {NIn NOut SNIn₁ SNOut₁ SNIn₂ SNOut₂ : Type}
    (S : PushComponent (pushAdvSig SNIn₁ SNOut₁ SNIn₂ SNOut₂))
    {sc₁ : SubCompState (hybridSimRouterSub (NIn := NIn) (NOut := NOut) S).comp}
    {sc₂ : SubCompState (splitSimRouterSub (NIn := NIn) (NOut := NOut) S).comp}
    (hsim : (sc₁.node .outer).sim = sc₂.node .outer)
    (hni : CompAdvRole.inner ∉ sc₂.halted) (hno : CompAdvRole.outer ∉ sc₂.halted)
    (inp : PortInput (pushAdvSig SNIn₁ SNOut₁ SNIn₂ SNOut₂)) (off₁ off₂ : ℕ)
    {p₁ : ProbComp (StandaloneBurstResult (hybridSimRouterSub (NIn := NIn) (NOut := NOut) S))}
    {p₂ : ProbComp (StandaloneBurstResult (splitSimRouterSub (NIn := NIn) (NOut := NOut) S))}
    (hp₁ : p₁.eval = (S.handle inp (sc₁.node .outer).sim).eval.map (simRouterMap₁ S sc₁ off₁))
    (hp₂ : p₂.eval = (S.handle inp (sc₂.node .outer)).eval.map (simRouterMap₂ S sc₂ off₂)) :
    ∃ μ : PMF (StandaloneBurstResult (hybridSimRouterSub (NIn := NIn) (NOut := NOut) S) ×
        StandaloneBurstResult (splitSimRouterSub (NIn := NIn) (NOut := NOut) S)),
      (∀ r ∈ μ.support, r.1.exit.isSome ∧ r.1.exit = r.2.exit ∧
        SimRouterRel S r.1.state r.2.state) ∧
      μ.map Prod.fst = p₁.eval ∧ μ.map Prod.snd = p₂.eval := by
  refine ⟨(S.handle inp (sc₁.node .outer).sim).eval.map fun x =>
      (simRouterMap₁ S sc₁ off₁ x, simRouterMap₂ S sc₂ off₂ x),
    fun _ h => ?_, (PMF.map_comp ..).trans hp₁.symm,
    (PMF.map_comp ..).trans (hsim ▸ hp₂.symm)⟩
  supp_cases h with ⟨⟨o, s'⟩, _, rfl⟩
  have hne : CompAdvRole.outer ≠ .inner := by decide
  have h1 : ∀ st' : HybridSimState S.State,
      Function.update sc₁.node .outer st' .outer = st' := fun st' =>
    Function.update_self .outer st' sc₁.node
  have h2 : Function.update sc₂.node .outer s' .outer = s' :=
    Function.update_self .outer s' sc₂.node
  have h1i : ∀ st' : HybridSimState S.State,
      Function.update (Function.update sc₁.node .outer st') .inner () .outer = st' := fun st' =>
    (Function.update_of_ne hne () _).trans (h1 st')
  have h2i : Function.update (Function.update sc₂.node .outer s') .inner () .outer = s' :=
    (Function.update_of_ne hne () _).trans h2
  rcases o with (_ | _) | _ | _ <;>
    refine ⟨rfl, rfl, ?_, rfl, ?_, ?_⟩ <;>
    simp [simRouterMap₁, simRouterMap₂, liftHybridSimOutcome, h1, h2, h1i, h2i, hni, hno]

private theorem runBurstFrom_pure_same {Sub : Type} [DecidableEq Sub]
    {bdrySig : PortSig} {subSig : Sub → PortSig} (sub : SubSystem bdrySig subSig)
    (k : ℕ) (tok : SubToken subSig) (sc : SubCompState sub.comp)
    (hn : tok.node ∉ sc.halted) (o : PushOutcome (subSig tok.node))
    (hh : (sub.comp tok.node).handle tok.input (sc.node tok.node) = pure (o, sc.node tok.node)) :
    sub.runBurstFrom (k + 1) tok sc =
      match o with
      | .yield => pure ⟨1, some .resume, sc⟩
      | .halt => pure ⟨1, some .resume, { sc with halted := insert tok.node sc.halted }⟩
      | .emit p msg =>
        match sub.wiring.fromSub tok.node p with
        | .toEnv q hq => pure ⟨1, some (.emit q (hq.symm ▸ msg : bdrySig.dual.inMsg q)), sc⟩
        | .toNode dst q hq => do
          let res ← sub.runBurstFrom k ⟨dst, ⟨q, hq.symm ▸ msg⟩⟩ sc
          return ⟨res.steps + 1, res.exit, res.state⟩ := by
  simp only [SubSystem.runBurstFrom, hn, ↓reduceIte, hh, pure_bind, Function.update_eq_self]
  cases o with
  | emit p msg => cases sub.wiring.fromSub tok.node p <;> rfl
  | yield | halt => rfl

private abbrev SimRouterBurstMatch {NIn NOut SNIn₁ SNOut₁ SNIn₂ SNOut₂ : Type}
    (S : PushComponent (pushAdvSig SNIn₁ SNOut₁ SNIn₂ SNOut₂))
    (sc₁ : SubCompState (hybridSimRouterSub (NIn := NIn) (NOut := NOut) S).comp)
    (sc₂ : SubCompState (splitSimRouterSub (NIn := NIn) (NOut := NOut) S).comp)
    (p : PushNetRouterIn)
    (msg : (simRouterBdrySig NIn NOut SNIn₁ SNOut₁ SNIn₂ SNOut₂).inMsg p) : Prop :=
  ∃ μ : PMF (StandaloneBurstResult (hybridSimRouterSub (NIn := NIn) (NOut := NOut) S) ×
      StandaloneBurstResult (splitSimRouterSub (NIn := NIn) (NOut := NOut) S)),
    (∀ r ∈ μ.support, r.1.exit.isSome ∧ r.1.exit = r.2.exit ∧
      SimRouterRel S r.1.state r.2.state) ∧
    μ.map Prod.fst = ((hybridSimRouterSub S).runBurst 3 p msg sc₁).eval ∧
    μ.map Prod.snd = ((splitSimRouterSub S).runBurst 3 p msg sc₂).eval

private theorem simRouter_init_coupling {NIn NOut SNIn₁ SNOut₁ SNIn₂ SNOut₂ : Type}
    (S : PushComponent (pushAdvSig SNIn₁ SNOut₁ SNIn₂ SNOut₂)) :
    ∃ μ₀ : PMF (SubCompState (hybridSimRouterSub (NIn := NIn) (NOut := NOut) S).comp ×
        SubCompState (splitSimRouterSub (NIn := NIn) (NOut := NOut) S).comp),
      (∀ sc ∈ μ₀.support, SimRouterRel S sc.1 sc.2) ∧
      μ₀.map Prod.fst = (hybridSimRouterSub (NIn := NIn) (NOut := NOut) S).initState.eval ∧
      μ₀.map Prod.snd = (splitSimRouterSub (NIn := NIn) (NOut := NOut) S).initState.eval := by
  let mk₁ : S.State → SubCompState (hybridSimRouterSub (NIn := NIn) (NOut := NOut) S).comp :=
    fun s => ⟨fun i => CompAdvRole.casesOn i ⟨s, false⟩ (), ∅⟩
  let mk₂ : S.State → SubCompState (splitSimRouterSub (NIn := NIn) (NOut := NOut) S).comp :=
    fun s => ⟨fun i => CompAdvRole.casesOn i s (), ∅⟩
  refine ⟨S.init.eval.map fun s => (mk₁ s, mk₂ s), fun _ h => ?_, ?_, ?_⟩
  · supp_cases h with ⟨_, _, rfl⟩
    exact ⟨rfl, rfl, Finset.notMem_empty _, by simp [mk₁, mk₂]⟩
  · rw [PMF.map_comp, eval_initState_compAdv_unit (hybridSimRouterSub S) () rfl]
    simp only [hybridSimRouterSub, hybridPushSimComp, ProbComp.eval_map, PMF.map_comp]
    rfl
  · rw [PMF.map_comp, eval_initState_compAdv_unit (splitSimRouterSub S) () rfl]
    rfl

private theorem simRouter_burst_fromOuter {NIn NOut SNIn₁ SNOut₁ SNIn₂ SNOut₂ : Type}
    (S : PushComponent (pushAdvSig SNIn₁ SNOut₁ SNIn₂ SNOut₂))
    {sc₁ : SubCompState (hybridSimRouterSub (NIn := NIn) (NOut := NOut) S).comp}
    {sc₂ : SubCompState (splitSimRouterSub (NIn := NIn) (NOut := NOut) S).comp}
    (hrel : SimRouterRel S sc₁ sc₂) (msg : NOut) :
    SimRouterBurstMatch S sc₁ sc₂ .fromOuter msg := by
  rcases hrel with ⟨hsim, hh₁, hni, hho⟩
  refine simRouter_couple_pure ⟨2, some (.emit .toAdv (.inl msg)), ⟨sc₁.node, ∅⟩⟩
    ⟨1, some (.emit .toAdv (.inl msg)), sc₂⟩ ?_
    (runBurstFrom_pure_same (splitSimRouterSub S) 2 ⟨.inner, ⟨.fromOuter, msg⟩⟩
      sc₂ hni (.emit .toAdv (.inl msg)) rfl) rfl rfl ⟨hsim, rfl, hni, hho⟩
  simp [SubSystem.runBurst, SubSystem.runBurstFrom, hybridSimRouterSub,
    hybridPushSimComp, pushNetRouterComp, PushComponent.stateless, PushComponent.ofPure, hh₁]

private theorem simRouter_burst_fromAdv {NIn NOut SNIn₁ SNOut₁ SNIn₂ SNOut₂ : Type}
    (S : PushComponent (pushAdvSig SNIn₁ SNOut₁ SNIn₂ SNOut₂))
    {sc₁ : SubCompState (hybridSimRouterSub (NIn := NIn) (NOut := NOut) S).comp}
    {sc₂ : SubCompState (splitSimRouterSub (NIn := NIn) (NOut := NOut) S).comp}
    (hrel : SimRouterRel S sc₁ sc₂) (msg : NIn ⊕ SNIn₁) :
    SimRouterBurstMatch S sc₁ sc₂ .fromAdv msg := by
  rcases hrel with ⟨hsim, hh₁, hni, hho⟩
  have hrel_id : SimRouterRel S ⟨sc₁.node, ∅⟩ sc₂ := ⟨hsim, rfl, hni, hho⟩
  rcases msg with nq | snq
  · refine simRouter_couple_pure ⟨2, some (.emit .toOuter nq), ⟨sc₁.node, ∅⟩⟩
      ⟨1, some (.emit .toOuter nq), sc₂⟩ ?_
      (runBurstFrom_pure_same (splitSimRouterSub S) 2 ⟨.inner, ⟨.fromAdv, .inl nq⟩⟩
        sc₂ hni (.emit .toOuter nq) rfl) rfl rfl hrel_id
    simp [SubSystem.runBurst, SubSystem.runBurstFrom, hybridSimRouterSub,
      hybridPushSimComp, pushNetRouterComp, PushComponent.stateless, PushComponent.ofPure, hh₁]
  · cases hfl : (sc₁.node .outer).halted with
    | true =>
      have hmo : CompAdvRole.outer ∈ sc₂.halted := hho.mpr hfl
      refine simRouter_couple_pure ⟨1, some .resume, ⟨sc₁.node, ∅⟩⟩
        ⟨2, some .resume, sc₂⟩ ?_ ?_ rfl rfl hrel_id
      · simp [SubSystem.runBurst, SubSystem.runBurstFrom, hybridSimRouterSub,
          hybridPushSimComp, hh₁, hfl]
      · refine (runBurstFrom_pure_same (splitSimRouterSub S) 2 ⟨.inner, ⟨.fromAdv, .inr snq⟩⟩
          sc₂ hni (.emit .toSub snq) rfl).trans ?_
        simp [SubSystem.runBurstFrom, splitSimRouterSub, hmo]
    | false =>
      have hno : CompAdvRole.outer ∉ sc₂.halted := fun h => by simp [hho.mp h] at hfl
      refine simRouter_couple_live S (sc₁ := sc₁) (sc₂ := sc₂) hsim hni hno
        ⟨.advQuery, snq⟩ 0 1 ?_ ?_
      · simp only [SubSystem.runBurst, SubSystem.runBurstFrom, hybridSimRouterSub,
          hybridPushSimComp, pushNetRouterComp, PushComponent.stateless, PushComponent.ofPure,
          hh₁, hfl, Finset.notMem_empty, Bool.false_eq_true, ↓reduceIte, pmf_norm]
        refine (congrArg _ (funext fun ⟨o, _⟩ => ?_)).trans (PMF.bind_pure_comp ..)
        rcases o with (_ | _) | _ | _ <;>
          simp only [liftHybridSimOutcome, pmf_norm] <;> rfl
      · refine (congrArg ProbComp.eval (runBurstFrom_pure_same (splitSimRouterSub S) 2
          ⟨.inner, ⟨.fromAdv, .inr snq⟩⟩ sc₂ hni (.emit .toSub snq) rfl)).trans ?_
        simp only [SubSystem.runBurstFrom, splitSimRouterSub, pushNetRouterComp,
          PushComponent.stateless, PushComponent.ofPure, hno, ↓reduceIte, pmf_norm]
        refine (congrArg _ (funext fun ⟨o, _⟩ => ?_)).trans (PMF.bind_pure_comp ..)
        rcases o with (_ | _) | _ | _ <;>
          simp only [hni, ↓reduceIte, pmf_norm] <;> rfl

private theorem simRouter_burst_fromSub {NIn NOut SNIn₁ SNOut₁ SNIn₂ SNOut₂ : Type}
    (S : PushComponent (pushAdvSig SNIn₁ SNOut₁ SNIn₂ SNOut₂))
    {sc₁ : SubCompState (hybridSimRouterSub (NIn := NIn) (NOut := NOut) S).comp}
    {sc₂ : SubCompState (splitSimRouterSub (NIn := NIn) (NOut := NOut) S).comp}
    (hrel : SimRouterRel S sc₁ sc₂) (msg : SNOut₂) :
    SimRouterBurstMatch S sc₁ sc₂ .fromSub msg := by
  rcases hrel with ⟨hsim, hh₁, hni, hho⟩
  cases hfl : (sc₁.node .outer).halted with
  | true =>
    have hmo : CompAdvRole.outer ∈ sc₂.halted := hho.mpr hfl
    refine simRouter_couple_pure ⟨2, some .resume, ⟨sc₁.node, ∅⟩⟩
      ⟨1, some .resume, sc₂⟩ ?_ ?_ rfl rfl ⟨hsim, rfl, hni, hho⟩ <;>
      simp [SubSystem.runBurst, SubSystem.runBurstFrom, hybridSimRouterSub, splitSimRouterSub,
        hybridPushSimComp, pushNetRouterComp, PushComponent.stateless, PushComponent.ofPure,
        hh₁, hmo, hfl]
  | false =>
    have hno : CompAdvRole.outer ∉ sc₂.halted := fun h => by simp [hho.mp h] at hfl
    refine simRouter_couple_live S (sc₁ := sc₁) (sc₂ := sc₂) hsim hni hno
      ⟨.netReply, msg⟩ 1 0 ?_ ?_
    · refine (congrArg ProbComp.eval (runBurstFrom_pure_same (hybridSimRouterSub S) 2
        ⟨.inner, ⟨.fromSub, msg⟩⟩ sc₁ (by simp [hh₁]) (.emit .toAdv (.inr msg)) rfl)).trans ?_
      simp only [SubSystem.runBurstFrom, hybridSimRouterSub, hybridPushSimComp,
        pushNetRouterComp, PushComponent.stateless, PushComponent.ofPure, hh₁,
        Finset.notMem_empty, ↓reduceIte, hfl, Bool.false_eq_true, pmf_norm]
      refine (congrArg _ (funext fun ⟨o, _⟩ => ?_)).trans (PMF.bind_pure_comp ..)
      rcases o with (_ | _) | _ | _ <;>
        simp only [liftHybridSimOutcome, pmf_norm] <;> rfl
    · simp only [SubSystem.runBurst, SubSystem.runBurstFrom, splitSimRouterSub,
        pushNetRouterComp, PushComponent.stateless, PushComponent.ofPure, hno,
        ↓reduceIte, pmf_norm]
      refine (congrArg _ (funext fun ⟨o, _⟩ => ?_)).trans (PMF.bind_pure_comp ..)
      rcases o with (_ | _) | _ | _ <;>
        simp only [hni, ↓reduceIte, pmf_norm] <;> rfl

private def subBurstCouplingHybridSimRouter {NIn NOut SNIn₁ SNOut₁ SNIn₂ SNOut₂ : Type}
    (S : PushComponent (pushAdvSig SNIn₁ SNOut₁ SNIn₂ SNOut₂)) :
    SubBurstCoupling (hybridSimRouterSub (NIn := NIn) (NOut := NOut) S)
      (splitSimRouterSub (NIn := NIn) (NOut := NOut) S) 3 3 where
  Rel := SimRouterRel S
  init_coupling := simRouter_init_coupling S
  burst_match hrel p msg := match p with
    | .fromOuter => simRouter_burst_fromOuter S hrel msg
    | .fromAdv => simRouter_burst_fromAdv S hrel msg
    | .fromSub => simRouter_burst_fromSub S hrel msg

private abbrev routerHoleNodeSig (PIn POut NIn NOut SubIn SubOut SNIn₂ SNOut₂ : Type) :
    CompAdvRole → PortSig
  | .outer => pushHybridSig PIn POut NIn NOut SubIn SubOut
  | .inner => pushProtoSig SubIn SubOut SNIn₂ SNOut₂

private def routerHoleCtx {PIn POut NIn NOut SubIn SubOut SNIn₁ SNOut₁ SNIn₂ SNOut₂ : Type}
    (ρ : PushComponent (pushHybridSig PIn POut NIn NOut SubIn SubOut))
    (σ : PushComponent (pushProtoSig SubIn SubOut SNIn₂ SNOut₂))
    (Z : EnvComponent (pushEnvSig PIn POut (NIn ⊕ SNIn₁) (NOut ⊕ SNOut₁))) :
    AmbientContext (pushEnvSig PIn POut (NIn ⊕ SNIn₁) (NOut ⊕ SNOut₁))
      (routerHoleNodeSig PIn POut NIn NOut SubIn SubOut SNIn₂ SNOut₂)
      (simRouterBdrySig NIn NOut SNIn₁ SNOut₁ SNIn₂ SNOut₂) where
  env := Z
  outComp | .outer => ρ | .inner => σ
  fromEnv | .partyQuery => .toOuter .outer .partyQuery | .advQuery => .toSub .fromAdv
  fromOuter
    | .outer, .partyReply => .toEnv .partyReply
    | .outer, .netReply => .toSub .fromOuter
    | .outer, .subQuery => .toOuter .inner .partyQuery
    | .inner, .partyReply => .toOuter .outer .subReply
    | .inner, .netReply => .toSub .fromSub
  fromSub
    | .toAdv => .toEnv .advReply
    | .toOuter => .toNode .outer .netQuery
    | .toSub => .toNode .inner .netQuery

private theorem eval_run_hybridPlug_eq_routerHole
    {PIn POut NIn NOut SubIn SubOut SNIn₁ SNOut₁ SNIn₂ SNOut₂ : Type}
    (ρ : PushComponent (pushHybridSig PIn POut NIn NOut SubIn SubOut))
    (σ : PushComponent (pushProtoSig SubIn SubOut SNIn₂ SNOut₂))
    (S : PushComponent (pushAdvSig SNIn₁ SNOut₁ SNIn₂ SNOut₂))
    (Z : EnvComponent (pushEnvSig PIn POut (NIn ⊕ SNIn₁) (NOut ⊕ SNOut₁)))
    (aux : List Bool) (fuel : ℕ) :
    (run (hybridPlugSystem ρ σ (hybridPushSimComp S) Z) aux fuel).eval =
      (run (plugSystem (routerHoleCtx ρ σ Z) (hybridSimRouterSub S)) aux fuel).eval := by
  let e : Unit ⊕ (PushHybridNode ⊕ Unit) ≃ CompAdvRole ⊕ CompAdvRole :=
    ⟨fun | .inl () => .inr .outer | .inr (.inl .router) => .inr .inner
         | .inr (.inl .hybrid) => .inl .outer | .inr (.inr ()) => .inl .inner,
      fun | .inl .outer => .inr (.inl .hybrid) | .inl .inner => .inr (.inr ())
          | .inr .outer => .inl () | .inr .inner => .inr (.inl .router),
      fun x => by rcases x with ⟨⟩ | ((_ | _) | ⟨⟩) <;> rfl,
      fun x => by rcases x with (_ | _) | (_ | _) <;> rfl⟩
  have hSig : (fun j => Sum.elim
        (fun _ : Unit => pushAdvSig (NIn ⊕ SNIn₁) (NOut ⊕ SNOut₁) (NIn ⊕ SNIn₂) (NOut ⊕ SNOut₂))
        (Sum.elim (pushHybridNodeSig PIn POut NIn NOut SubIn SubOut SNIn₂ SNOut₂)
          (fun _ : Unit => pushProtoSig SubIn SubOut SNIn₂ SNOut₂)) (e.symm j)) =
      Sum.elim (routerHoleNodeSig PIn POut NIn NOut SubIn SubOut SNIn₂ SNOut₂)
        (hybridSimRouterNodeSig NIn NOut SNIn₁ SNOut₁ SNIn₂ SNOut₂) := by
    funext j
    rcases j with (_ | _) | (_ | _) <;> rfl
  refine eval_run_eq_of_reindex e _ _ hSig rfl
    (fun j => by rcases j with (_ | _) | (_ | _) <;> rfl)
    (fun q => by cases q <;> exact reindexDest_toNode_heq e hSig rfl HEq.rfl)
    (fun j p₁ p₂ hp => ?_) aux fuel
  rcases j with (_ | _) | (_ | _) <;> cases p₁ <;> cases p₂ <;> cases hp <;>
    first | exact reindexDest_toEnv_heq e hSig | exact reindexDest_toNode_heq e hSig rfl HEq.rfl

private theorem eval_run_splitRouter_eq_hybridAbsorb
    {PIn POut NIn NOut SubIn SubOut SNIn₁ SNOut₁ SNIn₂ SNOut₂ : Type}
    (ρ : PushComponent (pushHybridSig PIn POut NIn NOut SubIn SubOut))
    (σ : PushComponent (pushProtoSig SubIn SubOut SNIn₂ SNOut₂))
    (S : PushComponent (pushAdvSig SNIn₁ SNOut₁ SNIn₂ SNOut₂))
    (Z : EnvComponent (pushEnvSig PIn POut (NIn ⊕ SNIn₁) (NOut ⊕ SNOut₁)))
    (aux : List Bool) (fuel : ℕ) :
    (run (plugSystem (routerHoleCtx ρ σ Z) (splitSimRouterSub S)) aux fuel).eval =
      (run (plugSystem (hybridAbsorbCtx ρ Z) (pairSub σ S)) aux fuel).eval := by
  let e : CompAdvRole ⊕ CompAdvRole ≃ PushHybridNode ⊕ PushRole :=
    ⟨fun | .inl .outer => .inl .hybrid | .inl .inner => .inr .proto
         | .inr .outer => .inr .adv | .inr .inner => .inl .router,
      fun | .inl .router => .inr .inner | .inl .hybrid => .inl .outer
          | .inr .adv => .inr .outer | .inr .proto => .inl .inner,
      fun x => by rcases x with (_ | _) | (_ | _) <;> rfl,
      fun x => by rcases x with (_ | _) | (_ | _) <;> rfl⟩
  have hSig : (fun j => Sum.elim (routerHoleNodeSig PIn POut NIn NOut SubIn SubOut SNIn₂ SNOut₂)
        (splitSimRouterNodeSig NIn NOut SNIn₁ SNOut₁ SNIn₂ SNOut₂) (e.symm j)) =
      Sum.elim (pushHybridNodeSig PIn POut NIn NOut SubIn SubOut SNIn₁ SNOut₁)
        (pushNodeSig SubIn SubOut SNIn₁ SNOut₁ SNIn₂ SNOut₂) := by
    funext j
    rcases j with (_ | _) | (_ | _) <;> rfl
  refine eval_run_eq_of_reindex e _ _ hSig rfl
    (fun j => by rcases j with (_ | _) | (_ | _) <;> rfl)
    (fun q => by cases q <;> exact reindexDest_toNode_heq e hSig rfl HEq.rfl)
    (fun j p₁ p₂ hp => ?_) aux fuel
  rcases j with (_ | _) | (_ | _) <;> cases p₁ <;> cases p₂ <;> cases hp <;>
    first | exact reindexDest_toEnv_heq e hSig | exact reindexDest_toNode_heq e hSig rfl HEq.rfl

private theorem eval_exec_hybridPushSim_dummy {PIn POut NIn NOut SNIn SNOut : Type}
    (P : PushComponent (pushProtoSig PIn POut (NIn ⊕ SNIn) (NOut ⊕ SNOut)))
    (Z : EnvComponent (pushEnvSig PIn POut (NIn ⊕ SNIn) (NOut ⊕ SNOut)))
    (aux : List Bool) (fuel : ℕ) :
    (exec (execSystem P (pushDummyAdversary (NIn ⊕ SNIn) (NOut ⊕ SNOut) 0) Z) aux fuel).eval =
      (exec (execSystem P (hybridPushSimComp (pushDummyAdversary SNIn SNOut 0)) Z)
        aux fuel).eval := by
  let sim : StateSim
      (execSystem P (pushDummyAdversary (NIn ⊕ SNIn) (NOut ⊕ SNOut) 0) Z)
      (execSystem P (hybridPushSimComp (pushDummyAdversary SNIn SNOut 0)) Z) :=
    { wiring_eq := rfl
      mapEnv := id
      mapNode := fun | .adv => fun _ => ⟨(), false⟩ | .proto => id
      env_init := (PMF.map_id _).symm
      env_handle := fun _ _ => (PMF.map_id _).symm
      node_init := fun
        | .adv => by simp [execSystem, hybridPushSimComp, pushDummyAdversary,
            PushComponent.stateless, PushComponent.ofPure, PMF.pure_map]
        | .proto => (PMF.map_id _).symm
      node_handle := fun
        | .adv, ⟨p, m⟩, () => by
          cases p <;> cases m <;>
            simp [execSystem, hybridPushSimComp, liftHybridSimOutcome, pushDummyAdversary,
              PushComponent.stateless, PushComponent.ofPure, PMF.pure_map]
        | .proto, _, _ => (PMF.map_id _).symm }
  exact (eval_exec_eq_of_stateSim sim aux fuel).symm

variable {PIn POut AIn AOut NIn NOut SubIn SubOut SNIn SNOut SNIn₁ SNOut₁ SNIn₂ SNOut₂ : Type}

private theorem eval_run_hybridPlugSystem_eq_collapse
    (ρ : PushComponent (pushHybridSig PIn POut NIn NOut SubIn SubOut))
    (σ : PushComponent (pushProtoSig SubIn SubOut SNIn SNOut))
    (A : PushComponent (pushAdvSig AIn AOut (NIn ⊕ SNIn) (NOut ⊕ SNOut)))
    (Z : EnvComponent (pushEnvSig PIn POut AIn AOut)) {m tA tρ f₁ f₂ : ℕ}
    (hZ : Z.EmitBounded m)
    (hA : A.CascadeBounded (pushAdvCascadeSpec AIn AOut (NIn ⊕ SNIn) (NOut ⊕ SNOut)) tA)
    (hρ : ρ.CascadeBounded (pushHybridCascadeSpec PIn POut NIn NOut SubIn SubOut) tρ)
    (hf₁ : pushExecFuel m tA ≤ f₁) (hf₂ : pushExecFuel m tA * (2 * tρ + 5) ≤ f₂)
    (aux : List Bool) :
    (run (hybridPlugSystem ρ σ A Z) aux f₂).eval =
      (run (execSystem ((composeProtoSub ρ σ).collapse (2 * tρ + 5)) A Z) aux f₁).eval := by
  obtain ⟨Inv, hI, hE⟩ := composeProtoSub_exits ρ σ hρ
  let f₀ := pushExecFuel m tA
  have h0 : (run (execSystem ((composeProtoSub ρ σ).collapse (2 * tρ + 5)) A Z) aux f₀).eval
      none = 0 := eval_run_execSystem_none_eq_zero _ A Z hZ hA le_rfl aux
  have h0p : (run (plugSystem (protoHoleCtx A Z)
      (singletonSub ((composeProtoSub ρ σ).collapse (2 * tρ + 5)))) aux f₀).eval none = 0 := by
    rwa [← eval_run_execSystem_eq_plug_proto]
  have hmax : max 1 (2 * tρ + 5) = 2 * tρ + 5 := by omega
  rw [eval_run_eq_of_none_eq_zero _ aux h0 hf₁, eval_run_execSystem_eq_plug_proto]
  exact eval_run_plugSystem_eq_of_coupling_entersNode (protoHoleCtx A Z)
    (subBurstCouplingCollapse (composeProtoSub ρ σ) (2 * tρ + 5) Inv hI hE)
    (singletonSub_entersNode _) aux h0p (hmax.symm ▸ hf₂)

/-- **Exact uncollapsed-vs-collapsed subroutine replacement**: running the uncollapsed
`hybridPlugSystem` (via `plugSystem` and `SubContext.plugSub`) matches `pushExec (composePush ...)`
with zero truncation error whenever `ρ κ` is `tρ κ`-cascade-bounded and both fuels are
sufficient. -/
theorem eval_exec_hybridPlugSystem_eq_composePush
    (ρ : PushHybridProtocol PIn POut NIn NOut SubIn SubOut) (tρ : ℕ → ℕ)
    (σ : PushProtocol SubIn SubOut SNIn SNOut)
    (A : PushAdversary AIn AOut (NIn ⊕ SNIn) (NOut ⊕ SNOut))
    (Z : PushEnvironment PIn POut AIn AOut) {κ m tA f₁ f₂ : ℕ}
    (hZ : (Z κ).EmitBounded m)
    (hA : (A κ).CascadeBounded (pushAdvCascadeSpec AIn AOut (NIn ⊕ SNIn) (NOut ⊕ SNOut)) tA)
    (hρ : (ρ κ).CascadeBounded (pushHybridCascadeSpec PIn POut NIn NOut SubIn SubOut) (tρ κ))
    (hf₁ : pushExecFuel m tA ≤ f₁) (hf₂ : pushExecFuel m tA * (2 * tρ κ + 5) ≤ f₂)
    (aux : List Bool) :
    (exec (hybridPlugSystem (ρ κ) (σ κ) (A κ) (Z κ)) aux f₂).eval =
      (pushExec (composePush ρ tρ σ) A Z κ aux f₁).eval := by
  change (exec _ aux f₂).eval = (exec _ aux f₁).eval
  rw [eval_exec, eval_exec,
    eval_run_hybridPlugSystem_eq_collapse (ρ κ) (σ κ) (A κ) (Z κ) hZ hA hρ hf₁ hf₂ aux]
  rfl

private theorem eval_exec_hybridPlug_hybridSim_eq_absorbPlug
    (ρ : PushComponent (pushHybridSig PIn POut NIn NOut SubIn SubOut))
    (σ : PushComponent (pushProtoSig SubIn SubOut SNIn₂ SNOut₂))
    (S : PushComponent (pushAdvSig SNIn₁ SNOut₁ SNIn₂ SNOut₂))
    (Z : EnvComponent (pushEnvSig PIn POut (NIn ⊕ SNIn₁) (NOut ⊕ SNOut₁)))
    {m tS tρ f₂ F : ℕ} (hZ : Z.EmitBounded m)
    (hS : S.CascadeBounded (pushAdvCascadeSpec SNIn₁ SNOut₁ SNIn₂ SNOut₂) tS)
    (hρ : ρ.CascadeBounded (pushHybridCascadeSpec PIn POut NIn NOut SubIn SubOut) tρ)
    (hf₂ : pushExecFuel m tS * (2 * tρ + 5) ≤ f₂)
    (hF : pushExecFuel m tS * (2 * tρ + 5) * 3 ≤ F) (aux : List Bool) :
    (exec (hybridPlugSystem ρ σ (hybridPushSimComp S) Z) aux f₂).eval =
      (exec (plugSystem (hybridAbsorbCtx ρ Z) (pairSub σ S)) aux F).eval := by
  let f₀ := pushExecFuel m tS * (2 * tρ + 5)
  have hHS := hybridPushSimComp_cascadeBounded (NIn := NIn) (NOut := NOut) S hS
  have heq0 := eval_run_hybridPlugSystem_eq_collapse ρ σ (hybridPushSimComp S) Z hZ hHS hρ
    le_rfl (le_refl f₀) aux
  have heq2 := eval_run_hybridPlugSystem_eq_collapse ρ σ (hybridPushSimComp S) Z hZ hHS hρ
    le_rfl hf₂ aux
  have h0 : (run (plugSystem (routerHoleCtx ρ σ Z) (hybridSimRouterSub S)) aux f₀).eval none = 0 :=
    by
      rw [← eval_run_hybridPlug_eq_routerHole, heq0]
      exact eval_run_execSystem_none_eq_zero _ _ Z hZ hHS le_rfl aux
  have hEnt : (hybridSimRouterSub (NIn := NIn) (NOut := NOut) S).EntersNode := fun p => by
    cases p <;> exact ⟨_, _, rfl, rfl⟩
  rw [eval_exec, eval_exec, heq2, ← heq0, eval_run_hybridPlug_eq_routerHole,
    ← eval_run_plugSystem_eq_of_coupling_entersNode (routerHoleCtx ρ σ Z)
      (subBurstCouplingHybridSimRouter S) hEnt aux h0 (by simpa using hF),
    eval_run_splitRouter_eq_hybridAbsorb]

private theorem eval_exec_hybridPlug_dummy_eq_absorbPlug
    (ρ : PushComponent (pushHybridSig PIn POut NIn NOut SubIn SubOut))
    (π : PushComponent (pushProtoSig SubIn SubOut SNIn₁ SNOut₁))
    (Z : EnvComponent (pushEnvSig PIn POut (NIn ⊕ SNIn₁) (NOut ⊕ SNOut₁)))
    {m tρ f₁ F : ℕ} (hZ : Z.EmitBounded m)
    (hρ : ρ.CascadeBounded (pushHybridCascadeSpec PIn POut NIn NOut SubIn SubOut) tρ)
    (hf₁ : pushExecFuel m 0 * (2 * tρ + 5) ≤ f₁)
    (hF : pushExecFuel m 0 * (2 * tρ + 5) * 3 ≤ F) (aux : List Bool) :
    (exec (hybridPlugSystem ρ π (pushDummyAdversary (NIn ⊕ SNIn₁) (NOut ⊕ SNOut₁) 0) Z)
        aux f₁).eval =
      (exec (plugSystem (hybridAbsorbCtx ρ Z)
        (pairSub π (pushDummyAdversary SNIn₁ SNOut₁ 0))) aux F).eval := by
  have hDo : (pushDummyAdversary (NIn ⊕ SNIn₁) (NOut ⊕ SNOut₁) 0).CascadeBounded
      (pushAdvCascadeSpec ..) 0 := by
    simpa only [Polynomial.eval_zero] using (pushDummyAdversary_polyBounded _ _ 0).2
  have hDi : (pushDummyAdversary SNIn₁ SNOut₁ 0).CascadeBounded (pushAdvCascadeSpec ..) 0 := by
    simpa only [Polynomial.eval_zero] using (pushDummyAdversary_polyBounded _ _ 0).2
  have hHS := hybridPushSimComp_cascadeBounded (NIn := NIn) (NOut := NOut) _ hDi
  calc (exec (hybridPlugSystem ρ π (pushDummyAdversary _ _ 0) Z) aux f₁).eval
      = (exec (execSystem ((composeProtoSub ρ π).collapse (2 * tρ + 5))
          (pushDummyAdversary _ _ 0) Z) aux (pushExecFuel m 0)).eval := by
        rw [eval_exec, eval_exec,
          eval_run_hybridPlugSystem_eq_collapse ρ π _ Z hZ hDo hρ le_rfl hf₁ aux]
    _ = (exec (execSystem ((composeProtoSub ρ π).collapse (2 * tρ + 5))
          (hybridPushSimComp (pushDummyAdversary SNIn₁ SNOut₁ 0)) Z)
          aux (pushExecFuel m 0)).eval := eval_exec_hybridPushSim_dummy _ Z aux _
    _ = (exec (hybridPlugSystem ρ π (hybridPushSimComp (pushDummyAdversary SNIn₁ SNOut₁ 0)) Z)
          aux f₁).eval := by
        rw [eval_exec, eval_exec,
          eval_run_hybridPlugSystem_eq_collapse ρ π _ Z hZ hHS hρ le_rfl hf₁ aux]
    _ = _ := eval_exec_hybridPlug_hybridSim_eq_absorbPlug ρ π _ Z hZ hDi hρ hf₁ hF aux

/-- **Pointwise `plugSystem` hybrid composition bound** (via
`advantage_plugSystem_le_of_absorbEnv`): bounds the distinguishing advantage between uncollapsed
`hybridPlugSystem ρ π D Z` and `hybridPlugSystem ρ φ (hybridPushSimComp S_D) Z` by the standalone
subroutine advantage against `(hybridAbsorbCtx ρ Z).absorbEnv (4 * m + 3)` at any subroutine fuel
`f_sub`, plus the `max` of the two absorbed timeout probabilities. -/
private theorem advantage_hybridPlugSystem_le_of_sub
    (ρ : PushComponent (pushHybridSig PIn POut NIn NOut SubIn SubOut))
    (π : PushComponent (pushProtoSig SubIn SubOut SNIn₁ SNOut₁))
    (φ : PushComponent (pushProtoSig SubIn SubOut SNIn₂ SNOut₂))
    (S_D : PushComponent (pushAdvSig SNIn₁ SNOut₁ SNIn₂ SNOut₂))
    (Z : EnvComponent (pushEnvSig PIn POut (NIn ⊕ SNIn₁) (NOut ⊕ SNOut₁)))
    {m tρ tD f₁ f₂ : ℕ} (hZ : Z.EmitBounded m)
    (hρ : ρ.CascadeBounded (pushHybridCascadeSpec PIn POut NIn NOut SubIn SubOut) tρ)
    (hD : S_D.CascadeBounded (pushAdvCascadeSpec SNIn₁ SNOut₁ SNIn₂ SNOut₂) tD)
    (hf₁ : pushExecFuel m 0 * (2 * tρ + 5) ≤ f₁) (hf₂ : pushExecFuel m tD * (2 * tρ + 5) ≤ f₂)
    (aux : List Bool) (f_sub : ℕ) :
    Game.advantage
        (typedPushGame (hybridPlugSystem ρ π
          (pushDummyAdversary (NIn ⊕ SNIn₁) (NOut ⊕ SNOut₁) 0) Z) aux f₁)
        (typedPushGame (hybridPlugSystem ρ φ (hybridPushSimComp S_D) Z) aux f₂) ≤
      Game.advantage
        (typedPushGame (execSystem π (pushDummyAdversary SNIn₁ SNOut₁ 0)
          ((hybridAbsorbCtx ρ Z).absorbEnv (4 * m + 3))) aux f_sub)
        (typedPushGame (execSystem φ S_D
          ((hybridAbsorbCtx ρ Z).absorbEnv (4 * m + 3))) aux f_sub) +
      max (Game.succProbability (typedPushTimeoutGame (execSystem π
            (pushDummyAdversary SNIn₁ SNOut₁ 0)
            ((hybridAbsorbCtx ρ Z).absorbEnv (4 * m + 3))) aux f_sub))
        (Game.succProbability (typedPushTimeoutGame (execSystem φ S_D
            ((hybridAbsorbCtx ρ Z).absorbEnv (4 * m + 3))) aux f_sub)) := by
  obtain ⟨⟨InvOut, hOuter⟩, _⟩ := hybridAbsorbCtx_outerExits_and_emitBounded ρ Z hZ hρ
  let F := max (pushExecFuel m tD * (2 * tρ + 5) * 3) (f_sub * (4 * m + 3))
  have hF0 : pushExecFuel m 0 * (2 * tρ + 5) * 3 ≤ F :=
    (Nat.mul_le_mul_right 3 (Nat.mul_le_mul_right _
      (pushExecFuel_mono le_rfl (Nat.zero_le tD)))).trans (le_max_left _ _)
  have hFD : pushExecFuel m tD * (2 * tρ + 5) * 3 ≤ F := le_max_left _ _
  dsimp only [typedPushGame]
  rw [eval_exec_hybridPlug_dummy_eq_absorbPlug ρ π Z hZ hρ hf₁ hF0 aux,
    eval_exec_hybridPlug_hybridSim_eq_absorbPlug ρ φ S_D Z hZ hD hρ hf₂ hFD aux]
  have hcl₁ := pairSub_close π (pushDummyAdversary SNIn₁ SNOut₁ 0)
    ((hybridAbsorbCtx ρ Z).absorbEnv (4 * m + 3))
  have hcl₂ := pairSub_close φ S_D ((hybridAbsorbCtx ρ Z).absorbEnv (4 * m + 3))
  have hb := advantage_plugSystem_le_of_absorbEnv (f₁ := F) (f₂ := F) (hybridAbsorbCtx ρ Z)
    (pairSub π (pushDummyAdversary SNIn₁ SNOut₁ 0)) (pairSub φ S_D)
    hOuter aux f_sub (le_max_right _ _) (le_max_right _ _)
  dsimp only [subSystemGame, typedPushGame] at hb
  have hg₁ := congrArg (fun T => (exec T aux f_sub).eval) hcl₁
  have hg₂ := congrArg (fun T => (exec T aux f_sub).eval) hcl₂
  have ht₁ := congrArg (fun T => (typedPushTimeoutGame T aux f_sub).succProbability) hcl₁
  have ht₂ := congrArg (fun T => (typedPushTimeoutGame T aux f_sub).succProbability) hcl₂
  exact hb.trans_eq (congrArg₂ (· + ·) (congrArg₂ Game.advantage hg₁ hg₂) (congrArg₂ max ht₁ ht₂))

/-- **Concrete `Game.IndistinguishableWithin` transfer for `hybridPlugSystem`** (via
`typedPush_plugSystem_indistinguishableWithin_of_sub`): lifts standalone `subSystemGame`
indistinguishability of `pairSub π D` vs. `pairSub φ S_D` directly to uncollapsed
`hybridPlugSystem` at zero timeout overhead. -/
theorem hybridPlugSystem_indistinguishableWithin_of_sub {ResourceOut ResourceSub : Type*}
    (ρ : PushComponent (pushHybridSig PIn POut NIn NOut SubIn SubOut))
    (π : PushComponent (pushProtoSig SubIn SubOut SNIn₁ SNOut₁))
    (φ : PushComponent (pushProtoSig SubIn SubOut SNIn₂ SNOut₂))
    (S_D : PushComponent (pushAdvSig SNIn₁ SNOut₁ SNIn₂ SNOut₂))
    (Z : EnvComponent (pushEnvSig PIn POut (NIn ⊕ SNIn₁) (NOut ⊕ SNOut₁)))
    {m tρ tD : ℕ} (hZ : Z.EmitBounded m)
    (hρ : ρ.CascadeBounded (pushHybridCascadeSpec PIn POut NIn NOut SubIn SubOut) tρ)
    (hD : S_D.CascadeBounded (pushAdvCascadeSpec SNIn₁ SNOut₁ SNIn₂ SNOut₂) tD)
    {WithinOut : ℕ → ResourceOut → List Bool → Prop}
    {WithinSub : ℕ → ResourceSub →
      EnvComponent (pushEnvSig SubIn SubOut SNIn₁ SNOut₁) × List Bool → Prop}
    {mapRes : ℕ → ResourceOut → ResourceSub} {ε : ℕ → ResourceSub → ℝ≥0}
    (hSub : Game.IndistinguishableWithin
      (subSystemGame (pairSub π (pushDummyAdversary SNIn₁ SNOut₁ 0)))
      (subSystemGame (pairSub φ S_D)) WithinSub ε)
    (hTransfer : ∀ n r aux, WithinOut n r aux →
      WithinSub n (mapRes n r) ((hybridAbsorbCtx ρ Z).absorbEnv (4 * m + 3), aux))
    (hn : ∀ n r aux, WithinOut n r aux → pushExecFuel (m * (tρ + 1) + tρ) tD ≤ n)
    (f₁ f₂ : ℕ → ℕ)
    (hf₁ : ∀ n r aux, WithinOut n r aux → pushExecFuel m 0 * (2 * tρ + 5) ≤ f₁ n)
    (hf₂ : ∀ n r aux, WithinOut n r aux → pushExecFuel m tD * (2 * tρ + 5) ≤ f₂ n) :
    Game.IndistinguishableWithin
      (fun aux n => typedPushGame (hybridPlugSystem ρ π
        (pushDummyAdversary (NIn ⊕ SNIn₁) (NOut ⊕ SNOut₁) 0) Z) aux (f₁ n))
      (fun aux n => typedPushGame (hybridPlugSystem ρ φ (hybridPushSimComp S_D) Z) aux (f₂ n))
      WithinOut (fun n r => ε n (mapRes n r)) := by
  obtain ⟨⟨InvOut, hOuter⟩, hEmit⟩ := hybridAbsorbCtx_outerExits_and_emitBounded ρ Z hZ hρ
  have hDi : (pushDummyAdversary SNIn₁ SNOut₁ 0).CascadeBounded (pushAdvCascadeSpec ..) 0 := by
    simpa only [Polynomial.eval_zero] using (pushDummyAdversary_polyBounded _ _ 0).2
  let F : ℕ → ℕ := fun n => max (pushExecFuel m tD * (2 * tρ + 5) * 3) (n * (4 * m + 3))
  have hPlug := typedPush_plugSystem_indistinguishableWithin_of_sub (hybridAbsorbCtx ρ Z) hOuter
    hSub hTransfer F F (fun _ _ _ _ => le_max_right _ _) (fun _ _ _ _ => le_max_right _ _)
    (fun n r aux hw =>
      (congrArg (fun T => (run T aux n).eval none) (pairSub_close π _ _)).trans
        (eval_run_execSystem_none_eq_zero _ _ _ hEmit hDi
          ((pushExecFuel_mono le_rfl (Nat.zero_le tD)).trans (hn n r aux hw)) aux))
    (fun n r aux hw =>
      (congrArg (fun T => (run T aux n).eval none) (pairSub_close φ _ _)).trans
        (eval_run_execSystem_none_eq_zero _ _ _ hEmit hD (hn n r aux hw) aux))
  intro n r aux hw
  have hF0 : pushExecFuel m 0 * (2 * tρ + 5) * 3 ≤ F n :=
    (Nat.mul_le_mul_right 3 (Nat.mul_le_mul_right _
      (pushExecFuel_mono le_rfl (Nat.zero_le tD)))).trans (le_max_left _ _)
  dsimp only [typedPushGame]
  rw [eval_exec_hybridPlug_dummy_eq_absorbPlug ρ π Z hZ hρ (hf₁ n r aux hw) hF0 aux,
    eval_exec_hybridPlug_hybridSim_eq_absorbPlug ρ φ S_D Z hZ hD hρ (hf₂ n r aux hw)
      (le_max_left _ _) aux]
  exact hPlug n r aux hw

private theorem pushAdvantage_composePush_le_absorb
    (ρ : PushHybridProtocol PIn POut NIn NOut SubIn SubOut)
    (π : PushProtocol SubIn SubOut SNIn₁ SNOut₁) (φ : PushProtocol SubIn SubOut SNIn₂ SNOut₂)
    (S_D : PushAdversary SNIn₁ SNOut₁ SNIn₂ SNOut₂)
    (Z : PushEnvironment PIn POut (NIn ⊕ SNIn₁) (NOut ⊕ SNOut₁))
    {pρ pD pZ : Polynomial ℕ} (hρ : ρ.PolyBounded pρ) (hD : S_D.PolyBounded pD)
    (hZ : Z.PolyBounded pZ) (κ : ℕ) (aux : List Bool) {fuel : ℕ}
    (hf : pushExecFuel (pZ.eval κ) (pD.eval κ) ≤ fuel) :
    pushAdvantage (composePush ρ pρ.eval π) (composePush ρ pρ.eval φ)
        (pushDummyAdversary (NIn ⊕ SNIn₁) (NOut ⊕ SNOut₁)) (hybridPushSim S_D) Z κ aux fuel ≤
      pushAdvantage π φ (pushDummyAdversary SNIn₁ SNOut₁) S_D (absorbPushHybrid ρ Z pZ.eval) κ aux
        (pushExecFuel ((pushAbsorbHybridPoly pZ pρ).eval κ) (pD.eval κ)) := by
  let m := pZ.eval κ
  let tρ := pρ.eval κ
  let tD := pD.eval κ
  let f_sub := pushExecFuel ((pushAbsorbHybridPoly pZ pρ).eval κ) tD
  have hDo : (pushDummyAdversary (NIn ⊕ SNIn₁) (NOut ⊕ SNOut₁) κ).CascadeBounded
      (pushAdvCascadeSpec ..) 0 := by
    simpa only [Polynomial.eval_zero] using (pushDummyAdversary_polyBounded _ _ κ).2
  have hDi : (pushDummyAdversary SNIn₁ SNOut₁ 0).CascadeBounded (pushAdvCascadeSpec ..) 0 := by
    simpa only [Polynomial.eval_zero] using (pushDummyAdversary_polyBounded _ _ 0).2
  have hHS := hybridPushSimComp_cascadeBounded (NIn := NIn) (NOut := NOut) (S_D κ) (hD κ).2
  have hf0 : pushExecFuel m 0 ≤ fuel := (pushExecFuel_mono le_rfl (Nat.zero_le tD)).trans hf
  have hEmit := (hybridAbsorbCtx_outerExits_and_emitBounded (ρ κ) (Z κ) (hZ κ).2 (hρ κ).2).2
  have hm' : m * (tρ + 1) + tρ ≤ (pushAbsorbHybridPoly pZ pρ).eval κ := by
    simp only [pushAbsorbHybridPoly, Polynomial.eval_mul, Polynomial.eval_add,
      Polynomial.eval_ofNat, m, tρ]
    nlinarith
  have hfs : pushExecFuel (m * (tρ + 1) + tρ) tD ≤ f_sub := pushExecFuel_mono hm' le_rfl
  have hn1 : (run (execSystem (π κ) (pushDummyAdversary SNIn₁ SNOut₁ 0)
      ((hybridAbsorbCtx (ρ κ) (Z κ)).absorbEnv (4 * m + 3))) aux f_sub).eval none = 0 :=
    eval_run_execSystem_none_eq_zero _ _ _ hEmit hDi
      ((pushExecFuel_mono le_rfl (Nat.zero_le tD)).trans hfs) aux
  have hn2 : (run (execSystem (φ κ) (S_D κ)
      ((hybridAbsorbCtx (ρ κ) (Z κ)).absorbEnv (4 * m + 3))) aux f_sub).eval none = 0 :=
    eval_run_execSystem_none_eq_zero _ _ _ hEmit (hD κ).2 hfs aux
  rw [pushAdvantage,
    ← eval_exec_hybridPlugSystem_eq_composePush ρ pρ.eval π _ Z (hZ κ).2 hDo (hρ κ).2 hf0 le_rfl,
    ← eval_exec_hybridPlugSystem_eq_composePush ρ pρ.eval φ _ Z (hZ κ).2 hHS (hρ κ).2 hf le_rfl]
  have hb := advantage_hybridPlugSystem_le_of_sub (ρ κ) (π κ) (φ κ) (S_D κ) (Z κ)
    (hZ κ).2 (hρ κ).2 (hD κ).2 le_rfl le_rfl aux f_sub
  dsimp only [m] at hn1 hn2
  simp only [Game.succProbability, eval_typedPushTimeoutGame_true, hn1, hn2, ENNReal.toNNReal_zero,
    max_self, add_zero] at hb
  exact hb

/-- **Concrete dummy-adversary push-semantics UC composition** (statistical, call-bounded,
unbounded local computation, single subroutine; not Canetti's PPT ITM UC theorem): if `π`
dummy-emulates `φ` with budget `pD` and error `ε`, then `composePush ρ pρ.eval π` dummy-emulates
`composePush ρ pρ.eval φ` with the same simulator budget `pD` and error
`ε (pushAbsorbHybridPoly pZ pρ)`. -/
theorem PushEmulatesDummyWithin.compose {ρ : PushHybridProtocol PIn POut NIn NOut SubIn SubOut}
    {π : PushProtocol SubIn SubOut SNIn₁ SNOut₁} {φ : PushProtocol SubIn SubOut SNIn₂ SNOut₂}
    {pρ pD : Polynomial ℕ} {ε : Polynomial ℕ → ℕ → ℝ≥0}
    (hρ : ρ.PolyBounded pρ) (h : PushEmulatesDummyWithin π φ pD ε) :
    PushEmulatesDummyWithin (composePush ρ pρ.eval π) (composePush ρ pρ.eval φ) pD
      (fun pZ => ε (pushAbsorbHybridPoly pZ pρ)) := by
  obtain ⟨S_D, hD, hadv⟩ := h
  refine ⟨hybridPushSim S_D, hybridPushSim_polyBounded hD, fun Z pZ hZ κ aux fuel hf => ?_⟩
  exact (pushAdvantage_composePush_le_absorb ρ π φ S_D Z hρ hD hZ κ aux hf).trans
    (hadv (absorbPushHybrid ρ Z pZ.eval) (pushAbsorbHybridPoly pZ pρ)
      (absorbPushHybrid_polyBounded hρ hZ) κ aux _ le_rfl)

/-- **Concrete push-semantics UC composition theorem** (statistical, call-bounded, unbounded local
computation, single subroutine; not Canetti's PPT ITM UC theorem): if `π` push-emulates `φ` with
overhead `g` and error `ε`, then `composePush ρ pρ.eval π` push-emulates `composePush ρ pρ.eval φ`
for every `pρ`-bounded `PushHybridProtocol ρ`. -/
theorem PushEmulatesWithin.compose {ρ : PushHybridProtocol PIn POut NIn NOut SubIn SubOut}
    {π : PushProtocol SubIn SubOut SNIn₁ SNOut₁} {φ : PushProtocol SubIn SubOut SNIn₂ SNOut₂}
    {pρ g : Polynomial ℕ} {ε : Polynomial ℕ → Polynomial ℕ → ℕ → ℝ≥0}
    (hρ : ρ.PolyBounded pρ) (h : PushEmulatesWithin π φ g ε) :
    PushEmulatesWithin (composePush ρ pρ.eval π) (composePush ρ pρ.eval φ)
      (pushCompSimPoly g)
      (fun pA pZ => ε 0 (pushAbsorbHybridPoly (pushAbsorbAdvPoly pZ pA) pρ)) :=
  (h.pushEmulatesDummyWithin.compose hρ).pushEmulatesWithin

/-- **Asymptotic push-semantics UC composition theorem** (statistical, call-bounded, unbounded
local computation, single subroutine; not Canetti's PPT ITM UC theorem): if `π` push-emulates `φ`,
then `composePush ρ pρ.eval π` push-emulates `composePush ρ pρ.eval φ` for every polynomially
bounded `PushHybridProtocol ρ`. -/
theorem PushEmulates.compose {ρ : PushHybridProtocol PIn POut NIn NOut SubIn SubOut}
    {π : PushProtocol SubIn SubOut SNIn₁ SNOut₁} {φ : PushProtocol SubIn SubOut SNIn₂ SNOut₂}
    {pρ : Polynomial ℕ} (hρ : ρ.PolyBounded pρ) (h : PushEmulates π φ) :
    PushEmulates (composePush ρ pρ.eval π) (composePush ρ pρ.eval φ) := by
  rw [pushEmulates_iff_pushEmulatesDummy] at h ⊢
  obtain ⟨S_D, pD, hD, hadv⟩ := h
  refine ⟨hybridPushSim S_D, pD, hybridPushSim_polyBounded hD, fun pZ => ?_⟩
  obtain ⟨ν, hν, hb⟩ := hadv (pushAbsorbHybridPoly pZ pρ)
  exact ⟨ν, hν, fun Z hZ κ aux fuel hf =>
    (pushAdvantage_composePush_le_absorb ρ π φ S_D Z hρ hD hZ κ aux hf).trans
      (hb (absorbPushHybrid ρ Z pZ.eval) (absorbPushHybrid_polyBounded hρ hZ) κ aux _ le_rfl)⟩

end Composition

/-! ### Section 2: Full native pull-to-push lifting -/

section PullLiftCorollaries

/-- Lift concrete pull-model `UC.EmulatesWithin` to full native `PushEmulatesWithin` (over all
native push adversaries, including yielding/halting ones, and all native push environments) for
every fixed static corruption set `C`, with overhead and error independent of `C`. -/
theorem pushEmulatesWithin_of_ucEmulatesWithin {n : ℕ}
    {In Out NetQ₁ NetR₁ NetQ₂ NetR₂ : Type}
    {π : UC.Protocol n In Out NetQ₁ NetR₁} {φ : UC.Protocol n In Out NetQ₂ NetR₂}
    {g : Polynomial ℕ} {ε : Polynomial ℕ → Polynomial ℕ → ℕ → ℝ≥0}
    (h : UC.EmulatesWithin π φ g ε) (C : Finset (Fin n)) :
    PushEmulatesWithin (ucPushProtocol π C) (ucPushProtocol φ C)
      (pushCompSimPoly (g.comp (Polynomial.X + 1)))
      (fun pA pZ => ε 1 (pushPullEnvPoly (pushAbsorbAdvPoly pZ pA))) :=
  (pushEmulatesDummyWithin_of_ucEmulatesWithin h C).pushEmulatesWithin

/-- Lift asymptotic call-bounded statistical `UC.EmulatesDummy` to full native `PushEmulates` (over
all native push adversaries, including yielding/halting ones, and all native push environments) for
every fixed static corruption set `C`. -/
theorem pushEmulates_of_ucEmulatesDummy {n : ℕ} {In Out NetQ₁ NetR₁ NetQ₂ NetR₂ : Type}
    {π : UC.Protocol n In Out NetQ₁ NetR₁} {φ : UC.Protocol n In Out NetQ₂ NetR₂}
    (h : UC.EmulatesDummy π φ) (C : Finset (Fin n)) :
    PushEmulates (ucPushProtocol π C) (ucPushProtocol φ C) :=
  (pushEmulates_iff_pushEmulatesDummy _ _).mpr (pushEmulatesDummy_of_ucEmulatesDummy h C)

/-- Lift asymptotic call-bounded statistical `UC.Emulates` to full native `PushEmulates` (over all
native push adversaries and environments) for every fixed static corruption set `C`. -/
theorem pushEmulates_of_ucEmulates {n : ℕ} {In Out NetQ₁ NetR₁ NetQ₂ NetR₂ : Type}
    {π : UC.Protocol n In Out NetQ₁ NetR₁} {φ : UC.Protocol n In Out NetQ₂ NetR₂}
    (h : UC.Emulates π φ) (C : Finset (Fin n)) :
    PushEmulates (ucPushProtocol π C) (ucPushProtocol φ C) :=
  (pushEmulates_iff_pushEmulatesDummy _ _).mpr (pushEmulatesDummy_of_ucEmulates h C)

end PullLiftCorollaries

/-! ### Section 3: Inline composition non-vacuity witness -/

section Witnesses

private theorem stateless_bounded_zero {sig : PortSig} (spec : CascadeSpec sig)
    (f : PortInput sig → PushOutcome sig)
    (hno : ∀ inp q m, spec.isReplyIn inp.1 = true → f inp = .emit q m → spec.isCallOut q = false) :
    (PushComponent.stateless f).IsBounded 0 ∧
      (PushComponent.stateless f).CascadeBounded spec 0 := by
  refine ⟨PushComponent.isBounded_ofPure _ _ _, fun _ _ => True, fun _ _ => trivial, ?_⟩
  rintro _ _ inp out _ _ hm
  supp_cases hm [PushComponent.stateless, PushComponent.ofPure]
  cases hr : spec.isReplyIn inp.1
  · simp
  · cases hf : f inp with
    | emit q m => simp [hno inp q m hr hf]
    | yield | halt => simp

private def echoTrueProto : PushProtocol Bool Bool Unit Bool :=
  fun _ => PushComponent.stateless fun
    | ⟨.partyQuery, b⟩ => .emit .partyReply b
    | ⟨.netQuery, ()⟩ => .emit .netReply true

private def echoUnitProto : PushProtocol Bool Bool Unit Unit :=
  fun _ => PushComponent.stateless fun
    | ⟨.partyQuery, b⟩ => .emit .partyReply b
    | ⟨.netQuery, ()⟩ => .emit .netReply ()

private def echoTrueSim : PushAdversary Unit Bool Unit Unit :=
  fun _ => PushComponent.stateless fun
    | ⟨.advQuery, ()⟩ => .emit .netQuery ()
    | ⟨.netReply, ()⟩ => .emit .advReply true

private def EchoTrueTokRel :
    ActiveToken (pushEnvSig Bool Bool Unit Bool) (pushNodeSig Bool Bool Unit Bool Unit Bool) →
    ActiveToken (pushEnvSig Bool Bool Unit Bool) (pushNodeSig Bool Bool Unit Bool Unit Unit) →
    Prop
  | .env d₁, .env d₂ => d₁ = d₂
  | .node .proto ⟨.partyQuery, b₁⟩, .node .proto ⟨.partyQuery, b₂⟩ => b₁ = b₂
  | .node .proto ⟨.netQuery, ()⟩, .node .proto ⟨.netQuery, ()⟩ => True
  | .node .adv ⟨.advQuery, ()⟩, .node .adv ⟨.advQuery, ()⟩ => True
  | .node .adv ⟨.netReply, true⟩, .node .adv ⟨.netReply, ()⟩ => True
  | _, _ => False

private theorem burstStep_pure_node {Node : Type} [DecidableEq Node]
    {eSig : PortSig} {nSig₁ nSig₂ : Node → PortSig}
    {S₁ : TypedSystem eSig nSig₁} {S₂ : TypedSystem eSig nSig₂}
    (Rel : SysCfg S₁ → SysCfg S₂ → Prop) {ts₁ : SchedulerState eSig nSig₁}
    {ts₂ : SchedulerState eSig nSig₂} {st₁ : SystemState S₁} {st₂ : SystemState S₂}
    {i : Node} {inp₁ : PortInput (nSig₁ i)} {inp₂ : PortInput (nSig₂ i)}
    {o₁ : PushOutcome (nSig₁ i)} {o₂ : PushOutcome (nSig₂ i)}
    (ho₁ : ts₁.output = none) (ho₂ : ts₂.output = none)
    (hh₁ : ts₁.halted = ∅) (hh₂ : ts₂.halted = ∅)
    (ht₁ : ts₁.token = .node i inp₁) (ht₂ : ts₂.token = .node i inp₂)
    (hs₁ : (S₁.comp i).handle inp₁ (st₁.node i) = pure (o₁, st₁.node i))
    (hs₂ : (S₂.comp i).handle inp₂ (st₂.node i) = pure (o₂, st₂.node i))
    (hRel : Rel (ts₁.stepNode S₁.wiring i o₁, st₁) (ts₂.stepNode S₂.wiring i o₂, st₂)) :
    BurstStepMatch 1 Rel (ts₁, st₁) (ts₂, st₂) :=
  BurstSim.step_of_eq le_rfl Rel
    (PMF.pure ((ts₁.stepNode S₁.wiring i o₁, st₁), (ts₂.stepNode S₂.wiring i o₂, st₂)))
    (fun _ hy => (PMF.mem_support_pure_iff ..).mp hy ▸ hRel)
    (by simp [step_node_of_not_mem_halted S₁ ho₁ ht₁ (by simp [hh₁]), hs₁,
      SystemState.updateNode, Function.update_eq_self, PMF.pure_map])
    (by simp [step_node_of_not_mem_halted S₂ ho₂ ht₂ (by simp [hh₂]), hs₂,
      SystemState.updateNode, Function.update_eq_self, PMF.pure_map])

private theorem eval_initSystem_execSystem_pure {PIn POut AIn AOut NIn NOut : Type}
    (P : PushComponent (pushProtoSig PIn POut NIn NOut))
    (A : PushComponent (pushAdvSig AIn AOut NIn NOut))
    (Z : EnvComponent (pushEnvSig PIn POut AIn AOut))
    {sA : A.State} {sP : P.State} (hA : A.init = pure sA) (hP : P.init = pure sP) :
    (initSystem (execSystem P A Z)).eval =
      Z.init.eval.map (fun e₀ => SystemState.mk (S := execSystem P A Z) e₀
        (fun i => PushRole.casesOn i sA sP)) := by
  have h : ∀ f : A.State → P.State → SystemState (execSystem P A Z),
      (A.init.eval.bind fun a => P.init.eval.map fun p => f a p) = PMF.pure (f sA sP) :=
    fun f => by rw [hA, hP, ProbComp.eval_pure, ProbComp.eval_pure, PMF.pure_bind, PMF.pure_map]
  exact (eval_initSystem_execSystem P A Z).trans
    ((congrArg Z.init.eval.bind (funext fun _ => h _)).trans (PMF.bind_pure_comp ..))

private theorem echoTrue_emulatesDummy :
    PushEmulatesDummyWithin echoTrueProto echoUnitProto 0 (fun _ _ => 0) := by
  have hS : echoTrueSim.PolyBounded 0 := fun _ => by
    rw [Polynomial.eval_zero]
    exact stateless_bounded_zero _ _ fun ⟨p, _⟩ _ _ hr hf => by
      cases p
      · cases hr
      · cases hf
        rfl
  refine ⟨echoTrueSim, hS, fun Z' _ _ κ aux fuel _ => ?_⟩
  let S₁ := execSystem (echoTrueProto κ) (pushDummyAdversary Unit Bool κ) (Z' κ)
  let S₂ := execSystem (echoUnitProto κ) (echoTrueSim κ) (Z' κ)
  let Rel : SysCfg S₁ → SysCfg S₂ → Prop := fun ⟨ts₁, st₁⟩ ⟨ts₂, st₂⟩ =>
    ts₁.output = ts₂.output ∧ ts₁.halted = ∅ ∧ ts₂.halted = ∅ ∧ st₁.env = st₂.env ∧
      (ts₁.output = none → EchoTrueTokRel ts₁.token ts₂.token)
  have hEq : (run S₁ aux fuel).eval = (run S₂ aux fuel).eval := by
    refine eval_run_burst_eq_of_one
      { Rel := Rel, output_eq := fun h => h.1, step_match := ?_ } aux fuel ?_
    · rintro ⟨ts₁, st₁⟩ ⟨ts₂, st₂⟩ ⟨hout, hh₁, hh₂, he, htok⟩ ho₁
      have ho₂ := hout.symm.trans ho₁
      have ht := htok ho₁
      rcases ht₁ : ts₁.token with d₁ | ⟨_ | _, ⟨_ | _, m₁⟩⟩ <;>
        rcases ht₂ : ts₂.token with d₂ | ⟨_ | _, ⟨_ | _, m₂⟩⟩ <;>
        simp only [ht₁, ht₂, EchoTrueTokRel] at ht
      · subst ht
        refine BurstSim.step_of_eq le_rfl Rel
          (((Z' κ).handle d₁ st₁.env).eval.map fun ⟨o, e'⟩ =>
            ((ts₁.stepEnv S₁.wiring o, { st₁ with env := e' }),
              (ts₂.stepEnv S₂.wiring o, { st₂ with env := e' })))
          (fun _ hy => ?_) (by uc_norm [step_env S₁ ho₁ ht₁])
          (by uc_norm [step_env S₂ ho₂ ht₂, he])
        supp_cases hy with ⟨⟨o, _⟩, _, rfl⟩
        rcases o with (⟨⟩ | ⟨⟩) | _ <;>
          exact ⟨by first | exact hout | rfl, hh₁, hh₂, rfl,
            fun _ => by first | rfl | trivial⟩
      · exact burstStep_pure_node Rel ho₁ ho₂ hh₁ hh₂ ht₁ ht₂ rfl rfl
          ⟨hout, hh₁, hh₂, he, fun _ => trivial⟩
      · cases m₁
        · exact ht.elim
        · exact burstStep_pure_node Rel ho₁ ho₂ hh₁ hh₂ ht₁ ht₂ rfl rfl
            ⟨hout, hh₁, hh₂, he, fun _ => rfl⟩
      · subst ht
        exact burstStep_pure_node Rel ho₁ ho₂ hh₁ hh₂ ht₁ ht₂ rfl rfl
          ⟨hout, hh₁, hh₂, he, fun _ => rfl⟩
      · exact burstStep_pure_node Rel ho₁ ho₂ hh₁ hh₂ ht₁ ht₂ rfl rfl
          ⟨hout, hh₁, hh₂, he, fun _ => trivial⟩
    · refine ⟨(Z' κ).init.eval.map fun e₀ =>
          (⟨e₀, fun i => PushRole.casesOn i () ()⟩, ⟨e₀, fun i => PushRole.casesOn i () ()⟩),
        fun _ h => ?_,
        (PMF.map_comp ..).trans (eval_initSystem_execSystem_pure _ _ _ rfl rfl).symm,
        (PMF.map_comp ..).trans (eval_initSystem_execSystem_pure _ _ _ rfl rfl).symm⟩
      rcases (PMF.mem_support_map_iff ..).mp h with ⟨_, _, rfl⟩
      exact ⟨rfl, rfl, rfl, rfl, fun _ => rfl⟩
  change Game.advantage (exec S₁ aux fuel).eval (exec S₂ aux fuel).eval ≤ 0
  rw [eval_exec, eval_exec, hEq, Game.advantage_self]

/-- Positive non-vacuity witness: `echoTrueProto` and `echoUnitProto` (distinct network output
types `Bool` vs. `Unit`) satisfy `PushEmulatesWithin` with zero error, compose under a hybrid
protocol `ρ` that negates and forwards party inputs through the subroutine, and an input-reading
`1`-bounded environment outputs `true` on `aux = [false]` in both `composePush` and
`hybridPlugSystem`. -/
private example :
    let ρ : PushHybridProtocol Bool Bool Unit Unit Bool Bool :=
      fun _ => PushComponent.stateless fun
        | ⟨.partyQuery, b⟩ => .emit .subQuery (!b)
        | ⟨.netQuery, ()⟩ => .emit .netReply ()
        | ⟨.subReply, b⟩ => .emit .partyReply b
    let Z : PushEnvironment Bool Bool (Unit ⊕ Unit) (Unit ⊕ Bool) :=
      fun _ => EnvComponent.ofPure Bool false fun d used =>
        match d, used with
        | .start aux, false => (.emit .partyQuery (aux.headD true), true)
        | .deliver ⟨.partyReply, b⟩, _ => (.decide b, true)
        | _, _ => (.decide false, true)
    PushEmulates (composePush ρ (0 : Polynomial ℕ).eval echoTrueProto)
        (composePush ρ (0 : Polynomial ℕ).eval echoUnitProto) ∧
      (pushExec (composePush ρ (0 : Polynomial ℕ).eval echoTrueProto)
        (pushDummyAdversary _ _) Z 0 [false] 5).eval = PMF.pure true ∧
      (exec (hybridPlugSystem (ρ 0) (echoTrueProto 0) (pushDummyAdversary _ _ 0) (Z 0))
        [false] 25).eval = PMF.pure true := by
  intro ρ Z
  have hρ : ρ.PolyBounded 0 := fun _ => by
    rw [Polynomial.eval_zero]
    exact stateless_bounded_zero _ _ fun ⟨p, _⟩ _ _ hr hf => by
      cases p
      · cases hr
      · cases hr
      · cases hf
        rfl
  have hZE : (Z 0).EmitBounded 1 :=
    ⟨fun k (used : Bool) => (if used then 0 else 1) ≤ k, fun _ hs => by
      supp_cases hs [Z, EnvComponent.ofPure]
      decide, fun {k used d _ _} hk hm => by
      rcases d with _ | ⟨_ | _, _⟩ | _ <;> cases used <;>
        supp_cases hm [Z, EnvComponent.ofPure] <;> simp_all⟩
  have hPlug : (exec (hybridPlugSystem (ρ 0) (echoTrueProto 0) (pushDummyAdversary _ _ 0) (Z 0))
      [false] 25).eval = PMF.pure true := by
    let Sys := hybridPlugSystem (ρ 0) (echoTrueProto 0) (pushDummyAdversary _ _ 0) (Z 0)
    let st₀ : SystemState Sys :=
      ⟨false, fun | .inl () => () | .inr (.inl .router) => ()
                  | .inr (.inl .hybrid) => () | .inr (.inr ()) => ()⟩
    change (exec Sys [false] 25).eval = PMF.pure true
    rw [eval_exec, run, ProbComp.eval_map,
      eval_runFull_of_pure_init Sys [false] 25 st₀ rfl
        (fun i => by rcases i with ⟨⟩ | ((_ | _) | ⟨⟩) <;> rfl),
      runFrom_succ_env_of_pure Sys 24 rfl rfl rfl,
      runFrom_succ_node_of_pure Sys 23 rfl rfl (Finset.notMem_empty _) rfl,
      runFrom_succ_node_of_pure Sys 22 rfl rfl (Finset.notMem_empty _) rfl,
      runFrom_succ_node_of_pure Sys 21 rfl rfl (Finset.notMem_empty _) rfl,
      runFrom_succ_env_of_pure Sys 20 rfl rfl rfl,
      runFrom_of_output_isSome Sys 20 rfl, ProbComp.eval_pure, PMF.pure_map, PMF.pure_map]
    rfl
  have hCompEq := eval_exec_hybridPlugSystem_eq_composePush ρ (0 : Polynomial ℕ).eval echoTrueProto
    (pushDummyAdversary _ _) Z (κ := 0) (m := 1) (tA := 0) (f₁ := 5) (f₂ := 25)
    hZE (by simpa using (pushDummyAdversary_polyBounded _ _ 0).2)
    (hρ 0).2 (by decide) (by simp [pushExecFuel, reactiveGlobalFuel]) [false]
  exact ⟨(echoTrue_emulatesDummy.pushEmulatesWithin.compose hρ).pushEmulates
      fun _ _ => negligible_zero, hCompEq.symm.trans hPlug, hPlug⟩

end Witnesses

end Cslib.Crypto.Protocols.UC.TypedPush
