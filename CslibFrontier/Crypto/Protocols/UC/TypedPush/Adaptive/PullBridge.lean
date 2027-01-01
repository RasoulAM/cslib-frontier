/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Adaptive
public import CslibFrontier.Crypto.Protocols.UC.AdaptiveDummyAdversary
public import CslibFrontier.Crypto.Protocols.UC.TypedPush.PullBridgeConcrete
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Languages.Probabilistic.QueryCount.Scale
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.SuppCases

/-!
# Statically Typed Pull-to-Push Bridge for Snapshot Adaptive UC

This module embeds this library's snapshot, call-bounded, fixed-`n`-party adaptive UC execution
`UC.adaptiveExec` (`CslibFrontier/Crypto/Protocols/UC/Adaptive.lean`) into the statically typed
three-role push runtime (`CslibFrontier/Crypto/Protocols/UC/TypedPush/ThreeRole.lean`,
`CslibFrontier/Crypto/Protocols/UC/TypedPush/Link.lean`), extending the static-corruption bridge
of `CslibFrontier/Crypto/Protocols/UC/TypedPush/PullBridge.lean` and
`CslibFrontier/Crypto/Protocols/UC/TypedPush/PullBridgeConcrete.lean` (advancing `#8377`).

By construction, `adaptiveTypedPushSystem mode P A Z κ` is definitionally equal (`rfl`) to
`execSystem (adaptiveProtoComp mode P κ (A.initial κ)) (adaptiveAdvComp A κ) (adaptiveEnvComp Z κ)`
over `PushRole`, reusing `pushEnvSig`, `pushAdvSig`, `pushProtoSig`, `pushWiring`, and `execSystem`
with `AdaptivePartyR` packaging the dependent reply of `UC.adaptivePartySpec`, and reusing
`ucPullBridgeFuel` (`2 * bZ * (tA + 1) + 1`) as its sufficient scheduler step budget.

## Model and scope

All definitions and theorems are original library infrastructure (no cited theorem) in the
statistical, unbounded-local-computation, call-bounded, snapshot adaptive-corruption model of
`UC.Adaptive` (motivated by [Canetti2020], §3.1.2 and §7.1–§7.2):

* **Snapshot corruption model:** `UC.AdaptiveProtocol.view` is caller-supplied and
  `UC.PartyMemory.nonErasing` records per-activation global `view` snapshots rather than enforcing
  [Canetti2020] §7.1.1's write-once storage, mandatory coin exposure, or per-party activation
  granularity (coin-recording protocols wrapped with `UC.AdaptiveProtocol.withWriteOnce` from
  `CslibFrontier/Crypto/Protocols/UC/AdaptiveStorage.lean` instantiate `P` directly).
* **Native vs. embedded quantification:** `support_runFrom_adaptiveProtoComp_mono` and
  `support_runFull_adaptiveProtoComp_corrupted` hold for *arbitrary* native `PushComponent`
  adversaries and `EnvComponent` environments wired via `execSystem`. The pull-to-push equivalence
  theorems apply strictly to embedded pull-model wrappers (`adaptiveAdvComp`, `adaptiveEnvComp`),
  which retain off-protocol fallbacks (`.yield` and `.decide false`) on unmatched `(input, state)`
  pairs, and make no PPT or Word-RAM running-time claims.

## Main definitions

* `Cslib.Crypto.Protocols.UC.TypedPush.AdaptivePartyR`, `AdaptivePartyR.ofSpec`: non-dependent
  reply wrapper for `UC.adaptivePartySpec` (`.party` and `.status`).
* `Cslib.Crypto.Protocols.UC.TypedPush.adaptiveEnvSig`, `adaptiveAdvSig`, `adaptiveProtoSig`,
  `adaptiveNodeSig`, `adaptiveWiring`: `ThreeRole` port-signature and wiring specializations.
* `Cslib.Crypto.Protocols.UC.TypedPush.AdaptiveEnvCont`, `AdaptiveAdvState`, `adaptiveEnvAction`,
  `adaptiveAdvAction`, `adaptiveEnvComp`, `adaptiveAdvComp`, `adaptiveClosedProtoComp`,
  `adaptiveProtoComp`, `adaptiveTypedPushSystem`: embedded adaptive push components and three-role
  system builder.

## Main results

* `Cslib.Crypto.Protocols.UC.TypedPush.support_runFrom_adaptiveProtoComp_mono`,
  `support_runFull_adaptiveProtoComp_corrupted`: multi-step corruption-set monotonicity, snapshot
  trace-prefix monotonicity, `.static`-mode freeze, and `.adv` wire-log provenance for arbitrary
  native adversaries and environments.
* `Cslib.Crypto.Protocols.UC.TypedPush.eval_init_adaptiveTypedPushSystem`,
  `eval_run_adaptiveTypedPushSystem_of_cost`, `eval_run_adaptiveTypedPushSystem`,
  `eval_exec_adaptiveTypedPushSystem`, `eval_run_adaptiveTypedPushSystem_none_eq_zero`,
  `eval_exec_adaptiveTypedPushSystem_of_polyBounded`, `adaptiveTypedPush_of_close`,
  `isPPT_adaptiveTypedPush`: exact output-distribution equality with `UC.adaptiveExec`, zero
  timeout mass at weighted cost `b + 1 ≤ fuel` or `ucPullBridgeFuel bZ tA ≤ fuel`, and
  computational closeness / strict-PPT output-law lifts.
* `Cslib.Crypto.Protocols.UC.TypedPush.eval_run_adaptiveTypedPushSystem_some_le`: unconditional
  sub-distribution upper bound against `UC.adaptiveExec` for every `fuel : ℕ`.
* `Cslib.Crypto.Protocols.UC.TypedPush.HasMinAdaptiveDummyStepsFor`, `HasMinAdaptiveDummySteps`,
  `eval_run_adaptiveTypedPushSystem_dummy_some_eq_zero`,
  `eval_run_adaptiveTypedPushSystem_dummy_eq_none`: exact-step timeout lower bounds under
  `UC.adaptiveDummyAdversary`.

(Unconditional all-fuel mode independence and static-bridge agreement live in
`CslibFrontier/Crypto/Protocols/UC/TypedPush/Adaptive/StaticBridge.lean`.)

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], §3.1.2 (single-token activation,
  JACM pp. 28:23–28:24) and §7.1–§7.2 (adaptive corruption background, JACM pp. 28:69–28:74).
-/

public section

namespace Cslib.Crypto.Protocols.UC.TypedPush

open Cslib.Probability

/-! ### Adaptive three-role port signatures and component embeddings -/

/-- Non-dependent reply payload carried on the `ThreeRole` party-reply port for snapshot adaptive
UC, pairing party-activation outputs with `.status` corruption-set snapshots. -/
inductive AdaptivePartyR (n : ℕ) (Out : Type) : Type
  /-- Reply to `UC.AdaptivePartyQ.party` (`none` when dropped or producing no output). -/
  | party (out : Option Out)
  /-- Reply to `UC.AdaptivePartyQ.status` returning the current set of corrupted parties. -/
  | status (corrupted : Finset (Fin n))
  deriving DecidableEq

/-- Inject a dependent `UC.adaptivePartySpec` reply into `AdaptivePartyR`. -/
@[expose] def AdaptivePartyR.ofSpec {n : ℕ} {In Out : Type} :
    (q : UC.AdaptivePartyQ n In) → UC.adaptivePartySpec n In Out q → AdaptivePartyR n Out
  | .party _ _, o => .party o
  | .status, C => .status C

/-- Environment local port signature for snapshot adaptive UC over `ThreeRole`. -/
abbrev adaptiveEnvSig (n : ℕ) (In Out AdvQ AdvR : Type) : PortSig :=
  pushEnvSig (UC.AdaptivePartyQ n In) (AdaptivePartyR n Out) AdvQ AdvR

/-- Adversary/simulator local port signature mediating `(AdvQ, AdvR)` and
`UC.AdaptiveNetQ` / `UC.AdaptiveNetR`. -/
abbrev adaptiveAdvSig (n : ℕ) (In Out NetQ NetR View AdvQ AdvR : Type) : PortSig :=
  pushAdvSig AdvQ AdvR (UC.AdaptiveNetQ n In NetQ) (UC.AdaptiveNetR Out NetR View)

/-- Adaptive-routed protocol local port signature matching `UC.adaptiveProtocolSpec`. -/
abbrev adaptiveProtoSig (n : ℕ) (In Out NetQ NetR View : Type) : PortSig :=
  pushProtoSig (UC.AdaptivePartyQ n In) (AdaptivePartyR n Out)
    (UC.AdaptiveNetQ n In NetQ) (UC.AdaptiveNetR Out NetR View)

/-- Non-environment `PushRole`-indexed port signature family for adaptive three-role runs. -/
abbrev adaptiveNodeSig (n : ℕ) (In Out NetQ NetR View AdvQ AdvR : Type) : PushRole → PortSig :=
  pushNodeSig (UC.AdaptivePartyQ n In) (AdaptivePartyR n Out) AdvQ AdvR
    (UC.AdaptiveNetQ n In NetQ) (UC.AdaptiveNetR Out NetR View)

/-- Canonical static three-role wiring for snapshot adaptive UC. -/
abbrev adaptiveWiring (n : ℕ) (In Out NetQ NetR View AdvQ AdvR : Type) :
    Wiring (adaptiveEnvSig n In Out AdvQ AdvR)
      (adaptiveNodeSig n In Out NetQ NetR View AdvQ AdvR) :=
  pushWiring (UC.AdaptivePartyQ n In) (AdaptivePartyR n Out) AdvQ AdvR
    (UC.AdaptiveNetQ n In NetQ) (UC.AdaptiveNetR Out NetR View)

/-- Saved adaptive-environment continuation awaiting a `.partyReply` or `.advReply`. -/
abbrev AdaptiveEnvCont (n : ℕ) (In Out AdvQ AdvR : Type) : Type :=
  (q : UC.AdaptivePartyQ n In ⊕ AdvQ) ×
    (UC.adaptiveExecSpec n In Out AdvQ AdvR q →
      ProbOracleComp (UC.adaptiveExecSpec n In Out AdvQ AdvR) Bool)

/-- State of the typed-push adaptive adversary wrapper `adaptiveAdvComp`: either idle holding
`sA : StateA`, or suspended waiting for a `.netReply`. -/
inductive AdaptiveAdvState (n : ℕ) (In Out NetQ NetR View AdvR StateA : Type) : Type
  /-- Ready to accept a new `.advQuery` with adversary state `sA`. -/
  | idle (sA : StateA)
  /-- Suspended waiting for `.netReply` to resume `cont`. -/
  | waiting
      (cont : UC.AdaptiveNetR Out NetR View →
        ProbOracleComp
          (UC.netSpec (UC.AdaptiveNetQ n In NetQ) (UC.AdaptiveNetR Out NetR View))
          (AdvR × StateA))

/-- Convert a `UC.CompStep` of an adaptive environment into an `EnvOutcome` and optional saved
continuation. -/
@[expose] def adaptiveEnvAction {n : ℕ} {In Out AdvQ AdvR : Type} :
    UC.CompStep (UC.adaptiveExecSpec n In Out AdvQ AdvR) Bool →
      EnvOutcome (adaptiveEnvSig n In Out AdvQ AdvR) × Option (AdaptiveEnvCont n In Out AdvQ AdvR)
  | .done b => (.decide b, none)
  | .wait (.inl pq) cont => (.emit .partyQuery pq, some ⟨.inl pq, cont⟩)
  | .wait (.inr q) cont => (.emit .advQuery q, some ⟨.inr q, cont⟩)

/-- Convert a `UC.CompStep` of an adaptive adversary into a `PushOutcome` and next
`AdaptiveAdvState`. -/
@[expose] def adaptiveAdvAction {n : ℕ} {In Out NetQ NetR View AdvQ AdvR StateA : Type} :
    UC.CompStep (UC.netSpec (UC.AdaptiveNetQ n In NetQ) (UC.AdaptiveNetR Out NetR View))
        (AdvR × StateA) →
      PushOutcome (adaptiveAdvSig n In Out NetQ NetR View AdvQ AdvR) ×
        AdaptiveAdvState n In Out NetQ NetR View AdvR StateA
  | .done (r, sA') => (.emit .advReply r, .idle sA')
  | .wait nq cont => (.emit .netQuery nq, .waiting cont)

/-- Typed-push `EnvComponent` wrapping a pull-based `UC.AdaptiveEnvironment`. Unmatched
`(delivery, state)` pairs decide `false`. -/
@[expose] def adaptiveEnvComp {n : ℕ} {In Out AdvQ AdvR : Type}
    (Z : UC.AdaptiveEnvironment n In Out AdvQ AdvR) (κ : ℕ) :
    EnvComponent (adaptiveEnvSig n In Out AdvQ AdvR) where
  State := Option (AdaptiveEnvCont n In Out AdvQ AdvR)
  init := pure none
  handle d state := match d, state with
    | .start z, _ => adaptiveEnvAction <$> UC.advance (Z κ z)
    | .deliver ⟨.partyReply, .party o⟩, some ⟨.inl (.party _ _), cont⟩ =>
      adaptiveEnvAction <$> UC.advance (cont o)
    | .deliver ⟨.partyReply, .status C⟩, some ⟨.inl .status, cont⟩ =>
      adaptiveEnvAction <$> UC.advance (cont C)
    | .deliver ⟨.advReply, r⟩, some ⟨.inr _, cont⟩ =>
      adaptiveEnvAction <$> UC.advance (cont r)
    | _, _ => pure (.decide false, state)

/-- Typed-push `PushComponent` wrapping a pull-based `UC.AdaptiveAdversary` machine at `κ`.
Unmatched `(input, state)` pairs yield control back to the environment. -/
@[expose] def adaptiveAdvComp {n : ℕ} {In Out NetQ NetR View AdvQ AdvR : Type}
    (A : UC.AdaptiveAdversary n In Out NetQ NetR View AdvQ AdvR) (κ : ℕ) :
    PushComponent (adaptiveAdvSig n In Out NetQ NetR View AdvQ AdvR) where
  State := AdaptiveAdvState n In Out NetQ NetR View AdvR (A.machine κ).State
  init := AdaptiveAdvState.idle <$> (A.machine κ).init
  handle input state := match input, state with
    | ⟨.advQuery, q⟩, .idle sA => adaptiveAdvAction <$> UC.advance (((A.machine κ).handle q).run sA)
    | ⟨.netReply, nr⟩, .waiting cont => adaptiveAdvAction <$> UC.advance (cont nr)
    | _, _ => pure (.yield, state)

/-- Typed-push `PushComponent` wrapping any closed `Machine` exporting
`UC.adaptiveProtocolSpec`. -/
@[expose] def adaptiveClosedProtoComp {n : ℕ} {In Out NetQ NetR View : Type}
    (M : Machine OracleSpec.empty (UC.adaptiveProtocolSpec n In Out NetQ NetR View)) :
    PushComponent (adaptiveProtoSig n In Out NetQ NetR View) where
  State := M.State
  init := M.init
  handle input s := match input with
    | ⟨.partyQuery, pq⟩ => do
      let y ← Machine.closeProgram ((M.handle (.inl pq)).run s)
      return (.emit .partyReply (AdaptivePartyR.ofSpec pq y.1), y.2)
    | ⟨.netQuery, nq⟩ => do
      let y ← Machine.closeProgram ((M.handle (.inr nq)).run s)
      return (.emit .netReply y.1, y.2)

/-- Typed-push `PushComponent` wrapping `UC.adaptiveRouter mode P κ C₀`. -/
@[expose] def adaptiveProtoComp {n : ℕ} {In Out NetQ NetR View : Type}
    (mode : UC.CorruptionMode) (P : UC.AdaptiveProtocol n In Out NetQ NetR View)
    (κ : ℕ) (C₀ : Finset (Fin n)) :
    PushComponent (adaptiveProtoSig n In Out NetQ NetR View) :=
  adaptiveClosedProtoComp (UC.adaptiveRouter mode P κ C₀)

/-- Complete statically typed three-role push system embedding `UC.adaptiveExec mode P A Z κ`. -/
@[expose] def adaptiveTypedPushSystem {n : ℕ} {In Out NetQ NetR View AdvQ AdvR : Type}
    (mode : UC.CorruptionMode) (P : UC.AdaptiveProtocol n In Out NetQ NetR View)
    (A : UC.AdaptiveAdversary n In Out NetQ NetR View AdvQ AdvR)
    (Z : UC.AdaptiveEnvironment n In Out AdvQ AdvR) (κ : ℕ) :
    TypedSystem (adaptiveEnvSig n In Out AdvQ AdvR)
      (adaptiveNodeSig n In Out NetQ NetR View AdvQ AdvR) :=
  execSystem (adaptiveProtoComp mode P κ (A.initial κ)) (adaptiveAdvComp A κ) (adaptiveEnvComp Z κ)

/-! ### Corruption-set evolution -/

section CorruptionEvolution

variable {n : ℕ} {In Out NetQ NetR View AdvQ AdvR : Type}

/-- Single-step corruption-set and snapshot-trace evolution for `adaptiveProtoComp`. -/
theorem support_adaptiveProtoComp_handle
    (mode : UC.CorruptionMode) (P : UC.AdaptiveProtocol n In Out NetQ NetR View)
    (κ : ℕ) (C₀ : Finset (Fin n))
    (inp : PortInput (adaptiveProtoSig n In Out NetQ NetR View))
    (rs : UC.AdaptiveRouterState (P.machine κ).State View n)
    {out : PushOutcome (adaptiveProtoSig n In Out NetQ NetR View)}
    {rs' : UC.AdaptiveRouterState (P.machine κ).State View n}
    (hmem : (out, rs') ∈ ((adaptiveProtoComp mode P κ C₀).handle inp rs).eval.support) :
    rs.corrupted ⊆ rs'.corrupted ∧
      (∀ j, rs.trace j <+: rs'.trace j) ∧
      (∀ i ∈ rs'.corrupted, i ∈ rs.corrupted ∨
        (mode = .adaptive ∧ inp = ⟨.netQuery, .corrupt i⟩)) := by
  let ok (t : UC.AdaptiveRouterState (P.machine κ).State View n) :=
    rs.corrupted ⊆ t.corrupted ∧ (∀ j, rs.trace j <+: t.trace j) ∧
      ∀ i ∈ t.corrupted, i ∈ rs.corrupted ∨ (mode = .adaptive ∧ inp = ⟨.netQuery, .corrupt i⟩)
  have hsame : ok rs := ⟨Finset.Subset.refl _, fun _ => List.prefix_rfl, fun _ hi => Or.inl hi⟩
  have hbind : ∀ {α β : Type} (c : ProbOracleComp OracleSpec.empty (α × (P.machine κ).State))
      (g : α → β) (f : β → PushOutcome (adaptiveProtoSig n In Out NetQ NetR View)),
      (out, rs') ∈ (Machine.closeProgram (c >>= fun a =>
        pure (g a.1, P.recordSnapshot κ a.2 rs.corrupted rs.trace)) >>=
        fun y => pure (f y.1, y.2)).eval.support → ok rs' := by
    intro α β c g f hm
    simp only [Machine.closeProgram_bind, Machine.closeProgram_pure, bind_assoc, pure_bind,
      ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff] at hm
    rcases hm with ⟨⟨_, s'⟩, _, hp⟩
    rw [PMF.mem_support_pure_iff, Prod.mk.injEq] at hp
    exact hp.2 ▸ ⟨Finset.Subset.refl _, fun _ => List.prefix_append _ _, fun _ hi => Or.inl hi⟩
  rcases inp with ⟨p, q⟩
  cases p <;> dsimp only [adaptiveProtoComp, adaptiveClosedProtoComp] at hmem
  · rcases q with ⟨i, x⟩ | _
    · dsimp only [UC.adaptiveRouter, StateT.run] at hmem
      split_ifs at hmem
      · supp_cases hmem [Machine.closeProgram_pure]
        exact hsame
      · exact hbind ((P.machine κ).handle (.inl (i, x)) rs.inner) id
          (fun y => .emit .partyReply (AdaptivePartyR.ofSpec (.party i x) y)) hmem
    · supp_cases hmem [UC.adaptiveRouter, StateT.run, Machine.closeProgram_pure]
      exact hsame
  · rcases q with ⟨i, x⟩ | i | nq
    · dsimp only [UC.adaptiveRouter, StateT.run] at hmem
      split_ifs at hmem
      · exact hbind ((P.machine κ).handle (.inl (i, x)) rs.inner) UC.AdaptiveNetR.party
          (fun y => .emit .netReply y) hmem
      · supp_cases hmem [Machine.closeProgram_pure]
        exact hsame
    · cases mode <;> dsimp only [UC.adaptiveRouter, StateT.run] at hmem
      · split_ifs at hmem <;> supp_cases hmem [Machine.closeProgram_pure] <;> exact hsame
      · supp_cases hmem [Machine.closeProgram_pure]
        by_cases hi : i ∈ rs.corrupted
        · simpa only [ok, hi, ↓reduceIte] using hsame
        · rw [ite_eq_right hi]
          exact ⟨Finset.subset_insert i _, fun _ => List.prefix_rfl, fun _ hj =>
            (Finset.mem_insert.mp hj).elim (fun h => Or.inr ⟨rfl, h ▸ rfl⟩) Or.inl⟩
    · exact hbind ((P.machine κ).handle (.inr nq) rs.inner) UC.AdaptiveNetR.net
        (fun y => .emit .netReply y) hmem

private theorem support_step_adaptiveProtoComp
    (mode : UC.CorruptionMode) (P : UC.AdaptiveProtocol n In Out NetQ NetR View)
    (κ : ℕ) (C₀ : Finset (Fin n))
    (A : PushComponent (adaptiveAdvSig n In Out NetQ NetR View AdvQ AdvR))
    (Z : EnvComponent (adaptiveEnvSig n In Out AdvQ AdvR))
    {ts ts' : SchedulerState (adaptiveEnvSig n In Out AdvQ AdvR)
      (adaptiveNodeSig n In Out NetQ NetR View AdvQ AdvR)}
    {st st' : SystemState (execSystem (adaptiveProtoComp mode P κ C₀) A Z)}
    (hmem : (ts', st') ∈
      (step (execSystem (adaptiveProtoComp mode P κ C₀) A Z) ts st).eval.support) :
    ts.wireLog <+: ts'.wireLog ∧
      (st.node .proto).corrupted ⊆ (st'.node .proto).corrupted ∧
      (∀ j, (st.node .proto).trace j <+: (st'.node .proto).trace j) ∧
      (∀ i ∈ (st'.node .proto).corrupted, i ∈ (st.node .proto).corrupted ∨
        (mode = .adaptive ∧ ts.token = .node .proto ⟨.netQuery, .corrupt i⟩)) := by
  have hkeep : ∀ {w} {Q : Fin n → Prop}, ts.wireLog <+: w →
      ts.wireLog <+: w ∧ (st.node .proto).corrupted ⊆ (st.node .proto).corrupted ∧
      (∀ j, (st.node .proto).trace j <+: (st.node .proto).trace j) ∧
      ∀ i ∈ (st.node .proto).corrupted, i ∈ (st.node .proto).corrupted ∨ Q i := fun hw =>
    ⟨hw, Finset.Subset.refl _, fun _ => List.prefix_rfl, fun _ hi => Or.inl hi⟩
  cases ho : ts.output with
  | some _ =>
    supp_cases hmem [step, ho]
    exact hkeep List.prefix_rfl
  | none =>
    cases ht : ts.token with
    | env d =>
      supp_cases hmem [step, ho, ht] with ⟨⟨out, _⟩, _, rfl, rfl⟩
      exact hkeep (ts.wireLog_prefix_stepEnv _ out)
    | node r inp =>
      by_cases hh : r ∈ ts.halted
      · supp_cases hmem [step, ho, ht, hh, ↓reduceIte]
        exact hkeep List.prefix_rfl
      · supp_cases hmem [step, ho, ht, hh, ↓reduceIte] with ⟨⟨out, s'⟩, hs, rfl, rfl⟩
        cases r with
        | adv =>
          simpa only [SystemState.updateNode_node_ne st (by decide : PushRole.proto ≠ .adv)] using
            hkeep (ts.wireLog_prefix_stepNode _ .adv out)
        | proto =>
          obtain ⟨hsub, htr, hnew⟩ := support_adaptiveProtoComp_handle mode P κ C₀ inp _ hs
          simp only [SystemState.updateNode_node_self]
          refine ⟨ts.wireLog_prefix_stepNode _ .proto out, hsub, htr, fun i hi => ?_⟩
          exact (hnew i hi).imp_right fun ⟨hm, hinp⟩ => ⟨hm, hinp ▸ rfl⟩

/-- **Multi-step corruption-set and snapshot-trace monotonicity**: for *arbitrary* native push
adversaries `A` and environments `Z`, every `runFrom` execution of
`execSystem (adaptiveProtoComp mode P κ C₀) A Z` only enlarges `corrupted`, only appends to each
party's snapshot `trace`, and keeps `corrupted` completely unchanged when `mode = .static`. -/
theorem support_runFrom_adaptiveProtoComp_mono
    (mode : UC.CorruptionMode) (P : UC.AdaptiveProtocol n In Out NetQ NetR View)
    (κ : ℕ) (C₀ : Finset (Fin n))
    (A : PushComponent (adaptiveAdvSig n In Out NetQ NetR View AdvQ AdvR))
    (Z : EnvComponent (adaptiveEnvSig n In Out AdvQ AdvR))
    (fuel : ℕ)
    {ts ts' : SchedulerState (adaptiveEnvSig n In Out AdvQ AdvR)
      (adaptiveNodeSig n In Out NetQ NetR View AdvQ AdvR)}
    {st st' : SystemState (execSystem (adaptiveProtoComp mode P κ C₀) A Z)}
    (hmem : (ts', st') ∈
      (runFrom (execSystem (adaptiveProtoComp mode P κ C₀) A Z) fuel ts st).eval.support) :
    (st.node .proto).corrupted ⊆ (st'.node .proto).corrupted ∧
      (∀ j, (st.node .proto).trace j <+: (st'.node .proto).trace j) ∧
      (mode = .static → (st'.node .proto).corrupted = (st.node .proto).corrupted) := by
  induction fuel generalizing ts st with
  | zero =>
    supp_cases hmem [runFrom_zero]
    exact ⟨Finset.Subset.refl _, fun _ => List.prefix_rfl, fun _ => rfl⟩
  | succ fuel ih =>
    rw [runFrom_succ] at hmem
    supp_cases hmem with ⟨⟨ts₁, st₁⟩, h₁, h₂⟩
    obtain ⟨_, hsub₁, htr₁, hnew₁⟩ := support_step_adaptiveProtoComp mode P κ C₀ A Z h₁
    obtain ⟨hsub₂, htr₂, hstat₂⟩ := ih h₂
    refine ⟨hsub₁.trans hsub₂, fun j => (htr₁ j).trans (htr₂ j), fun hm => ?_⟩
    refine (hstat₂ hm).trans (Finset.Subset.antisymm (fun i hi => ?_) hsub₁)
    exact (hnew₁ i hi).resolve_right fun ⟨ha, _⟩ => by cases hm.symm.trans ha

/-- **Reachable corruption-set evolution and adversary wire-log provenance**: for *arbitrary* native
push adversaries `A` and environments `Z`, every reachable configuration of
`runFull (execSystem (adaptiveProtoComp mode P κ C₀) A Z) aux fuel` contains `C₀`, freezes at `C₀`
in `.static` mode, and in `.adaptive` mode contains a party `i ∉ C₀` only if `.adv` previously
emitted `TraceEntry.fromNode .adv .netQuery (.corrupt i)` in `ts.wireLog`. -/
theorem support_runFull_adaptiveProtoComp_corrupted
    (mode : UC.CorruptionMode) (P : UC.AdaptiveProtocol n In Out NetQ NetR View)
    (κ : ℕ) (C₀ : Finset (Fin n))
    (A : PushComponent (adaptiveAdvSig n In Out NetQ NetR View AdvQ AdvR))
    (Z : EnvComponent (adaptiveEnvSig n In Out AdvQ AdvR))
    (aux : List Bool) (fuel : ℕ)
    {ts : SchedulerState (adaptiveEnvSig n In Out AdvQ AdvR)
      (adaptiveNodeSig n In Out NetQ NetR View AdvQ AdvR)}
    {st : SystemState (execSystem (adaptiveProtoComp mode P κ C₀) A Z)}
    (hmem : (ts, st) ∈
      (runFull (execSystem (adaptiveProtoComp mode P κ C₀) A Z) aux fuel).eval.support) :
    C₀ ⊆ (st.node .proto).corrupted ∧
      (mode = .static → (st.node .proto).corrupted = C₀) ∧
      (∀ i ∈ (st.node .proto).corrupted,
        i ∈ C₀ ∨ TraceEntry.fromNode .adv PushAdvOut.netQuery
          (UC.AdaptiveNetQ.corrupt i) ∈ ts.wireLog) := by
  let S := execSystem (adaptiveProtoComp mode P κ C₀) A Z
  induction fuel generalizing ts st with
  | zero =>
    rw [eval_runFull, eval_initSystem_execSystem] at hmem
    simp only [runFrom_zero, ProbComp.eval_pure, PMF.mem_support_bind_iff,
      PMF.mem_support_map_iff, PMF.mem_support_pure_iff, Prod.mk.injEq] at hmem
    rcases hmem with ⟨_, ⟨_, _, _, _, rs, hrs, rfl⟩, _, rfl⟩
    supp_cases hrs [adaptiveProtoComp, adaptiveClosedProtoComp, UC.adaptiveRouter] with ⟨_, _, rfl⟩
    exact ⟨Finset.Subset.refl _, fun _ => rfl, fun _ hi => Or.inl hi⟩
  | succ fuel ih =>
    have hsplit : runFull S aux (fuel + 1) =
        (runFull S aux fuel >>= fun x => step S x.1 x.2) := by
      simp only [runFull_eq, runFrom_add, bind_assoc]
      refine bind_congr fun _ => bind_congr fun x => ?_
      rw [runFrom_succ S 0]
      simp only [runFrom_zero, Prod.mk.eta, bind_pure]
    change (ts, st) ∈ (runFull S aux (fuel + 1)).eval.support at hmem
    rw [hsplit] at hmem
    supp_cases hmem with ⟨⟨ts₁, st₁⟩, h₁, h₂⟩
    obtain ⟨hC₁, hstat₁, hprov₁⟩ := ih h₁
    obtain ⟨hw, hsub, _, hnew⟩ := support_step_adaptiveProtoComp mode P κ C₀ A Z h₂
    refine ⟨hC₁.trans hsub, fun hm => ?_, fun i hi => ?_⟩
    · refine Finset.Subset.antisymm (fun i hi => ?_) (hC₁.trans hsub)
      have hi₁ := (hnew i hi).resolve_right fun ⟨ha, _⟩ => by cases hm.symm.trans ha
      exact hstat₁ hm ▸ hi₁
    · rcases hnew i hi with hi₁ | ⟨_, htok⟩
      · exact (hprov₁ i hi₁).imp_right fun h => hw.subset h
      · have hlast := support_pushWiring_proto_netQuery_from_adv S rfl aux fuel (.corrupt i) h₁ htok
        exact Or.inr (hw.subset (List.mem_of_getLast? hlast))

end CorruptionEvolution

/-! ### Pull-to-push distribution equivalence -/

section BridgeProof

variable {n : ℕ} {In Out NetQ NetR View AdvQ AdvR : Type}
  (mode : UC.CorruptionMode) (P : UC.AdaptiveProtocol n In Out NetQ NetR View)
  (A : UC.AdaptiveAdversary n In Out NetQ NetR View AdvQ AdvR)
  (Z : UC.AdaptiveEnvironment n In Out AdvQ AdvR) (κ : ℕ)

private abbrev AdaptSched (n : ℕ) (In Out NetQ NetR View AdvQ AdvR : Type) : Type :=
  SchedulerState (adaptiveEnvSig n In Out AdvQ AdvR)
    (adaptiveNodeSig n In Out NetQ NetR View AdvQ AdvR)

private abbrev adaptSysState
    (sE : Option (AdaptiveEnvCont n In Out AdvQ AdvR))
    (sA : AdaptiveAdvState n In Out NetQ NetR View AdvR (A.machine κ).State)
    (sP : UC.AdaptiveRouterState (P.machine κ).State View n) :
    SystemState (adaptiveTypedPushSystem mode P A Z κ) where
  env := sE
  node i := PushRole.casesOn i sA sP

private theorem adaptSysState_updAdv
    (sE : Option (AdaptiveEnvCont n In Out AdvQ AdvR))
    (sA sA' : AdaptiveAdvState n In Out NetQ NetR View AdvR (A.machine κ).State)
    (sP : UC.AdaptiveRouterState (P.machine κ).State View n) :
    (adaptSysState mode P A Z κ sE sA sP).updateNode .adv sA' =
      adaptSysState mode P A Z κ sE sA' sP :=
  congrArg (SystemState.mk (S := adaptiveTypedPushSystem mode P A Z κ) sE)
    (funext fun | .adv => rfl | .proto => rfl)

private theorem adaptSysState_updProto
    (sE : Option (AdaptiveEnvCont n In Out AdvQ AdvR))
    (sA : AdaptiveAdvState n In Out NetQ NetR View AdvR (A.machine κ).State)
    (sP : UC.AdaptiveRouterState (P.machine κ).State View n)
    (sP' : (UC.adaptiveRouter mode P κ (A.initial κ)).State) :
    (adaptSysState mode P A Z κ sE sA sP).updateNode .proto sP' =
      adaptSysState mode P A Z κ sE sA sP' :=
  congrArg (SystemState.mk (S := adaptiveTypedPushSystem mode P A Z κ) sE)
    (funext fun | .adv => rfl | .proto => rfl)

private theorem adaptiveEnvComp_handle_ofSpec (pq : UC.AdaptivePartyQ n In)
    (r : UC.adaptivePartySpec n In Out pq)
    (cont : UC.adaptivePartySpec n In Out pq →
      ProbOracleComp (UC.adaptiveExecSpec n In Out AdvQ AdvR) Bool) :
    (adaptiveEnvComp Z κ).handle (.deliver ⟨.partyReply, AdaptivePartyR.ofSpec pq r⟩)
        (some ⟨.inl pq, cont⟩) =
      adaptiveEnvAction <$> UC.advance (cont r) := by
  cases pq <;> rfl

private theorem adaptProto_handle_party (pq : UC.AdaptivePartyQ n In)
    (sP : UC.AdaptiveRouterState (P.machine κ).State View n) :
    ((adaptiveTypedPushSystem mode P A Z κ).comp .proto).handle ⟨.partyQuery, pq⟩ sP =
      (fun y => (PushOutcome.emit PushProtoOut.partyReply
        (AdaptivePartyR.ofSpec pq y.1), y.2)) <$>
        Machine.closeProgram
          (((UC.adaptiveRouter mode P κ (A.initial κ)).handle (.inl pq)).run sP) := by
  simp only [adaptiveTypedPushSystem, execSystem, adaptiveProtoComp,
    adaptiveClosedProtoComp, bind_pure_comp]

private theorem adaptProto_handle_net (nq : UC.AdaptiveNetQ n In NetQ)
    (sP : UC.AdaptiveRouterState (P.machine κ).State View n) :
    ((adaptiveTypedPushSystem mode P A Z κ).comp .proto).handle ⟨.netQuery, nq⟩ sP =
      (fun y => (PushOutcome.emit PushProtoOut.netReply y.1, y.2)) <$>
        Machine.closeProgram
          (((UC.adaptiveRouter mode P κ (A.initial κ)).handle (.inr nq)).run sP) := by
  simp only [adaptiveTypedPushSystem, execSystem, adaptiveProtoComp,
    adaptiveClosedProtoComp, bind_pure_comp]

private theorem adaptiveExecMachine_runFrom_inl {α : Type} (pq : UC.AdaptivePartyQ n In)
    (cont : UC.adaptivePartySpec n In Out pq →
      ProbOracleComp (UC.adaptiveExecSpec n In Out AdvQ AdvR) α)
    (sA : (A.machine κ).State) (sP : UC.AdaptiveRouterState (P.machine κ).State View n) :
    (UC.adaptiveExecMachine mode P A κ).runFrom
        (PFunctor.FreeM.bind (OracleComp.query (Sum.inr (Sum.inl pq))) cont) (sA, sP) =
      ((UC.adaptiveRouter mode P κ (A.initial κ)).handle (Sum.inl pq)).run sP >>= fun y =>
        (UC.adaptiveExecMachine mode P A κ).runFrom (cont y.1) (sA, y.2) := by
  rw [PFunctor.FreeM.bind_eq_bind]
  change (UC.adaptiveExecMachine mode P A κ).runFrom
    (ProbOracleComp.query (Sum.inl pq) >>= cont) (sA, sP) = _
  uc_norm [UC.adaptiveExecMachine, UC.liftAdaptiveAdversary, Machine.comp, Machine.liftRight,
    StateT.lift, StateT.run, Equiv.prodAssoc_apply]

private theorem adaptiveExecMachine_runFrom_inr {α : Type} (q : AdvQ)
    (cont : AdvR → ProbOracleComp (UC.adaptiveExecSpec n In Out AdvQ AdvR) α)
    (sA : (A.machine κ).State) (sP : UC.AdaptiveRouterState (P.machine κ).State View n) :
    (UC.adaptiveExecMachine mode P A κ).runFrom
        (PFunctor.FreeM.bind (OracleComp.query (Sum.inr (Sum.inr q))) cont) (sA, sP) =
      (UC.adaptiveRouter mode P κ (A.initial κ)).runFrom
          (UC.liftAdaptiveNet (((A.machine κ).handle q).run sA)) sP >>=
        fun ((r, sA'), sP') => (UC.adaptiveExecMachine mode P A κ).runFrom (cont r) (sA', sP') := by
  rw [PFunctor.FreeM.bind_eq_bind]
  change (UC.adaptiveExecMachine mode P A κ).runFrom
    (ProbOracleComp.query (Sum.inr q) >>= cont) (sA, sP) = _
  uc_norm [UC.adaptiveExecMachine, UC.liftAdaptiveAdversary, Machine.comp, Machine.liftRight,
    StateT.run, Equiv.prodAssoc_apply]

private theorem eval_adaptiveExec_eq_bind (z : List Bool) :
    (UC.adaptiveExec mode P A Z κ z).eval =
      (A.machine κ).init.eval.bind fun sA =>
        (UC.adaptiveRouter mode P κ (A.initial κ)).init.eval.bind fun sP =>
          (Prod.fst <$> Machine.closeProgram
            ((UC.adaptiveExecMachine mode P A κ).runFrom (Z κ z) (sA, sP))).eval := by
  have hinit : (UC.adaptiveExecMachine mode P A κ).init.eval =
      (A.machine κ).init.eval.bind fun sA =>
        (UC.adaptiveRouter mode P κ (A.initial κ)).init.eval.map fun sP => (sA, sP) := by
    change (do
      let sP ← (UC.adaptiveRouter mode P κ (A.initial κ)).init
      let sA ← (A.machine κ).init
      return (sA, sP)).eval = _
    simp only [ProbComp.eval_bind, ProbComp.eval_pure]
    exact PMF.bind_comm _ _ _
  change (Machine.closeProgram (ProbOracleComp.sample (UC.adaptiveExecMachine mode P A κ).init >>=
    fun x => Prod.fst <$> (UC.adaptiveExecMachine mode P A κ).runFrom (Z κ z) x)).eval = _
  uc_norm [hinit]

private noncomputable def runAdaptEnv (f : ℕ)
    (ts : AdaptSched n In Out NetQ NetR View AdvQ AdvR)
    (st : SystemState (adaptiveTypedPushSystem mode P A Z κ))
    (prog : ProbOracleComp (UC.adaptiveExecSpec n In Out AdvQ AdvR) Bool) :
    ProbComp (Option Bool) :=
  (fun x => x.1.output) <$>
    ((adaptiveEnvAction <$> UC.advance prog) >>= fun x =>
      runFrom (adaptiveTypedPushSystem mode P A Z κ) f
        (ts.stepEnv (adaptiveWiring n In Out NetQ NetR View AdvQ AdvR) x.1) { st with env := x.2 })

private noncomputable def runAdaptAdv (f : ℕ)
    (ts : AdaptSched n In Out NetQ NetR View AdvQ AdvR)
    (st : SystemState (adaptiveTypedPushSystem mode P A Z κ))
    (sub : ProbOracleComp (UC.netSpec (UC.AdaptiveNetQ n In NetQ) (UC.AdaptiveNetR Out NetR View))
      (AdvR × (A.machine κ).State)) : ProbComp (Option Bool) :=
  (fun x => x.1.output) <$>
    ((adaptiveAdvAction <$> UC.advance sub) >>= fun x =>
      runFrom (adaptiveTypedPushSystem mode P A Z κ) f
        (ts.stepNode (adaptiveWiring n In Out NetQ NetR View AdvQ AdvR) .adv x.1)
        (st.updateNode .adv x.2))

private theorem runAdaptEnv_sample (f : ℕ) (ts : AdaptSched n In Out NetQ NetR View AdvQ AdvR)
    (st : SystemState (adaptiveTypedPushSystem mode P A Z κ)) (k : ℕ)
    (cont : Fin (k + 1) → ProbOracleComp (UC.adaptiveExecSpec n In Out AdvQ AdvR) Bool) :
    runAdaptEnv mode P A Z κ f ts st (PFunctor.FreeM.bind (OracleComp.query (Sum.inl k)) cont) =
      ProbComp.unifFin k >>= fun a => runAdaptEnv mode P A Z κ f ts st (cont a) := by
  simp only [runAdaptEnv, map_bind]
  rfl

private theorem runAdaptAdv_sample (f : ℕ) (ts : AdaptSched n In Out NetQ NetR View AdvQ AdvR)
    (st : SystemState (adaptiveTypedPushSystem mode P A Z κ)) (k : ℕ)
    (cont : Fin (k + 1) →
      ProbOracleComp (UC.netSpec (UC.AdaptiveNetQ n In NetQ) (UC.AdaptiveNetR Out NetR View))
        (AdvR × (A.machine κ).State)) :
    runAdaptAdv mode P A Z κ f ts st (PFunctor.FreeM.bind (OracleComp.query (Sum.inl k)) cont) =
      ProbComp.unifFin k >>= fun a => runAdaptAdv mode P A Z κ f ts st (cont a) := by
  simp only [runAdaptAdv, map_bind]
  rfl

private theorem runAdapt_proto_step {α : Type} (f : ℕ)
    (ts : AdaptSched n In Out NetQ NetR View AdvQ AdvR)
    (sE : Option (AdaptiveEnvCont n In Out AdvQ AdvR))
    (sA : AdaptiveAdvState n In Out NetQ NetR View AdvR (A.machine κ).State)
    (sP : UC.AdaptiveRouterState (P.machine κ).State View n)
    (inp : PortInput (adaptiveProtoSig n In Out NetQ NetR View))
    (p : PushProtoOut) (mk : α → (adaptiveProtoSig n In Out NetQ NetR View).outMsg p)
    (m : ProbComp (α × (UC.adaptiveRouter mode P κ (A.initial κ)).State))
    (ho : ts.output = none) (ht : ts.token = .node .proto inp) (hh : .proto ∉ ts.halted)
    (hH : ((adaptiveTypedPushSystem mode P A Z κ).comp .proto).handle inp sP =
      (fun y => (PushOutcome.emit p (mk y.1), y.2)) <$> m) :
    (fun x => x.1.output) <$> runFrom (adaptiveTypedPushSystem mode P A Z κ) (f + 1) ts
        (adaptSysState mode P A Z κ sE sA sP) =
      m >>= fun y => (fun x => x.1.output) <$>
        runFrom (adaptiveTypedPushSystem mode P A Z κ) f
          (ts.stepNode (adaptiveWiring n In Out NetQ NetR View AdvQ AdvR) .proto
            (.emit p (mk y.1)))
          (adaptSysState mode P A Z κ sE sA y.2) := by
  rw [runFrom_succ_node (adaptiveTypedPushSystem mode P A Z κ) f ho ht hh,
    show (adaptSysState mode P A Z κ sE sA sP).node .proto = sP from rfl, hH]
  refine (congrArg (Functor.map (SchedulerState.output ∘ Prod.fst)) (bind_map_left ..)).trans ?_
  rw [map_bind]
  refine bind_congr fun ⟨_, sP'⟩ => ?_
  rw [adaptSysState_updProto mode P A Z κ sE sA sP sP']
  rfl

private theorem runAdaptAdv_eq
    (sub : ProbOracleComp (UC.netSpec (UC.AdaptiveNetQ n In NetQ) (UC.AdaptiveNetR Out NetR View))
      (AdvR × (A.machine κ).State))
    {bA rem : ℕ} (hsub : ProbOracleComp.IsQueryBounded sub bA)
    (cont : AdvR → ProbOracleComp (UC.adaptiveExecSpec n In Out AdvQ AdvR) Bool)
    (houter : ∀ r f ts sE sA sP, ts.output = none → ts.halted = ∅ → rem ≤ f →
      runAdaptEnv mode P A Z κ f ts (adaptSysState mode P A Z κ sE (.idle sA) sP) (cont r) =
        (some ∘ Prod.fst) <$>
          Machine.closeProgram ((UC.adaptiveExecMachine mode P A κ).runFrom (cont r) (sA, sP)))
    {q : AdvQ} {f : ℕ} {ts : AdaptSched n In Out NetQ NetR View AdvQ AdvR}
    {s₁ : AdaptiveAdvState n In Out NetQ NetR View AdvR (A.machine κ).State}
    {sP : UC.AdaptiveRouterState (P.machine κ).State View n}
    (ho : ts.output = none) (hh : ts.halted = ∅) (hf : 2 * bA + 1 + rem ≤ f) :
    runAdaptAdv mode P A Z κ f ts (adaptSysState mode P A Z κ (some ⟨.inr q, cont⟩) s₁ sP) sub =
      (some ∘ Prod.fst) <$>
        (Machine.closeProgram ((UC.adaptiveRouter mode P κ (A.initial κ)).runFrom
            (UC.liftAdaptiveNet sub) sP) >>= fun ((r, sA'), sP') =>
          Machine.closeProgram ((UC.adaptiveExecMachine mode P A κ).runFrom
            (cont r) (sA', sP'))) := by
  let S := adaptiveTypedPushSystem mode P A Z κ
  let W := adaptiveWiring n In Out NetQ NetR View AdvQ AdvR
  let R := UC.adaptiveRouter mode P κ (A.initial κ)
  induction sub using OracleComp.induction generalizing bA f ts s₁ sP with
  | pure res =>
    rcases res with ⟨r, sA'⟩
    obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
    uc_norm [UC.liftAdaptiveNet, runAdaptAdv, UC.advance_pure, adaptiveAdvAction,
      adaptSysState_updAdv]
    rw [runFrom_succ_env S f' (ts := ts.stepNode W .adv (.emit .advReply r))
      (d := .deliver ⟨.advReply, r⟩) ho rfl]
    exact houter r f' _ (some ⟨.inr q, cont⟩) sA' sP ho hh (by omega)
  | query_bind u kA ih =>
    obtain ⟨hle, hkA⟩ := OracleComp.IsCostBounded.liftBind_iff.mp hsub
    rcases u with k | nq
    · rw [runAdaptAdv_sample, show R.runFrom (UC.liftAdaptiveNet _) sP = _ from
        UC.liftRight_runFrom_sample (UC.adaptivePartySpec n In Out) R k kA sP,
        Machine.closeProgram_bind, Machine.closeProgram_sample, bind_assoc, map_bind]
      exact bind_congr fun a => ih a (hkA a) ho hh hf
    · simp only [Sum.elim_inr] at hle hkA
      obtain ⟨b', rfl⟩ : ∃ b', bA = b' + 1 := ⟨bA - 1, by omega⟩
      simp only [Nat.add_sub_cancel] at hkA
      obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 + 1 := ⟨f - 2, by omega⟩
      rw [runAdaptAdv, UC.advance_query]
      simp only [map_pure, pure_bind, adaptiveAdvAction, adaptSysState_updAdv]
      refine (runAdapt_proto_step mode P A Z κ (f' + 1) (ts.stepNode W .adv (.emit .netQuery nq))
        _ _ sP _ .netReply (fun x => x) _ ho rfl (by simp [hh])
        (adaptProto_handle_net mode P A Z κ nq sP)).trans ?_
      rw [show R.runFrom (UC.liftAdaptiveNet _) sP = _ from
        UC.liftRight_runFrom_query (UC.adaptivePartySpec n In Out) R nq kA sP,
        Machine.closeProgram_bind, bind_assoc, map_bind]
      refine bind_congr fun ⟨nr, sP'⟩ => ?_
      rw [runFrom_succ_node S f' (ts := (ts.stepNode W .adv (.emit .netQuery nq)).stepNode W .proto
        (.emit .netReply nr)) (i := .adv) (input := ⟨.netReply, nr⟩) ho rfl (by simp [hh])]
      exact ih nr (hkA nr) ho (by simp [hh]) (by omega)

private theorem runAdaptEnv_eq
    (prog : ProbOracleComp (UC.adaptiveExecSpec n In Out AdvQ AdvR) Bool)
    {b tA : ℕ}
    (hprog : OracleComp.IsCostBounded
      (Sum.elim (fun _ => 0) (Sum.elim (fun _ => 2) (fun _ => 2 * (tA + 1)))) prog b)
    (hA : ∀ q s, ProbOracleComp.IsQueryBounded (((A.machine κ).handle q).run s) tA)
    {f : ℕ} {ts : AdaptSched n In Out NetQ NetR View AdvQ AdvR}
    {sE : Option (AdaptiveEnvCont n In Out AdvQ AdvR)} {sA : (A.machine κ).State}
    {sP : UC.AdaptiveRouterState (P.machine κ).State View n}
    (ho : ts.output = none) (hh : ts.halted = ∅) (hf : b ≤ f) :
    runAdaptEnv mode P A Z κ f ts (adaptSysState mode P A Z κ sE (.idle sA) sP) prog =
      (some ∘ Prod.fst) <$>
        Machine.closeProgram ((UC.adaptiveExecMachine mode P A κ).runFrom prog (sA, sP)) := by
  let S := adaptiveTypedPushSystem mode P A Z κ
  let W := adaptiveWiring n In Out NetQ NetR View AdvQ AdvR
  induction prog using OracleComp.induction generalizing b f ts sE sA sP with
  | pure b' =>
    simp only [runAdaptEnv, UC.advance_pure, map_pure, pure_bind, adaptiveEnvAction]
    rw [runFrom_of_output_isSome S f (by simp)]
    rfl
  | query_bind u cont ih =>
    obtain ⟨hle, hcont⟩ := OracleComp.IsCostBounded.liftBind_iff.mp hprog
    rcases u with k | q
    · rw [runAdaptEnv_sample,
        UC.machine_runFrom_sample (UC.adaptiveExecMachine mode P A κ) k cont (sA, sP)]
      uc_norm
      exact bind_congr fun a => ih a (hcont a) ho hh hf
    · rcases q with pq | q
      · simp only [Sum.elim_inr, Sum.elim_inl] at hle hcont
        obtain ⟨f', rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 2 ≤ f)
        rw [runAdaptEnv, UC.advance_query]
        simp only [map_pure, pure_bind, adaptiveEnvAction]
        refine (runAdapt_proto_step mode P A Z κ (f' + 1) (ts.stepEnv W (.emit .partyQuery pq))
          (some ⟨.inl pq, cont⟩) (.idle sA) sP _ .partyReply (AdaptivePartyR.ofSpec pq) _ ho rfl
          (by simp [hh]) (adaptProto_handle_party mode P A Z κ pq sP)).trans ?_
        rw [adaptiveExecMachine_runFrom_inl, Machine.closeProgram_bind, map_bind]
        refine bind_congr fun ⟨r, sP'⟩ => ?_
        rw [runFrom_succ_env S f' (ts := (ts.stepEnv W (.emit .partyQuery pq)).stepNode W .proto
            (.emit .partyReply (AdaptivePartyR.ofSpec pq r)))
          (d := .deliver ⟨.partyReply, AdaptivePartyR.ofSpec pq r⟩) ho rfl,
          show S.env.handle (.deliver ⟨.partyReply, AdaptivePartyR.ofSpec pq r⟩)
              (adaptSysState mode P A Z κ (some ⟨.inl pq, cont⟩) (.idle sA) sP').env = _ from
            adaptiveEnvComp_handle_ofSpec Z κ pq r cont]
        exact ih r (hcont r) ho (by simp [hh]) (by omega)
      · simp only [Sum.elim_inr] at hle hcont
        obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
        rw [runAdaptEnv, UC.advance_query]
        simp only [map_pure, pure_bind, adaptiveEnvAction]
        rw [runFrom_succ_node S f' (ts := ts.stepEnv W (.emit .advQuery q))
          (i := .adv) (input := ⟨.advQuery, q⟩) ho rfl (by simp [hh]),
          adaptiveExecMachine_runFrom_inr, Machine.closeProgram_bind]
        exact runAdaptAdv_eq mode P A Z κ (((A.machine κ).handle q).run sA)
          (rem := b - 2 * (tA + 1)) (hA q sA) cont
          (fun r _ _ _ _ _ ho' hh' hf' => ih r (hcont r) ho' hh' hf')
          ho (by simp [hh]) (by omega)

private theorem eval_runAdaptAdv_some_le
    (sub : ProbOracleComp (UC.netSpec (UC.AdaptiveNetQ n In NetQ) (UC.AdaptiveNetR Out NetR View))
      (AdvR × (A.machine κ).State))
    (cont : AdvR → ProbOracleComp (UC.adaptiveExecSpec n In Out AdvQ AdvR) Bool) (b : Bool)
    (houter : ∀ r f (ts : AdaptSched n In Out NetQ NetR View AdvQ AdvR) sE sA sP,
      ts.output = none → ts.halted = ∅ →
      (runAdaptEnv mode P A Z κ f ts
        (adaptSysState mode P A Z κ sE (.idle sA) sP) (cont r)).eval (some b) ≤
        ((some ∘ Prod.fst) <$>
          Machine.closeProgram ((UC.adaptiveExecMachine mode P A κ).runFrom (cont r) (sA, sP))).eval
          (some b))
    {q : AdvQ} {f : ℕ} {ts : AdaptSched n In Out NetQ NetR View AdvQ AdvR}
    {s₁ : AdaptiveAdvState n In Out NetQ NetR View AdvR (A.machine κ).State}
    {sP : UC.AdaptiveRouterState (P.machine κ).State View n}
    (ho : ts.output = none) (hh : ts.halted = ∅) :
    (runAdaptAdv mode P A Z κ f ts
        (adaptSysState mode P A Z κ (some ⟨.inr q, cont⟩) s₁ sP) sub).eval (some b) ≤
      ((some ∘ Prod.fst) <$>
        (Machine.closeProgram ((UC.adaptiveRouter mode P κ (A.initial κ)).runFrom
            (UC.liftAdaptiveNet sub) sP) >>= fun ((r, sA'), sP') =>
          Machine.closeProgram ((UC.adaptiveExecMachine mode P A κ).runFrom
            (cont r) (sA', sP')))).eval (some b) := by
  let S := adaptiveTypedPushSystem mode P A Z κ
  let W := adaptiveWiring n In Out NetQ NetR View AdvQ AdvR
  let R := UC.adaptiveRouter mode P κ (A.initial κ)
  induction sub using OracleComp.induction generalizing f ts s₁ sP with
  | pure res =>
    rcases res with ⟨r, sA'⟩
    rcases f with _ | f'
    · simp [runAdaptAdv, adaptiveAdvAction, runFrom_zero, ho]
    · rw [runAdaptAdv, UC.advance_pure, map_pure, pure_bind]
      simp only [adaptiveAdvAction, adaptSysState_updAdv, UC.liftAdaptiveNet]
      rw [runFrom_succ_env S f' (ts := ts.stepNode W .adv (.emit .advReply r))
        (d := .deliver ⟨.advReply, r⟩) ho rfl]
      exact houter r f' (ts.stepNode W .adv (.emit .advReply r))
        (some ⟨.inr q, cont⟩) sA' sP ho hh
  | query_bind u kA ih =>
    rcases u with k | nq
    · rw [runAdaptAdv_sample, show R.runFrom (UC.liftAdaptiveNet _) sP = _ from
        UC.liftRight_runFrom_sample (UC.adaptivePartySpec n In Out) R k kA sP,
        Machine.closeProgram_bind, Machine.closeProgram_sample, bind_assoc, map_bind,
        ProbComp.eval_bind, ProbComp.eval_bind]
      exact Probability.PMF.bind_apply_mono_on_support _ _ fun a _ => ih a ho hh
    · rcases f with _ | f'
      · rw [runAdaptAdv, UC.advance_query]
        simp [adaptiveAdvAction, runFrom_zero, ho]
      · rw [runAdaptAdv, UC.advance_query]
        simp only [map_pure, pure_bind, adaptiveAdvAction, adaptSysState_updAdv]
        refine (congrArg (fun p : ProbComp _ => p.eval (some b))
          (runAdapt_proto_step mode P A Z κ f' (ts.stepNode W .adv (.emit .netQuery nq))
            _ _ sP _ .netReply (fun x => x) _ ho rfl (by simp [hh])
            (adaptProto_handle_net mode P A Z κ nq sP))).trans_le ?_
        rw [show R.runFrom (UC.liftAdaptiveNet _) sP = _ from
          UC.liftRight_runFrom_query (UC.adaptivePartySpec n In Out) R nq kA sP,
          Machine.closeProgram_bind, bind_assoc, map_bind, ProbComp.eval_bind, ProbComp.eval_bind]
        refine Probability.PMF.bind_apply_mono_on_support _ _ fun ⟨nr, sP'⟩ _ => ?_
        rcases f' with _ | f''
        · simp [runFrom_zero, ho]
        · rw [runFrom_succ_node S f''
            (ts := (ts.stepNode W .adv (.emit .netQuery nq)).stepNode W .proto
              (.emit .netReply nr)) (i := .adv) (input := ⟨.netReply, nr⟩) ho rfl (by simp [hh])]
          exact ih nr ho (by simp [hh])

private theorem eval_runAdaptEnv_some_le
    (prog : ProbOracleComp (UC.adaptiveExecSpec n In Out AdvQ AdvR) Bool) (b : Bool)
    {f : ℕ} {ts : AdaptSched n In Out NetQ NetR View AdvQ AdvR}
    {sE : Option (AdaptiveEnvCont n In Out AdvQ AdvR)} {sA : (A.machine κ).State}
    {sP : UC.AdaptiveRouterState (P.machine κ).State View n}
    (ho : ts.output = none) (hh : ts.halted = ∅) :
    (runAdaptEnv mode P A Z κ f ts (adaptSysState mode P A Z κ sE (.idle sA) sP) prog).eval
        (some b) ≤
      ((some ∘ Prod.fst) <$>
        Machine.closeProgram ((UC.adaptiveExecMachine mode P A κ).runFrom prog (sA, sP))).eval
        (some b) := by
  let S := adaptiveTypedPushSystem mode P A Z κ
  let W := adaptiveWiring n In Out NetQ NetR View AdvQ AdvR
  induction prog using OracleComp.induction generalizing f ts sE sA sP with
  | pure b' =>
    simp only [runAdaptEnv, UC.advance_pure, map_pure, pure_bind, adaptiveEnvAction]
    rw [runFrom_of_output_isSome S f (by simp)]
    exact le_rfl
  | query_bind u cont ih =>
    rcases u with k | q
    · rw [runAdaptEnv_sample,
        UC.machine_runFrom_sample (UC.adaptiveExecMachine mode P A κ) k cont (sA, sP)]
      uc_norm
      exact Probability.PMF.bind_apply_mono_on_support _ _ fun a _ => by
        simpa only [ProbComp.eval_map, Function.comp_def] using ih a ho hh
    · rcases f with _ | f'
      · rw [runAdaptEnv, UC.advance_query]
        rcases q with _ | _ <;> simp [adaptiveEnvAction, runFrom_zero, ho]
      · rcases q with pq | q
        · rw [runAdaptEnv, UC.advance_query]
          simp only [map_pure, pure_bind, adaptiveEnvAction]
          refine (congrArg (fun p : ProbComp _ => p.eval (some b))
            (runAdapt_proto_step mode P A Z κ f' (ts.stepEnv W (.emit .partyQuery pq))
              (some ⟨.inl pq, cont⟩) (.idle sA) sP _ .partyReply (AdaptivePartyR.ofSpec pq) _
              ho rfl (by simp [hh]) (adaptProto_handle_party mode P A Z κ pq sP))).trans_le ?_
          rw [adaptiveExecMachine_runFrom_inl, Machine.closeProgram_bind, map_bind,
            ProbComp.eval_bind, ProbComp.eval_bind]
          refine Probability.PMF.bind_apply_mono_on_support _ _ fun ⟨r, sP'⟩ _ => ?_
          rcases f' with _ | f''
          · simp [runFrom_zero, ho]
          · rw [runFrom_succ_env S f'' (ts := (ts.stepEnv W (.emit .partyQuery pq)).stepNode W
                .proto (.emit .partyReply (AdaptivePartyR.ofSpec pq r)))
              (d := .deliver ⟨.partyReply, AdaptivePartyR.ofSpec pq r⟩) ho rfl,
              show S.env.handle (.deliver ⟨.partyReply, AdaptivePartyR.ofSpec pq r⟩)
                  (adaptSysState mode P A Z κ (some ⟨.inl pq, cont⟩) (.idle sA) sP').env = _ from
                adaptiveEnvComp_handle_ofSpec Z κ pq r cont]
            exact ih r ho (by simp [hh])
        · rw [runAdaptEnv, UC.advance_query]
          simp only [map_pure, pure_bind, adaptiveEnvAction]
          rw [runFrom_succ_node S f' (ts := ts.stepEnv W (.emit .advQuery q))
            (i := .adv) (input := ⟨.advQuery, q⟩) ho rfl (by simp [hh]),
            adaptiveExecMachine_runFrom_inr, Machine.closeProgram_bind]
          exact eval_runAdaptAdv_some_le mode P A Z κ (((A.machine κ).handle q).run sA) cont b
            (fun r _ _ _ _ _ ho' hh' => ih r ho' hh') ho (by simp [hh])

/-- Finite-role initialization characterization for `adaptiveTypedPushSystem`: samples
`(A.machine κ).init` and `(UC.adaptiveRouter mode P κ (A.initial κ)).init` independently, leaving
the environment state `none` and the adversary state `.idle`. -/
theorem eval_init_adaptiveTypedPushSystem :
    (initSystem (adaptiveTypedPushSystem mode P A Z κ)).eval =
      (A.machine κ).init.eval.bind fun sA =>
        (UC.adaptiveRouter mode P κ (A.initial κ)).init.eval.map fun sP =>
          SystemState.mk none (fun i => PushRole.casesOn i (AdaptiveAdvState.idle sA) sP) := by
  change (initSystem (execSystem _ _ _)).eval = _
  rw [eval_initSystem_execSystem]
  simp only [adaptiveEnvComp, adaptiveAdvComp, adaptiveProtoComp, adaptiveClosedProtoComp, pmf_norm]
  rfl

end BridgeProof

section BridgeTheorems

variable {n : ℕ} {In Out NetQ NetR View AdvQ AdvR : Type}

/-- **Weighted-cost adaptive pull-to-push output equivalence (`run`)**: when every path of `Z κ z`
has weighted scheduler-step cost at most `b` (charging `0` per private sample, `2` per party or
`.status` query, and `2 * (tA + 1)` per adversary query), each activation of `A.machine κ` makes at
most `tA` external queries, and `b + 1 ≤ fuel`, running `adaptiveTypedPushSystem mode P A Z κ`
produces the exact same `Option Bool` distribution as `(UC.adaptiveExec mode P A Z κ z).eval.map
some`. -/
theorem eval_run_adaptiveTypedPushSystem_of_cost
    (mode : UC.CorruptionMode) (P : UC.AdaptiveProtocol n In Out NetQ NetR View)
    (A : UC.AdaptiveAdversary n In Out NetQ NetR View AdvQ AdvR)
    (Z : UC.AdaptiveEnvironment n In Out AdvQ AdvR)
    (κ : ℕ) (z : List Bool) {b tA fuel : ℕ}
    (hZ : OracleComp.IsCostBounded
      (Sum.elim (fun _ => 0) (Sum.elim (fun _ => 2) (fun _ => 2 * (tA + 1)))) (Z κ z) b)
    (hA : ∀ q s, ProbOracleComp.IsQueryBounded (((A.machine κ).handle q).run s) tA)
    (hfuel : b + 1 ≤ fuel) :
    (run (adaptiveTypedPushSystem mode P A Z κ) z fuel).eval =
      (UC.adaptiveExec mode P A Z κ z).eval.map some := by
  obtain ⟨f', rfl⟩ : ∃ f', fuel = f' + 1 := ⟨fuel - 1, by omega⟩
  uc_norm [eval_run, eval_init_adaptiveTypedPushSystem mode P A Z κ,
    eval_adaptiveExec_eq_bind mode P A Z κ z]
  refine congrArg (A.machine κ).init.eval.bind (funext fun sA =>
    congrArg (UC.adaptiveRouter mode P κ (A.initial κ)).init.eval.bind (funext fun sP => ?_))
  rw [runFrom_succ_env (adaptiveTypedPushSystem mode P A Z κ) f' (d := .start z) rfl rfl]
  exact (ProbComp.eval_map ..).symm.trans ((congrArg ProbComp.eval
    (runAdaptEnv_eq mode P A Z κ (Z κ z) hZ hA rfl rfl (by omega))).trans (ProbComp.eval_map ..))

/-- **Adaptive pull-to-push output equivalence (`run`)**: when `Z κ z` makes at most `bZ` external
queries, each activation of `A.machine κ` makes at most `tA` external queries, and
`ucPullBridgeFuel bZ tA ≤ fuel`, `run (adaptiveTypedPushSystem mode P A Z κ) z fuel` has the exact
same `Option Bool` distribution as `(UC.adaptiveExec mode P A Z κ z).eval.map some`. -/
theorem eval_run_adaptiveTypedPushSystem
    (mode : UC.CorruptionMode) (P : UC.AdaptiveProtocol n In Out NetQ NetR View)
    (A : UC.AdaptiveAdversary n In Out NetQ NetR View AdvQ AdvR)
    (Z : UC.AdaptiveEnvironment n In Out AdvQ AdvR)
    (κ : ℕ) (z : List Bool) {bZ tA fuel : ℕ}
    (hZ : ProbOracleComp.IsQueryBounded (Z κ z) bZ)
    (hA : ∀ q s, ProbOracleComp.IsQueryBounded (((A.machine κ).handle q).run s) tA)
    (hfuel : ucPullBridgeFuel bZ tA ≤ fuel) :
    (run (adaptiveTypedPushSystem mode P A Z κ) z fuel).eval =
      (UC.adaptiveExec mode P A Z κ z).eval.map some := by
  have hcost := hZ.mul_of_le (c := 2 * (tA + 1))
    (cost' := Sum.elim (fun _ => 0) (Sum.elim (fun _ => 2) (fun _ => 2 * (tA + 1)))) fun
      | .inl _ => by simp
      | .inr (.inl _) => show 2 ≤ 1 * (2 * (tA + 1)) by omega
      | .inr (.inr _) => by simp
  refine eval_run_adaptiveTypedPushSystem_of_cost mode P A Z κ z hcost hA ?_
  unfold ucPullBridgeFuel at hfuel
  rwa [← Nat.mul_assoc, Nat.mul_comm bZ 2]

/-- **Unconditional adaptive pull-to-push sub-distribution bound (`run`)**: at every scheduler
budget `fuel : ℕ` and every decision bit `b : Bool`, with no query-bound premises on `Z` or `A`, the
probability that `adaptiveTypedPushSystem mode P A Z κ` outputs `some b` is at most the probability
that `UC.adaptiveExec mode P A Z κ z` outputs `b` (early fuel exhaustion emits `none`). -/
theorem eval_run_adaptiveTypedPushSystem_some_le
    (mode : UC.CorruptionMode) (P : UC.AdaptiveProtocol n In Out NetQ NetR View)
    (A : UC.AdaptiveAdversary n In Out NetQ NetR View AdvQ AdvR)
    (Z : UC.AdaptiveEnvironment n In Out AdvQ AdvR)
    (κ : ℕ) (z : List Bool) (fuel : ℕ) (b : Bool) :
    (run (adaptiveTypedPushSystem mode P A Z κ) z fuel).eval (some b) ≤
      (UC.adaptiveExec mode P A Z κ z).eval b := by
  rcases fuel with _ | f
  · simp [eval_run_zero]
  rw [← Probability.PMF.map_apply_of_injective (UC.adaptiveExec mode P A Z κ z).eval
    (Option.some_injective Bool) b]
  uc_norm [eval_run, eval_init_adaptiveTypedPushSystem mode P A Z κ,
    eval_adaptiveExec_eq_bind mode P A Z κ z]
  refine Probability.PMF.bind_apply_mono_on_support _ _ fun sA _ =>
    Probability.PMF.bind_apply_mono_on_support _ _ fun sP _ => ?_
  simp only [← ProbComp.eval_map]
  rw [runFrom_succ_env _ f (d := .start z) rfl rfl]
  exact eval_runAdaptEnv_some_le mode P A Z κ (Z κ z) b (f := f)
    (ts := SchedulerState.initial z) (sE := none) (sA := sA) (sP := sP) rfl rfl

/-- Every execution path of `prog` deciding a bit `b` with `P b = true` consumes at least `k`
scheduler steps before its final deciding activation under `UC.adaptiveDummyAdversary` (`0` per
private sample, `2` per party or `.status` query, `4` per adversary query). -/
@[expose] def HasMinAdaptiveDummyStepsFor (P : Bool → Bool) :
    ProbOracleComp (UC.adaptiveExecSpec n In Out AdvQ AdvR) Bool → ℕ → Prop
  | .pure b, k => bif P b then k = 0 else True
  | .liftBind (.inl _) cont, k => ∀ a, HasMinAdaptiveDummyStepsFor P (cont a) k
  | .liftBind (.inr (.inl _)) cont, k => ∀ o, HasMinAdaptiveDummyStepsFor P (cont o) (k - 2)
  | .liftBind (.inr (.inr _)) cont, k => ∀ r, HasMinAdaptiveDummyStepsFor P (cont r) (k - 4)

/-- Every execution path of `prog` consumes at least `k` scheduler steps before its final deciding
activation under `UC.adaptiveDummyAdversary`. -/
@[expose] def HasMinAdaptiveDummySteps
    (prog : ProbOracleComp (UC.adaptiveExecSpec n In Out AdvQ AdvR) Bool) (k : ℕ) : Prop :=
  HasMinAdaptiveDummyStepsFor (fun _ => true) prog k

private theorem eval_runAdaptEnv_dummy_some_eq_zero
    (mode : UC.CorruptionMode) (P : UC.AdaptiveProtocol n In Out NetQ NetR View)
    (C₀ : ℕ → Finset (Fin n))
    (Z : UC.AdaptiveEnvironment n In Out (UC.AdaptiveNetQ n In NetQ)
      (UC.AdaptiveNetR Out NetR View)) (κ : ℕ)
    (prog : ProbOracleComp (UC.adaptiveExecSpec n In Out (UC.AdaptiveNetQ n In NetQ)
      (UC.AdaptiveNetR Out NetR View)) Bool)
    {Pred : Bool → Bool} {b : Bool} (hb : Pred b = true) {k f : ℕ}
    (hprog : HasMinAdaptiveDummyStepsFor Pred prog k) (hf : f < k)
    {ts : AdaptSched n In Out NetQ NetR View (UC.AdaptiveNetQ n In NetQ)
      (UC.AdaptiveNetR Out NetR View)}
    {sE : Option (AdaptiveEnvCont n In Out (UC.AdaptiveNetQ n In NetQ)
      (UC.AdaptiveNetR Out NetR View))}
    {sP : UC.AdaptiveRouterState (P.machine κ).State View n}
    (ho : ts.output = none) (hh : ts.halted = ∅) :
    let A := UC.adaptiveDummyAdversary C₀ NetQ NetR
    (runAdaptEnv mode P A Z κ f ts (adaptSysState mode P A Z κ sE (.idle ()) sP) prog).eval
      (some b) = 0 := by
  intro A
  let S := adaptiveTypedPushSystem mode P A Z κ
  let W := adaptiveWiring n In Out NetQ NetR View (UC.AdaptiveNetQ n In NetQ)
    (UC.AdaptiveNetR Out NetR View)
  have hbind {α β : Type} (p : ProbComp α) (c : α → ProbComp β) {x : β}
      (hc : ∀ y, (c y).eval x = 0) : (p >>= c).eval x = 0 := by
    simp only [ProbComp.eval_bind, PMF.bind_apply, hc, mul_zero, tsum_zero]
  induction prog using OracleComp.induction generalizing k f ts sE sP with
  | pure b' =>
    have hne : b ≠ b' := by
      rintro rfl
      have hk : bif Pred b then k = 0 else True := hprog
      simp only [hb, Bool.cond_true] at hk
      omega
    rw [runAdaptEnv, UC.advance_pure, map_pure, pure_bind]
    simp [adaptiveEnvAction, runFrom_of_output_isSome, hne]
  | query_bind u cont ih =>
    rcases u with m | q
    · rw [runAdaptEnv_sample, ProbComp.eval_bind, PMF.bind_apply]
      simp only [ih _ (hprog _) hf ho hh, mul_zero, tsum_zero]
    · rw [runAdaptEnv, UC.advance_query, map_pure, pure_bind]
      rcases f with _ | f
      · rcases q with _ | _ <;> simp [adaptiveEnvAction, runFrom_zero, ho]
      rcases q with pq | q <;> simp only [adaptiveEnvAction]
      · refine (congrArg (fun p : ProbComp _ => p.eval (some b)) (runAdapt_proto_step mode P A Z κ f
          (ts.stepEnv W (.emit .partyQuery pq)) (some ⟨.inl pq, cont⟩) (.idle ()) sP _ .partyReply
          (AdaptivePartyR.ofSpec pq) _ ho rfl (by simp [hh])
          (adaptProto_handle_party mode P A Z κ pq sP))).trans (hbind _ _ fun ⟨r, sP'⟩ => ?_)
        rcases f with _ | f
        · simp [runFrom_zero, ho]
        · rw [runFrom_succ_env S f
            (ts := (ts.stepEnv W (.emit .partyQuery pq)).stepNode W .proto
              (.emit .partyReply (AdaptivePartyR.ofSpec pq r)))
            (d := .deliver ⟨.partyReply, AdaptivePartyR.ofSpec pq r⟩) ho rfl,
            show S.env.handle _ _ = _ from adaptiveEnvComp_handle_ofSpec Z κ pq r cont]
          exact ih r (hprog r) (by omega) ho (by simp [hh])
      · let ts₁ := ts.stepEnv W (.emit .advQuery q)
        rw [runFrom_succ_node_of_pure S f (ts := ts₁) (i := .adv) (input := ⟨.advQuery, q⟩)
          (out := .emit .netQuery q) (s' := .waiting fun r => pure (r, ())) ho rfl
          (by simp [ts₁, hh]) rfl, adaptSysState_updAdv]
        rcases f with _ | f
        · simp [runFrom_zero, ts₁, ho]
        refine (congrArg (fun p : ProbComp _ => p.eval (some b)) (runAdapt_proto_step mode P A Z κ f
          (ts₁.stepNode W .adv (.emit .netQuery q)) (some ⟨.inr q, cont⟩)
          (.waiting fun r => pure (r, ())) sP _ .netReply (fun x => x) _ ho rfl (by simp [ts₁, hh])
          (adaptProto_handle_net mode P A Z κ q sP))).trans (hbind _ _ fun ⟨nr, sP'⟩ => ?_)
        rcases f with _ | f
        · simp [runFrom_zero, ts₁, ho]
        let ts₃ := (ts₁.stepNode W .adv (.emit .netQuery q)).stepNode W .proto (.emit .netReply nr)
        rw [runFrom_succ_node_of_pure S f (ts := ts₃) (i := .adv) (input := ⟨.netReply, nr⟩)
          (out := .emit .advReply nr) (s' := .idle ()) ho rfl (by simp [ts₃, ts₁, hh])
          (by simp [S, adaptiveTypedPushSystem, execSystem, adaptiveAdvComp, UC.advance_pure,
            adaptiveAdvAction])]
        erw [adaptSysState_updAdv]
        rcases f with _ | f
        · simp [runFrom_zero, ts₃, ts₁, ho]
        rw [runFrom_succ_env S f (ts := ts₃.stepNode S.wiring .adv (.emit .advReply nr))
          (d := .deliver ⟨.advReply, nr⟩) ho rfl]
        exact ih nr (hprog nr) (by omega) ho (by simp [ts₃, ts₁, hh])

/-- **Exact-step decision lower bound under `UC.adaptiveDummyAdversary`**: if every execution path
of `Z κ z` deciding a bit selected by `Pred` requires at least `k` scheduler steps before its
final deciding activation, then every run with `fuel ≤ k` decides each such bit with probability
`0`. -/
theorem eval_run_adaptiveTypedPushSystem_dummy_some_eq_zero
    (mode : UC.CorruptionMode) (P : UC.AdaptiveProtocol n In Out NetQ NetR View)
    (C₀ : ℕ → Finset (Fin n))
    (Z : UC.AdaptiveEnvironment n In Out (UC.AdaptiveNetQ n In NetQ)
      (UC.AdaptiveNetR Out NetR View))
    (κ : ℕ) (z : List Bool) {Pred : Bool → Bool} {b : Bool} {k fuel : ℕ}
    (hZ : HasMinAdaptiveDummyStepsFor Pred (Z κ z) k) (hb : Pred b = true) (hfuel : fuel ≤ k) :
    (run (adaptiveTypedPushSystem mode P (UC.adaptiveDummyAdversary C₀ NetQ NetR) Z κ)
      z fuel).eval (some b) = 0 := by
  rcases fuel with _ | f
  · simp [eval_run_zero]
  uc_norm [eval_run, eval_init_adaptiveTypedPushSystem mode P
    (UC.adaptiveDummyAdversary C₀ NetQ NetR) Z κ]
  simp only [PMF.bind_apply]
  refine tsum_eq_zero_iff.mpr fun _sA => mul_eq_zero_of_right _ <|
    tsum_eq_zero_iff.mpr fun sP => mul_eq_zero_of_right _ ?_
  rw [← ProbComp.eval_map, runFrom_succ_env _ f (d := .start z) rfl rfl]
  exact eval_runAdaptEnv_dummy_some_eq_zero mode P C₀ Z κ (Z κ z) hb hZ (by omega)
    (ts := SchedulerState.initial z) (sE := none) (sP := sP) rfl rfl

/-- **Exact-step timeout lower bound under `UC.adaptiveDummyAdversary`**: if every execution path
of `Z κ z` requires at least `k` scheduler steps before its final deciding activation, then every
run with `fuel ≤ k` times out with probability `1`. -/
theorem eval_run_adaptiveTypedPushSystem_dummy_eq_none
    (mode : UC.CorruptionMode) (P : UC.AdaptiveProtocol n In Out NetQ NetR View)
    (C₀ : ℕ → Finset (Fin n))
    (Z : UC.AdaptiveEnvironment n In Out (UC.AdaptiveNetQ n In NetQ)
      (UC.AdaptiveNetR Out NetR View))
    (κ : ℕ) (z : List Bool) {k fuel : ℕ}
    (hZ : HasMinAdaptiveDummySteps (Z κ z) k) (hfuel : fuel ≤ k) :
    (run (adaptiveTypedPushSystem mode P (UC.adaptiveDummyAdversary C₀ NetQ NetR) Z κ)
      z fuel).eval = PMF.pure none :=
  eval_run_eq_pure_none_of_some_eq_zero _ z fun _ =>
    eval_run_adaptiveTypedPushSystem_dummy_some_eq_zero mode P C₀ Z κ z hZ rfl hfuel

/-- **Adaptive pull-to-push output equivalence (`exec`)**: under `ucPullBridgeFuel bZ tA ≤ fuel`,
`exec (adaptiveTypedPushSystem mode P A Z κ) z fuel` has the exact same Boolean output distribution
as `UC.adaptiveExec mode P A Z κ z`. -/
theorem eval_exec_adaptiveTypedPushSystem
    (mode : UC.CorruptionMode) (P : UC.AdaptiveProtocol n In Out NetQ NetR View)
    (A : UC.AdaptiveAdversary n In Out NetQ NetR View AdvQ AdvR)
    (Z : UC.AdaptiveEnvironment n In Out AdvQ AdvR)
    (κ : ℕ) (z : List Bool) {bZ tA fuel : ℕ}
    (hZ : ProbOracleComp.IsQueryBounded (Z κ z) bZ)
    (hA : ∀ q s, ProbOracleComp.IsQueryBounded (((A.machine κ).handle q).run s) tA)
    (hfuel : ucPullBridgeFuel bZ tA ≤ fuel) :
    (exec (adaptiveTypedPushSystem mode P A Z κ) z fuel).eval =
      (UC.adaptiveExec mode P A Z κ z).eval := by
  rw [eval_exec, eval_run_adaptiveTypedPushSystem mode P A Z κ z hZ hA hfuel, PMF.map_comp]
  exact PMF.map_id _

/-- Once `fuel` meets `ucPullBridgeFuel bZ tA`, the timeout probability of
`adaptiveTypedPushSystem` is exactly zero. -/
theorem eval_run_adaptiveTypedPushSystem_none_eq_zero
    (mode : UC.CorruptionMode) (P : UC.AdaptiveProtocol n In Out NetQ NetR View)
    (A : UC.AdaptiveAdversary n In Out NetQ NetR View AdvQ AdvR)
    (Z : UC.AdaptiveEnvironment n In Out AdvQ AdvR)
    (κ : ℕ) (z : List Bool) {bZ tA fuel : ℕ}
    (hZ : ProbOracleComp.IsQueryBounded (Z κ z) bZ)
    (hA : ∀ q s, ProbOracleComp.IsQueryBounded (((A.machine κ).handle q).run s) tA)
    (hfuel : ucPullBridgeFuel bZ tA ≤ fuel) :
    (run (adaptiveTypedPushSystem mode P A Z κ) z fuel).eval none = 0 := by
  rw [eval_run_adaptiveTypedPushSystem mode P A Z κ z hZ hA hfuel, PMF.map_apply]
  simp

/-- Specialization of `eval_exec_adaptiveTypedPushSystem` to `UC.AdaptiveEnvironment.PolyBounded`
and `UC.AdaptiveAdversary.PolyBounded`. -/
theorem eval_exec_adaptiveTypedPushSystem_of_polyBounded
    (mode : UC.CorruptionMode) (P : UC.AdaptiveProtocol n In Out NetQ NetR View)
    (A : UC.AdaptiveAdversary n In Out NetQ NetR View AdvQ AdvR)
    (Z : UC.AdaptiveEnvironment n In Out AdvQ AdvR)
    {pZ pA : Polynomial ℕ} (hZ : Z.PolyBounded pZ) (hA : A.PolyBounded pA)
    (κ : ℕ) (z : List Bool) {fuel : ℕ}
    (hfuel : ucPullBridgeFuel (pZ.eval κ) (pA.eval κ) ≤ fuel) :
    (exec (adaptiveTypedPushSystem mode P A Z κ) z fuel).eval =
      (UC.adaptiveExec mode P A Z κ z).eval :=
  eval_exec_adaptiveTypedPushSystem mode P A Z κ z
    ((hZ κ z).of_le fun q => by cases q <;> simp)
    (fun q s => ((hA κ).2 q s).of_le fun q' => by cases q' <;> simp) hfuel

/-- Computational closeness of two adaptive pull executions carries over to the embedded push
executions, once each side has the fuel for its own external-query budget. -/
theorem adaptiveTypedPush_of_close {NQ₁ NR₁ V₁ NQ₂ NR₂ V₂ : Type} {mode : UC.CorruptionMode}
    {P : UC.AdaptiveProtocol n In Out NQ₁ NR₁ V₁}
    {Q : UC.AdaptiveProtocol n In Out NQ₂ NR₂ V₂}
    {A : UC.AdaptiveAdversary n In Out NQ₁ NR₁ V₁ AdvQ AdvR}
    {S : UC.AdaptiveAdversary n In Out NQ₂ NR₂ V₂ AdvQ AdvR}
    {Z : UC.AdaptiveEnvironment n In Out AdvQ AdvR}
    (h : UC.Computational.Close (UC.adaptiveExec mode P A Z) (UC.adaptiveExec mode Q S Z))
    {bZ : ℕ → List Bool → ℕ} {tA tS : ℕ → ℕ} {fuel₁ fuel₂ : ℕ → List Bool → ℕ}
    (hZ : ∀ κ z, ProbOracleComp.IsQueryBounded (Z κ z) (bZ κ z))
    (hA : ∀ κ q s, ProbOracleComp.IsQueryBounded (((A.machine κ).handle q).run s) (tA κ))
    (hS : ∀ κ q s, ProbOracleComp.IsQueryBounded (((S.machine κ).handle q).run s) (tS κ))
    (hf₁ : ∀ κ z, ucPullBridgeFuel (bZ κ z) (tA κ) ≤ fuel₁ κ z)
    (hf₂ : ∀ κ z, ucPullBridgeFuel (bZ κ z) (tS κ) ≤ fuel₂ κ z) :
    UC.Computational.Close
      (fun κ z => exec (adaptiveTypedPushSystem mode P A Z κ) z (fuel₁ κ z))
      (fun κ z => exec (adaptiveTypedPushSystem mode Q S Z κ) z (fuel₂ κ z)) :=
  (UC.Computational.Close.of_eval_eq fun κ z => eval_exec_adaptiveTypedPushSystem mode P A Z κ z
      (hZ κ z) (hA κ) (hf₁ κ z)).trans
    (h.trans (UC.Computational.Close.of_eval_eq fun κ z => (eval_exec_adaptiveTypedPushSystem
      mode Q S Z κ z (hZ κ z) (hS κ) (hf₂ κ z)).symm))

/-- A strict-PPT output law of an adaptive pull execution carries over to the embedded push
execution. It does not bound the running time of the scheduler. -/
theorem isPPT_adaptiveTypedPush {mode : UC.CorruptionMode}
    {P : UC.AdaptiveProtocol n In Out NetQ NetR View}
    {A : UC.AdaptiveAdversary n In Out NetQ NetR View AdvQ AdvR}
    {Z : UC.AdaptiveEnvironment n In Out AdvQ AdvR}
    (h : IsPPT Turing.MultiTapeTM.encBool (UC.adaptiveExec mode P A Z))
    {bZ fuel : ℕ → List Bool → ℕ} {tA : ℕ → ℕ}
    (hZ : ∀ κ z, ProbOracleComp.IsQueryBounded (Z κ z) (bZ κ z))
    (hA : ∀ κ q s, ProbOracleComp.IsQueryBounded (((A.machine κ).handle q).run s) (tA κ))
    (hf : ∀ κ z, ucPullBridgeFuel (bZ κ z) (tA κ) ≤ fuel κ z) :
    IsPPT Turing.MultiTapeTM.encBool
      (fun κ z => exec (adaptiveTypedPushSystem mode P A Z κ) z (fuel κ z)) :=
  h.congr fun κ z =>
    (eval_exec_adaptiveTypedPushSystem mode P A Z κ z (hZ κ z) (hA κ) (hf κ z)).symm

end BridgeTheorems

end Cslib.Crypto.Protocols.UC.TypedPush
